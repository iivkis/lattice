# Состояние реализации LATTICE (спека v3.0.6)

## Текущий incremental снимок — 2026-12-26 UTC

Ветка: `arena/1e021881-lattice`, ответвлена от `05697892`. Фокус этого этапа —
**коллекционный рантайм §12** (закрытие D-01 по-настоящему, а не разбиением на
пункты): `String` (D-01.1) и `Vec[T]` для `Copy`-элементов (D-01.2) —
`new`/`push`/`len`/`is_empty`/`clear`/`free`/`get`/`pop`/`remove` — в VM и в
native, с одинаковыми ответами. По дороге закрыты три дефекта, найденные при
проверке, а не тестами: D-69 (беззнаковое сравнение выдавалось как знаковое —
безопасная программа читала за границей вектора), D-68 (решатель
экспоненциален по цепочке checked-арифметики) и D-64/D-66 (SSA-присваивание в
ветвях и `for i in 0..n`); D-67 (время жизни вида) остаётся открытым.

Направление работ и критерий отбора задач — [`docs/DIRECTION.md`](docs/DIRECTION.md):
сначала то, что закрывает класс ошибок (дифференциальное исполнение,
валидация бэкенда, бюджет обязательств — D-70/D-71/D-72), потом новая
функциональность.

Свежие измерения выполнены на рабочем дереве этой ветки.
ABI design подтверждён пользователем: export multi-value uses
`void f(..., f_result *out)`; native `main -> Result` uses `Ok=0` и typed `Err`
status conversion. No-legacy cleanup удалил старый `corpus/spec` matrix и его
harness; текущие §14-блоки извлекаются из спецификации через
`normative_examples.rs` (с policy-root `pub` в памяти), а `corpus/min` остаётся
isolated regression corpus. Нормативный §15.2 и parser inventory синхронизированы:
три inert флага больше не перечисляются как supported surface.

| Проверка | Результат |
|---|---|
| `cargo fmt --all -- --check` | чисто |
| `cargo clippy --workspace --offline --all-targets -- -D warnings` | без ошибок |
| `cargo test --workspace --offline --all-targets` | **975 passed, 0 failed, 63 harness**; exit 0 |
| targeted D-34/D-35/D-60/D-62/D-64/D-65/D-66 CLI + parser suites | **157 passed, 0 failed** (`--test derive` 40, `--test derived` 13, `--test loops` 20, `--test parse_examples` 16, `--test d65_backend` 5, `--test strings` 7, `--test vec` 13, `--test ownership_types` 8) |
| `crates/lattice-cli/tests/variants.rs` | **15 passed** (previous merged snapshot) |
| `crates/lattice-cli/tests/normative_examples.rs` | **1 passed**: current §14 blocks extracted from the specification |
| `crates/lattice-cli/tests/par.rs` | **20 passed**, including C caller result copy |
| `lat test --suite all` | **33/33 dispatcher suites passed** — 67 проверок по 38 уникальным target'ам, каждый target запускается один раз (было 67 запусков) |
| `lat conformance --op-matrix all --fp-mode strict` | **13266/13266**, native_checked=13266 |
| `lat conformance --op-matrix all --fp-mode fast` | **13728/13728**, native_checked=13728 |
| `lat audit-repo` | **passed=true, 10/10 checks** |
| `scripts/native-check.sh` | **ok**, включая `vm == llvm (derive)` — 15/15 на `scripts/derive_generic.lat`, `vm == llvm (loop state)` — 16 на `scripts/loop_state.lat`, `vm == llvm (string)` — 22 на `scripts/strings.lat`, `vm == llvm (string buffer)` — 47 на `scripts/strbuf.lat` и `vm == llvm (vector)` — 26 на `scripts/vecbuf.lat`, `vm == llvm (derived body)` — 48 на `scripts/derived_body.lat`; `llvm-as` отсутствует (optional) |
| `scripts/cross-check.sh` | **ok**; `lat test scripts/cross.lat --backend both` — **3/3 tests agree (vm == native)**; `tests/backend.rs` **10/10** |
| `scripts/cli-inventory.sh` | **ok**; `cli_inventory` **8/8**, removed flags return exit 2 |
| targeted `rustfmt --check` for changed enum/monomorphise files | **ok**; full workspace fmt also passes |

### Тело из контракта: `derived;`

Функция, у которой контракт *определяет* результат (`ensures ret == e`), больше
не требует тела:

```lattice
pub fn doubled(x: u64) -> ret: u64
  requires x <= 1000u64
  ensures ret == x + x
  eff() cost(time <= 1, work <= 1, mem = 0)
derived;
```

`derived;` — мягкое слово, стоящее на месте блока. Расширитель подставляет
`e` до типизации, поэтому дальше это обычная функция: одинаковый Core с
написанной руками (`crates/lattice-cli/tests/derived.rs`, 13 тестов), те же
эффекты, стоимость, обязательства и оба исполнителя. Ноль определяющих клауз —
`E4001/DERIVED_UNDEFINED`, две — `E4001/DERIVED_AMBIGUOUS`, «спецификация вместо
терма» (`old(..)`, квантор, ссылка на `ret`, const-параметр функции) —
`E4001/DERIVED_BODY`; у
`stream fn`/`chor fn` тело — форма, а не значение, и `derived` отклоняется по
имени. Та же граница показана на `corpus/min/derived_*.lat` (4 строки в
`corpus/CASES.md`).

Чего это **не** делает: не выводит алгоритмы. Бинарный поиск и всё, чей результат
задан предикатом (`a[i] == k`), остаётся рукописным — контракт его не определяет,
и равенство доказательств у разных тел как раз это и означает. Аргумент и порядок
дальнейших шагов (выразительные постусловия → объявленные стратегии → кандидаты
со стоимостью) — [`docs/SYNTHESIS.md`](docs/SYNTHESIS.md), статус — D-73.

Строки `normative_examples` и `par` в таблице выше — наследованные результаты
previous merged snapshot; в текущем pass они не перезапускались (`normative_examples`
покрывает §14-блоки, которые этот pass не менял). `lat test --suite all`,
`cli-inventory` и обе conformance-матрицы перезапущены на этом дереве (D-51).

Derived generic instances: `#[derive(Clone, Eq, Ord)]` для `P[T]` при `T = i64`
исполняется в VM и native (`vm == llvm (derive)`). Раньше такие программы
принимались `lat check`, но падали fail-stop'ом `E5005/VM`
(`no such function \`i64::clone\``): скалярные impl — intrinsic, символов нет.
Теперь инстанс несёт операцию сам — `copy` (новая Core-операция, §5 memory
group), `cmp`/`fcmp`, и для `cmp` вызов синтезированного
`__lat_scalar_cmp::<ty>` с тем же diamond'ом `Ordering`, что строит lowering для
конкретного ресивера. `Eq`/`Ord` на float-инстансе отвергается на `lat check`
(`E2008/DERIVE_FLOAT_FIELD`), потому что при объявлении generic-поля `T` открыт.

Derived options and Debug/Hash: `#[ser(skip)]` не выводит поле и не читает его
(заполняет `Default`), у варианта `skip` даёт `UnknownVariant` на чтении вместо
молчаливого декодирования; `rename`/`rename_all`/`rename_all_fields`/
`transparent`/`default` доходят до wire в JSON и binary. `#[dbg(skip)]` не
печатает поле, `#[dbg(redacted)]` печатает `<redacted>` и не требует `Debug` у
типа поля. `#[derive(Debug)]` исполняется через `std::fmt::to_string`
(`Outer { i: Inner { a: 1 }, b: true }`, `A(3)`, `B`, `C { x: 4 }`), а
`#[derive(Hash)]` — через пользовательский `Hasher`: обход идёт по полям в
порядке объявления, у перечисления первым индекс варианта, и равные значения
дают равный хеш. Восемь новых тестов в `crates/lattice-cli/tests/derive.rs`
(`--test derive` 32 → 40).

Находка этого pass (не связана с `#[derive]`, воспроизводилась на `f8c486b`) —
D-64 — **исправлена здесь**. Присваивание локальной внутри `if`/`if`-`else` не
доходило до точки слияния, а присваивание внутри тела `while`/`for` не
становилось параметром головы, поэтому
`let mut n = 0; if 1 < 2 { n = n + 1; } n` давал `0` и в VM, и в native, а
`while n < 3 { n = n + 1; }` выглядел как исчерпанный шаг-бюджет. Теперь ветви
материализуют оба операнда в своих региональных областях (настоящий φ), а
внешние локальные, которым тело цикла делает простое присваивание, становятся
дополнительными параметрами головы/выхода и переустанавливают внешнюю привязку в
той области, где имя жило до цикла. Те же программы дают `1`, `3` (while),
`3` (for), `63` (слот и внешняя локальная вместе), `6` (вложенные циклы), `36`
(struct через голову); `scripts/native-check.sh` сверяет VM и native на
`scripts/loop_state.lat` (`vm == llvm (loop state)` — 16). Регрессии:
`crates/lattice-cli/tests/loops.rs` 13 → 20. `break`/`continue` в теле
`while`/`for` по-прежнему не поддержаны и отклоняются (`E1004/TERMINATOR_CONTEXT`),
так что цикл с ними не понижается неверно; это записано в D-64 как граница
фрагмента.

Вместе с D-64 закрыт парсерный дефект, найденный при написании его регрессий:
`for i in 0..n { … }` читался как struct literal `n { … }` и был ошибкой разбора
(D-66). Конец диапазона теперь разбирается как block-head позиция, как условие
`if`/`while`, а аудит остальных таких позиций (условие `if`/`else if`, scrutinee
и guard `match`, условие `while`, конец диапазона `for`; начало диапазона,
`with (…)`, `meas (…)`, `inv (…)`, тело замыкания и lane `par` защиты не требуют,
потому что следующий токен там не `{`) записан в D-66 таблицей — класс дефекта
закрыт, а не только его экземпляр. Регрессии:
`parse_examples::a_for_range_end_is_not_a_struct_literal` (исходный случай) и
`parse_examples::block_head_positions_end_at_the_body_brace` (`if`, `while`,
`for` и `match` с путём в заголовке в одной программе).

Коллекционный слой §12 начат с `String` (D-01.1): это теперь объект в куче по
стабильному адресу `{len, cap, data}`, байты лежат в отдельной аллокации, чей
заголовочный `len` держится равным текущей длине. Поэтому `push_str(&mut self,
s: &str)` растёт без перепривязки владельца, `&mut String`-параметр меняет строку
вызывающего, а `as_str` отдаёт `&str`, который `lat_alloc_len` читает как
литерал. Работают `String::new`/`from_str` (`-> own Self`), `len`, `is_empty`,
`as_str`, `push_str`, `clear`, `free`; забытый `free` — `E3003/LEAK`. VM и native
считают одинаково: 37 добавлений через несколько реаллокаций, копия через
`from_str`, `clear`+`is_empty`, два `free` (`tests/strings.rs` 7 тестов,
`scripts/strbuf.lat`, строка `vm == llvm (string buffer)` — 47 из обоих).
Следом сделан `Vec[T]` для `Copy`-элементов (D-01.2): объект `{len, cap, data,
elem_size}`, `Vec::new`, `push(&mut self, v: own T)`, `len`, `is_empty`, `clear`,
`free`; элемент скалярного типа спиллится в стек-слот, агрегат передаётся
указателем; `&mut Vec[u64]`-параметр добавляет в вектор вызывающего. Не-`Copy`
элемент отвергается `E5005/VEC_ELEMENT` (drop glue ещё нет), `Vec::new()` без
типа элемента — тоже. Следом сделана выборка элементов: `get(&self, i)` и
`pop(&mut self)` опускаются в обычный поток управления Core (`Br` по
`i < len` / `len != 0`), а не в новую раскладку `Option`, поверх примитивов
`__lat_vec_at` (загрузка с проверкой границы), `__lat_vec_at_last` (последний
живой элемент) и `__lat_vec_shrink` (укорачивание длины); native считает адрес
элемента inline (`gep`/`load`), VM берёт значение из `Machine::vectors`. Чтение стоит внутри региона `Some`, поэтому индекс за
границей не читает блок вовсе. Дальше — `remove(&mut self, i)`, тоже в форме значения: элемент копируется в слот
вызывающего до сдвига (иначе для агрегата указатель стал бы указывать на
следующий элемент), затем `memmove` хвоста и `len - 1`; VM снимает значение из
`Machine::vectors` с тем же порядком. Проверено 25 и 37 добавлений через
несколько реаллокаций, агрегатные элементы, `clear`+refill, `get` в границах и
за границей (`None`), `pop` до пустого (`None`, не trap) и `len` после него,
`remove` первого/среднего/последнего индекса и за границей, агрегатный элемент
через `get`/`remove`, `&Vec`/`&mut Vec`-получатель без расхода владения
(`tests/vec.rs` 13, 10 модульных в `lattice-vm/src/vecbuf.rs`,
`scripts/vecbuf.lat`, строка `vm == llvm (vector)` — 26 из обоих). Осталось:
`get`/`pop`/`remove` отдают копию, а не `Option[&T]`/вью, `get_mut`, `iter`,
`try_push`, drop glue; затем пункты D-01.3–D-01.7 (HashMap/BTreeMap/sets/VecDeque/
Box, буферы, итераторы, OS-сервисы, stdx, `#[example]`, `cost`/`eff`).

Третья находка этого pass — производительность, не корректность: решатель
обязательств по переполнению растёт надлинейно с длиной цепочки **checked**
арифметики на непрозрачных значениях. Замеры на `lat check` одной и той же
программы (`own Vec[u64]`, `len` как непрозрачное значение, сумма `n` слагаемых):
2 слагаемых — 0.2 с, 3 — 1.1 с, 4 — 3.2 с, 5 — 8.7 с, 7 — больше 25 с, а
9 слагаемых доходят до ответа за 101 с (то есть это чистое время, а не отказ:
`SOLVER_BUDGET` не наступает). Те же программы с константами вместо `len` проверяются мгновенно, то
есть цена именно в интервальном выводе по цепочке. Практический вывод для
фикстур: сумма из многих слагаемых на непрозрачных значениях — плохой способ
сверять VM с native, потому что `lat check` уходит в минуты; `scripts/vecbuf.lat`
поэтому сверяет каждое наблюдаемое сравнением (`ok = ok && …`) и возвращает
константу 26, укладывающуюся в байт exit-статуса, — это и строже (проверяется
каждое значение, а не сумма), и 0.03 с вместо минут. Сам дефект решателя открыт
и записан ниже как D-68.

Четвёртая находка — дыра в границе безопасности, найденная при разборе вопроса
«нужен ли `unsafe`, чтобы пользоваться `Vec`», и закрытая в этом же pass (D-69).
Эмиттер LLVM выдавал для любой инструкции `cmp:` знаковые предикаты
(`slt`/`sle`/`sgt`/`sge`) независимо от знаковости `LirTy::Int`, поэтому
беззнаковый операнд выше своей знаковой середины читался как отрицательный:
`255u8 > 1u8` было ложным в native и истинным в VM. Опасная половина — страж:
`Vec::get` опускается в `i < len` перед загрузкой элемента, и индекс `2^63`
проходил в ветку `Some`, после чего `mul i64` переполнялось по модулю `2^64` и
читался элемент 0 (с соседним индексом — за блоком). Безопасная программа, ни
одного `unsafe`, тихое чтение вне вектора; в VM то же место держит
`Trap::OutOfBounds`. Теперь предикат выбирается по типу операнда
(`ult/ule/ugt/uge` для беззнакового, как уже делали `min`/`max` и `mid`),
`eq`/`ne` не тронуты, неизвестный тип остаётся знаковым. Тесты:
`tests/comparisons.rs` (4: беззнаковый порядок на `u8/u16/u32/u64` до `u64::MAX`,
знаковый на `i8…i64`, страж `get` выше `i64::MAX`, и сами предикаты в IR).

Стоимость обязательств (D-68). Проверка checked-арифметики решалась полным
точным LP по всему префиксу функции, поэтому цена росла с длиной программы:
цепочка из 48 `let a{i} = a{i-1} + 1` занимала 14.4 с, из 12 — 27 с. Причина
оказалась тройной: (1) контекст обязательства — это все гипотезы, накопленные
функцией (550 у цели на 48-шаговой цепочке); (2) точная рациональная арифметика
не держит масштаб `u64`, переполнение `i128` возвращалось как «бюджет
исчерпан»; (3) для вопроса «линейная форма не выходит за границы типа» не было
дешёвой процедуры, хотя у него есть замкнутая формула на ящике. Теперь в
`solver` есть сокращение контекста (`context.rs`: дип-складка дубликатов,
исключение определений подстановкой, конус влияния, и перенос сертификата
обратно через «рецепты» с перепроверкой в TCB) и решатель box-фрагмента
(`boxsolve.rs`: один вес Фаркаса на переменную для доказательства, настоящая
целочисленная точка для опровержения). Замер на том же дереве: 8 шагов — 23 мс
(было 2623), 12 — 36 мс (было 27 126), 48 — 915 мс (было 14 419); исходная форма
D-68 с `v.len()` — 9 слагаемых 32 мс вместо 5804. Целый корпус ускорился:
полный набор гейтов **11/11 за 96 с вместо 283 с**, workspace-тесты 164 → 55 с,
семантические сьюты 92 → 23 с. Остаток записан в D-68 и измерен: на 96-шаговой цепочке (192 обязательства,
1150 гипотез) цена делится примерно пополам между прикреплением контекста в
lowering (~2.3 с на клонирование гипотез в каждое обязательство) и обходом того
же префикса в сокращении (~2.2 с); инкрементальная схема сокращения была
проверена и отвергнута — 1.2× за ~450 строк состояния в самом чувствительном
модуле. Закрытие требует двух шагов, оба записаны с критерием: срез контекста,
вычисляемый при прикреплении, и сводки-факты с собственным сертификатом («спина
фактов») вместо транзитивной цепочки определений.

Шаг 2 начат 2026-12-26: в `lattice-core` есть `Summary` — факт, который
обязательство несёт, не наблюдая его, вместе с выводом; `check_proof`
перепроверяет каждую сводку как отдельное обязательство (посылки → факт) и
отвергает сводку без посылок, так что сводка не может стать недоверенной
аксиомой. Построение сводок в lowering (аффинная «спина» `x = scale*root +
offset` по определениям) было сделано и дало ожидаемое: контекст обязательства на
96-шаговой цепочке 1150 → 4–6 фактов, решение 4771 → 1240 мс. Первый заход был
откачен: отождествление определения по содержимому ненадёжно (копия, пришедшая
другим путём, ускользает от отбрасывания; непредставимая сводка теряет факт),
из-за чего `corpus/min/mid_bounds.lat` и один `ghost_soundness`-контроль
ломаются, а смешанный контекст уводит решатель в патологию.

**Шаг 2 сделан и D-68 закрыта (2026-12-26).** Производитель сводок: `let x = e`
с аффинным `e` от одной переменной даёт запись «спины» — факт против корня плюс
шаг вывода `определение + step * факт родителя`, где родитель **цитируется по
индексу**. Шаг вывода потому и постоянен по размеру на любой глубине: цепочка
живёт в порядке цитат, а не в списках посылок. Обход контекста идёт от переменных
цели, встречая определение суммированной переменной, прикрепляет её сводку вместо
определения — двумя половинами одной операции, так что факт не теряется, а TCB
перепроверяет каждую сводку и запрещает цитировать себя или более позднюю запись
(порядок цитат = порядок зависимостей). Чистые синонимы `x = y` не суммируются.

Свёрнуты три квадратичности, все в lowering: `equality_rhs` сканировала все
гипотезы (и внутри ещё раз все) — 660 мс из 1006 мс `expand` на 96 шагах;
индекс «переменная → гипотезы» строился заново для каждого обязательства;
идентификатор сертификата хешировал `Debug` всего запроса, включая таблицу
сводок. Первое заменено типом `Hypotheses` с производными индексами (точное
структурное сравнение сохраняется, отпечаток только сужает поиск), второе —
индексом на функцию, третье — `Goal::cert_seed` (гипотезы, диапазоны, заключение
и факты **использованных** сводок). В TCB добавлены два кеша, ключованные полным
содержимым шага: «шаг проверен» и «цепочка установлена».

Замеры (debug, 2 ядра, минимум из трёх; в скобках — release): 96 шагов с
`assert` на каждом шаге (192 обязательства) **8.35 с → 294 мс** (68 мс), 48 шагов
1.59 с → 140 мс (30 мс), 24 шага 366 мс → 62 мс (16 мс); цепочки без
промежуточных `assert`: 96 шагов **10.8 с → 221 мс** (57 мс), 48 — 1996 → 95 мс
(23 мс); `derive`-фикстура с `skip`/`rename`/`default` — из отказа
`E4002/SOLVER_BUDGET` в 19 мс с доказательством; корпус без регрессии.
**Критерий D-68 выполнен:** 96 шагов укладываются в 100 мс (68 мс в release),
цена обязательства при удвоении цепочки растёт в 1.05× (0.33 → 0.31 → 0.35 мс;
сырое время — 2.27× при вдвое большем числе обязательств), контекст
обязательства постоянен (8 фактов, 1–2 переменные) независимо от префикса.
Тесты: три на TCB сводок плюс композиция через цитату, запрет цитирования себя
и будущего, «запись вне корней не попадает в контекст»,
`a_summary_decides_a_relational_goal_across_a_chain` и
`ninety_six_steps_with_an_assertion_each_stay_cheap`. Остаток, записанный честно:
обязательство несёт префикс таблицы сводок указателями `Rc` (на контекст и
проверку это не влияет), и в release цепочка из 192 обязательств стоит 68 мс —
потолок задаёт уже не решатель, а разбор и lowering.

Полный набор гейтов стал короче: **11/11 за 96 с** вместо 369–390 с. Дороже
всего были семантические suites — 33 suite задавали 67 проверок по 38 уникальным
Cargo-target'ам, и каждый target перезапускался столько раз, в скольких наборах
он назван (`numeric` — в 5, 6 и 17, `corpus_min` — в четырёх). Теперь `lat test
--suite all` планирует уникальные target'ы, крутит их на пуле воркеров
(`LAT_SUITE_JOBS`, по умолчанию — по числу ядер, `1` возвращает строгий порядок)
и раздаёт одно и то же свидетельство каждому набору, который его назвал; вердикт
и вывод набора не изменились. Замер: 201 с → 95 с. Второй тяжёлый шаг,
`cargo test --workspace`, уже упирается в машину: `--test derive` на
`--test-threads=1/2/4/8` даёт 20.0/9.7/10.9/10.4 с, то есть два потока на два
ядра — потолок, и наложение двух тяжёлых шагов друг на друга ничего не даёт.
Остающийся рычаг — сборка инструмента с `opt-level = 1`: одно `lat`-обращение
ускоряется втрое (40 мс → 14 мс на `scripts/vecbuf.lat`), но это отдельный
профиль и отдельный target-каталог, поэтому по умолчанию не включено.
Планировщик закреплён двумя модульными тестами в `acceptance.rs`. 

Вторая находка этого pass (тоже предсуществующая, `f8c486b`) — D-65 — закрыта
наполовину. **(1) Строковый литерал теперь кодогенерируется:** литерал — это
модульный объект `@lat_str_N` с тем же 64-байтовым заголовком, что пишет
`lat_alloc` (`len`, magic `LATS`, padding), указатель программы — payload со
смещением 64; `lat_alloc_len` читает заголовок одинаково для аллокации и
литерала, а `lat_free` на `LATS` делает fail-stop. Литералы интернируются по
содержимому, экранируются побайтово (UTF-8, raw-строки, `0`-терминатор), выровнены
на 64. `let text = "abc"; text.len()` теперь даёт `3` в VM и в native;
`scripts/native-check.sh` сверяет `scripts/strings.lat` (`vm == llvm (string)` —
22 из обоих бэкендов, включая `own`-биндинг с `free`), регрессии — `crates/lattice-cli/tests/d65_backend.rs`.
**(2) Native runtime производного обхода не появился:** `__lat_derive_*`
реализован только в VM (2704 строки схемного обхода, JSON/бинарный формат,
`Default`-резолв через LIR). Вместо утечки `use of undefined value
'@lat___lat_derive_…'` от clang бэкенд теперь сам отказывает
`E5005/DERIVE_RUNTIME` для всех native-целей, называя операцию (`Debug::fmt_debug`),
цель и альтернативу (`lat run`, или полевые `Clone`/`Eq`/`Ord`/`Free`/`Default`).
То есть `#[derive(Debug)]`/`Hash`/`Serialize`/`Deserialize` по-прежнему
исполняются только в VM, но это честный, тестируемый fail-closed с диагностикой
компилятора, а не вердикт C-компилятора о мангл-имени; план настоящего закрытия —
в D-65.

Host ABI probes: exported `(P, u64)` result copied into C caller storage gives
`20 21 22`; shared-library `(Arr[u8,3], u64)` probe gives `abc 7`. Native
`main -> Result[f64,u32]`: `Ok` → `0`, `Err(7)` → `7`; boolean and non-integer
errors use the documented fallback/conversion rules. These are host measurements,
not cross-target or full §16 evidence (D-55/D-59).

## Предыдущий снимок — 2026-12-25 UTC

Ветка: `arena/be64848f-lattice`; измерения выполнены на коммите
`3438000b28ff861a6185d4042659eacc44ddea5b`
(`fix: trap undischarged checked arithmetic overflow`). Базовый коммит:
`33fd4aedb2e508317f314d3e451fa68c223bffa4`. Нормативный источник —
[`docs/LATTICE_v3.0.6_SPEC.md`](docs/LATTICE_v3.0.6_SPEC.md), SHA-256
`7f2f845694a711931169abdf6e58b682bb4653c848fdad78e05ef3fdeea0e9ee`
(2032 строки).

Это предыдущий статус, сохранённый как исторический снимок. Исторические этапы и предисправительные
доказательства сохранены в [`REVIEW.md`](REVIEW.md), [`REVIEW-FINDINGS.md`](REVIEW-FINDINGS.md)
и ранних записях [`DEVIATIONS.md`](DEVIATIONS.md); здесь они не дублируются как
актуальные утверждения.

### Измеренная проверка

В этой среде выполнены следующие проверки:

| Проверка | Результат |
|---|---|
| `cargo fmt --all -- --check` | чисто |
| `cargo clippy --workspace --offline --all-targets -- -D warnings` | без ошибок и предупреждений |
| `cargo test --workspace --offline --all-targets --no-fail-fast` | **781 passed, 0 failed, 53 harness** |
| `lat test --suite all` | **33/33 semantic suites passed, 0 failed**; это dispatcher, а не полное Required evidence §16 |
| `lat audit-repo --root . --json` | **10 проверок, passed=true**; **47/58** codes raised, **11** `NAMES_ONLY` |
| `lat conformance --op-matrix all --fp-mode strict --json` | **13266/13266**, `native_checked=13266`, `green` |
| `lat conformance --op-matrix all --fp-mode fast --json` | **13728/13728**, `native_checked=13728`, `green` |
| `scripts/native-check.sh` | IR, native executable, entry ABI, статический archive и VM == LLVM: **ok**; `llvm-as` absent (optional) |

Нативные проверки выполнены через установленный clang-совместимый driver
(в этом снимке `clang 18.1.6`, Zig bootstrap). `llvm-as` отсутствует; это
optional-проверка, текстовый IR проверяется in-process. Полного соответствия
§11.4/§16 не заявляется: проверен host target, а не cross-target/bf16,
TSan/ASan stress и весь обязательный корпус §16.

Старый `corpus/spec/` fixture matrix удалён в рамках no-legacy. Текущий
[`corpus/CASES.md`](corpus/CASES.md) описывает только `corpus/min/` и другие
регрессионные сьюты. Нормативные §14-программы остаются в спецификации и
проверяются dedicated-тестами там, где реализована поддержка; residual FFI
bracket forms учтены отдельно в D-62.

Для закоммиченного implementation HEAD `3438000` GitHub CI также зелёный:
push run `51868269312` и pull_request run `51868273960`. Эти runs не включают
последующие незакоммиченные правки документации.

### Дифференциальный запуск: `lat test --backend vm|native|both`

Два исполнителя — самый сильный оракул проекта, но согласие проверялось вручную
(`scripts/native-check.sh` с поддерживаемым списком фикстур). Теперь `lat test
<file>` исполняет каждый `#[test]` этого файла в **обоих** исполнителях по
умолчанию, а `--backend vm|native|both` выбирает один или оба явно. Программа собирается один раз в статический архив
(`--target c-lib`), на каждый тест пишется C-драйвер, вызывающий символ
`lat_<имя>` и возвращающий код 0/1; `bool`-тест объявляется `unsigned char`,
unit-тест — `void`, потому что ABI у них разный. Наблюдение — вердикт
исполнителя, поэтому trap тоже наблюдение: падение нативно и `false`/trap в VM
сравниваются как ответы.

Расхождение — `E5005/DIVERGENCE` и exit 1; предлагавшийся в DIRECTION
`E6001/DIVERGENCE` недоступен (блок `E6xxx` занят CHOR_*/DIFF_TARGET), поэтому
взято `E5005` с подкодом. Отсутствие C-компилятора или символа теста — не «ok», а
`native: skipped` / `not cross-checked`: заявка на сравнение, которого не было,
была бы ложью, поэтому итоговая строка и `--json` печатают фактическое множество
исполнителей (`backend vm`, а не `both`). `--backend native` при недоступном
нативном исполнении — отказ (`E5005/NATIVE`), а не тихий переход на VM; `--backend
--suite all` — usage error (exit 2).

Проверено на настоящем расхождении: программа из D-67 (вид читается после
`free`) — `--backend vm` даёт `ok`, `--backend native` даёт `FAILED`, умолчание
(`both`) печатает `DIVERGED stale_view (VM saw bool true, native saw terminated by
a signal)`. Гейт: `scripts/cross-check.sh` (3/3 на `scripts/cross.lat` —
арифметика, `String`, `Vec`), тесты `crates/lattice-cli/tests/backend.rs` (10).

### CLI §15.2

| Что | Текущее состояние | Где проверяется |
|---|---|---|
| Команды | **3 полностью** (`check`, `view`, `hash`), **13 частично**, **0 отсутствуют**; всего 16 | `crates/lattice-cli/tests/cli_inventory.rs`, [`docs/cli-inventory.md`](docs/cli-inventory.md) |
| Измеренные пары команда+флаг | **31 present / 0 stub / 3 absent** из 34 | тот же тест; три absent — `run --fp-mode`, `run --trusted-pubkey`, `build --sign-key` (usage error, exit 2) |
| Мета-флаги | `--help [--json]` и `--version`; это не команды §15.2 | unit-тесты CLI |
| Дополнительные инструменты | `stats` и `mask` — помощники §13 вне 16 команд; `--arg`, `--root`, `--quiet`, `format --check/--write` — явно задокументированные расширения; `doc --json`/`format --json` влияют только на диагностики | [`docs/cli-inventory.md`](docs/cli-inventory.md) |

`lat --version` печатает `lat 3.0.6`; старые команды `lat version` и `lat help`
больше не являются поддерживаемой поверхностью. `lat mod replace`,
`dropreplace` и `release-check` по-прежнему возвращают exit 3.

### Диагностики и аудит

`ErrorCode::ALL` содержит **58 кодов**. Статический `audit-repo` видит
**48 из 58**; **10** остаются в `NAMES_ONLY`:
`E1006`, `E2004`, `E3004`, `E3009`, `E4006`, `E4007`,
`E4008`, `E7013`, `E8005`, `E8006`. `E4003` и `E4001` больше не входят в этот
список: `E4001` выдаётся подкодами `derived`-тел (`DERIVED_UNDEFINED`,
`DERIVED_AMBIGUOUS`, `DERIVED_BODY`), хотя правила trait LSP по-прежнему
относятся к тому же коду и ещё не написаны.
Сканер исключает `lattice-cli`, поэтому этот список — не полная метрика выдачи
диагностик во всём репозитории.

Аудит также проверяет LoC-бюджеты, запрет `unsafe`, отсутствие внешних
зависимостей и relaxation-флагов, константы формата и наличие `corpus/min`.

#### Границы типов: `T::MAX` / `T::MIN` и `MAGIC_BOUND`

`u64::MAX`, `u32::MAX`, `i64::MIN` и остальные fixed-width границы разрешаются
в значение — в теле литералом, в контракте константой `LinExpr`, поэтому
`ensures ret <= u8::MAX` доказуемо, а `lat check` не «верит» имени. Литерал
границы в контракте отвергается (`E4001/MAGIC_BOUND`), причём правило читает
сравнение, а не цифры: `x <= 18446744073709551615u64` при `x: u64` — это
`u64::MAX`, а `n <= 2147483647` при `n: u64` (§14.10) — предел предметной
области, и его не трогают; `n > 0` не превращается в `n > u64::MIN`. В
определении константы литерал уместен. Правило строже спеки v3.0.6 — записано в
D-74. Константа теперь несёт **значение**: `pub const M: u8 = 255u8;` в
`ensures ret <= M` доказуемо через 255 (было `CE: M=-1`), в том числе для
констант, определённых выражением, и в `derived`-теле (`ensures ret == M` даёт
тот же Core, что `ensures ret == 42u64`). Параметр затеняет константу с тем же
именем; обычная программа не переписывается — замена происходит, только если
константа названа в клаузе.
Тексты, где раньше стояли литералы (`pipeline.rs`, `cli.rs`, `cli_inventory.rs`,
`ghost_soundness.rs`, `corpus/min/derived_body.lat`, `scripts/derived_body.lat`),
переписаны на константы — правило нашло их само.

## Что реализовано

- 14 крейтов workspace без внешних зависимостей; offline-сборка и тесты.
- Surface/Core/LIR lowering, проверка ownership/IFC/effects/cost, сертификаты
  и solver-tactic pipeline.
- VM, replay v2/v3, PCC containers, LLVM IR и native executable/static/shared
  libraries; для поддерживаемых entry-сигнатур `main` получает фактические
  process arguments и возвращает result.
- Checked operational arithmetic: undischarged overflow в `Add`/`Sub`/`Mul`/`Neg`
  сохраняется как explicit checked trap в VM и LLVM; discharged operations lower to
  plain operations. Contractual violations и solver-budget exhaustion
  остаются statically rejected. Trap marker входит в Core display и canonical/
  skeleton hashes (D-58).
- `lat check`, `build`, `run`, `test`, `view`, `hash`, `doc`, `format`, `mcp`,
  `lsp` (базовый JSON-RPC/diagnostics), `audit-repo` и частичные package,
  bundle, replay и conformance команды.
- `lat.lock`/manifest loader, local path requirements и root `[replace]` —
  частично; `#[derive]` — частично; `format!`/`print!` — validation без
  раскрытия; source `par` и внутренние multi-return ABI — частично.

### Открытые границы

Подробности и обоснования — в [`DEVIATIONS.md`](DEVIATIONS.md), особенно D-33
и далее:

1. Полное `std`/`stdx`, все `#[example]` и validation cost/eff §12.4 не сделаны.
2. Полные semantic suites §16 не покрыты; 33/33 dispatcher не заменяет их
   Required evidence. Открыты TSan/ASan stress, byte-identical replay для
   suites 23–24 и source-level tensor/`par_map`/`par_reduce` lowering.
3. `mod replace`, `dropreplace`, `release-check`, загрузка импортов из
   `vendor/`, полная MVS/git/lock/vendor semantika и сьюта 33 остаются
   неполными (D-39).
4. `verify-bundle` проверяет доверие по ключу, но не выполняет полный шаг
   «caps ⊆ манифест» и TCB-verifier (D-38).
5. `replay` остаётся частичным: implementation-local `run --trace` пишет
   фактические VM-события, но не все события покрыты, а byte-identical semantic
   replay для suites 23–24 не завершён (D-48/D-54).
6. `conformance` green на host не закрывает aarch64/bf16, source tensor
   lowering и моноидные `AxiomApp` certificate для source reduction functions
   (D-49). D-51 закрыт для host Core/LIR/VM/LLVM, но не для cross-target или
   полной §16 conformance.
7. `lsp` частичен: framing, initialize, full-sync и diagnostics есть;
   hover/completion и остальные LSP-возможности не анонсируются.
8. `build --target lbc` не эмитится; `run --fp-mode`,
   `run --trusted-pubkey` и `build --sign-key` отвергаются с usage error
   (exit 2), а не принимаются без эффекта. `lat --version` печатает версию
   workspace, но ещё не заявляет обязательный уровень conformance L1/L2/L3.
9. Языковые разделы v3.0.6 не сверены полностью: bounded quantified/implication
   contract support (D-60; normative §14.2 имеет positive/negative regression),
   исполнимость производных impl'ов вне VM (D-34/D-65) и `format!`/`print!`
   lowering (D-35) остаются ограничениями. D-62 current bracket audit закрыт для текущих examples;
   parser rejects the old angle-bracket FFI form. `scope`, `for-in`,
   §14.10a/§14.11/§14.12, Appendix I и часть §11.1 остаются открытыми.
   `TRAP_OP` реализован для undischarged checked
   `Add`/`Sub`/`Mul`/`Neg`; `DivZero`, `Shift`, `Cast`, `Index` и `Alloc`
   остаются вне операционной audit coverage (D-58).
10. Native `main -> Result` и export multi-value C ABI реализованы для host
    scalar/C-struct/array result fields (D-55/D-59). Single-array export,
    16-bit float C ABI и cross-target layouts не закрыты.
11. CLI не запускает FFI header preflight (D-08). Реальная header валидация и
    `E5003/HEADER_MISMATCH` не заявляются для этого path.

Оценка поверхности — примерно **35–50%**, но точный процент по языку §3–§14
не посчитан. Числа выше являются снимком команды проверки, а не инвариантом
спецификации (D-14).
