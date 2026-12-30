# От `.lat` до ответа: слои, хеши и то, что лежит в `.latb`

Короткий тур по всем промежуточным формам одним и тем же примером, с настоящими
дампами. Все команды ниже воспроизводимы; файл примера — `scripts/bench/arith.lat`
без цикла, вот он целиком (дальше он называется `tour.lat`):

```lat
pub fn main(n: u64, cap: &Cap[stdio]) -> () eff(stdio) {
    let mut i = 0u64;
    let mut acc = 0u64;
    while i < n {
        acc = acc + i;
        i = i + 1u64;
    }
    println!("{}", acc);
}
```

## 0. Цепочка

```text
tour.lat                        поверхность: грамматика, типы, владение,
   │                            эффекты, стоимость, сертификаты
   │  parse + link + check (§3, §4, §12.4)
   ▼
Core SSMF                       SSA-граф регионов: типизирован, имена x0…,
   │                            Ghost/Fold на месте, обязательства доказаны
   │  erasure (§11.1)
   ▼
LIR                             то, что исполняет VM: слоты v0…, опкоды
   │                            (`Bin`, `BinK`, `Call`), имена рантайма
   ├──────────────► VM          интерпретация (25 нс на инструкцию)
   └──► LLVM IR ──► clang       нативный код (2–6 мс на бенчмарк)
```

Каждый слой — не украшение: **на каждом считается свой хеш**, и разные хеши
отвечают за разные обещания (ниже, §3).

## 1. Core SSMF — типизированный SSA-граф регионов

Спецификация §5: `Core SSMF` — «canonical SSA region graph used for verification,
content addressing, differentiation, endpoint projection, and code generation».
Функция — это список **регионов** (базовых блоков с параметрами), значения — SSA
имена `%v<n>` (`n: u32`, без потолка), состояние цикла — именованные слоты.

`lat view --core tour.lat`:

```text
fn y0 main #ae02744eece6:
  y0():
    x0 = ghost (Ghost)          ; параметр n
    x1 = ghost (Ghost)          ; параметр cap
    x2 = ghost (Ghost)          ; const 0
    x3 = ghost (Ghost)          ; const 0
    fold (FoldBegin)
    -> jmp y1(x2, x3, x0)
  y1(x4:u64, x5:u64, x6:u64):
    x7 = cmp (Cmp)
    -> br x7 -> y2(x6, x4, x5), y3(x4, x5)
  y2(x8:u64, x9:u64, x10:u64):
    x11 = arith (Arith)
    x12 = ghost (Ghost)
    x13 = arith (Arith)
    -> jmp y1(x11, x13, x8)
  y3(x14:u64, x15:u64):
    x16 = call (Call)           ; __lat_str_new
    …                           ; push_u64, push "\n", io_write, str_free
    -> ret
```

Что здесь важно и чего нет ни в одном другом слое:

* **Всё типизировано по-настоящему.** В `LAT_DUMP_CORE` у функции видно
  `params [("n", "u64"), ("cap", "Borrow { lifetime: N…` — владение и
  заимствование живут здесь, и здесь же проверяются (§4).
* **Ghost-операции.** `x0…x3` — значения, которых в машине не будет: параметры,
  константы, меры циклов. `Ghost` материален для проверки и исчезает при стирании.
* **`FoldBegin`.** Цикл — это `fold(state; meas μ, decay; inv I)` (§5): мера,
  затухание, инвариант. `decay: Linear` в дампе — из него следует тотальность:
  «тело не более Iter раз».
* **Обязательства.** `arith(add, ty, checked|wrap|sat)` несёт список долгов
  (нет переполнения) и доказательство на каждый — это то, что решает, станет ли
  сложение `addTrap` или `addNocheck` в LIR.
* **Именованные регионы, а не адреса.** `y0, y1, …` — проекция §5; внутренние id
  после канонизации (§2.4) не входят ни в `#H`, ни в проводной формат.

`lat hash tour.lat` печатает `#H` функции (`main #ae02744e…`): канонический хеш
Core — это адрес содержимого, по которому программу можно опознать.

## 2. LIR — то, что реально исполняется

LIR — результат **erasure** (§11.1): призраки удалены, типы сведены к машинным
формам, регион стал списком инструкций со слотами, а вызовы — строками, которые
резолвятся в рантайм (`__lat_vec_push`, `__lat_str_new`, …). Это единственный
слой, который видят оба исполнителя — VM и LLVM-бэкенд.

`lat view --lir tour.lat`:

```text
fn main(%0: u64) -> ()  [3 regions]
  y1():
    v1 = Const(Int(0), Int { bits: 64, signed: false })
    v2 = Const(Int(0), Int { bits: 64, signed: false })
    FoldBegin { decay: Linear, state_slots: 0 }
    v23 = Bin { op: "cmp:Lt", lhs: 2, rhs: 0, ty: Bool }
    -> Br { cond: 23, then_args: [0, 1, 2], then_region: 3, else_args: [1, 2], else_region: 4 }
  y3(v7: u64, v8: u64, v9: u64):
    v10 = Bin { op: "addTrap", lhs: 8, rhs: 9, ty: Int { bits: 64, signed: false } }
    v12 = BinK { op: "addNocheck", lhs: 9, k: Int(1), lit_ty: …, ty: … }
    v24 = Bin { op: "cmp:Lt", lhs: 12, rhs: 7, ty: Bool }
    -> Br { cond: 24, then_args: [7, 10, 12], then_region: 3, else_args: [10, 12], else_region: 4 }
  y4(v13: u64, v14: u64):
    v15 = Call { target: "__lat_str_new", args: [], rets: [Ptr { to: Int { bits: 8, … } }], aggregate: false }
    v17 = Call { target: "__lat_str_push_u64", args: [(15, Ptr …), (13, Int …), (16, Int …)], rets: [] }
    v19 = Call { target: "__lat_str_push", args: [(15, …), (18, Slice …)] }
    v21 = Call { target: "__lat_io_write", args: [(15, …), (20, Int { bits: 64, signed: true })] }
    v22 = Call { target: "__lat_str_free", args: [(15, …)] }
    -> Ret([], [])
```

Отличия от Core, которые видны прямо в дампе:

| | Core SSMF | LIR |
|---|---|---|
| значения | `x0…` SSA-имена | слоты `v0…` (u32), параметры региона — слоты |
| типы | `u64`, `&Bag`, `Cap[stdio]`, владение | `Int { bits: 64, signed }`, `Ptr { to: u8 }`, `Slice`, `Struct{size}` |
| ghost | есть (`Ghost`, `FoldBegin`) | `Ghost` выброшены; `FoldBegin` остался меткой |
| арифметика | `arith(add, checked)` + доказательство | `Bin { op: "addTrap" }` / `"addNocheck"` |
| вызов | `Call { Builtin(…) }` / LIR-функция | строка-цель + `args: [(value, ty)]` |
| цикл | `fold(meas, decay)` + инвариант | обратное ребро `Br/Jmp` в регион |

Две вещи, которые тут решаются и стоят денег:

1. **`addTrap` против `addNocheck`.** `acc + i` — проверяемое сложение (трап при
   переполнении). `i + 1u64` стало `addNocheck`: обязательство «нет переполнения»
   снято на этапе вывода, и в VM это одна инструкция без проверки. Ровно этот
   выбор — источник разрыва между «интерпретатор с проверкой» и «голый `add`».
2. **Вызов — это строка.** `__lat_str_push` резолвится один раз в план вызова
   (`CallPlan`), и дальше в горячем цикле стоит только номер плана; строка
   участвует только при первом заходе в регион.

Посмотреть тела других функций: `LAT_DUMP_ERASE=1` печатает, что стирание
сделало с параметрами и терминаторами, а `LAT_TRACE_VM=1` показывает LIR-шаги в
исполнении.

## 3. `.latb` — конверт, внутри которого лежит программа

Формат описан в `crates/lattice-vm/src/container.rs` (§11.4) и он текстовый:

```text
LATB <version>\n
canonical_hash <hex>\n
lir_hash <hex>\n
manifest_hash <hex>\n
caps <a,b,c|->\n
bundle <yes|no>\n
payload <len>\n
<len bytes payload>
sig <len>\n
<len bytes signature>
```

Подписанная область — всё до `sig` включительно, с префиксом домена
`LATTICE_LATB_SIG_V3`; `sig` — единственная часть, выведенная из подписи.

Настоящий `tour.latb`, 823 байта, начало и конец:

```text
0000  4c 41 54 42 20 33 0a 63 61 6e 6f 6e 69 63 61 6c  LATB 3.canonical
0010  5f 68 61 73 68 20 64 35 63 37 64 37 33 30 35 64  _hash d5c7d7305d
0020  31 34 31 66 66 37 35 36 65 34 34 65 65 35 64 65  141ff756e44ee5de
0030  38 39 63 61 35 36 39 38 61 64 66 36 38 66 36 64  89ca5698adf68f6d
0040  32 30 35 31 33 32 37 63 66 66 61 37 62 62 31 64  2051327cffa7bb1d
0050  39 32 31 38 38 62 0a 6c 69 72 5f 68 61 73 68 20  92188b.lir_hash 
0060  63 39 30 37 66 32 62 63 32 38 66 61 31 36 33 32  c907f2bc28fa1632
0070  61 62 62 66 66 62 62 33 38 37 37 63 31 36 65 62  abbffbb3877c16eb
0080  39 32 32 36 33 63 66 37 61 63 34 64 36 35 34 31  92263cf7ac4d6541
0090  32 64 66 35 66 32 33 64 30 34 62 62 64 62 62 35  2df5f23d04bbdbb5
00a0  0a 6d 61 6e 69 66 65 73 74 5f 68 61 73 68 20 64  .manifest_hash d
00b0  35 63 65 31 32 65 62 31 35 37 37 36 66 65 33 30  5ce12eb15776fe30
00c0  35 36 34 39 61 31 64 63 38 33 63 31 37 36 30 36  5649a1dc83c17606
00d0  39 32 65 34 35 36 34 31 38 62 64 37 66 61 61 31  92e456418bd7faa1
00e0  64 65 61 33 66 63 37 61 38 35 32 61 37 65 37 0a  dea3fc7a852a7e7.
00f0  63 61 70 73 20 2d 0a 62 75 6e 64 6c 65 20 6e 6f  caps -.bundle no
0100  0a 70 61 79 6c 6f 61 64 20 35 34 38 0a 46 4f 52  .payload 548.FOR
0110  4d 41 54 5f 56 45 52 53 49 4f 4e 3d 33 0a 4c 41  MAT_VERSION=3.LA
0120  54 54 49 43 45 5f 4c 49 52 3d 32 0a 17 04 6d 61  TTICE_LIR=2...ma
0130  69 6e 05 65 6e 74 72 79 06 63 6d 70 3a 4c 74 0a  in.entry.cmp:Lt.
0140  77 68 69 6c 65 2e 62 6f 64 79 07 61 64 64 54 72  while.body.addTr
0150  61 70 0a 61 64 64 4e 6f 63 68 65 63 6b 0a 77 68  ap.addNocheck.wh
0160  69 6c 65 2e 65 78 69 74 0d 5f 5f 6c 61 74 5f 73  ile.exit.__lat_s
…    (остальное — интернированная таблица строк и тела регионов)
0327  00 14 00 00 15 00 00 16 00 00 73 69 67 20 30 0a  ..........sig 0.
```

Что означает каждая строка:

| строка | что обещает | кто проверяет |
|---|---|---|
| `LATB 3` | версия формата (§2.4) | `container::verify`, иначе `LATB_VERSION` |
| `canonical_hash` | хеш Core, `#H` | сверяется с `core_hash`, который назвал фронтенд; для LIR-формы — провенанс, который в payload не возится |
| `lir_hash` | хеш программы в payload | пересчитывается по payload: для LIR-формы — линейным валидатором (`lattice_lir::payload::verify`), для исходниковой — через `erase(core)` (D-96) |
| `manifest_hash` | хеш манифеста (пакет, `[capabilities] allowed`) | сверяется с манифестом |
| `caps -` | маска capability, которую бандл объявляет | подмножество `allowed` (`E8002`), а выданное `--caps` — подмножество маски |
| `bundle no` | приложен ли сертификат | если `yes`, проверяется набор сертификатов |
| `payload 548` | длина полезной нагрузки | — |
| `FORMAT_VERSION=3\n` + `LATTICE_LIR=2\n` + код | сама программа | LIR-форма: декодируется и валидируется линейно; исходниковая: разбирается и компилируется заново |
| `sig 0` | подпись (0 = не подписана) | `E8001/PCC_UNAVAILABLE`, если нет ни ключа, ни TCB |

**Payload — это исполняемая программа, а не исходник.** Префикс говорит, какая из
двух форм внутри, и `lat build --target lbc` пишет LIR-форму: строки интернированы
в одну таблицу (`main`, `entry`, `cmp:Lt`, `while.body`, `addTrap`, …), а всё, что
из неё выводится — контентный адрес функции, список целей `Call`, поверхностные
типы за таблицей агрегатов, — на загрузке пересчитывается, поэтому подменённое
тело меняет свой адрес и заявка `lir_hash` перестаёт сходиться. Исходниковая форма
читается по-прежнему (старые артефакты и
`tests/latb.rs::a_source_payload_from_an_older_producer_still_runs`), но она
заново выводит Core и LIR, поэтому и стоит 302.8 мс там, где LIR-форма стоит
15.5 мс на 1 000 функций (`docs/perf/BENCH.md` §2.17). Цена — сделка D-96: payload
больше не доказывается как результат стирания объявленной Core-программы.

Без ключа или полного TCB бандл не исполняется вовсе:

```text
$ lat verify-bundle tour.latb
◄ ⚠ REJECT :1 [E8001/PCC_UNAVAILABLE]: no TCB verifier available: refusing to execute an unverified bundle
```

## 4. Следующий слой, для полноты

`lat build --target llvm-ir` даёт ту же программу в LLVM IR — видно, как LIR лёг
на машинные понятия (`phi`, `icmp ult`, `lat_trap_add_64_u`, `@lat_str_0`):

```llvm
; lir_hash: c907f2bc28fa1632abbffbb3877c16eb92263cf7ac4d65412df5f23d04bbdbb5
define void @lat_main(i64 %v0) {
R1:
  %v1 = add i64 0, 0
  %v23 = icmp ult i64 %v2, %v0
  br i1 %v23, label %R3, label %R4
R3:
  %v7  = phi i64 [ %v0, %R1 ], [ %v7, %R3 ]
  %v10 = call i64 @lat_trap_add_64_u(i64 %v8, i64 %v9)
  %v12 = add i64 %v9, %v25
  …
```

## 5. Где что смотреть

| слой | команда |
|---|---|
| поверхность (нормализованная) | `lat view tour.lat` (по умолчанию `--human`) |
| сигнатуры/контракты | `lat view --skel tour.lat` |
| Core SSMF | `lat view --core tour.lat`, `LAT_DUMP_CORE=1`, `LAT_DUMP_PRE=1` |
| LIR | `lat view --lir tour.lat`, `LAT_DUMP_ERASE=1` |
| LIR в исполнении | `LAT_TRACE_VM=1 lat run tour.lat --arg 3` |
| LLVM IR | `LAT_DUMP_IR=1`, `lat build --target llvm-ir` |
| бандл | `lat build --target lbc`, `lat verify-bundle x.latb` |
| хеши | `lat hash tour.lat` |

Правило, которое здесь действует и которое стоит держать в голове: **тот слой,
чей хеш сверяется на входе, и есть граница доверия.** Долгое время это были Core
и LIR, выведенные из исходника: payload бандла был исходником, и читатель
пересчитывал `erase(core) == lir`. Теперь payload — сам LIR (`LATTICE_LIR=2`, тот
же конверт и те же хеши), и граница доверия стоит на LIR, а держит её линейный валидатор: каноничность байт, контентные адреса функций, SSA, рёбра и
арность, размерность типов, таблица агрегатов (`lattice_lir::payload::verify`;
`docs/perf/BENCH.md` §2.17, D-96). Что это не проверяет: payload не доказывается как
результат понижения объявленной Core-программы — именно этой проверки и ждёт шаг 2
в `docs/design/EXECUTION.md` P2.
