use lattice_parser::parse_program;

fn parse_ok(name: &str, src: &str) {
    let out = parse_program(0, src);
    if !out.diagnostics.is_empty() {
        let msgs = out
            .diagnostics
            .iter()
            .map(|d| format!("{}: {}", d.label(), d.message))
            .collect::<Vec<_>>()
            .join("\n");
        panic!("{name}: unexpected diagnostics:\n{msgs}");
    }
}

#[test]
fn safe_swap_14_1() {
    parse_ok(
        "safe_swap",
        r#"
fn safe_swap[T: Copy, const n: Nat](arr: own Arr[T, n], i: Fin[n], j: Fin[n])
    -> ret: own Arr[T, n]
  requires n >= 1
  ensures ret[i] == arr[j] && ret[j] == arr[i]
       && forall(k: Fin[n]) => k != i && k != j -> ret[k] == arr[k]
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  if i == j { arr } else {
    let vi = arr[i];
    let vj = arr[j];
    let arr = arr.with(i, vj);
    arr.with(j, vi)
  }
}
"#,
    );
}

#[test]
fn bin_search_14_2() {
    parse_ok(
        "bin_search",
        r#"
fn bin_search[const n: Nat](sorted: &Arr[u64, n], key: u64)
    -> ans: Option[Fin[n]]
  requires forall(a: Nat, b: Nat) => a <= b && b < n -> sorted[a] <= sorted[b]
  ensures forall(k: Fin[n]) => ans == Some(k) -> sorted[k] == key
  eff() cost(time <= 8 * (bitlen(n) + 1) + 4, work <= 8 * (bitlen(n) + 1) + 4, mem = 0)
{
  let len = sorted.len();
  fold (lo = 0, hi = len, xs = &sorted)
    meas(hi - lo, HALF) inv(lo <= hi && hi <= n) init by lia
  {
    if lo < hi {
      let mid = mid(lo, hi);
      match xs[mid].cmp(key) {
        Ordering::Less => { next lo = mid + 1, hi = hi, xs = xs; }
        Ordering::Equal => { done Some(mid); }
        Ordering::Greater => { next lo = lo, hi = mid, xs = xs; }
      }
    } else { done None; }
  }
}
"#,
    );
}

#[test]
fn bin_search_two_sided_14_2() {
    parse_ok(
        "bin_search_two_sided",
        r#"
fn bin_search[const n: Nat](sorted: &Arr[u64, n], key: u64)
    -> ans: Option[Fin[n]]
  requires forall(a: Nat, b: Nat) => a <= b && b < n -> sorted[a] <= sorted[b]
  ensures forall(k: Fin[n]) => (ans == Some(k) -> sorted[k] == key)
       && (ans == None -> sorted[k] != key)
  eff() cost(time <= 8 * (bitlen(n) + 1) + 4, work <= 8 * (bitlen(n) + 1) + 4, mem = 0)
{
  let len = sorted.len();
  fold (lo = 0, hi = len)
    meas(hi - lo, HALF)
    inv(lo <= hi && hi <= n && forall(k: Nat) => (k < n && (k < lo || hi <= k)) -> sorted[k] != key)
    init by lia; cong
  {
    if lo < hi {
      let m = mid(lo, hi);
      match sorted[m].cmp(&key) {
        Ordering::Less => { next lo = m + 1, hi = hi; }
        Ordering::Equal => { done Some(m); }
        Ordering::Greater => { next lo = lo, hi = m; }
      }
    } else { done None; }
  }
}
"#,
    );
}

#[test]
fn window_energy_14_6() {
    parse_ok(
        "window_energy",
        r#"
const SCALE: f64 = 0.5;

fn window_energy[const n: Nat](xs: &Arr[f64, n], lo: u64, hi: u64)
    -> Result[f64, u32]
  requires n >= 1
  eff() cost(time <= 512 * (n + 1) + 16, work <= 512 * (n + 1) + 16, mem = 0)
{
  if lo > hi || hi > xs.len() { return Err(400); }
  let win = &xs[lo..hi];
  let sum = for i in 0..win.len() with (acc = 0.0) {
    let s = math::sigmoid(win[i]);
    acc = acc + s * s;
  };
  let energy = if win.len() == 0 { 0.0 } else { (sum * SCALE) / (win.len() as f64) };
  Ok(energy)
}
"#,
    );
}

#[test]
fn uart_14_7() {
    parse_ok(
        "uart",
        r#"
#[repr("C")]
struct UartTxResult { status_raw: u32, sent: u8 }

#[export("uart_try_tx_byte")]
fn uart_try_tx_byte(mmio: own Mmio[0x10000000, 64, 4], byte: u8)
    -> UartTxResult
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let st = unsafe { mmio.read[u32](0x04) };
  if st & 0x20 == 0 {
    UartTxResult { status_raw: st, sent: 0 }
  } else {
    unsafe { mmio.write[u8](0x00, byte); }
    UartTxResult { status_raw: st, sent: 1 }
  }
}
"#,
    );
}

#[test]
fn sqlite_bind_14_10() {
    parse_ok(
        "sqlite",
        r#"
mod sql {
  #[foreign(c_type = "sqlite3*", null = "null", drop = "sqlite3_close_v2", thread_safe)]
  pub opaque type SqliteDb;
  #[foreign(c_type = "sqlite3_stmt*", null = "null", drop = "sqlite3_finalize")]
  pub opaque type SqliteStmt;
  opaque type Tx = SqliteDb;

  pub enum SqlErr { Busy, Constraint, IoErr }

  #[bind(lib = "sqlite3", header = "sqlite3.h", cap = "sql")]
  extern "C" {
    #[blocking, replayable]
    fn sqlite3_open_v2(filename: &CStr, flags: c_int, vfs: Option[&CStr],
                       #[out] db: &mut Option[SqliteDb])
      -> (rc: c_int, out_db: Option[SqliteDb])
      eff(sql) cost(time <= 250000, work <= 250000, mem <= 4096);
    #[blocking, replayable]
    fn sqlite3_close_v2(db: own SqliteDb) -> c_int
      eff(sql) cost(time <= 50000, work <= 50000, mem = 0);
    #[blocking, replayable]
    fn sqlite3_prepare_v2[const n: Nat](db: own SqliteDb, sql_text: &Arr[u8, n],
                       #[out] stmt: &mut Option[SqliteStmt],
                       #[null_ptr("const char**")])
      -> (rc: c_int, out_stmt: Option[SqliteStmt], out_db: own SqliteDb)
      requires n > 0 && n <= 2147483647
      eff(sql) cost(time <= 100000, work <= 100000, mem <= 2048);
    #[blocking, replayable]
    fn sqlite3_bind_text[const n: Nat](stmt: own SqliteStmt, idx: c_int, text: &Arr[u8, n],
                       #[header_sentinel("void(*)(void*)", "SQLITE_TRANSIENT")])
      -> (rc: c_int, out_stmt: own SqliteStmt)
      requires idx >= 1 && n <= 2147483647
      eff(sql) cost(time <= 500, work <= 500, mem <= n);
    #[blocking, replayable]
    fn sqlite3_step(stmt: own SqliteStmt) -> (rc: c_int, out_stmt: own SqliteStmt)
      eff(sql) cost(time <= 200000, work <= 200000, mem <= 1024);
    #[blocking, replayable]
    fn sqlite3_finalize(stmt: own SqliteStmt) -> c_int
      eff(sql) cost(time <= 10000, work <= 10000, mem = 0);
  }

  const SQLITE_OK: c_int = 0;
  const SQLITE_BUSY: c_int = 5;
  const SQLITE_CONSTRAINT: c_int = 19;
  const SQLITE_DONE: c_int = 101;

  fn map_err(rc: c_int) -> SqlErr {
    if rc == SQLITE_BUSY { SqlErr::Busy }
    else if rc == SQLITE_CONSTRAINT { SqlErr::Constraint } else { SqlErr::IoErr }
  }

  fn exec_raw[const n: Nat](cap: &Cap[sql], db: own SqliteDb, text: &Arr[u8, n])
      -> (own SqliteDb, Result[(), SqlErr])
    requires n > 0 && n <= 2147483647
    eff(sql) cost(time <= 310200, work <= 310200, mem <= 3072)
  {
    let (prc, maybe_st, db2) = sqlite3_prepare_v2(db, text);
    match maybe_st {
      Some(st) => {
        if prc != SQLITE_OK {
          let frc = sqlite3_finalize(st);
          let err = if frc == SQLITE_BUSY { frc } else { prc };
          (db2, Err(map_err(err)))
        } else {
          let (src, st2) = sqlite3_step(st);
          let frc = sqlite3_finalize(st2);
          if src == SQLITE_DONE && frc == SQLITE_OK { (db2, Ok(())) }
          else { (db2, Err(map_err(if src != SQLITE_DONE { src } else { frc }))) }
        }
      }
      None => (db2, Err(map_err(prc))),
    }
  }

  pub fn begin_tx(cap: &Cap[sql], db: own SqliteDb)
      -> Result[own Tx, (own SqliteDb, SqlErr)]
    eff(sql) cost(time <= 310300, work <= 310300, mem <= 3080)
  {
    let (db2, r) = exec_raw(cap, db, &Arr::from_static("BEGIN IMMEDIATE"));
    match r {
      Ok(()) => Ok(Tx(db2)),
      Err(e) => Err((db2, e)),
    }
  }

  pub fn commit_tx(cap: &Cap[sql], tx: own Tx)
      -> (own SqliteDb, Result[(), SqlErr])
    eff(sql) cost(time <= 310300, work <= 310300, mem <= 3072)
  {
    exec_raw(cap, tx.0, &Arr::from_static("COMMIT"))
  }
}
"#,
    );
}

#[test]
fn angle_bracket_generic_ffi_form_is_rejected() {
    // D-62: the normative FFI spelling is `Option[...]`; the old angle
    // form must not remain a second accepted syntax.
    let out = parse_program(
        0,
        r#"
#[bind(lib = "sqlite3", header = "none", cap = "sql")]
extern "C" {
  fn open(filename: &CStr, vfs: Option<&CStr>) -> c_int;
}
fn main() -> i64 { 0 }
"#,
    );
    assert!(
        out.diagnostics
            .iter()
            .any(|d| d.message.contains("found `<`")),
        "angle-bracket generic was not rejected at `<`: {:?}",
        out.diagnostics
    );
}

#[test]
fn trait_service_14_8() {
    parse_ok(
        "users",
        r#"
mod users {
  pub type UserId = u64;
  pub struct CreateUserReq { name: own StringBuf[128], email: own StringBuf[256] }
  pub struct User { id: UserId, name: own StringBuf[128], email: own StringBuf[256] }

  impl Free for CreateUserReq {
    fn free(self: own Self) -> () eff() cost(time <= 4, work <= 4, mem = 0) {
      let CreateUserReq { name, email } = self;
      name.free(); email.free();
    }
  }

  pub trait UserRepo eff(sql) cost(time <= 500000, work <= 500000, mem <= 32768) {
    type Id;
    fn find_by_email(&self, email: &str) -> Result[Option[Self::Id], u32];
    fn insert(self: own Self, dto: own CreateUserReq)
      -> Result[(own Self, own User), (own Self, own CreateUserReq, u32)];
  }

  pub fn register_user[R: UserRepo](repo: own R, dto: own CreateUserReq)
      -> (own R, Result[own User, u32])
    eff(sql) cost(time <= 1050000, work <= 1050000, mem <= 40960)
  {
    let found = try repo.find_by_email(dto.email.as_str())
      else |e| { dto.free(); return (repo, Err(e)); };
    if found.is_some() { dto.free(); return (repo, Err(409)); }
    let (repo, user) = try repo.insert(dto)
      else |repo_back, dto_back, e| { dto_back.free(); return (repo_back, Err(e)); };
    (repo, Ok(user))
  }
}
"#,
    );
}

#[test]
fn stream_14_9() {
    parse_ok(
        "bot",
        r#"
enum BotState { Idle, WaitName }

trait BotApi eff(net) cost(time <= 300000, work <= 300000, mem <= 65536) {
  fn send_text(&self, token: &Secret[Bytes[64]], chat_id: i64, text: &str) -> bool;
}
trait FsmStorage eff(net) cost(time <= 100000, work <= 100000, mem <= 16384) {
  fn get_state(&self, chat_id: i64) -> BotState;
  fn set_state(&self, chat_id: i64, st: BotState) -> bool;
}

stream fn bot_step[Api: BotApi, Fsm: FsmStorage](chat_id: i64, is_start: bool)
    -> bool
  state(api: own Api, fsm: own Fsm, bot_token: own Secret[Bytes[64]])
  inv true
  eff(net) cost(time <= 500000, work <= 500000, mem <= 131072)
{
  let st = fsm.get_state(chat_id);
  let msg: &str = match st {
    BotState::Idle => "Send /start to begin.",
    BotState::WaitName => "Thanks! Profile saved.",
  };
  let reply: &str = if is_start { "Welcome! Send your name:" } else { msg };
  let saved = fsm.set_state(chat_id, if is_start { BotState::WaitName } else { BotState::Idle });
  let sent = api.send_text(&bot_token, chat_id, reply);
  yield saved && sent;
}
"#,
    );
}

#[test]
fn chor_14_4() {
    parse_ok(
        "transfer",
        r#"
chor fn atomic_transfer @nodes [bank_a, bank_b]
    (db_a@bank_a: own sql::SqliteDb, db_b@bank_b: own sql::SqliteDb,
     cap_a@bank_a: &Cap[sql], cap_b@bank_b: &Cap[sql], amt@bank_a: u64)
  -> (db_a: own sql::SqliteDb @bank_a, db_b: own sql::SqliteDb @bank_b)
  eff(sql, net) cost(time <= 800000, work <= 800000, mem <= 8192)
{
  match try_debit(&cap_a, db_a, amt) {
    Ok((db_a2, esc)) => {
      send_tag Ok @bank_a -> bank_b;
      match send esc @bank_a -> bank_b {
        Ok(esc_b) => {
          let db_b2 = credit(&cap_b, db_b, esc_b);
          (db_a2, db_b2)
        }
        Err((esc_back, e)) => (refund(&cap_a, db_a2, esc_back, e), db_b),
      }
    }
    Err((db_a2, _)) => {
      send_tag Err @bank_a -> bank_b;
      (db_a2, db_b)
    }
  }
}
"#,
    );
}

#[test]
fn generics_and_where_clauses() {
    parse_ok(
        "generics",
        r#"
fn outer[F: Fn(u64) -> bool, T: Copy + Send](f: F, xs: &[T]) -> u64 {
  let mut n = 0;
  for i in 0..xs.len() {
    if f(i as u64) { n = n + 1; }
  }
  n
}

fn clos() -> some Fn(u64) -> u64 {
  move |x| x + 1
}
"#,
    );
}

#[test]
fn syntax_and_macros() {
    // One mechanism (SYNTAX.md §0): a single `surface` declaration carries
    // pattern rules, grammar productions, context/binding clauses and its
    // token bound. There is no `syntax` keyword and no `macro` keyword.
    parse_ok(
        "surfaces",
        r#"
surface twice {
  ($e:expr) => { $e + $e };
}

surface style {
  context item;
  sheet ::= (rule)*;
  rule ::= $name:ident "{" $decls:(decl)* "}" => pub fn $name() -> u64 { 0 };
  decl ::= "padding" ":" $px:int "px" ";" => padding: $px;
  bind $name = export;
  bound tokens <= 4096;
}

fn use_it(x: u64) -> u64 {
  twice!(x) + twice!{ 1 }
}
"#,
    );
}

#[test]
fn an_index_with_a_name_is_an_index_not_a_type_argument() {
    // `a[mid]` reads `mid` from the environment. Parsing it as a type argument
    // (as `ptr.vec_load[64]` legitimately is) turned every such read into a
    // unit index, which no amount of arithmetic could prove in bounds.
    let out = parse_program(
        0,
        r#"
pub fn at(a: Arr[u32, n], mid: usize, n: usize) -> u32
  eff() cost(time <= 2, work <= 4, mem = 0)
{
  a[mid]
}
"#,
    );
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let text = format!("{:?}", out.program);
    assert!(
        text.contains("Index") && text.contains("\"mid\""),
        "the index expression should be the path `mid`: {text}"
    );
    assert!(
        !text.contains("ty_arg: Some"),
        "no type argument should be inferred from `[mid]`: {text}"
    );
}

#[test]
fn a_builtin_still_takes_its_type_argument() {
    // The receiver decides: `ptr.vec_load[64]` is a method call on a pointer,
    // so `[64]` stays a type argument.
    parse_ok(
        "vec_load",
        r#"
pub fn load(ptr: own Ptr, i: u32) -> u32
  eff() cost(time <= 2, work <= 4, mem = 0)
{
  ptr.vec_load[64](&i, 0)
}
"#,
    );
}

/// §3.3 ForExpr: the range end is a block-head position, exactly like `if`'s
/// and `while`'s condition. The body's `{` therefore starts the body, and
/// `for i in 0..n { … }` is not read as the struct literal `n { … }` (which
/// used to make the most ordinary counting loop a parse error).
#[test]
fn a_for_range_end_is_not_a_struct_literal() {
    parse_ok(
        "for_range_end",
        r#"
struct P { x: u64 }

fn total(n: u64) -> u64 {
  let mut t: u64 = 0;
  for i in 0..n {
    t = t + i;
  }
  t
}
"#,
    );
}

/// One rule, every head: the `{` that follows a head ends the head, so a path
/// there is a path and not the start of a struct literal (D-66). `if`, `while`
/// and `match` already kept it; the range end of a `for` did not. Keeping the
/// four in one program means the rule cannot drift away in a single position
/// without this test noticing.
#[test]
fn block_head_positions_end_at_the_body_brace() {
    parse_ok(
        "block_heads",
        r#"
enum E { A, B }

fn heads(c: bool, e: E, n: u64) -> u64 {
  let mut t: u64 = 0;
  if c { t = t + 1; }
  while t < n {
    t = t + 1;
  }
  for i in 0..n {
    t = t + i;
  }
  match e { E::A => { t = t + 1; } E::B => { t = t + 2; } }
  t
}
"#,
    );
}

/// COST-AUTO §4: `= auto` is refused at the token — a synthesised bound is an
/// upper estimate, never an exact value. `<= auto` parses clean.
#[test]
fn eq_auto_is_refused_and_le_auto_is_grammatical() {
    let bad =
        lattice_parser::parse_program(0, "pub fn f(x: u64) -> u64 eff() cost(time = auto) { x }");
    assert!(
        bad.diagnostics
            .iter()
            .any(|d| d.code == lattice_ast::diag::ErrorCode::Parse
                && d.message.contains("`<= auto`")),
        "expected the E1002 refusal: {:?}",
        bad.diagnostics
    );
    let good =
        lattice_parser::parse_program(0, "pub fn f(x: u64) -> u64 eff() cost(time <= auto) { x }");
    assert!(
        good.diagnostics.is_empty(),
        "`<= auto` must parse clean: {:?}",
        good.diagnostics
    );
}
