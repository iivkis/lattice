//! Normalisation-by-evaluation (NbE): total normalisation of ghost/index
//! expressions, shapes, and C layout (`sizeof`/`align_of`/`offsetof`), with fuel
//! (SPEC §5, §6.1).
//!
//! Every failure mode here is a *rejection* (`E4002` on fuel exhaustion, `E6003`
//! on shape mismatch); there are no panics and no partial values.

use std::collections::BTreeMap;
use std::fmt;

/// Fuel for NbE: first-order in program size plus declared measures (§6.3).
#[derive(Clone, Copy, Debug)]
pub struct Fuel {
    remaining: u64,
}

impl Fuel {
    pub fn new(steps: u64) -> Fuel {
        Fuel { remaining: steps }
    }
    pub fn spend(&mut self) -> Result<(), NbeError> {
        if self.remaining == 0 {
            Err(NbeError::FuelExhausted)
        } else {
            self.remaining -= 1;
            Ok(())
        }
    }
    pub fn remaining(&self) -> u64 {
        self.remaining
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NbeError {
    FuelExhausted,
    DivisionByZero,
    Overflow,
    UnknownName(String),
    NotConstant(String),
    ShapeMismatch { expected: String, found: String },
    Uninhabited(String),
}

impl fmt::Display for NbeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NbeError::FuelExhausted => write!(f, "NbE fuel exhausted"),
            NbeError::DivisionByZero => write!(f, "division by zero in ghost evaluation"),
            NbeError::Overflow => write!(f, "arithmetic overflow in ghost evaluation"),
            NbeError::UnknownName(n) => write!(f, "unknown name `{n}` in ghost evaluation"),
            NbeError::NotConstant(n) => write!(f, "`{n}` is not constant"),
            NbeError::ShapeMismatch { expected, found } => {
                write!(f, "shape mismatch: expected {expected}, found {found}")
            }
            NbeError::Uninhabited(t) => write!(f, "type `{t}` is uninhabited (Fin[0])"),
        }
    }
}

/// Ghost expression: indices, shapes and layout arithmetic (§5 NbE domain).
#[derive(Clone, Debug, PartialEq)]
pub enum Ghost {
    Int(i128),
    Bool(bool),
    Var(String),
    Neg(Box<Ghost>),
    Add(Box<Ghost>, Box<Ghost>),
    Sub(Box<Ghost>, Box<Ghost>),
    Mul(Box<Ghost>, Box<Ghost>),
    Div(Box<Ghost>, Box<Ghost>),
    Rem(Box<Ghost>, Box<Ghost>),
    Eq(Box<Ghost>, Box<Ghost>),
    Lt(Box<Ghost>, Box<Ghost>),
    Le(Box<Ghost>, Box<Ghost>),
    And(Box<Ghost>, Box<Ghost>),
    Or(Box<Ghost>, Box<Ghost>),
    Not(Box<Ghost>),
    If(Box<Ghost>, Box<Ghost>, Box<Ghost>),
    BitLen(Box<Ghost>),
    Pow2(Box<Ghost>),
    SizeOf(String),
    AlignOf(String),
    OffsetOf(String, String),
    LenOf(String),
}

/// Normalised value.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Int(i128),
    Bool(bool),
    Unit,
    Struct(BTreeMap<String, Value>),
    Enum(String, Vec<Value>),
    Array(Vec<Value>),
    Str(String),
}

impl Value {
    pub fn as_int(&self) -> Option<i128> {
        match self {
            Value::Int(i) => Some(*i),
            _ => None,
        }
    }
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }
    pub fn describe(&self) -> String {
        match self {
            Value::Int(i) => i.to_string(),
            Value::Bool(b) => b.to_string(),
            Value::Unit => "()".into(),
            Value::Struct(m) => format!(
                "{{{}}}",
                m.iter()
                    .map(|(k, v)| format!("{k}: {}", v.describe()))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Value::Enum(v, args) => format!(
                "{}[{}]",
                v,
                args.iter()
                    .map(|a| a.describe())
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            Value::Array(a) => format!(
                "[{}]",
                a.iter().map(|x| x.describe()).collect::<Vec<_>>().join(",")
            ),
            Value::Str(s) => format!("{s:?}"),
        }
    }
}

/// Layout model of a type as seen by NbE (§4.1, §7.1).
#[derive(Clone, Debug, PartialEq)]
pub enum Shape {
    Unit,
    Bool,
    Char,
    Int {
        bits: u32,
        signed: bool,
    },
    Float {
        bits: u32,
    },
    Ptr,
    Array(Box<Shape>, u64),
    Tuple(Vec<Shape>),
    Struct {
        name: String,
        fields: Vec<(String, Shape)>,
        repr_c: bool,
    },
    Enum {
        name: String,
        variants: usize,
        payload_max: Option<Box<Shape>>,
        repr_c: bool,
    },
    Opaque {
        name: String,
        size: u64,
        align: u64,
    },
}

impl Shape {
    pub fn size(&self) -> Result<u64, NbeError> {
        Ok(match self {
            Shape::Unit => 0,
            Shape::Bool => 1,
            Shape::Char => 4,
            Shape::Int { bits, .. } => (*bits as u64) / 8,
            Shape::Float { bits } => (*bits as u64) / 8,
            Shape::Ptr => 8,
            Shape::Array(t, n) => t.size()?.saturating_mul(*n),
            Shape::Tuple(ts) => {
                let mut off = 0u64;
                let mut align = 1u64;
                for t in ts {
                    let a = t.align()?;
                    align = align.max(a);
                    off = round_up(off, a);
                    off = off.saturating_add(t.size()?);
                }
                round_up(off, align)
            }
            Shape::Struct { fields, .. } => {
                let mut off = 0u64;
                let mut align = 1u64;
                for (_, t) in fields {
                    let a = t.align()?;
                    align = align.max(a);
                    off = round_up(off, a);
                    off = off.saturating_add(t.size()?);
                }
                round_up(off, align)
            }
            Shape::Enum { .. } => 4,
            Shape::Opaque { size, .. } => *size,
        })
    }

    pub fn align(&self) -> Result<u64, NbeError> {
        Ok(match self {
            Shape::Unit => 1,
            Shape::Bool => 1,
            Shape::Char => 4,
            Shape::Int { bits, .. } => (*bits as u64) / 8,
            Shape::Float { bits } => (*bits as u64) / 8,
            Shape::Ptr => 8,
            Shape::Array(t, _) => t.align()?,
            Shape::Tuple(ts) => ts
                .iter()
                .map(|t| t.align())
                .collect::<Result<Vec<_>, _>>()?
                .into_iter()
                .max()
                .unwrap_or(1),
            Shape::Struct { fields, .. } => fields
                .iter()
                .map(|(_, t)| t.align())
                .collect::<Result<Vec<_>, _>>()?
                .into_iter()
                .max()
                .unwrap_or(1),
            Shape::Enum { .. } => 4,
            Shape::Opaque { align, .. } => *align,
        })
    }

    pub fn offset_of(&self, field: &str) -> Option<u64> {
        match self {
            Shape::Struct { fields, .. } => {
                let mut off = 0u64;
                let mut align = 1u64;
                for (name, t) in fields {
                    let a = t.align().ok()?;
                    align = align.max(a);
                    off = round_up(off, a);
                    if name == field {
                        return Some(off);
                    }
                    off += t.size().ok()?;
                }
                let _ = align;
                None
            }
            _ => None,
        }
    }
}

pub fn round_up(v: u64, align: u64) -> u64 {
    if align <= 1 {
        v
    } else {
        v.div_ceil(align) * align
    }
}

/// Environment for NbE: ghost bindings and the layout of known types.
#[derive(Clone, Debug, Default)]
pub struct NbeEnv {
    pub vars: BTreeMap<String, Value>,
    pub shapes: BTreeMap<String, Shape>,
}

impl NbeEnv {
    pub fn new() -> NbeEnv {
        NbeEnv::default()
    }
    pub fn bind(&mut self, name: impl Into<String>, v: Value) {
        self.vars.insert(name.into(), v);
    }
    pub fn shape(&self, name: &str) -> Option<&Shape> {
        self.shapes.get(name)
    }
    pub fn declare_shape(&mut self, name: impl Into<String>, s: Shape) {
        self.shapes.insert(name.into(), s);
    }

    pub fn eval(&self, e: &Ghost, fuel: &mut Fuel) -> Result<Value, NbeError> {
        fuel.spend()?;
        match e {
            Ghost::Int(i) => Ok(Value::Int(*i)),
            Ghost::Bool(b) => Ok(Value::Bool(*b)),
            Ghost::Var(name) => self
                .vars
                .get(name)
                .cloned()
                .ok_or_else(|| NbeError::NotConstant(name.clone())),
            Ghost::Neg(a) => {
                let v = self.eval_int(a, fuel)?;
                v.checked_neg().map(Value::Int).ok_or(NbeError::Overflow)
            }
            Ghost::Add(a, b) => {
                let (x, y) = (self.eval_int(a, fuel)?, self.eval_int(b, fuel)?);
                x.checked_add(y).map(Value::Int).ok_or(NbeError::Overflow)
            }
            Ghost::Sub(a, b) => {
                let (x, y) = (self.eval_int(a, fuel)?, self.eval_int(b, fuel)?);
                x.checked_sub(y).map(Value::Int).ok_or(NbeError::Overflow)
            }
            Ghost::Mul(a, b) => {
                let (x, y) = (self.eval_int(a, fuel)?, self.eval_int(b, fuel)?);
                x.checked_mul(y).map(Value::Int).ok_or(NbeError::Overflow)
            }
            Ghost::Div(a, b) => {
                let (x, y) = (self.eval_int(a, fuel)?, self.eval_int(b, fuel)?);
                if y == 0 {
                    Err(NbeError::DivisionByZero)
                } else {
                    x.checked_div(y).map(Value::Int).ok_or(NbeError::Overflow)
                }
            }
            Ghost::Rem(a, b) => {
                let (x, y) = (self.eval_int(a, fuel)?, self.eval_int(b, fuel)?);
                if y == 0 {
                    Err(NbeError::DivisionByZero)
                } else {
                    x.checked_rem(y).map(Value::Int).ok_or(NbeError::Overflow)
                }
            }
            Ghost::Eq(a, b) => Ok(Value::Bool(self.eval(a, fuel)? == self.eval(b, fuel)?)),
            Ghost::Lt(a, b) => Ok(Value::Bool(
                self.eval_int(a, fuel)? < self.eval_int(b, fuel)?,
            )),
            Ghost::Le(a, b) => Ok(Value::Bool(
                self.eval_int(a, fuel)? <= self.eval_int(b, fuel)?,
            )),
            Ghost::And(a, b) => {
                let x = self.eval(a, fuel)?;
                match x.as_bool() {
                    Some(false) => Ok(Value::Bool(false)),
                    Some(true) => {
                        let y = self.eval(b, fuel)?;
                        y.as_bool()
                            .map(Value::Bool)
                            .ok_or_else(|| NbeError::NotConstant("&&".into()))
                    }
                    None => Err(NbeError::NotConstant("&&".into())),
                }
            }
            Ghost::Or(a, b) => {
                let x = self.eval(a, fuel)?;
                match x.as_bool() {
                    Some(true) => Ok(Value::Bool(true)),
                    Some(false) => {
                        let y = self.eval(b, fuel)?;
                        y.as_bool()
                            .map(Value::Bool)
                            .ok_or_else(|| NbeError::NotConstant("||".into()))
                    }
                    None => Err(NbeError::NotConstant("||".into())),
                }
            }
            Ghost::Not(a) => {
                let x = self.eval(a, fuel)?;
                x.as_bool()
                    .map(|b| Value::Bool(!b))
                    .ok_or_else(|| NbeError::NotConstant("!".into()))
            }
            Ghost::If(c, t, f) => {
                let cv = self.eval(c, fuel)?;
                match cv.as_bool() {
                    Some(true) => self.eval(t, fuel),
                    Some(false) => self.eval(f, fuel),
                    None => Err(NbeError::NotConstant("if".into())),
                }
            }
            Ghost::BitLen(a) => {
                let x = self.eval_int(a, fuel)?;
                if x < 0 {
                    return Err(NbeError::NotConstant("bitlen(negative)".into()));
                }
                Ok(Value::Int(if x == 0 {
                    0
                } else {
                    128 - x.leading_zeros() as i128
                }))
            }
            Ghost::Pow2(a) => {
                let x = self.eval_int(a, fuel)?;
                if !(0..=62).contains(&x) {
                    return Err(NbeError::Overflow);
                }
                Ok(Value::Int(1i128 << x))
            }
            Ghost::SizeOf(name) => {
                let s = self
                    .shape(name)
                    .ok_or_else(|| NbeError::UnknownName(name.clone()))?;
                Ok(Value::Int(s.size()? as i128))
            }
            Ghost::AlignOf(name) => {
                let s = self
                    .shape(name)
                    .ok_or_else(|| NbeError::UnknownName(name.clone()))?;
                Ok(Value::Int(s.align()? as i128))
            }
            Ghost::OffsetOf(name, field) => {
                let s = self
                    .shape(name)
                    .ok_or_else(|| NbeError::UnknownName(name.clone()))?;
                s.offset_of(field)
                    .map(|o| Value::Int(o as i128))
                    .ok_or_else(|| NbeError::UnknownName(format!("{name}.{field}")))
            }
            Ghost::LenOf(name) => {
                let v = self
                    .vars
                    .get(name)
                    .ok_or_else(|| NbeError::NotConstant(name.clone()))?;
                match v {
                    Value::Array(a) => Ok(Value::Int(a.len() as i128)),
                    Value::Str(s) => Ok(Value::Int(s.len() as i128)),
                    _ => Err(NbeError::NotConstant(format!("len({name})"))),
                }
            }
        }
    }

    pub fn eval_int(&self, e: &Ghost, fuel: &mut Fuel) -> Result<i128, NbeError> {
        self.eval(e, fuel)?
            .as_int()
            .ok_or_else(|| NbeError::NotConstant("integer".into()))
    }

    /// Evaluate an index expression, checking it lies in `[0, bound)` — the
    /// `Fin` obligation of §5.
    pub fn eval_index(&self, e: &Ghost, bound: u64, fuel: &mut Fuel) -> Result<u64, String> {
        let v = self
            .eval_int(e, fuel)
            .map_err(|err| format!("index not constant: {err}"))?;
        if v < 0 || (v as u64) >= bound {
            return Err(format!("index {v} out of bounds for length {bound}"));
        }
        Ok(v as u64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_repr_c() {
        let s = Shape::Struct {
            name: "UartTxResult".into(),
            fields: vec![
                (
                    "status_raw".into(),
                    Shape::Int {
                        bits: 32,
                        signed: false,
                    },
                ),
                (
                    "sent".into(),
                    Shape::Int {
                        bits: 8,
                        signed: false,
                    },
                ),
            ],
            repr_c: true,
        };
        assert_eq!(s.size().unwrap(), 8);
        assert_eq!(s.align().unwrap(), 4);
        assert_eq!(s.offset_of("sent"), Some(4));
        assert_eq!(s.offset_of("status_raw"), Some(0));
    }

    #[test]
    fn layout_padding() {
        let s = Shape::Struct {
            name: "P".into(),
            fields: vec![
                (
                    "a".into(),
                    Shape::Int {
                        bits: 8,
                        signed: false,
                    },
                ),
                (
                    "b".into(),
                    Shape::Int {
                        bits: 64,
                        signed: false,
                    },
                ),
            ],
            repr_c: true,
        };
        assert_eq!(s.size().unwrap(), 16);
        assert_eq!(s.offset_of("b"), Some(8));
    }

    #[test]
    fn eval_arithmetic_and_fuel() {
        let env = NbeEnv::new();
        let e = Ghost::Add(
            Box::new(Ghost::Int(2)),
            Box::new(Ghost::Mul(Box::new(Ghost::Int(3)), Box::new(Ghost::Int(4)))),
        );
        let mut f = Fuel::new(100);
        assert_eq!(env.eval(&e, &mut f).unwrap(), Value::Int(14));
        let mut f2 = Fuel::new(1);
        assert_eq!(env.eval(&e, &mut f2), Err(NbeError::FuelExhausted));
    }

    #[test]
    fn bitlen_and_pow2() {
        let env = NbeEnv::new();
        let mut f = Fuel::new(100);
        assert_eq!(
            env.eval(&Ghost::BitLen(Box::new(Ghost::Int(255))), &mut f)
                .unwrap(),
            Value::Int(8)
        );
        assert_eq!(
            env.eval(&Ghost::Pow2(Box::new(Ghost::Int(10))), &mut f)
                .unwrap(),
            Value::Int(1024)
        );
    }

    #[test]
    fn index_bounds() {
        let mut env = NbeEnv::new();
        env.bind("i", Value::Int(3));
        let mut f = Fuel::new(100);
        assert!(env.eval_index(&Ghost::Var("i".into()), 8, &mut f).is_ok());
        assert!(env.eval_index(&Ghost::Var("i".into()), 3, &mut f).is_err());
    }
}
