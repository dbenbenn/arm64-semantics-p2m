// Concrete real-number primops for Isla (added for the arm-spec-check oracle).
//
// Sail-ARM's floating point (FPUnpack, FPRound, FPToFixed, ...) uses ASL `real`
// arithmetic. Upstream Isla leaves these primops unimplemented. Here a real is
// a concrete rational carried as Val::String("R:<num>/<den>") in lowest terms
// (so string equality is real equality). Symbolic reals are not supported.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::HashMap;

use crate::bitvector::BV;
use crate::error::ExecError;
use crate::executor::LocalFrame;
use crate::ir::Val;
use crate::primop::Variadic;
use crate::smt::Solver;
use crate::source_loc::SourceLoc;

fn err(s: &str, info: SourceLoc) -> ExecError {
    ExecError::Type(format!("real primop: {}", s), info)
}

pub fn real_val<B: BV>(r: &BigRational) -> Val<B> {
    Val::String(format!("R:{}/{}", r.numer(), r.denom()))
}

pub fn get_real<B: BV>(v: &Val<B>, info: SourceLoc) -> Result<BigRational, ExecError> {
    match v {
        Val::String(s) if s.starts_with("R:") => {
            let body = &s[2..];
            let (n, d) = body.split_once('/').ok_or_else(|| err("bad real", info))?;
            let n: BigInt = n.parse().map_err(|_| err("bad numerator", info))?;
            let d: BigInt = d.parse().map_err(|_| err("bad denominator", info))?;
            Ok(BigRational::new(n, d))
        }
        Val::Symbolic(_) => Err(err("symbolic real", info)),
        other => Err(err(&format!("not a real: {:?}", other), info)),
    }
}

fn get_int<B: BV>(v: &Val<B>, info: SourceLoc) -> Result<BigInt, ExecError> {
    match v {
        Val::I128(i) => Ok(BigInt::from(*i)),
        Val::I64(i) => Ok(BigInt::from(*i)),
        other => Err(err(&format!("not a concrete int: {:?}", other), info)),
    }
}

// Integers in Isla are at most i128. FPToFixed rounds reals up to 2^1024 to an int
// before saturating; clamping to +-2^120 keeps every comparison with a <=64-bit bound
// and the subsequent +1 rounding step exact in outcome (still out of range).
fn int_val<B: BV>(i: &BigInt) -> Val<B> {
    let lim = BigInt::one() << 120;
    let c = if *i > lim {
        lim
    } else if *i < -lim.clone() {
        -lim
    } else {
        i.clone()
    };
    Val::I128(c.to_i128().unwrap())
}

fn args1<B: BV>(args: &[Val<B>], info: SourceLoc) -> Result<BigRational, ExecError> {
    get_real(args.get(0).ok_or_else(|| err("arity", info))?, info)
}

fn args2<B: BV>(args: &[Val<B>], info: SourceLoc) -> Result<(BigRational, BigRational), ExecError> {
    if args.len() != 2 {
        return Err(err("arity", info));
    }
    Ok((get_real(&args[0], info)?, get_real(&args[1], info)?))
}

macro_rules! binop {
    ($name:ident, $e:expr) => {
        fn $name<B: BV>(
            args: Vec<Val<B>>,
            _: &mut Solver<B>,
            _: &mut LocalFrame<B>,
            info: SourceLoc,
        ) -> Result<Val<B>, ExecError> {
            let (a, b) = args2(&args, info)?;
            let f: fn(BigRational, BigRational) -> Result<Val<B>, &'static str> = $e;
            f(a, b).map_err(|s| err(s, info))
        }
    };
}

binop!(add_real, |a, b| Ok(real_val(&(a + b))));
binop!(sub_real, |a, b| Ok(real_val(&(a - b))));
binop!(mult_real, |a, b| Ok(real_val(&(a * b))));
binop!(div_real, |a, b| if b.is_zero() { Err("division by zero") } else { Ok(real_val(&(a / b))) });
binop!(eq_real, |a, b| Ok(Val::Bool(a == b)));
binop!(lt_real, |a, b| Ok(Val::Bool(a < b)));
binop!(gt_real, |a, b| Ok(Val::Bool(a > b)));
binop!(lteq_real, |a, b| Ok(Val::Bool(a <= b)));
binop!(gteq_real, |a, b| Ok(Val::Bool(a >= b)));

fn neg_real<B: BV>(args: Vec<Val<B>>, _: &mut Solver<B>, _: &mut LocalFrame<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(real_val(&(-args1(&args, info)?)))
}

fn abs_real<B: BV>(args: Vec<Val<B>>, _: &mut Solver<B>, _: &mut LocalFrame<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(real_val(&args1(&args, info)?.abs()))
}

fn round_down<B: BV>(args: Vec<Val<B>>, _: &mut Solver<B>, _: &mut LocalFrame<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(exact_int(args1(&args, info)?.floor().to_integer()))
}

fn round_up<B: BV>(args: Vec<Val<B>>, _: &mut Solver<B>, _: &mut LocalFrame<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(exact_int(args1(&args, info)?.ceil().to_integer()))
}

fn to_real<B: BV>(args: Vec<Val<B>>, _: &mut Solver<B>, _: &mut LocalFrame<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let i = get_int(args.get(0).ok_or_else(|| err("arity", info))?, info)?;
    Ok(real_val(&BigRational::from_integer(i)))
}

fn real_power<B: BV>(args: Vec<Val<B>>, _: &mut Solver<B>, _: &mut LocalFrame<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if args.len() != 2 {
        return Err(err("arity", info));
    }
    let base = get_real(&args[0], info)?;
    let n = get_int(&args[1], info)?.to_i64().ok_or_else(|| err("exponent too large", info))?;
    if n.abs() > 2_000_000 {
        return Err(err("exponent too large", info));
    }
    let mut r = BigRational::one();
    let mut b = if n < 0 {
        if base.is_zero() {
            return Err(err("0 ^ negative", info));
        }
        base.recip()
    } else {
        base
    };
    let mut e = n.unsigned_abs();
    while e > 0 {
        if e & 1 == 1 {
            r = &r * &b;
        }
        b = &b * &b;
        e >>= 1;
    }
    Ok(real_val(&r))
}

// sqrt(p/q) = sqrt(p*q)/q. Exact when p*q is a perfect square; otherwise floor at 2^-K
// precision plus half a unit, so the result is never on an FP rounding boundary and is
// inexact, as the true square root is.
fn sqrt_real<B: BV>(args: Vec<Val<B>>, _: &mut Solver<B>, _: &mut LocalFrame<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let x = args1(&args, info)?;
    if x.is_negative() {
        return Err(err("sqrt of negative", info));
    }
    let pq = x.numer() * x.denom();
    let s = pq.sqrt();
    if &s * &s == pq {
        return Ok(real_val(&BigRational::new(s, x.denom().clone())));
    }
    let k: usize = 2400;
    let scaled = (pq << (2 * k)).sqrt();
    let num = (scaled << 1) + BigInt::one();
    let den = x.denom() << (k + 1);
    Ok(real_val(&BigRational::new(num, den)))
}

fn string_to_real<B: BV>(args: Vec<Val<B>>, _: &mut Solver<B>, _: &mut LocalFrame<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match args.get(0) {
        Some(Val::String(s)) => {
            let s = s.trim();
            let (neg, s) = if let Some(t) = s.strip_prefix('-') { (true, t) } else { (false, s) };
            let (ip, fp) = s.split_once('.').unwrap_or((s, ""));
            let digits = format!("{}{}", ip, fp);
            let n: BigInt = digits.parse().map_err(|_| err(&format!("bad real literal {}", s), info))?;
            let d = num_traits::pow(BigInt::from(10), fp.len());
            let r = BigRational::new(if neg { -n } else { n }, d);
            Ok(real_val(&r))
        }
        _ => Err(err("string->real arg", info)),
    }
}

fn undefined_real<B: BV>(_: Vec<Val<B>>, _: &mut Solver<B>, _: &mut LocalFrame<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(real_val(&BigRational::zero()))
}

fn print_real<B: BV>(_: Vec<Val<B>>, _: &mut Solver<B>, _: &mut LocalFrame<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(Val::Unit)
}

pub fn variadic_primops<B: BV>() -> HashMap<String, Variadic<B>> {
    let mut p: HashMap<String, Variadic<B>> = HashMap::new();
    p.insert("%string->%real".to_string(), string_to_real as Variadic<B>);
    p.insert("neg_real".to_string(), neg_real as Variadic<B>);
    p.insert("mult_real".to_string(), mult_real as Variadic<B>);
    p.insert("sub_real".to_string(), sub_real as Variadic<B>);
    p.insert("add_real".to_string(), add_real as Variadic<B>);
    p.insert("div_real".to_string(), div_real as Variadic<B>);
    p.insert("sqrt_real".to_string(), sqrt_real as Variadic<B>);
    p.insert("abs_real".to_string(), abs_real as Variadic<B>);
    p.insert("round_down".to_string(), round_down as Variadic<B>);
    p.insert("round_up".to_string(), round_up as Variadic<B>);
    p.insert("to_real".to_string(), to_real as Variadic<B>);
    p.insert("eq_real".to_string(), eq_real as Variadic<B>);
    p.insert("lt_real".to_string(), lt_real as Variadic<B>);
    p.insert("gt_real".to_string(), gt_real as Variadic<B>);
    p.insert("lteq_real".to_string(), lteq_real as Variadic<B>);
    p.insert("gteq_real".to_string(), gteq_real as Variadic<B>);
    p.insert("real_power".to_string(), real_power as Variadic<B>);
    p.insert("print_real".to_string(), print_real as Variadic<B>);
    p.insert("prerr_real".to_string(), print_real as Variadic<B>);
    p.insert("undefined_real".to_string(), undefined_real as Variadic<B>);
    p
}

// ---- exact integers ------------------------------------------------------------------
//
// Sail integers are unbounded; Isla's concrete integers are i128 and its arithmetic wraps.
// ASL computes e.g. `element << shift` with shift up to 127 before SatQ. A result r with
// |r| >= 2^126 is represented by r' with the same sign, |r'| >= 2^125, and
// r' = r (mod 2^125): every comparison against a bound below 2^125 and every extraction of
// bits below 125 then gives the true answer. Each such substitution is counted in
// INT_CLAMPS (per thread), which the oracle reports with its result.

thread_local! {
    pub static INT_CLAMPS: std::cell::Cell<u64> = std::cell::Cell::new(0);
}

pub fn exact_int<B: BV>(r: BigInt) -> Val<B> {
    let lim: BigInt = BigInt::one() << 126usize;
    if r < lim && r > -lim.clone() {
        return Val::I128(r.to_i128().unwrap());
    }
    INT_CLAMPS.with(|c| c.set(c.get() + 1));
    let m: BigInt = BigInt::one() << 125usize;
    let low = ((&r % &m) + &m) % &m; // r mod 2^125 in [0, 2^125)
    let v: BigInt = if r.is_positive() { m + low } else { low - (BigInt::one() << 126usize) };
    Val::I128(v.to_i128().unwrap())
}

// ASL integer shift: x << n = RoundDown(x * 2^n); a negative n shifts right (floor).
pub fn exact_shl<B: BV>(x: BigInt, n: i128) -> Val<B> {
    if n >= 0 {
        if n > 4096 {
            INT_CLAMPS.with(|c| c.set(c.get() + 1));
            return exact_int(if x.is_zero() { x } else { x << 4096usize });
        }
        exact_int(x << (n as usize))
    } else {
        let k = (-n).min(4096) as usize;
        // floor division by 2^k
        let d = BigInt::one() << k;
        let q = if x.is_negative() { -((-x + &d - BigInt::one()) / &d) } else { x / &d };
        exact_int(q)
    }
}
