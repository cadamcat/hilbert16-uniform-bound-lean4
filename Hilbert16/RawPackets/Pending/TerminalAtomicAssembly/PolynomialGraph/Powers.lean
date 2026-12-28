import Mathlib.Algebra.Ring.GeomSum
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Polynomials
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Rescaling
/-! # Positive rational powers and polynomial root equations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers

namespace AtomPolynomial
variable {d calls : ℕ} {P : Fin calls → PrimitiveCall d}

def pow (p : AtomPolynomial P) : ℕ → AtomPolynomial P
  | 0 => .constant 1
  | n+1 => .mul (pow p n) p

@[simp] theorem eval_pow (p : AtomPolynomial P) (n : ℕ) (x : Space d) :
    (p.pow n).eval x = p.eval x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow, eval, pow_succ, ih]

theorem regular_pow (p : AtomPolynomial P) (n : ℕ) {x : Space d} (hp : p.RegularAt x) :
    (p.pow n).RegularAt x := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, hp⟩

end AtomPolynomial

theorem rationalPower_root_identity (q : ℚ) {x : ℝ} (hx : 0 < x) :
    (Real.rpow x (q : ℝ)) ^ q.den * x ^ (-q.num).toNat = x ^ q.num.toNat := by
  simp only [Real.rpow_eq_pow]
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : (q : ℝ) * q.den = q.num := by
    rw [Rat.cast_def]
    exact div_mul_cancel₀ _ hden
  have hi : (q.num : ℝ) + ((-q.num).toNat : ℝ) = (q.num.toNat : ℝ) := by
    cases h : q.num with
    | ofNat n => simp
    | negSucc n => simp
  rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_natCast x (-q.num).toNat,
    ← Real.rpow_add hx, hq, hi, Real.rpow_natCast]

def rootFactor (n : ℕ) (b y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, y ^ i * b ^ (n - 1 - i)

theorem rootFactor_identity (n : ℕ) (b y : ℝ) :
    rootFactor n b y * (y-b) = y^n-b^n := geom_sum₂_mul y b n

theorem rootFactor_pos {n : ℕ} (hn : 0 < n) {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    0 < rootFactor n b y := by
  exact Finset.sum_pos (fun i _ => mul_pos (pow_pos hy i) (pow_pos hb _))
    (Finset.nonempty_range_iff.mpr hn.ne')

theorem rootFactor_analyticAt {D : ℕ} (n : ℕ) (b y : Space D → ℝ) (z : Space D)
    (hb : AnalyticAt ℝ b z) (hy : AnalyticAt ℝ y z) :
    AnalyticAt ℝ (fun z => rootFactor n (b z) (y z)) z := by
  exact Finset.analyticAt_fun_sum _ fun i _ => (hy.pow i).mul (hb.pow _)

end Hilbert16.RawPackets.TerminalAtomicAssembly
