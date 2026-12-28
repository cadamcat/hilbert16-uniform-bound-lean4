import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.SubJetBounds
/-! # Constant bounds for exponentials of uniformly bounded arguments -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A constant exponential jet bound at a fixed derivative order. -/
def boundedExponentialJetConst (r : ℕ) (D : ℝ) : ℝ :=
  (r.factorial : ℝ) * (max 1 D) ^ r * Real.exp (max 1 D)

theorem boundedExponentialJetConst_nonneg (r : ℕ) (D : ℝ) :
    0 ≤ boundedExponentialJetConst r D := by
  unfold boundedExponentialJetConst
  positivity

/-- A numerical argument bound controls the exponential with no loss
of a decay exponent used elsewhere in a product estimate. -/
theorem subJetBound_exp_of_uniform {q : ℕ} {f : ComplexSpace q → ℂ}
    {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : ComplexSpace q} (hx : x ∈ U)
    {word : List (ComplexDerivativeSlot q)} {r : ℕ} (hr : word.length ≤ r)
    {D : ℝ} (hj : SubJetBound f x word D) :
    SubJetBound (fun y => Complex.exp (f y)) x word (boundedExponentialJetConst r D) := by
  let A := max 1 D
  have hA : 1 ≤ A := le_max_left _ _
  have hjA : SubJetBound f x word A := hj.mono (le_max_right _ _)
  have he := subJetBound_exp hU hf hx hA hjA
  have hn : ‖Complex.exp (f x)‖ ≤ Real.exp A := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hjA.value_le)
  refine he.mono ?_
  exact mul_le_mul (mul_le_mul (by exact_mod_cast Nat.factorial_le hr)
    (pow_le_pow_right₀ hA hr) (by positivity) (by positivity)) hn (norm_nonneg _) (by positivity)

end Hilbert16.ExponentialMonomial
