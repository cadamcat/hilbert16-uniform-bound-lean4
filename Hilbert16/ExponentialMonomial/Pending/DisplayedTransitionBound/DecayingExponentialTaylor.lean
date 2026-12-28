import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.ExponentialRemainderOrder
import Hilbert16.ExponentialMonomial.Pending.MixedExponentialRemainderWord
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.PacketCalculus.ExponentialTranslation
/-! # One Taylor order for exponentially decaying sublist jets -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A positive decay rate and a common jet prefactor give a Taylor order
uniform over all smooth exponents and inputs with the stated bounds. -/
theorem exponentialTaylor_subJetBound_of_decay_uniformOrder
    (sigma M : ℝ) (hsigma : 0 < sigma) (r N0 : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ (N : ℕ) (D : ℝ), N0 ≤ N ∧ r ≤ N ∧ 1 ≤ D ∧
      ∀ {q : ℕ} {U : Set (ComplexSpace q)}, IsOpen U →
      ∀ {f : ComplexSpace q → ℂ}, ContDiffOn ℝ (⊤ : ℕ∞) f U →
      ∀ {x : ComplexSpace q}, x ∈ U →
      ∀ {word : List (ComplexDerivativeSlot q)}, word.length ≤ r →
      ∀ {u : ℝ}, 0 ≤ u → SubJetBound f x word (A * Real.exp (-sigma * u)) →
        SubJetBound (fun y => Complex.exp (f y) - exponentialTaylor N (f y)) x word
          (D * Real.exp (-M * u)) := by
  obtain ⟨N, hN0, hrN, horder⟩ := exponentialRemainderOrder_exists sigma 0 M hsigma le_rfl r N0
  let D := (r.factorial : ℝ) * A ^ r * A ^ N * Real.exp A
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) (one_le_pow₀ hA))
      (one_le_pow₀ hA)) (Real.one_le_exp (zero_le_one.trans hA))
  refine ⟨N, D, hN0, hrN, hD, ?_⟩
  intro q U hU f hf x hx word hlen u hu hbound v hv
  have he1 : Real.exp (-sigma * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hj : SubJetBound f x word A := hbound.mono (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he1 (zero_le_one.trans hA))
  have hvR : v.length ≤ r := hv.length_le.trans hlen
  have ht := independentJet_exp_sub_taylor_separate_bounds hU hf v N hx A A sigma 0 u
    (zero_le_one.trans hA) hA hsigma.le le_rfl hu (hvR.trans hrN) hbound.value_le
    (fun w hw => by simpa using hj w (hw.trans hv))
  have hcoef : (v.length.factorial : ℝ) * A ^ v.length ≤ (r.factorial : ℝ) * A ^ r :=
    mul_le_mul (by exact_mod_cast Nat.factorial_le hvR) (pow_le_pow_right₀ hA hvR)
      (by positivity) (by positivity)
  have hexp : Real.exp (-(((N - v.length : ℕ) : ℝ) * sigma - (v.length : ℝ) * 0) * u) ≤
      Real.exp (-M * u) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (horder v.length hvR) hu
    nlinarith
  rw [max_eq_right hA] at ht
  exact ht.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (Real.exp_nonneg _))
    hexp (Real.exp_nonneg _) (by dsimp [D]; positivity))

end Hilbert16.ExponentialMonomial
