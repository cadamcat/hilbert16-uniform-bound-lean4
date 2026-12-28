import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SmoothJetNorm
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RemainderComposition
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TupleJetBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.TaylorPrecision
/-! # Taylor error bounds in the independent complex coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Metric Hilbert16.Blueprint Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped ContDiff

variable {s d : ℕ} {f : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)}
  {y : ComplexSpace s} {ρ : ℝ}

private theorem absorb_dimension {i : ℕ} (hi : 1 ≤ i) {T L : ℝ} (hT : 1 ≤ T) (hL : 0 ≤ L)
    (d : ℕ) :
    (2 * (d : ℝ)) ^ i * Real.exp (L * T) ≤ Real.exp ((L + 2 * d) * T) ^ i := by
  have large := Real.one_le_exp (mul_nonneg hL (zero_le_one.trans hT))
  have side : 2 * (d : ℝ) ≤ Real.exp (2 * d * T) := by
    have := Real.add_one_le_exp (2 * d * T)
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  rw [add_mul,Real.exp_add,mul_pow (Real.exp (L * T)) _ _,mul_comm (Real.exp (L * T) ^ i)]
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) side _) _ (by positivity) (by positivity)
  simpa using pow_le_pow_right₀ large hi

/-- A Taylor depth and a threshold suffice for all words
up to the specified length. Only coordinate derivatives of the
actual base and increment need to be bounded.
Source: `04-calculus.tex:95–109,632–652`. -/
theorem independent_remainder (minimum : ℕ) (op : IsOpen U) (hol : AnalyticOnNhd ℂ f U)
    (ball : closedBall y ρ ⊆ U) {c : ℝ} (pos : 0 < c) {L : ℝ} (growth : 0 ≤ L)
    (budget : ℝ) (r d : ℕ) :
    ∃ N : ℕ, max minimum r < N ∧ ∃ threshold : ℝ, 0 ≤ threshold ∧
    ∀ T : ℝ, threshold ≤ T → ∀ (g : ComplexSpace d → ComplexSpace (s+s))
      (S : Set (ComplexSpace d)) (x : ComplexSpace d), IsOpen S → x ∈ S →
      ContDiffOn ℝ (⊤ : ℕ∞) g S → MapsTo g S (room U) →
      (∀ j : Fin (s+s), ∀ w : List (ComplexDerivativeSlot d), 1 ≤ w.length → w.length ≤ r →
        ‖complexIndependentJet w (fun z => g z j) x‖ ≤ Real.exp (L * T)) →
      ‖increment (g x)‖ ≤ Real.exp (-c * T) →
      dist (base (g x)) y + 3 * ‖increment (g x)‖ < ρ →
      ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
        ‖complexIndependentJet w (remainder N f ∘ g) x‖ ≤ Real.exp (-budget * T) := by
  obtain ⟨N,lt,T₀,hT₀,decay⟩ := taylor_precision minimum op hol ball pos (show 0 ≤ L + 2 * d by positivity) budget r
  refine ⟨N,lt,max T₀ 1,hT₀.trans (le_max_left _ _),?_⟩
  intro T hT g S x openS mem smooth maps derivatives small margin w size
  have fine : ContDiffOn ℝ (⊤ : ℕ∞) (remainder N f ∘ g) S :=
    (contDiffOn_remainder hol _ _).comp smooth maps
  apply (Hilbert16.AdditiveA.complexIndependentJet_norm_le_iteratedFDeriv openS fine mem w).trans
  refine decay T ((le_max_left _ _).trans hT) g S x openS mem
    (smooth.of_le (by exact_mod_cast le_top)) maps ?_ small margin w.length size
  intro i hi le
  apply le_trans _ (absorb_dimension hi ((le_max_right _ _).trans hT) growth d)
  apply norm_iteratedFDeriv_tuple_le_coordinate_jets openS smooth mem i (Real.exp_pos _).le
  intro j color
  exact derivatives j (List.ofFn color) (by simpa using hi) (by simpa using le)

#print axioms independent_remainder

end Hilbert16.CleanRoom.Calculation
