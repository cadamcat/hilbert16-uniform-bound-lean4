import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Inverse
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3StraightData
/-!
# Recovering the original factor from straightened profiles

Straightening original profiles `X` by the state shift at their slow part
gives profiles `Y = X e^{β h}`. The inverse slow profile map recovers the slow
part of `X`, the recovered profiles are `X` itself, and the straightened
factor at `Y` is the original factor at `X` divided by the slow factor.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real ComplexConjugate

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- The straightened profiles of original profiles. -/
def straighten (o : ComplexSpace k) (X : ComplexSpace r) : ComplexSpace r := fun j =>
  X j * Complex.exp ((T.β j : ℂ) * stateShift T.F S0 T.D T.Ws (Fin.append o (slowRestrict S0 X)))

theorem slowRestrict_straighten (o : ComplexSpace k) (X : ComplexSpace r) :
    slowRestrict S0 (T.straighten o X) =
      diagExpChange (slowBeta S0 T.D T.Ws) (shiftProd T.F S0 T.D T.Ws) o (slowRestrict S0 X) := by
  funext i
  simp only [slowRestrict, straighten, diagExpChange, shiftProd, T.β_slow]

/-- Recovery of the slow part. -/
theorem recover_slow (o : ComplexSpace k) (ho : o ∈ ball T.o0 (T.δ / 2)) (X : ComplexSpace r)
    (hXs : ‖slowRestrict S0 X‖ ≤ T.δ / 2)
    (hY : ‖slowRestrict S0 (T.straighten o X)‖ < T.r0) :
    l3Xs S0 T.Ψ o (T.straighten o X) = slowRestrict S0 X := by
  unfold l3Xs
  rw [T.slowRestrict_straighten] at hY ⊢
  exact T.Ψ_unique o ho _ (by rw [mem_closedBall, dist_zero_right]; exact hXs) hY

/-- Recovery of all profiles. -/
theorem recover (o : ComplexSpace k) (ho : o ∈ ball T.o0 (T.δ / 2)) (X : ComplexSpace r)
    (hXs : ‖slowRestrict S0 X‖ ≤ T.δ / 2)
    (hY : ‖slowRestrict S0 (T.straighten o X)‖ < T.r0) :
    l3X S0 T.F T.D T.Ws T.β T.Ψ o (T.straighten o X) = X := by
  have hs := T.recover_slow o ho X hXs hY
  have hh : l3h S0 T.F T.D T.Ws T.Ψ o (T.straighten o X) =
      stateShift T.F S0 T.D T.Ws (Fin.append o (slowRestrict S0 X)) := by
    unfold l3h; rw [hs]
  funext j
  by_cases hj : j ∈ S0
  · simp only [l3X, hj, dite_true, hs, slowRestrict]
    congr 1
    have e : (⟨j, hj⟩ : S0) = S0.orderIsoOfFin rfl ((S0.orderIsoOfFin rfl).symm ⟨j, hj⟩) :=
      (OrderIso.apply_symm_apply _ _).symm
    exact congrArg Subtype.val e.symm
  · simp only [l3X, hj, dite_false, hh, straighten]
    rw [mul_assoc, ← Complex.exp_add]
    simp

/-- The straightened factor at straightened profiles is the original factor
divided by the slow factor. -/
theorem value_straighten (o : ComplexSpace k) (ho : o ∈ ball T.o0 (T.δ / 2)) (X : ComplexSpace r)
    (hXs : ‖slowRestrict S0 X‖ ≤ T.δ / 2)
    (hY : ‖slowRestrict S0 (T.straighten o X)‖ < T.r0) (z : ℂ) :
    l3Value S0 T.F T.D T.Ws T.β T.Ψ (Fin.append (Fin.append o (T.straighten o X)) (fun _ : Fin 1 => z)) =
      T.F.value (Fin.append (Fin.append o X) (fun _ : Fin 1 => 0)) *
        (slowFactor T.F S0 (Fin.append o (slowRestrict S0 X)))⁻¹ := by
  unfold l3Value
  rw [wo_append, wy_append, T.recover o ho X hXs hY, T.recover_slow o ho X hXs hY]

end L3Setup

#print axioms L3Setup.recover
#print axioms L3Setup.value_straighten

end Hilbert16.TerminalAnnuli
