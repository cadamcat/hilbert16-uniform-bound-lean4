import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedLastBand
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningData
/-! # The members' owning data at the last band

At the last band the children of the zero prefix are terminal labels. For positive members whose room fits the
coefficients of the children of their truncations, the negative children vanish wherever they are evaluated, so the
cleaned transition of each member holds with the constant and the threshold of its bounds
(`PositiveAnalytic.cleaned_last`, from `Cleanup.cleanedTransition_last`), and the positive children are bounded
(`PositiveAnalytic.owningMemberInputs_terminal`). With the zero child demanded on the owning fringe, the members' owning
data at the last band follow from the positivity of the members and the fit of the room alone
(`PositiveAnalytic.owningMemberInputs_last`).
Source: `04-calculus.tex:95–109,141–158,494–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R' : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

/-- **The cleaned transitions at the last band.** For positive members whose room fits the coefficients of the negative
children of their truncations at a zero-prefix transition of the last band, the cleaned transition of every member holds
with the constant and the threshold of its bounds. -/
theorem cleaned_last (sign : Bool) (j : Fin m) (hj : j.val + 1 = m) {Mb : ℝ}
    (ht : (⟨sign, j, 0, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    (positive : ∀ i, (A.core i).tree.array.IsPositive)
    (fits : ∀ i, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms, c < 0 →
      ∀ hc : (PacketLabel.child j 0 c).1 = Fin.last m,
        closure O.ordinary.larger ⊆
          ((A.core i).coefficient sign ((PacketLabel.child j 0 c).terminalExponent hc)).domain) :
    ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, Mb⟩ ((Bd i).transition _ ht).truncation.terms Kc Hc := by
  intro i
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  obtain rfl : j = Fin.last d := Fin.ext (by rw [Fin.val_last]; omega)
  refine ⟨(Bd i).constant, (Bd i).threshold, (Bd i).constant_positive.le, (Bd i).threshold_expressions,
    Cleanup.cleanedTransition_last (positive i) (Bd i) ht rfl rfl fun a ha hneg => ?_⟩
  have fit := fits i a ha hneg (Fin.ext rfl)
  have same : PacketLabel.terminalExponent (PacketLabel.child (Fin.last d) 0 a) (Fin.ext rfl) =
      Fin.snoc (0 : Space d) a := by
    funext x
    rfl
  rw [same] at fit
  exact subset_closure.trans fit

end Hilbert16.CleanRoom.PositiveAnalytic
