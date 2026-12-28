import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedLastBand
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticTerminalChildren
import Hilbert16.Retest.FormalArray
/-! # The members' owning data at the last band

At the last band the children of the zero prefix are terminal labels. For positive members whose room fits the
coefficients of the children of their truncations, the negative children vanish wherever they are evaluated, so the
cleaned transition of each member holds with the constant and the threshold of its bounds
(`PositiveAnalytic.cleaned_last`, from `Cleanup.cleanedTransition_last`), and the positive children are bounded
(`PositiveAnalytic.owningMemberInputs_terminal`). With the zero child demanded on the owning fringe, the members' owning
data at the last band follow from the positivity of the members and the fit of the room alone
(`PositiveAnalytic.owningMemberInputs_last`).
Source: `04-calculus.tex:95–109,141–158,494–537`. -/

set_option autoImplicit false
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

/-- **The members' owning data at the last band.** At the last band, on the weakening of a family on which every
positive member has differentiated bounds at the zero-prefix transition `⟨sign, j, 0, Mb⟩` at a deeper budget
`Mb ≥ max 0 M + 1`, with every word up to the weakened request's longest: the members' owning data at the budget `M`
hold where the zero child is demanded on the owning fringe and the room of the request fits the coefficients of the
children of the members' truncations. -/
theorem owningMemberInputs_last (h : R'.Refines O) (htay : R'.taylorOrder = O.taylorOrder)
    (H : RegularOperation A B) (sign : Bool) (j : Fin m) (hj : j.val + 1 = m) {M Mb : ℝ}
    (hMb : max 0 M + 1 ≤ Mb) (ht : (⟨sign, j, 0, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (positive : ∀ i, (A.core i).tree.array.IsPositive)
    (zeroDemand : ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      (fam.test q).MainDemandAt O sign (PacketLabel.child j 0 0) z)
    (fits : ∀ i, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms,
      ∀ hc : (PacketLabel.child j 0 c).1 = Fin.last m,
        closure O.ordinary.larger ⊆
          ((A.core i).coefficient sign ((PacketLabel.child j 0 c).terminalExponent hc)).domain) :
    OwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j M :=
  owningMemberInputs_terminal fam E Bd h htay H sign j hj hMb ht words
    (owningZero_of_demand fam E Bd sign j zeroDemand)
    (cleaned_last fam E Bd sign j hj ht positive fun i c hc _ => fits i c hc)
    fun i c hc => fits i c (Finset.mem_filter.mp hc).1

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.cleaned_last
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningMemberInputs_last
