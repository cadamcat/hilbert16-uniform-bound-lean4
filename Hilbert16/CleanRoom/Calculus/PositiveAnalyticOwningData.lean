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
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowingThreshold
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticTerminalChildren
import Hilbert16.Retest.FormalArray
/-! # The members' owning data at every band

The members' owning data for the owning transition of a band, on the weakening of a family on which every member has
differentiated bounds at the zero-prefix transition. Below the last band the weighted positive children lose at most the
one rate `owningChildRate`, fixed by the truncations, the budget and the word length, by the growth of the members:
where the children are demanded on the owning fringe in the request of the growth and the side weight of the tests is at
least four times the growth constant over that rate (`PositiveAnalytic.owningMemberInputs_of_growth`). At the last band
they lose at most any rate where the room of the request fits the coefficients of the children
(`PositiveAnalytic.owningMemberInputs_terminal`). Together they give the owning data at every band
(`PositiveAnalytic.owningMemberInputs_of_band`), from the cleaned transitions of the members and the domain of an absent
zero child.
Source: `04-calculus.tex:95–109,141–158,291–306,494–499`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R' : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

/-- **The domain of the zero child from its demand.** Where the zero child of a band is demanded in the family's
request on the admitted owning fringe past the threshold of a member's bounds, it is evaluated there, by the coverage of
the bounds, also where it is not a child. -/
theorem owningZero_of_demand (sign : Bool) (j : Fin m)
    (demand : ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      (fam.test q).MainDemandAt O sign (PacketLabel.child j 0 0) z) :
    ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      0 ∉ (A.core i).tree.children sign j 0 → z ∈ (E i q).domain sign (PacketLabel.child j 0 0) :=
  fun i q z hz _ => ((Bd i).coverage q z hz.2).1 sign _ (demand i q z hz)

/-- **The members' owning data below the last band, from their growth.** Below the last band, on the weakening of a
family on which every member has differentiated bounds at the zero-prefix transition `⟨sign, j, 0, Mb⟩` at a deeper
budget `Mb ≥ max 0 M + 1`, with every word up to the weakened request's longest: the members' owning data at the budget
`M` hold, given the cleaned transitions of the members, the domain of an absent zero child, label growth of every member
at a request `L` asking every word of the family's request, the positive children of the truncations demanded in `L` on
the owning fringe past a threshold of the family, and side weights of the tests at least four times the growth constant
over the rate `owningChildRate`. -/
theorem owningMemberInputs_of_growth (h : R'.Refines O) (htay : R'.taylorOrder = O.taylorOrder)
    (H : RegularOperation A B) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) {M Mb : ℝ}
    (hMb : max 0 M + 1 ≤ Mb) (ht : (⟨sign, j, 0, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zero : ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      0 ∉ (A.core i).tree.children sign j 0 → z ∈ (E i q).domain sign (PacketLabel.child j 0 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, Mb⟩ ((Bd i).transition _ ht).truncation.terms Kc Hc)
    {L : PacketRequest m n k b} {Kg : ℝ} (G : ∀ i, PacketLabelGrowth fam (E i) L Kg) (hKg : 0 ≤ Kg)
    (wordsL : O.derivatives ⊆ L.derivatives) {Hd : RateThreshold m}
    (hHd : ∀ e ∈ Hd.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
    (demand : ∀ i q, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·),
      ∀ z ∈ (fam.test q).admittedRegion Hd sign j .fringe,
        (fam.test q).MainDemandAt L sign (PacketLabel.child j 0 c) z)
    (side : ∀ q, 4 * Kg ≤ owningChildRate H M (R'.derivatives.sup List.length)
      (childrenGap (fun i => ((Bd i).transition _ ht).truncation)) * (fam.test q).geometry.sideWeight) :
    OwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j M := by
  obtain ⟨hcg, -⟩ := childrenGap_spec (fun i => ((Bd i).transition _ ht).truncation)
  exact owningMemberInputs_of_cleaned fam h htay E Bd H sign j hMb ht words zero cleaned
    (weighted_members fam E Bd sign j ht _ words fun i =>
      weighted_children_of_growth fam (Bd i) (G i) hKg sign j hj 0 _ (owningChildRate_pos H M _ hcg) wordsL hHd
        (demand i) side)

/-- **The members' owning data at every band.** As `owningMemberInputs_of_growth` below the last band and as
`owningMemberInputs_terminal` at the last band: the growth, the demand of the children and the side weights are read
below the last band only, the fit of the room to the coefficients of the children at the last band only. -/
theorem owningMemberInputs_of_band (h : R'.Refines O) (htay : R'.taylorOrder = O.taylorOrder)
    (H : RegularOperation A B) (sign : Bool) (j : Fin m) {M Mb : ℝ}
    (hMb : max 0 M + 1 ≤ Mb) (ht : (⟨sign, j, 0, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zero : ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      0 ∉ (A.core i).tree.children sign j 0 → z ∈ (E i q).domain sign (PacketLabel.child j 0 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, Mb⟩ ((Bd i).transition _ ht).truncation.terms Kc Hc)
    {L : PacketRequest m n k b} {Kg : ℝ} (G : ∀ i, PacketLabelGrowth fam (E i) L Kg) (hKg : 0 ≤ Kg)
    (wordsL : O.derivatives ⊆ L.derivatives) {Hd : RateThreshold m}
    (hHd : ∀ e ∈ Hd.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
    (demand : j.val + 1 < m → ∀ i q, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·),
      ∀ z ∈ (fam.test q).admittedRegion Hd sign j .fringe,
        (fam.test q).MainDemandAt L sign (PacketLabel.child j 0 c) z)
    (side : j.val + 1 < m → ∀ q, 4 * Kg ≤ owningChildRate H M (R'.derivatives.sup List.length)
      (childrenGap (fun i => ((Bd i).transition _ ht).truncation)) * (fam.test q).geometry.sideWeight)
    (fits : j.val + 1 = m → ∀ i, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·),
      ∀ hc : (PacketLabel.child j 0 c).1 = Fin.last m,
        closure O.ordinary.larger ⊆
          ((A.core i).coefficient sign ((PacketLabel.child j 0 c).terminalExponent hc)).domain) :
    OwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j M := by
  rcases Nat.lt_or_ge (j.val + 1) m with hj | hj
  · exact owningMemberInputs_of_growth fam E Bd h htay H sign j hj hMb ht words zero cleaned G hKg wordsL hHd
      (demand hj) (side hj)
  · have hj' : j.val + 1 = m := by
      have := j.isLt
      omega
    exact owningMemberInputs_terminal fam E Bd h htay H sign j hj' hMb ht words zero cleaned (fits hj')

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningZero_of_demand
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningMemberInputs_of_growth
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningMemberInputs_of_band
