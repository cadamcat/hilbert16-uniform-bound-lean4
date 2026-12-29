import Hilbert16.CleanRoom.Calculus.PositiveAnalyticTerminalChildren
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

end Hilbert16.CleanRoom.PositiveAnalytic
