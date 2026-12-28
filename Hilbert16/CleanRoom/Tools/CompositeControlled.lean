import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BackgroundClosure
import Hilbert16.CleanRoom.BoundaryLists
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundaryReadsAccuracy
import Hilbert16.CleanRoom.Tools.CompositeProfile
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.RoomAcrossBounds
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.CleanRoom.UniformPrefixPowers
/-! # The control of a member of the composed family

The fixed profile of the composed family, completed from its shape and its
retention at the inner boundaries and given the common powers, controls each
member with record accuracy: the member is physical, its profile agrees, its
generators are moderate at its end, its record and exogenous orders are those
of the profile at the end, it reads its added ordinary inputs boundedly at each
boundary, it has its Jacobian bound, admissible changes, and the room and the
inverse records across the added free scales at a fixed power, whose room is
also its room at that power. The powers depend only on the order, the Jacobian
loss and that power.
Source: `05-elimination.tex:84–98,403–435,495–526,570–588,636–673,793–816,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Layout

/-- The fixed profile of the composed family controls each member with record
accuracy, in powers fixed before the member and the accuracy. -/
theorem composite_controlled (calculus : Packages.FormulaPacketClosure source)
    {X J₁ K : Endpoint source} (G : Segment X J₁ K) (H : PrefixData K) (recs : List (Fin (J₁.n + J₁.k)))
    (order loss π : ℕ) (one : 1 ≤ order)
    (nonempty : 0 < (G.compositeProfile H recs).shape.length) :
    ∃ p : Powers, p.availableSource = π ∧ π < p.inverseSource ∧
      ∀ {Z : Endpoint source} (S : Segment K K Z) {e r : ℕ} (L : Layout (G.extend S) e r)
        (ρ : ℕ → ℝ) (precision : ℕ),
      (G.extend S).Hits →
      Tendsto ((G.extend S).hitScale ρ) atTop (𝓝 0) →
      (∀ᶠ i in atTop, 0 < (G.extend S).hitScale ρ i ∧ (G.extend S).hitScale ρ i ≤ 1) →
      H.agrees S → (G.extend S).noRestriction →
      (G.extend S).GeneratorsAt Z ρ (G.compositeProfile H recs) →
      List.ofFn L.records = recs →
      List.ofFn L.exogenous = placeOrder (H.exogenousOrder H.shape.length) →
      (G.extend S).BoundaryReads →
      L.JacobianBound id L.anchor ((G.extend S).hitScale ρ) loss →
      (∀ i c, (G.extend S).changes[i]? = some c → (G.extend S).validChange i c) →
      L.RoomAcrossAdded ((G.extend S).hitScale ρ) π →
      L.RecordsAcrossAdded ((G.extend S).hitScale ρ) π precision →
      L.Controlled (((G.compositeProfile H recs).ordered G.retention).withPowers p) ρ order
        (some precision) := by
  let D := G.compositeProfile H recs
  obtain ⟨p, hp, hq, family⟩ := family_profile_of_jacobians_reads_across D G.retention order π loss π one
    (fun E => E.near_background_jets) nonempty
  refine ⟨p, hp, hq, ?_⟩
  intro Z S e r L ρ precision hits lim unit agreeS full gens records exo reads jac valid acrossRoom
    acrossRecords
  have room := terminal_room_of_roomAcross hits acrossRoom
  have fixed : ∀ᶠ a in atTop, ∀ i,
      (G.extend S).atStart (Z.anchors.point a) (Fin.natAdd J₁.n ((G.extend S).retention.free i)) =
        X.anchors.point ((G.extend S).index a) (Fin.natAdd X.n i) :=
    Eventually.of_forall hits.fixed_inputs
  have recordsD : List.ofFn L.records = D.recordOrder D.shape.length :=
    records.trans (G.compositeProfile_records H recs nonempty.ne').symm
  have exoD : List.ofFn L.exogenous = D.exogenousOrder D.shape.length :=
    exo.trans (G.compositeProfile_exogenous H recs nonempty.ne').symm
  obtain ⟨inv, bounds⟩ := family L ρ precision lim unit (G.compositeProfile_agrees H recs calculus S agreeS)
    full rfl fixed gens (G.compositeProfile_initial H recs) recordsD exoD reads room jac valid acrossRoom
    acrossRecords
  refine ⟨hits, inv, ?_, ?_, bounds⟩
  · exact recordsD.trans (D.ordered_last G.retention).1.symm
  · exact exoD.trans (D.ordered_last G.retention).2.symm

end Layout

#print axioms Layout.composite_controlled

end Hilbert16.CleanRoom
