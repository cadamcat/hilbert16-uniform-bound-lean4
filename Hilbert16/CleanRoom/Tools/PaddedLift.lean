import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundsJacobian
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PaddedQuietCopy
import Hilbert16.CleanRoom.Tools.PaddedVisibleBlock
import Hilbert16.CleanRoom.Tools.PromotionSelectedChangeAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberLayout
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.Retest.PrefixSupport
/-! # The padded lift

The lift with its scalings read as their widths and padded with a selection
before each correction after its start ends at the padded end of the lift. Its
layout is the old one read again: regular, with the inverse Jacobian bound of
the old bounds in the same hit scale, charged in that scale at its hits, with
the stored records, the old clock, the old reading of its start and the old hit
scale. Source: `05-elimination.tex:653–656,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The padded lift, with its scalings read as their widths. -/
theorem padded_lift {W' U' D : Endpoint source} (VV : Segment W' U' D) {q : ℕ} {M : Layout VV 0 q}
    (ok : M.Regular) {ρ : ℕ → ℝ} {order order' : ℕ} {powers : Powers}
    (bounds : M.Bounds (VV.hitScale ρ) order powers none) {profile : PrefixData U'}
    (inv : PrefixInvariant VV profile ρ order') (pos : ∀ a, 0 < VV.hitScale ρ a)
    (stores : VV.StoresRecords) :
    ∃ M' : Layout VV.asThickness.padded 0 q, M'.Regular ∧
      M'.JacobianBound id M'.anchor (VV.asThickness.padded.hitScale ρ) powers.inverseJacobian ∧
      VV.asThickness.padded.chargesAtHits ρ ∧ VV.asThickness.padded.StoresRecords ∧
      VV.asThickness.padded.index = VV.index ∧
      U'.indexAt (D.padAfter U'.path.length) VV.asThickness.padded.earlier = U'.indexAt D VV.earlier ∧
      VV.asThickness.padded.atStart = VV.atStart ∧
      (∀ a, VV.asThickness.padded.hitScale ρ a = VV.hitScale ρ a) := by
  have regT : M.asThickness.Regular := M.asThickness_regular ok
  have q := VV.asThickness.padded_quietCopy
  have hitsB := q.hits strictMono_id regT.1
  obtain ⟨M', _, _, _, hanchor, hsquare, hdomain, houtput, regOf⟩ := q.layout hitsB M.asThickness regT
  have scale : ∀ j' c', VV.asThickness.padded.changes[j']? = some c' →
      VV.asThickness.padded.SelectedScalingAdmission j' c' := by
    intro j' c' h
    rcases (padChanges_quietly VV.asThickness.changes).new_place h with quiet | ⟨j, hj, _⟩
    · cases c' <;> first | trivial | (simp only [Change.SelectOrCut] at quiet)
    · have ns := VV.asThickness_noScaling j c' hj
      cases c' <;> first | trivial | exact False.elim ns
  have reg' := regOf (q.validChange VV.asThickness.padded_stages scale regT.2.2.1)
  have width : ∀ a, VV.asThickness.padded.hitScale ρ a = VV.asThickness.hitScale ρ (id a) := fun a =>
    congrArg ρ (congrFun (VV.asThickness.earlier.padAfter_indexAt le_rfl) a)
  have bT : M.asThickness.Bounds (VV.asThickness.hitScale ρ) order powers none := bounds
  have bM := M.asThickness.selected_member_bounds (Endpoint.selectedFields_self W') M' id strictMono_id
    hanchor hsquare hdomain houtput bT
  have e : VV.asThickness.padded.hitScale ρ = VV.asThickness.hitScale ρ ∘ id := funext width
  have jac : M'.JacobianBound id M'.anchor (VV.asThickness.padded.hitScale ρ) powers.inverseJacobian := by
    rw [e]
    exact bM.jacobianBound
  have chS : VV.chargesAtHits ρ := fun γ mem =>
    inv.moderate_at_hit (Eventually.of_forall fun a => (pos a).le) γ mem
  have chT : VV.asThickness.chargesAtHits ρ := by
    intro γ mem
    change γ ∈ Factors.inventory U'.F U'.instructions (VV.changes.map Change.asThickness) at mem
    rw [Change.asThickness_inventory] at mem
    exact chS γ mem
  exact ⟨M', reg', jac, q.charges (fun _ => rfl) HEq.rfl width chT, q.stores (VV.asThickness_stores stores),
    VV.asThickness.padded_index, VV.asThickness.earlier.padAfter_indexAt le_rfl, VV.asThickness.padded_atStart,
    width⟩

end Segment

#print axioms Segment.padded_lift

end Hilbert16.CleanRoom
