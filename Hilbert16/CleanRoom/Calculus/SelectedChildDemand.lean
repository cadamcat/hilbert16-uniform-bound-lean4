import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PaidAdjacentGap
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The finite demand for positive next children at every zero prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Pay all positive next children that can occur at a unit cutoff.
Local left-finiteness makes this one finite list before choosing
the side weight or an evaluated family.
Source: `04-calculus.tex:34–77,288–304,569–586`. -/
def zeroPrefixChildDemand (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    PacketRequest m n k b := by
  classical
  exact { R with
    labels := R.labels ∪ (Finset.univ : Finset (Bool × Fin m)).biUnion fun p =>
      ((C.tree.children_left_finite p.1 p.2 0 2).toFinset.filter (0 < ·)).image
        (fun a => (p.1, PacketLabel.child p.2 0 a)) }

theorem zeroPrefixChildDemand_refines (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    R.Refines (zeroPrefixChildDemand C R) := by
  classical
  exact ⟨Finset.subset_union_left, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩

/-- This finite label request pays every positive exponent in an actual
unit zero-prefix cutoff of the working request. Source: `04-calculus.tex:299–304`. -/
theorem zeroPrefixChildDemand_pays {R Q : PacketRequest m n k b}
    (plan : PlannedPacketRequest C Q) (sign : Bool) (j : Fin m)
    (ht : (⟨sign, j, 0, 1⟩ : TransitionRequest m) ∈ plan.working.transitions)
    (a : ℝ) (included : a ∈ (plan.truncation ⟨sign, j, 0, 1⟩ ht).terms) (positive : 0 < a) :
    (sign, PacketLabel.child j 0 a) ∈ (zeroPrefixChildDemand C R).labels := by
  classical
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨(sign, j), Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
  have child := ((plan.truncation ⟨sign, j, 0, 1⟩ ht).exact_terms a).mp included |>.1
  have cutoff := plan.truncation_terms ⟨sign, j, 0, 1⟩ ht a included
  have small : a < 2 := by
    change a < max (0 : ℝ) 1 + 1 at cutoff
    norm_num at cutoff
    exact cutoff
  exact ⟨a, Finset.mem_filter.mpr
    ⟨(C.tree.children_left_finite sign j 0 2).mem_toFinset.mpr ⟨child, small.le⟩, positive⟩, rfl⟩

/-- The selected continuation stays ready after adjoining the finite
child labels and increasing the side by the old request's actual
growth constant. Other working controls are retained.
Source: `04-calculus.tex:46–77,299–304,569–586`. -/
theorem prepareSelectedChildGrowth (V : RoomComplexPathSupply C D)
    {demand initial : PacketRequest m n k b} (ready : V.ready demand initial) (precision : ℝ) :
    let L := zeroPrefixChildDemand C initial
    let K := max 0 (D.uniform_forward_anchors.growthBound L)
    let prepared := L.raiseSideWeight (2 * (K + 1) / precision)
    V.ready demand prepared ∧ L.GrowthExtension prepared ∧
      0 ≤ K ∧ D.uniform_forward_anchors.growthBound L ≤ K ∧
      2 * (K + 1) / precision ≤ (D.plan prepared).working.minimumSideWeight := by
  let L := zeroPrefixChildDemand C initial
  let K := max 0 (D.uniform_forward_anchors.growthBound L)
  let prepared := L.raiseSideWeight (2 * (K + 1) / precision)
  have extend : L.GrowthExtension prepared := PacketRequest.growthExtension_raiseSideWeight _ _
  have enlarged := (zeroPrefixChildDemand_refines C initial).trans extend.refines
  have admitted : V.ready demand prepared :=
    V.ready_enlarge demand initial prepared ready enlarged rfl (fun _ h => h) le_rfl le_rfl
  exact ⟨admitted, extend, le_max_left _ _, le_max_right _ _,
    (le_max_right _ _).trans (D.plan prepared).refines.2.2.2.2.1⟩

#print axioms zeroPrefixChildDemand_pays
#print axioms prepareSelectedChildGrowth

end Hilbert16.CleanRoom
