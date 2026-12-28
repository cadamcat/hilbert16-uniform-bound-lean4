import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The original inputs within the active retained flag

The coarse member retains the completed active part of the list.
Its original node and free embeddings are therefore contained in
the incremental retained comparison of the new physical residual.
Source: `05-elimination.tex:636–673,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {I V G D J E : Endpoint origin.prepared}
  {B : Segment Q.Z I V} {v : ℕ → ℕ} {C : Segment Q.Z J E} {Start : ∀ {U V : Endpoint origin.prepared}, Retention U V → Prop} (M : Q.PhysicalMemberReplay C Start)

/-- The selected literal fields identify their flag frame. -/
theorem selected_frame_eq {X Y : Endpoint origin.prepared} {s : ℕ → ℕ} (h : X.SelectedFields Y s) : X.frame = Y.frame := by
  obtain ⟨_,_,rfl,_,_,_⟩ := h
  rfl

private theorem range_of_composition {a b c a' b' c' : ℕ} (ha : a = a') (hb : b = b') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin b ↪o Fin c} {f' : Fin a' ↪o Fin c'} {g' : Fin b' ↪o Fin c'}
    (inner : Fin a' ↪o Fin b') (left : HEq f f') (right : HEq g g')
    (comp : ∀ i, f' i = g' (inner i)) : range f ⊆ range g := by
  subst a' b' c'
  rw [eq_of_heq left,eq_of_heq right]
  rintro _ ⟨i,rfl⟩
  exact ⟨inner i,(comp i).symm⟩

/-- The total original embeddings are contained in the exact
incremental retained embeddings of the measured physical member. -/
theorem selected_retained_ranges (oldSec : SectionOf G D) (oldFields : I.SelectedFields D v)
    (p : Retention I J) (ret : Retention G M.ambient)
    (node : HEq ret.node p.node) (free : HEq ret.free p.free)
    (ambientNode : HEq M.retain.node C.retention.node) (ambientFree : HEq M.retain.free C.retention.free)
    {plan : List (PendingStep I.m I.k)} {s : ℕ → ℕ} {w : StageWidth J} {st : ℕ}
    (keeps : KeepsActive B plan p s w C st) :
    range M.retain.node ⊆ range ret.node ∧ range M.retain.free ⊆ range ret.free := by
  have center : M.center.ambient.frame = Q.Z.frame :=
    M.center.zeroSection.2.2.2.1.frame_eq.trans (selected_frame_eq (origin := origin) M.center.fields).symm
  have old : G.frame = I.frame := oldSec.2.2.2.1.frame_eq.trans (selected_frame_eq (origin := origin) oldFields).symm
  have new : M.ambient.frame = J.frame := M.zeroSection.2.2.2.1.frame_eq.trans (selected_frame_eq (origin := origin) M.lowerFields).symm
  constructor
  · exact range_of_composition (congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.1) center)
      (congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.1) old)
      (congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.1) new)
      B.retention.node ambientNode node keeps.2.1
  · exact range_of_composition (congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.2.1) center)
      (congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.2.1) old)
      (congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.2.1) new)
      B.retention.free ambientFree free keeps.2.2.1

#print axioms selected_frame_eq
#print axioms selected_retained_ranges

end Hilbert16.CleanRoom.InductionCases.PromotionCall
