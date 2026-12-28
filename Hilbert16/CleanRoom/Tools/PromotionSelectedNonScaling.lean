import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionSelectedChangeAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedLayoutAdmission
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.Retest.PrefixSupport
/-! # Selected layout admissions away from a scaling

Every non-scaling change is admitted on the literal selected
member by its retained numerical and actual input-map receipts.
The only additional comparison is the derivative-center witness
of a scaling. Source: `05-elimination.tex:295–332,733–766`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Change
variable {m k : ℕ}

def NotScaling : Change m k → Prop
  | .scaling .. => False
  | _ => True

end Change

namespace Segment

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E : Endpoint source} (C : Segment X J E)

theorem selectedScaling_of_nonScaling (i : ℕ) {c : Change J.m J.k} (h : c.NotScaling) :
    C.SelectedScalingAdmission i c := by
  cases c <;> simp [Change.NotScaling,SelectedScalingAdmission] at h ⊢

end Segment

namespace InductionCases.PromotionCall

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {J E : Endpoint origin.prepared} {C : Segment Q.Z J E}
  {Start : ∀ {U V : Endpoint origin.prepared}, Retention U V → Prop} (M : Q.PhysicalMemberReplay C Start)

private theorem notScaling_heq {m k m' k' : ℕ} (hm : m' = m) (hk : k' = k)
    {c : Change m k} {c' : Change m' k'} (eq : HEq c' c) (h : c.NotScaling) : c'.NotScaling := by
  subst m' k'
  rw [eq_of_heq eq]
  exact h

private theorem selected_counts {X Y : Endpoint origin.prepared} {s : ℕ → ℕ} (h : X.SelectedFields Y s) :
    Y.m = X.m ∧ Y.k = X.k := by
  obtain ⟨_,_,rfl,_,_,_⟩ := h
  exact ⟨rfl,rfl⟩

/-- A selected replay of a list without a scaling requires no
new derivative-center witness. -/
theorem PhysicalMemberReplay.selectedScaling_noScaling
    (h : ∀ (i : ℕ) (c : Change J.m J.k), C.changes[i]? = some c → c.NotScaling) :
    ∀ (j : ℕ) (c : Change M.lower.m M.lower.k), M.member.changes[j]? = some c → M.member.SelectedScalingAdmission j c := by
  have stage (j : ℕ) (hj : j ≤ (E.instructions.drop J.path.length).length) :
      ∃ s : ℕ → ℕ, StrictMono s ∧ (E.atStep (J.path.length+j)).SelectedFields (M.final.atStep (M.lower.path.length+j)) s := by
    obtain ⟨t,ht,selected,_⟩ := M.stages j hj
    exact ⟨t,ht,selected⟩
  intro j c read
  obtain ⟨old,oldRead,same,_⟩ := Segment.selected_change_receipt M.lowerFields M.changes stage j read
  obtain ⟨hm,hk⟩ := selected_counts (origin := origin) M.lowerFields
  exact M.member.selectedScaling_of_nonScaling j (c := c) (notScaling_heq (c := old) (c' := c) hm hk same (h j old oldRead))

end InductionCases.PromotionCall

#print axioms Segment.selectedScaling_of_nonScaling
#print axioms InductionCases.PromotionCall.PhysicalMemberReplay.selectedScaling_noScaling

end Hilbert16.CleanRoom
