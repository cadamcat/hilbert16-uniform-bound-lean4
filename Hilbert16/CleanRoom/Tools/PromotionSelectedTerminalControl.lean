import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionChosenPhysicalMember
import Hilbert16.CleanRoom.Tools.PromotionSelectedInventory
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberLayout
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The selected lower member's terminal field and monomial bounds

The physical reference replays the same lower fields and actual
input maps. It retains the charged monomial inventory and the
field bound at the same selected hit points. Source:
`05-elimination.tex:264–281,636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E X' J' E' : Endpoint source} {C : Segment X J E} {D : Segment X' J' E'}

/-- The selected literal fields and actual hit map carry the
fixed inventory's original bounds to the selected hit clock. -/
theorem selected_inventory_control {u v : ℕ → ℕ} (start : J.SelectedFields J' u)
    (final : E.SelectedFields E' v) (hv : StrictMono v)
    (changes : HEq D.changes C.changes) (map : HEq D.atStart C.atStart)
    (named : Factors.named J.m J'.instructions = Factors.named J.m J.instructions)
    {profile : PrefixData J} {ρ : ℕ → ℝ} {order : ℕ} (controlled : PrefixInvariant C profile ρ order)
    (positive : ∀ᶠ a in atTop, 0 ≤ C.hitScale ρ a) :
    ∀ γ ∈ Factors.inventory J'.F J'.instructions D.changes,
      Factors.moderate γ (fun a => J'.field.scale (D.atStart (E'.anchors.point a))) (C.hitScale ρ ∘ v) := by
  obtain ⟨_,HJ,rfl,_,_,_⟩ := start
  obtain ⟨_,HE,rfl,_,points,_⟩ := final
  have list := eq_of_heq changes
  have input := eq_of_heq map
  intro γ mem
  change γ ∈ Factors.inventory J.F HJ.endpoint.instructions D.changes at mem
  rw [list,Factors.inventory_eq_of_named J.F named] at mem
  obtain ⟨p,hp⟩ := controlled.moderate_at_hit positive γ mem
  refine ⟨p,?_⟩
  filter_upwards [hv.tendsto_atTop.eventually hp] with a ha
  have point : D.atStart (HE.endpoint.anchors.point a) = C.atStart (E.anchors.point (v a)) := by
    rw [input]
    exact congrArg C.atStart (congrFun points a)
  have scale : HJ.endpoint.field.scale (D.atStart (HE.endpoint.anchors.point a)) =
      J.field.scale (C.atStart (E.anchors.point (v a))) := by
    rw [point]
    rfl
  dsimp only [Function.comp_apply] at ha ⊢
  rw [scale]
  exact ha

/-- The distinguished stored slot and its width are the same
functions on the selected entire real field, including its
arbitrary-order smallness bound. -/
theorem selected_output_control {s u v : ℕ → ℕ} (physical : X.SelectedFields X' s)
    (start : J.SelectedFields J' u) (final : E.SelectedFields E' v)
    (map : HEq D.atStart C.atStart) (names : HEq D.retention.slot C.retention.slot)
    {w : StageWidth J} {w' : StageWidth J'} (width : HEq w' w)
    (i : Fin (X.d+1)) (j : Fin (X'.d+1)) (index : i.val = j.val)
    (old : X.d ≤ E.d) (new : X'.d ≤ E'.d) (M : ℕ)
    (bound : ∀ x ∈ E.field.core.realDomain,
      0 < w.current J (C.atStart x) ∧ |(E.slots (C.outputSlot i old)).value x| ≤ (w.current J (C.atStart x))^M) :
    ∀ x ∈ E'.field.core.realDomain,
      0 < w'.current J' (D.atStart x) ∧ |(E'.slots (D.outputSlot j new)).value x| ≤ (w'.current J' (D.atStart x))^M := by
  obtain ⟨_,HX,rfl,_,_,_⟩ := physical
  obtain ⟨_,HJ,rfl,_,_,_⟩ := start
  obtain ⟨_,HE,rfl,_,_,_⟩ := final
  have input := eq_of_heq map
  have same := eq_of_heq width
  subst w'
  have slot : j = i := Fin.ext index.symm
  subst j
  have outputSlot : D.outputSlot i new = C.outputSlot i old := by
    apply Fin.ext
    change (D.retention.slot i).val = (C.retention.slot i).val
    rw [eq_of_heq names]
    rfl
  change ∀ x ∈ E.field.core.realDomain,
    0 < w.current J (D.atStart x) ∧ |(E.slots (D.outputSlot i new)).value x| ≤ (w.current J (D.atStart x))^M
  rw [input, outputSlot]
  exact bound

#print axioms selected_inventory_control
#print axioms selected_output_control

end Hilbert16.CleanRoom.Segment
