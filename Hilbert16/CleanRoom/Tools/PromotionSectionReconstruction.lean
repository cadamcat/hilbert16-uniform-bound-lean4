import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # Reconstruct the physical point from the selected lower copy

An actual restricted chart and its selected copy identify every
independent coordinate of their corresponding ambient parents
except the common last ordinary coordinate. Restoring that
coordinate gives exactly the prescribed physical reference.
Source: `05-elimination.tex:233–245,383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionOf
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U K I G D : Endpoint source}

private theorem anchor_slot (sec : SectionOf U K) (a : ℕ) (j : Fin (K.n+K.k)) :
    U.anchors.point a (sec.inclusion j) = K.anchors.point a j := by
  have pos : ((sec.inclusion j).val < K.n ∧ j.val = (sec.inclusion j).val) ∨
      (K.n < (sec.inclusion j).val ∧ j.val+1 = (sec.inclusion j).val) := by
    rw [sec.inclusion_val]
    split <;> omega
  have read := Endpoint.restrict_anchors sec.2.2.2.1 sec.2.2.2.2 a _ _ pos
  rwa [sec.index_id] at read

set_option backward.isDefEq.respectTransparency false in
/-- The selected literal fields and their immediate sections read
the same physical point after restoring the specified transverse
value. All ordinary and free coordinates are identified exactly. -/
theorem reference_point_of_selected_section (old : SectionOf U K)
    (new : SectionOf G D) (same : U.SameCalculatedFields G)
    (pick : K.Earlier I) (tail : List Instruction)
    (steps : I.instructions = K.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    {v : ℕ → ℕ} (fields : I.SelectedFields D v)
    {w : ℕ → ℝ} (transverse : ∀ a, G.anchors.point a new.transverseIndex = w a) :
    ∀ a, HEq (G.anchors.point a)
      (Function.update (U.anchors.point (U.indexAt I (old.2.2.2.1.trans pick) (v a))) old.transverseIndex (w a)) := by
  have sel := (pick.select_only_receipt tail steps only).trans fields
  obtain ⟨BG,HG,rfl⟩ := same
  obtain ⟨BD,HD,rfl,_,points,_⟩ := sel
  intro a
  apply heq_of_eq
  funext i
  have trans : new.transverseIndex = old.transverseIndex := Fin.ext rfl
  rcases old.cases_index i with rfl | ⟨j,rfl⟩
  · rw [Function.update_self,← trans]
    exact transverse a
  · have includeEq : new.inclusion j = old.inclusion j := by
      apply Fin.ext
      rw [new.inclusion_val,old.inclusion_val]
      rfl
    rw [Function.update_of_ne (old.ne_transverse j),← includeEq]
    rw [anchor_slot new]
    change BD.point a j = U.anchors.point (U.indexAt I (old.2.2.2.1.trans pick) (v a)) (new.inclusion j)
    rw [points,includeEq]
    change K.anchors.point (K.indexAt I pick (v a)) j = _
    calc
      _ = U.anchors.point (K.indexAt I pick (v a)) (old.inclusion j) :=
        (anchor_slot old (K.indexAt I pick (v a)) j).symm
      _ = _ := by
        rw [Endpoint.indexAt_trans old.2.2.2.1 pick,old.index_id]
        rfl

#print axioms reference_point_of_selected_section

end Hilbert16.CleanRoom.SectionOf
