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
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedSectionAtRegime
import Hilbert16.CleanRoom.Tools.MarkedDropReplay
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The direct physical zero section on a completed lower clock -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U K I E U' : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The selected tail of a zero section changes no fields or input
coordinates. At a completed pulled-back regime the corresponding
physical parent therefore has an actual direct section with the
fields of the later lower start. -/
theorem section_through_selection_at_regime
    (sect : SectionOf U K) (pick : K.Earlier I) (tail : List Instruction)
    (steps : I.instructions = K.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    (earlier : I.Earlier E) (v : ℕ → ℕ)
    (y : ℕ → Space (U.n+U.k))
    (h : U.FieldsAt U' y (U.indexAt E ((sect.2.2.2.1.trans pick).trans earlier) ∘ v))
    (regime : RegimeAt I.field.core (I.inputAt E earlier ∘ E.anchors.point ∘ v))
    (common : ∀ a (j : Fin (U.n+U.k)), j.val ≠ K.n →
      y a j = U.inputAt E ((sect.2.2.2.1.trans pick).trans earlier) (E.anchors.point (v a)) j) :
    ∃ K' : Endpoint source, SectionOf U' K' ∧
      I.FieldsAt K' (I.inputAt E earlier ∘ E.anchors.point ∘ v) (I.indexAt E earlier ∘ v) := by
  have selected := pick.select_only_receipt tail steps only
  have identity := pick.select_only_input tail steps only
  obtain ⟨BI,HI,rfl,freeI,pointsI,clockI⟩ := selected
  obtain ⟨B',H',rfl,free,points,clock⟩ := h
  obtain ⟨W,readW⟩ := regime
  let step := sect.2.2.2.1
  let s := K.indexAt HI.endpoint pick ∘ (HI.endpoint.indexAt E earlier ∘ v)
  have time : H'.endpoint.index = K.index ∘ s := by
    rw [clock]
    funext a
    change U.index (U.indexAt E ((step.trans pick).trans earlier) (v a)) =
      K.index (K.indexAt HI.endpoint pick (HI.endpoint.indexAt E earlier (v a)))
    calc U.index (U.indexAt E ((step.trans pick).trans earlier) (v a)) = E.index (v a) :=
          (congrFun ((step.trans pick).trans earlier).index_eq (v a)).symm
      _ = HI.endpoint.index (HI.endpoint.indexAt E earlier (v a)) := congrFun earlier.index_eq (v a)
      _ = K.index (K.indexAt HI.endpoint pick (HI.endpoint.indexAt E earlier (v a))) :=
        congrFun pick.index_eq (HI.endpoint.indexAt E earlier (v a))
  have same (a : ℕ) (j : Fin (U.n+U.k)) (ne : j.val ≠ K.n) :
      B'.point a j = U.inputAt K step (W.point a) j := by
    rw [points,common a j ne,Endpoint.inputAt_trans (step.trans pick) earlier,
      Endpoint.inputAt_trans step pick,Function.comp_apply,Function.comp_apply,eq_of_heq identity, id_eq,readW]
    rfl
  obtain ⟨K',sec,fields⟩ := (step.section_at_regime sect.2.2.2.2) step B' H' W s free time same
  obtain ⟨BK,HK,rfl,freeK,pointsK,clockK⟩ := fields
  refine ⟨HK.endpoint,sec,⟨BK,HK,rfl,freeK.trans freeI.symm,pointsK.trans readW,?_⟩⟩
  rw [clockK,clockI]
  rfl

#print axioms section_through_selection_at_regime

end Hilbert16.CleanRoom.Endpoint
