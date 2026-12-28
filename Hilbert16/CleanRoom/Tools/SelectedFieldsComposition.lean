import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SelectionPosition
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
/-! # Exact composition of selected copies of the same fields -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U V W : Endpoint source} {s t : ℕ → ℕ}

/-- Independent reindexings of literal fields compose, together with
the fixed free embedding and the original root times. -/
theorem SelectedFields.trans (h : U.SelectedFields V s) (g : V.SelectedFields W t) :
    U.SelectedFields W (s ∘ t) := by
  obtain ⟨B',H',rfl,free,points,clock⟩ := h
  obtain ⟨B'',H'',rfl,free',points',clock'⟩ := g
  refine ⟨B'',H'',rfl,free'.trans free,?_,?_⟩
  · change B''.point = B'.point ∘ t at points'
    rw [points',points]
    rfl
  · rw [clock',clock]
    rfl

/-- A further selection of a common field list is a selection of its
intermediate copy, with exactly the same new points and root times. -/
theorem SelectedFields.cancel (h : U.SelectedFields V s) (g : U.SelectedFields W (s ∘ t)) :
    V.SelectedFields W t := by
  obtain ⟨B',H',rfl,free,points,clock⟩ := h
  obtain ⟨B'',H'',rfl,free',points',clock'⟩ := g
  refine ⟨B'',H'',rfl,free'.trans free.symm,?_,?_⟩
  · change B''.point = B'.point ∘ t
    rw [points',points]
    rfl
  · rw [clock',clock]
    rfl

/-- The actual selection instruction is a selected copy with all its
root times and field data unchanged. -/
theorem selectedFields_select (U : Endpoint source) (t : ℕ → ℕ) (ht : StrictMono t) :
    U.SelectedFields (U.history.subsequence t ht).endpoint t := by
  exact ⟨reindex U.anchors t ht,U.history.subsequence t ht,rfl,rfl,rfl,rfl⟩

/-- A sequence of selection instructions has a literal selected-field
receipt on its actual chronological clock. -/
theorem Earlier.select_only_receipt (h : U.Earlier V) (tail : List Instruction)
    (steps : V.instructions = U.instructions ++ tail) (all : ∀ i ∈ tail, i = .select) :
    U.SelectedFields V (U.indexAt V h) := by
  have length : V.path.length = U.path.length + tail.length := by
    simpa only [Endpoint.instructions,List.length_map,List.length_append] using congrArg List.length steps
  have read (j : ℕ) (hj : j < tail.length) : V.instructions[U.path.length+j]? = some .select := by
    rw [steps,List.getElem?_append_right (by simp [Endpoint.instructions])]
    rw [show U.path.length+j-U.instructions.length = j by simp [Endpoint.instructions]]
    rw [List.getElem?_eq_getElem hj,all _ (List.getElem_mem hj)]
  have keep (j : ℕ) (hj : j ≤ tail.length) : ∃ v, U.SelectedFields (V.atStep (U.path.length+j)) v := by
    induction j with
    | zero =>
      change ∃ v, U.SelectedFields (V.atStep U.path.length) v
      rw [h.atStep_length]
      exact ⟨id,U.anchors,U.history,rfl,rfl,rfl,rfl⟩
    | succ j ih =>
      obtain ⟨v,hv⟩ := ih (by omega)
      obtain ⟨s,hs,eq⟩ := V.each_selection _ _ (read j (by omega)) rfl
      have next := selectedFields_select (V.atStep (U.path.length+j)) s hs
      rw [eq] at next
      exact ⟨v ∘ s,hv.trans next⟩
  obtain ⟨v,hv⟩ := keep tail.length le_rfl
  rw [← length,V.atStep_length] at hv
  have clock : V.index = U.index ∘ v := by
    obtain ⟨_,_,_,_,_,clock⟩ := hv
    exact clock
  have eq : v = U.indexAt V h := by
    funext a
    apply U.history.strict.injective
    exact (congrFun clock a).symm.trans (congrFun h.index_eq a)
  rwa [← eq]

#print axioms SelectedFields.cancel
#print axioms Earlier.select_only_receipt
#print axioms SelectedFields.trans
#print axioms selectedFields_select

end Hilbert16.CleanRoom.Endpoint
