import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationRead
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MatchedSites
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RecordedGerms
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AnchoredChargeCompose
import Hilbert16.CleanRoom.Tools.ExtendedSuffixIntervals
import Hilbert16.CleanRoom.Tools.SelectedComparisonReceipts
/-! # The common structural data after restricting the product

The concluding selection and restriction of the real domain introduce
no structural coordinate change, equation, analytic argument or charged
monomial. Every earlier structural comparison retains exactly its
original finite limiting data. Source: `05-elimination.tex:408–435,495–526,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} (V : Segment X I E)
  {s : ℕ → ℕ} (hs : StrictMono s) {O : Set (Space E.n)} {F₀ : Set (Space E.k)}
  (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀)

private theorem cutInventory_empty {m k m' k' n' : ℕ} (F : FlagSignature m k)
    (hm : m'=m) (hk : k'=k) (U : Set (Space n')) (W : Set (Space k')) (ps : List Instruction) :
    Factors.inventory F ps ([.select,.narrow U W].map (Change.cast hm hk)) = [] := by
  subst m' k'
  rfl

/-- All the earlier equation, argument and generator data in a fixed
profile are unchanged by the selected final product. -/
theorem agrees_selected_product {D : PrefixData I} (calculus : Packages.FormulaPacketClosure source) (h : D.agrees V) :
    D.agrees (V.extend (E.readingSegment hs cut points)) := by
  let S := E.readingSegment hs cut points
  let G := V.extend S
  have shape : G.shape=V.shape := V.extend_shape_empty (S := S) rfl
  have quiet (a : ℕ) (p : Position source ((E.selectedCut hs cut points).endpoint.n+
      (E.selectedCut hs cut points).endpoint.k)) (mem : p ∈ S.interval a) :
      p.instruction.writesSlot=none ∧ ¬ p.instruction.solves := by
    obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp mem
    have lt := List.mem_range.mp (List.mem_filter.mp hj).1
    obtain ⟨c,hc⟩ : ∃ c,S.changes[j]?=some c := ⟨_,List.getElem?_eq_getElem lt⟩
    have member := List.mem_of_getElem? hc
    change c ∈ [Change.select,Change.narrow O F₀] at member
    apply S.no_stores_inside hc (fun i hi => ?_) p hp
    rcases List.mem_cons.mp member with rfl | other
    · simp [Change.instructions] at hi
      subst i
      exact ⟨rfl,by simp [Instruction.solves]⟩
    · obtain rfl := List.mem_singleton.mp other
      simp [Change.instructions] at hi
      subst i
      exact ⟨rfl,by simp [Instruction.solves]⟩
  have equations (a : ℕ) : S.equations a=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro g mem
    obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp mem
    rw [Position.equationTuple_none (quiet a p hp).2] at eq
    contradiction
  have sites (a : ℕ) : S.sites a=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t mem
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp mem
    have no : ¬ ∃ f : p.before.Expression, p.instruction = .absorb f := by
      rintro ⟨f,eq⟩
      have impossible := (quiet a p hp).1
      rw [eq] at impossible
      cases impossible
    rw [Position.sites,dif_neg no] at ht
    exact List.not_mem_nil ht
  refine (G.agrees_iff_of_sites (G.admitted_sites_of_calculus calculus) _).mpr ⟨shape.trans h.1,?_,?_,?_⟩
  · intro a
    rw [V.equations_extend S, h.2.1]
    simp [equations]
  · intro a
    rw [V.sites_extend S]
    simpa [sites] using h.2.2.1 a
  · intro γ mem
    change γ ∈ Factors.inventory I.F I.instructions G.changes at mem
    rw [V.extend_changes,Factors.inventory_append] at mem
    have empty : Factors.inventory I.F (I.instructions ++ V.changes.flatMap Change.instructions)
        (S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm)) = [] :=
      cutInventory_empty I.F V.sameFlag.symm V.sameFree.symm O F₀ _
    rw [empty,List.append_nil] at mem
    exact h.2.2.2.2 γ mem

#print axioms agrees_selected_product

end Hilbert16.CleanRoom.Segment
