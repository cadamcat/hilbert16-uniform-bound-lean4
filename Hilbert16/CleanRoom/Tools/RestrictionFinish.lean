import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.RestrictionCentered
import Hilbert16.CleanRoom.Tools.RestrictionPrepare
import Hilbert16.CleanRoom.Tools.RestrictionSolve
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact regular replacement and restriction of the selected zeros -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m n k M K l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {G : FlagSignature M K}
  {c : Space l} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + 1) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem regular_zero_section (H : StageHistory source Y B)
    (calculus : Packages.FormulaPacketClosure source)
    (f : PacketFormula (d + 1) (l + 1) M K)
    (adm : Stage.wellFormed Y B f) (ok : (H.packet f).isSome)
    (pos : ((H.packet f).get ok).Positive) (can : Stage.canStore Y B f ok)
    (g : Space (l + 1) → ℝ) (an : AnalyticAt ℝ g (Fin.append c u))
    (coeff : ∀ sign, (((H.packet f).get ok).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (zero : g (Fin.append c u) = 0)
    (regular : fderiv ℝ (fun x : Space 1 => g (Fin.append c x)) u (fun _ => 1) ≠ 0)
    (vanish : ∀ a, H.value f (B.point a) = 0) :
    ∃ (Z : Endpoint source) (C : Segment H.endpoint H.endpoint Z),
      C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧ Z.n = l ∧
      (H.endpoint.history.chain.cutsKeepSlices → Z.history.chain.cutsKeepSlices) := by
  obtain ⟨Y₁,B₁,H₁,h₁,steps,kept,reg,hit,fresh⟩ :=
    H.prepare_regular_zero calculus f adm ok pos can g an coeff zero regular vanish
  let idx : Fin 1 → Fin (d+2+1) := fun _ => Fin.last (d+2)
  obtain ⟨good,s,strict,along,exactHit⟩ := H₁.exact_regular_system calculus idx reg (fun a _ => hit a)
  let W := H₁.implicit idx reg good s strict along
  let h₂ := H₁.implicit_earlier idx reg good s strict along
  have kept₂ : H₁.endpoint.AnchorsKept W.endpoint h₂ := by
    have clockW : H₁.endpoint.indexAt W.endpoint h₂ = s :=
      H₁.implicit_indexAt idx reg good s strict along h₂
    refine Eventually.of_forall fun a => ?_
    rw [clockW]
    exact exactHit a
  obtain ⟨N,tail⟩ := eventually_atTop.mp (kept.trans kept₂)
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ hab => Nat.add_lt_add_right hab _
  let W' := W.subsequence t ht
  let h₃ := W.subsequence_earlier t ht
  have read := Endpoint.at_last_step (E := W'.endpoint) (D := W.endpoint)
    (i := .select) (f := id) (s := t) rfl
  have input₃ : W.endpoint.inputAt W'.endpoint h₃ = id := read.choose_spec.1
  have index₃ : W.endpoint.indexAt W'.endpoint h₃ = t := read.choose_spec.2
  let C : Segment H.endpoint H.endpoint W'.endpoint :=
    { retention := Retention.identity H.endpoint
      clock := id
      initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩
      earlier := (h₁.trans h₂).trans h₃
      sameFlag := rfl
      sameFree := rfl
      changes := [.regular c u 0 f, .select]
      expands := by
        have solved : W.endpoint.instructions = H₁.endpoint.instructions ++ [.solve _ _ idx] :=
          H₁.implicit_instructions idx reg good s strict along
        have selected : W'.endpoint.instructions = W.endpoint.instructions ++ [.select] :=
          W.subsequence_instructions t ht
        rw [selected, solved, steps]
        simp [Change.instructions, Replacement.regular, Replacement.withFresh, idx, List.append_assoc]
        exact ⟨rfl,rfl,rfl⟩ }
  have cp : C.Plain := ⟨rfl,rfl⟩
  have ch : C.Hits := by
    apply cp.hits
    intro a
    rw [cp.input, cp.index]
    change H.endpoint.inputAt W'.endpoint ((h₁.trans h₂).trans h₃) (W'.endpoint.anchors.point a) =
      B.point (H.endpoint.indexAt W'.endpoint ((h₁.trans h₂).trans h₃) a)
    rw [Endpoint.inputAt_trans (h₁.trans h₂) h₃, Endpoint.indexAt_trans (h₁.trans h₂) h₃, input₃, index₃,
      Function.comp_apply, Function.comp_apply, id_eq]
    exact tail (t a) (Nat.le_add_left _ _)
  have lastZero (a : ℕ) : W'.endpoint.anchors.point a (Fin.castAdd K (Fin.last l)) = 0 := by
    change W.endpoint.anchors.point (t a) (Fin.castAdd K (Fin.last l)) = 0
    have anchorsW : W.endpoint.anchors.point = _ := H₁.implicit_anchors idx reg good s strict along
    rw [anchorsW]
    simp only [eraseGraphState, Fin.append_left]
    change B₁.point (s (t a)) (Fin.castAdd K (Replacement.fresh l)) = 0
    exact fresh _
  obtain ⟨Z,S,sp,sh,struct,dim,keeps⟩ := W'.exact_centered_section calculus lastZero
  have uncut := C.uncut_of_changes (by
    intro q hq
    change q ∈ [Change.regular c u 0 f, Change.select] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> intro bad <;> cases bad)
  refine ⟨Z,C.extend S,cp,ch.extend sh sp,?_,dim,fun before => keeps (C.earlier.cutsKeepSlices_uncut before uncut)⟩
  intro v hv
  rcases List.mem_append.mp hv with prior | later
  · change v ∈ [Change.regular c u 0 f, Change.select] at prior
    simp only [List.mem_cons, List.not_mem_nil, or_false] at prior
    rcases prior with rfl | rfl <;> trivial
  · obtain ⟨v',hv',rfl⟩ := List.mem_map.mp later
    exact (struct v' hv').cast _ _

#print axioms regular_zero_section

end Hilbert16.CleanRoom.StageHistory
