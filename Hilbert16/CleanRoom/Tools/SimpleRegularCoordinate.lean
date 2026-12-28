import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionSolve
import Hilbert16.CleanRoom.Tools.SimpleRegularPrepare
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact coordinate replacement by the normalized scalar

The passive values are the actual scalar at the selected input.
After solving its regular equation, the scalar is the last ordinary
coordinate everywhere in the resulting room.
Source: `05-elimination.tex:710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T Tag : Type} {m n k M K l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {G : FlagSignature M K}
  {c : Space l} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + 1) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem regular_coordinate_at_values (H : StageHistory source Y B)
    (calculus : Packages.FormulaPacketClosure source)
    (f : PacketFormula (d + 1) (l + 1) M K)
    (adm : Stage.wellFormed Y B f) (ok : (H.packet f).isSome)
    (pos : ((H.packet f).get ok).Positive) (can : Stage.canStore Y B f ok)
    (g : Space (l + 1) → ℝ) (an : AnalyticAt ℝ g (Fin.append c u))
    (coeff : ∀ sign, (((H.packet f).get ok).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (zero : g (Fin.append c u) = 0)
    (regular : fderiv ℝ (fun x : Space 1 => g (Fin.append c x)) u (fun _ => 1) ≠ 0)
    (lim : Tendsto (H.value f ∘ B.point) atTop (𝓝 0)) :
    ∃ (Tag' : Type) (Y' : Fin (d + 2 + 1) → RealPacketField Tag' G (l + 1)
        (Fin.append c (0 : Space 1)))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (C : Segment H.endpoint H.endpoint H'.endpoint),
      C.Plain ∧ C.Hits ∧ C.changes = [.regular c u 0 f] ∧
      ∀ x ∈ H'.endpoint.field.core.realDomain,
        H.value f (C.atStart x) = x (Fin.castAdd K (Fin.last l)) := by
  obtain ⟨Z,D,U,h,steps,kept,reg,zeros,equation,fresh⟩ :=
    H.prepare_regular_at_values calculus f adm ok pos can g an coeff zero regular lim
  let idx : Fin 1 → Fin (d+2+1) := fun _ => Fin.last (d+2)
  obtain ⟨sol,s,hs,along,hit⟩ := U.exact_regular_system calculus idx reg (fun a _ => zeros a)
  obtain ⟨N,tail⟩ := eventually_atTop.mp (hs.tendsto_atTop.eventually kept)
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ hab => Nat.add_lt_add_right hab _
  let v := s ∘ t
  have hv := hs.comp ht
  have along' : RegimeAt (((Stage.solveWithRaws Z D idx U.ready reg).get sol).scalar 0).core
      (fun a => eraseGraphState (D.point (v a))) := by
    refine ⟨reindex along.choose t ht, ?_⟩
    funext a
    change along.choose.point (t a) = _
    rw [along.choose_spec]
    rfl
  let W := U.implicit idx reg sol v hv along'
  let h₀ := U.implicit_earlier idx reg sol s hs along
  let h₁ := U.implicit_earlier idx reg sol v hv along'
  let J := (Stage.solveWithRaws Z D idx U.ready reg).get sol
  have exact_solve (a : ℕ) : U.endpoint.inputAt W.endpoint h₁ (W.endpoint.anchors.point a) = D.point (v a) := by
    have old := hit (t a)
    rw [U.implicit_inputAt idx reg sol s hs along h₀, U.implicit_anchors idx reg sol s hs along] at old
    rw [U.implicit_inputAt idx reg sol v hv along' h₁, U.implicit_anchors idx reg sol v hv along']
    exact old
  have expands : H.endpoint.instructions ++ (Change.regular (m := M) (k := K) c u 0 f).instructions = W.endpoint.instructions := by
    conv_rhs => erw [U.implicit_instructions idx reg sol v hv along', steps]
    simp [Replacement.regular,Replacement.withFresh,idx,List.append_assoc,Change.instructions]
  let C := Segment.single (h.trans h₁) rfl rfl (.regular c u 0 f) expands
  have plain : C.Plain := ⟨rfl,rfl⟩
  refine ⟨_,_,_,W,C,plain,plain.hits ?_,rfl,?_⟩
  · intro a
    rw [plain.input, plain.index]
    change H.endpoint.inputAt W.endpoint (h.trans h₁) (W.endpoint.anchors.point a) = _
    rw [Endpoint.inputAt_trans h h₁, Endpoint.indexAt_trans h h₁,
      Function.comp_apply, Function.comp_apply, exact_solve,
      U.implicit_indexAt idx reg sol v hv along' h₁]
    exact tail (t a) (Nat.le_add_left _ _)
  · intro x hx
    have read : U.endpoint.inputAt W.endpoint h₁ x = J.input x := by
      rw [U.implicit_inputAt idx reg sol v hv along' h₁]
    have hz : J.input x ∈ U.endpoint.field.core.realDomain := (J.actual 0 hx).1
    have z : (Z (Fin.last (d+2))).value (J.input x) = 0 := J.equations_zero hx 0
    have eq := equation (J.input x) hz
    rw [z] at eq
    have same := (sub_eq_zero.mp eq.symm).symm
    change H.value f (H.endpoint.inputAt W.endpoint (h.trans h₁) x) = _
    rw [Endpoint.inputAt_trans h h₁, Function.comp_apply, read, same]
    show Stage.Solution.input J x (Fin.castAdd K (Fin.castAdd 1 (Fin.last l))) = _
    simp only [Stage.Solution.input, realOrdinaryGraphInput, Fin.append_left, packetOrdinaryInput]

#print axioms regular_coordinate_at_values

end Hilbert16.CleanRoom.StageHistory
