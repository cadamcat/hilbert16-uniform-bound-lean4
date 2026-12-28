import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.OrdinaryVariation
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.ComposedRoom
import Hilbert16.CleanRoom.Tools.MarkedDropReplay
import Hilbert16.CleanRoom.Tools.PlainLayoutReading
import Hilbert16.CleanRoom.Tools.PlainPrefixVisible
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
import Hilbert16.CleanRoom.Tools.SelectedCenterAnchors
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.VisibleComposedSegment
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Plain selections as a visible prefix

A plain segment of selections reads the anchors of its start along its own
clock and keeps every input. Its ordinary square is the identity, it has no
charges and no cut, so it is a visible prefix of every scalar whose samples at
its hits are eventually nonzero and tend to zero.
Source: `04-calculus.tex:223–241`, `05-elimination.tex:59–98,233–261,627–635`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

private theorem inventory_selects {m' k' : ℕ} (F' : FlagSignature m' k') :
    ∀ (ps : List Instruction) (cs : List (Change m' k')), (∀ c ∈ cs, c = .select) →
      Factors.inventory F' ps cs = []
  | _, [], _ => rfl
  | ps, c :: cs, h => by
    obtain rfl := h c (by simp)
    show Factors.inventory F' (ps ++ [.select]) cs = []
    exact inventory_selects F' _ cs (fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- A plain segment of selections reads the anchors of its start along its own
clock. Source: `05-elimination.tex:59–98`. -/
theorem selections_hits {J Z : Endpoint source} (B : Segment J J Z) (plain : B.Plain)
    (selects : ∀ c ∈ B.changes, c = .select) : B.Hits := by
  let tail := B.changes.flatMap Change.instructions
  have steps : Z.instructions = J.instructions ++ tail := B.expands.symm
  have only : ∀ q ∈ tail, q = .select := by
    intro q hq
    obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
    obtain rfl := selects c hc
    simpa [Change.instructions] using hq
  exact plain.hits fun a => by
    unfold Segment.input Segment.atStart Segment.index
    rw [plain.1, plain.2, Retention.identity_project]
    exact B.earlier.select_only_anchors tail steps only a

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A plain segment of selections is a visible prefix of every scalar whose
samples at its hits are eventually nonzero and tend to zero.
Source: `04-calculus.tex:223–241`, `05-elimination.tex:59–98,233–261,627–635`. -/
theorem selections_visible (calculus : Packages.FormulaPacketClosure source)
    {J Z : Endpoint source} (B : Segment J J Z) (plain : B.Plain)
    (selects : ∀ c ∈ B.changes, c = .select) (i : Fin (J.d+1))
    (positive : ∀ᶠ a in atTop, J.samples i (B.index a) ≠ 0)
    (small : Tendsto (fun a => J.samples i (B.index a)) atTop (𝓝 0)) :
    ∃ dim : Z.n = J.n, B.VisiblePrefix i (B.plain_layout plain dim) := by
  let tail := B.changes.flatMap Change.instructions
  have steps : Z.instructions = J.instructions ++ tail := B.expands.symm
  have only : ∀ q ∈ tail, q = .select := by
    intro q hq
    obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
    obtain rfl := selects c hc
    simpa [Change.instructions] using hq
  obtain ⟨B',H,eq,_,_,_⟩ := B.earlier.select_only_receipt tail steps only
  subst eq
  refine ⟨rfl, ?_⟩
  let L := B.plain_layout plain rfl
  let ρ : ℕ → ℝ := fun a => min 1 |J.samples i (B.clock a)|
  have inputId : J.inputAt H.endpoint B.earlier = id :=
    eq_of_heq (B.earlier.select_only_input tail steps only)
  have hits : B.Hits := plain.hits fun a => by
    unfold Segment.input Segment.atStart Segment.index
    rw [plain.1, plain.2, Retention.identity_project]
    exact B.earlier.select_only_anchors tail steps only a
  have square : ∀ a, L.square a = id := by
    intro a
    funext x j
    rw [B.plain_layout_square plain rfl a x, B.plain_layout_assemble plain rfl hits a x]
    unfold Segment.input Segment.atStart
    rw [plain.1, Retention.identity_project, inputId]
    show Fin.append (fun j => x (Fin.cast rfl j)) (H.endpoint.field.freeInput (H.endpoint.anchors.point a))
      (Fin.castAdd J.k j) = x j
    exact Fin.append_left _ _ j
  have deriv : ∀ a, fderiv ℝ (L.square a) (L.anchor a) = ContinuousLinearMap.id ℝ _ := by
    intro a
    rw [square a]
    exact fderiv_id
  have jac0 : ∀ a, (fderiv ℝ (L.square a) (L.anchor a)).IsInvertible ∧
      ‖(fderiv ℝ (L.square a) (L.anchor a)).inverse‖ ≤ 1 := by
    intro a
    rw [deriv a, ContinuousLinearMap.inverse_id]
    exact ⟨⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩, ContinuousLinearMap.norm_id_le⟩
  have full : B.noRestriction := fun l hl => by
    have h := selects _ hl
    cases h
  have regular : L.Regular := by
    refine ⟨hits, full, fun j c read => ?_, ?_, Eventually.of_forall fun a => (jac0 a).1⟩
    · apply B.validChange_of_structural j c
      obtain rfl := selects c (List.mem_of_getElem? read)
      trivial
    · symm
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      obtain rfl := selects c hc
      simp
  have units : ∀ᶠ a in atTop, 0 < B.hitScale ρ a ∧ B.hitScale ρ a ≤ 1 := by
    filter_upwards [positive] with a ha
    change 0 < min 1 |J.samples i (B.index a)| ∧ min 1 |J.samples i (B.index a)| ≤ 1
    exact ⟨lt_min one_pos (abs_pos.mpr ha), min_le_left _ _⟩
  have decay : Tendsto (B.hitScale ρ) atTop (𝓝 0) := by
    have vanish := small
    have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    change Tendsto (fun a => min 1 |J.samples i (B.index a)|) atTop (𝓝 0)
    simpa only [Function.comp_apply, abs_zero, min_eq_right (by norm_num : (0:ℝ) ≤ 1)] using
      one.min vanish.abs
  have track : Tracks H.endpoint.anchors.point H.endpoint.b H.endpoint.anchors.point id :=
    Tracks.self tendsto_id H.endpoint.anchors.ordinary_converges
  have ordinaryRoom := H.endpoint.ordinary_room_at track
    (Eventually.of_forall H.endpoint.anchors.admissible) (units.mono fun _ h => ⟨h.1.le, h.2⟩)
  have uncut : ∀ q ∈ H.endpoint.instructions.drop J.instructions.length, q.noCut := by
    intro q hq
    rw [steps, List.drop_left] at hq
    rw [only q hq]
    trivial
  have keeps := B.keepsRoom_of_plain_uncut plain uncut ρ
  obtain ⟨pw, pwpos, room⟩ := terminal_room_of_keeps B hits ordinaryRoom units keeps
  have jac : L.JacobianBound id L.anchor (B.hitScale ρ) 0 :=
    ⟨1, one_pos, Eventually.of_forall fun a =>
      ⟨(jac0 a).1, by rw [pow_zero, inv_one, mul_one]; exact (jac0 a).2⟩⟩
  have charges : B.chargesAtHits ρ := by
    intro γ mem
    rw [inventory_selects J.F J.instructions B.changes selects] at mem
    exact absurd mem (by simp)
  refine ⟨regular, ?_, ?_, ?_, keeps, ?_⟩
  · exact L.controlled_of_plain_terminal_room regular plain calculus ρ pw 0 pwpos decay units charges room jac
  · rw [plain.1, plain.2]
    exact .unchanged J
  · rw [plain.1]
    exact Retention.identity_noQuietStores J
  · intro j fresh
    rw [plain.1] at fresh
    exact (fresh (Retention.identity_position_mem J _)).elim

#print axioms selections_hits
#print axioms selections_visible

end Hilbert16.CleanRoom.InductionCases
