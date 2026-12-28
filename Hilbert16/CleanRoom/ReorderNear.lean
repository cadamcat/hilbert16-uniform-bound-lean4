import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenFree
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryPullback
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.ReorderStep
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Comparisons through the reorder of the fresh input

An affine change reads the inputs through a fixed affine map, so every
coordinate of its input map grows with no loss. Comparisons, rooms and
slots of a chart pass to the chart after the move along its anchors.
A restriction to the zero section starts and ends at the base zero.
Source: `05-elimination.tex:254–262,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section growth

variable {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}

/-- A constant plus a continuous linear functional grows with no loss. -/
theorem GrowDIn.const_add_clm {order : ℕ} (v : ℝ) (L : Space N →L[ℝ] ℝ) :
    GrowDIn a ρ power slice order 0 (fun _ x => v + L x) := by
  obtain ⟨c, K, hc, hK, ev⟩ := GrowDIn.of_clm (a := a) (ρ := ρ) (power := power)
    (slice := slice) (order := order) L
  refine ⟨c, K, hc, hK, ev.mono fun i hi x hx => ?_⟩
  obtain ⟨_, d⟩ := hi x hx
  refine ⟨contDiffAt_const.add L.contDiff.contDiffAt, fun j hj1 hj => ?_⟩
  have e := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (f := fun _ : Space N => v)
    (g := fun y => L y) (x := x) contDiffAt_const L.contDiff.contDiffAt
  rw [iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, zero_add] at e
  change ‖iteratedFDeriv ℝ j ((fun _ : Space N => v) + fun y => L y) x‖ * ρ i ^ 0 ≤ K
  rw [e]
  exact d j hj1 hj

/-- Every coordinate of an affine input map grows with no loss. -/
theorem GrowDIn.affine_coord {n k : ℕ} {a : ℕ → Space (n + k)} {slice : ℕ → Set (Space (n + k))}
    {order : ℕ} (b c : Space n) (L : Space n ≃L[ℝ] Space n) (l : Fin (n + k)) :
    GrowDIn a ρ power slice order 0 (fun _ x => affinePacketInput k b c L x l) := by
  have e : (fun (_ : ℕ) (x : Space (n + k)) => affinePacketInput k b c L x l) =
      fun _ x => (Fin.append (b - L c) (0 : Space k) : Space (n + k)) l +
        ((ContinuousLinearMap.proj l).comp (ordinaryBlockLinear k L.toContinuousLinearMap)) x :=
    rfl
  rw [e]
  exact GrowDIn.const_add_clm _ _

end growth

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- If the last instruction of a chain restricts to the zero section,
both charts of its last step have the base zero. -/
theorem StageChain.restrict_base {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k}
    {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) (a : ℕ) :
    ∀ (ps : List (Position source (n + k))) (p : Position source (n + k)),
      H.path = ps ++ [p] → p.instruction = .restrict a →
      HEq p.before.b (0 : Space (a + 1)) ∧ HEq b (0 : Space a) := by
  induction H with
  | start _ _ =>
    intro ps p h
    simp [StageChain.path] at h
  | absorb H r f _ ok _ can _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | move H M ok points _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases M with
    | affine => cases hi
    | passive => cases hi
    | «section» n' =>
      cases hi
      exact ⟨HEq.rfl, HEq.rfl⟩
  | implicit H idx r reg ok s _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | adjust H _ _ _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | narrow H U W _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | subsequence H s _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi

/-- Across a final restriction to the zero section both charts have the
base zero. -/
theorem Endpoint.restrict_base {I J : Endpoint source} (h : I.Earlier J) {a : ℕ}
    (instr : J.instructions = I.instructions ++ [.restrict a]) :
    HEq I.b (0 : Space (a + 1)) ∧ HEq J.b (0 : Space a) := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · have len := congrArg List.length instr
    simp at len
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have ord := J.ordered i p hi
    have len := congrArg List.length instr
    simp only [Endpoint.instructions, List.length_map, List.length_append,
      List.length_singleton] at len
    have hlt : i < J.path.length := by omega
    have hp' : J.path[i] = p := (List.getElem?_eq_some_iff.mp hi).2
    have hd : J.path.drop i = [p] := by
      rw [List.drop_eq_getElem_cons hlt, hp', List.drop_eq_nil_of_le (by omega)]
    have last : J.path = J.path.take i ++ [p] := by
      rw [← hd, List.take_append_drop]
    have hinst : p.instruction = .restrict a := by
      have e : J.instructions[i]? = some p.instruction := by
        simp only [Endpoint.instructions, List.getElem?_map, hi, Option.map_some]
      rw [instr, List.getElem?_append_right
        (by simp only [Endpoint.instructions, List.length_map]; omega)] at e
      simp only [Endpoint.instructions, List.length_map, ord, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at e
      exact e.symm
    exact J.history.chain.restrict_base a _ p last hinst

namespace StageHistory

variable {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n} {u : Space 1}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- The reorder of the fresh input carries the rooms and the comparisons
about the anchors to the chart after the move, read through its affine
input map. Source: `05-elimination.tex:254–262,319–332`. -/
theorem reorder_near (calculus : Packages.FormulaPacketClosure source) :
    ∃ (Y' : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.cons (u 0) b : Space (n + 1)))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (S : Segment H.endpoint H.endpoint H'.endpoint),
      S.retention = Retention.identity H.endpoint ∧ S.Plain ∧
      S.changes = [.affine (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n)] ∧
      H.endpoint.indexAt H'.endpoint S.earlier = id ∧
      H.endpoint.inputAt H'.endpoint S.earlier =
        affinePacketInput K (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n) ∧
      H.endpoint.AnchorsKept H'.endpoint S.earlier ∧
      (∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        RoomIn B'.point ρ pw (frozenSlice free B'.point) (Y' 0).core.realDomain) ∧
      ∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw order accuracy : ℕ)
        (f g : Space ((n + 1) + K) → ℝ), 1 ≤ order →
        (∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) →
        NearIn B.point ρ pw (frozenSlice free B.point) order accuracy (fun _ => f) (fun _ => g) →
        NearIn B'.point ρ pw (frozenSlice free B'.point) order accuracy
          (fun _ x => f (H.endpoint.inputAt H'.endpoint S.earlier x))
          (fun _ x => g (H.endpoint.inputAt H'.endpoint S.earlier x)) := by
  obtain ⟨ok, points⟩ := H.affine_step (calculus.1 H.endpoint).2.1
    (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n)
  let Mv := Move.affine (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n)
  have expands : H.endpoint.instructions ++
      (Change.affine (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n) :
        Change M K).instructions = (H.move Mv ok points).endpoint.instructions := by
    rw [H.move_instructions Mv ok points]
    rfl
  let S := Segment.single (H.move_earlier Mv ok points) rfl rfl _ expands
  have idx := H.move_indexAt Mv ok points S.earlier
  have inp : H.endpoint.inputAt (H.move Mv ok points).endpoint S.earlier =
      affinePacketInput K (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n) :=
    H.move_inputAt Mv ok points S.earlier
  have inv : ∀ a, Mv.input K (Mv.sample K B.point a) = B.point a :=
    Move.input_sample_affine _ _ _ B.point
  have kept := H.move_anchorsKept Mv ok points inv S.earlier
  refine ⟨_, _, H.move Mv ok points, S, rfl, Segment.single_plain _ _ _ _ _, rfl, idx, inp, kept,
    ?_, ?_⟩
  · intro k' free ρ pw unit room
    have into := Endpoint.frozen_into_of S.earlier kept free free (fun _ => rfl)
    refine H.roomIn_move Mv ok points inv room (into.mono fun i hi y hy => ?_) unit
    have e := hi y hy
    rw [inp, idx] at e
    exact e
  · intro k' free ρ pw order accuracy f g one unit near
    have grow : ∀ l, GrowDIn (H.move Mv ok points).endpoint.anchors.point
        (ρ ∘ H.endpoint.indexAt (H.move Mv ok points).endpoint S.earlier) pw
        (frozenSlice free (H.move Mv ok points).endpoint.anchors.point) order 0
        (fun _ x => H.endpoint.inputAt (H.move Mv ok points).endpoint S.earlier x l) := by
      intro l
      rw [inp]
      exact GrowDIn.affine_coord _ _ _ l
    have pulled := NearIn.pullback S.earlier kept near grow one (frozenSlice_convex _ _)
      (Eventually.of_forall fun i => frozenSlice_anchor _ _ i)
      (Endpoint.frozen_into_of S.earlier kept free free (fun _ => rfl)) le_rfl unit
    rw [idx] at pulled
    exact pulled

end StageHistory

#print axioms GrowDIn.const_add_clm
#print axioms GrowDIn.affine_coord
#print axioms StageChain.restrict_base
#print axioms Endpoint.restrict_base
#print axioms StageHistory.reorder_near

end Hilbert16.CleanRoom
