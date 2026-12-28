import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.PrefixInput
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.FrontNormalization
import Hilbert16.CleanRoom.Tools.PlaceShiftedReplay
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.SameStageAtReadings
import Hilbert16.CleanRoom.Tools.ShiftedClosedStart
/-! # A closed start carried to its copy with moved inserted and fresh free inputs

A copy of a chart holds, after its first chart, one selection and one point
correction, and then every stage of the chart with its literal fields at the
anchors moved on the first `e` ordinary inputs and on the free inputs at some
positions, with the same maps between stages. A closed start of the chart which
inserts `e` ordinary inputs in front and retains none of the moved free inputs
is carried to the copy: the selection is a quiet front operation, the correction
a front correction, and every pair is read at the moved stages with the same
comparison data. No projection reads the moved inputs. The comparison at each
stage is taken anew at the moved anchors from the comparison along all admitted
regimes, which every closed start carries.
Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:96–98,110–115,138–155,233–269,624–626`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

/-- `D'` holds the first chart of `D`, a selection and a correction, and then
every stage of `D` with its literal fields at anchors moved on the first `e`
ordinary inputs and on the free inputs at the positions `S`, with the same maps
between every two stages. -/
def PlaceCopy (e : ℕ) (S : Set ℕ) (D D' : Endpoint source) : Prop :=
  D'.path.length = D.path.length + 2 ∧ D'.atStep 0 = D.atStep 0 ∧
  D'.instructions = [.select, .adjust] ++ D.instructions ∧
  (∃ h : (D'.atStep 0).Earlier (D'.atStep 2),
    HEq ((D'.atStep 0).inputAt (D'.atStep 2) h) (@id (Space ((D'.atStep 2).n + (D'.atStep 2).k)))) ∧
  (∀ j ≤ D.path.length, ∃ (τ : ℕ → ℕ) (ε : ℕ → ℕ → ℝ), StrictMono τ ∧
    (∀ a l, l ∉ S → ε a (e + l) = 0) ∧
    (∀ l < (D.atStep j).k, Tendsto (fun a => ε a (e + l)) atTop (𝓝 0)) ∧
    (D.atStep j).FieldsAt (D'.atStep (j+2))
      (fun a => (D.atStep j).anchors.point (τ a) + placeShift e (ε a)) τ) ∧
  ∀ i j, i ≤ j → j ≤ D.path.length →
    ∃ (old : (D.atStep i).Earlier (D.atStep j)) (new : (D'.atStep (i+2)).Earlier (D'.atStep (j+2))),
      HEq ((D'.atStep (i+2)).inputAt (D'.atStep (j+2)) new) ((D.atStep i).inputAt (D.atStep j) old)

/-- A moved stage receipt is read on equal charts. -/
theorem place_stage_congr {e : ℕ} {S : Set ℕ} {U U' V V' : Endpoint source} (hU : U = U') (hV : V = V')
    (h : ∃ (τ : ℕ → ℕ) (ε : ℕ → ℕ → ℝ), StrictMono τ ∧ (∀ a l, l ∉ S → ε a (e + l) = 0) ∧
      (∀ l < U.k, Tendsto (fun a => ε a (e + l)) atTop (𝓝 0)) ∧
      U.FieldsAt V (fun a => U.anchors.point (τ a) + placeShift e (ε a)) τ) :
    ∃ (τ : ℕ → ℕ) (ε : ℕ → ℕ → ℝ), StrictMono τ ∧ (∀ a l, l ∉ S → ε a (e + l) = 0) ∧
      (∀ l < U'.k, Tendsto (fun a => ε a (e + l)) atTop (𝓝 0)) ∧
      U'.FieldsAt V' (fun a => U'.anchors.point (τ a) + placeShift e (ε a)) τ := by
  subst hU hV
  exact h

/-- A moved chart is read on equal charts. -/
theorem place_fields_congr {e : ℕ} {U U' V V' : Endpoint source} (hU : U = U') (hV : V = V')
    {τ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ}
    (h : U.FieldsAt V (fun a => U.anchors.point (τ a) + placeShift e (ε a)) τ) :
    U'.FieldsAt V' (fun a => U'.anchors.point (τ a) + placeShift e (ε a)) τ := by
  subst hU hV
  exact h

/-- The copy of a prefix is the prefix of the copy. -/
theorem PlaceCopy.atStep {e : ℕ} {S : Set ℕ} {D D' : Endpoint source} (h : PlaceCopy e S D D') {k : ℕ}
    (hk : k ≤ D.path.length) : PlaceCopy e S (D.atStep k) (D'.atStep (k+2)) := by
  obtain ⟨len, first, instr, front, stages, pairs⟩ := h
  have hk' : k + 2 ≤ D'.path.length := by omega
  have lenk : (D.atStep k).path.length = k := D.atStep_path_length hk
  have lenk' : (D'.atStep (k+2)).path.length = k+2 := D'.atStep_path_length hk'
  have sub (j : ℕ) (hj : j ≤ k) : (D.atStep k).atStep j = D.atStep j := by
    have hj' : j ≤ (D.atStep k).path.length := by rw [lenk]; exact hj
    exact ((D.atStep_earlier k).atStep_le hj').symm
  have sub' (j : ℕ) (hj : j ≤ k + 2) : (D'.atStep (k+2)).atStep j = D'.atStep j := by
    have hj' : j ≤ (D'.atStep (k+2)).path.length := by rw [lenk']; exact hj
    exact ((D'.atStep_earlier (k+2)).atStep_le hj').symm
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sub' 0 (by omega), sub 0 (by omega)]
    exact first
  · rw [D'.atStep_instructions hk', D.atStep_instructions hk, instr]
    simp
  · rw [sub' 0 (by omega), sub' 2 (by omega)]
    exact front
  · intro j hj
    rw [lenk] at hj
    exact place_stage_congr (sub j hj).symm (sub' (j+2) (by omega)).symm (stages j (by omega))
  · intro i j hij hj
    rw [lenk] at hj
    exact maps_congr (sub' (i+2) (by omega)).symm (sub' (j+2) (by omega)).symm (sub i (by omega)).symm
      (sub j hj).symm (pairs i j hij (by omega))

private theorem heq_comp₂' {α β γ α' β' γ' : Type} {f : β → γ} {f' : β' → γ'}
    {g : α → β} {g' : α' → β'} (ha : α=α') (hb : β=β') (hc : γ=γ')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ∘ g) (f' ∘ g') := by
  subst α'; subst β'; subst γ'
  rw [eq_of_heq hf,eq_of_heq hg]

/-- The copy reads the root inputs as the chart does. -/
theorem PlaceCopy.input {e : ℕ} {S : Set ℕ} {D D' : Endpoint source} (h : PlaceCopy e S D D') :
    HEq D'.input D.input := by
  obtain ⟨len, first, _, ⟨front, frontMap⟩, stages, pairs⟩ := h
  obtain ⟨old, new, map⟩ := pairs 0 D.path.length (Nat.zero_le _) le_rfl
  have endD : D.atStep D.path.length = D := D.atStep_length
  have endD' : D'.atStep (D.path.length+2) = D' := by rw [← len]; exact D'.atStep_length
  have inD : D.input = (D.atStep 0).input ∘ (D.atStep 0).inputAt D (D.atStep_earlier 0) :=
    (D.atStep_earlier 0).input_eq
  have inD' : D'.input = (D'.atStep 0).input ∘ (D'.atStep 0).inputAt D' (D'.atStep_earlier 0) :=
    (D'.atStep_earlier 0).input_eq
  have two : (D'.atStep 2).Earlier D' := D'.atStep_earlier 2
  have split : (D'.atStep 0).inputAt D' (D'.atStep_earlier 0) =
      (D'.atStep 0).inputAt (D'.atStep 2) front ∘ (D'.atStep 2).inputAt D' two :=
    Endpoint.inputAt_trans front two
  have tail : HEq ((D'.atStep 2).inputAt D' two) ((D.atStep 0).inputAt D (D.atStep_earlier 0)) := by
    have e₁ : HEq ((D'.atStep 2).inputAt D' two) ((D'.atStep (0+2)).inputAt (D'.atStep (D.path.length+2)) new) := by
      clear map
      revert new
      rw [endD']
      intro new
      rfl
    have e₂ : HEq ((D.atStep 0).inputAt (D.atStep D.path.length) old) ((D.atStep 0).inputAt D (D.atStep_earlier 0)) := by
      clear map
      revert old
      rw [endD]
      intro old
      rfl
    exact e₁.trans (map.trans e₂)
  obtain ⟨τ₀, ε₀, _, _, _, f₀⟩ := stages 0 (Nat.zero_le _)
  obtain ⟨τL, εL, _, _, _, fL⟩ := stages D.path.length le_rfl
  have sp₀₂ : Space ((D'.atStep 0).n + (D'.atStep 0).k) = Space ((D'.atStep 2).n + (D'.atStep 2).k) := by
    rw [first]
    exact f₀.space_eq
  have spD : Space (D'.n + D'.k) = Space (D.n + D.k) := by
    have sp := fL.space_eq
    rw [endD, endD'] at sp
    exact sp.symm
  have sp₀ : Space ((D'.atStep 0).n + (D'.atStep 0).k) = Space ((D.atStep 0).n + (D.atStep 0).k) := by
    rw [first]
  have frontTail : HEq ((D'.atStep 0).inputAt (D'.atStep 2) front ∘ (D'.atStep 2).inputAt D' two)
      ((D.atStep 0).inputAt D (D.atStep_earlier 0)) :=
    (heq_comp₂' rfl rfl sp₀₂ frontMap HEq.rfl).trans tail
  have firstIn : HEq (D'.atStep 0).input (D.atStep 0).input := by rw [first]
  rw [inD', inD, split]
  exact heq_comp₂' spD sp₀ rfl firstIn frontTail

/-- A position of the chart and the position two later in the copy: the same
instruction, the same map into the end, and the matching stages before them. -/
theorem PlaceCopy.position {e : ℕ} {S : Set ℕ} {D D' : Endpoint source} (sc : D.PlaceCopy e S D') {k : ℕ}
    {y : Position source (D.n+D.k)} {y' : Position source (D'.n+D'.k)}
    (hy : D.path[k]? = some y) (hy' : D'.path[k+2]? = some y') :
    y.before = D.atStep k ∧ y'.before = D'.atStep (k+2) ∧ y'.instruction = y.instruction ∧
      HEq y'.input y.input := by
  obtain ⟨len, _, instr, _, _, pairs⟩ := sc
  have yb : y.before = D.atStep k := by simp [Endpoint.atStep, hy]
  have yb' : y'.before = D'.atStep (k+2) := by simp [Endpoint.atStep, hy']
  have hk : k ≤ D.path.length := (List.getElem?_eq_some_iff.mp hy).1.le
  refine ⟨yb, yb', ?_, ?_⟩
  · have r₁ : D'.instructions[k+2]? = some y'.instruction := by
      rw [Endpoint.instructions, List.getElem?_map, hy']
      rfl
    have r₂ : D.instructions[k]? = some y.instruction := by
      rw [Endpoint.instructions, List.getElem?_map, hy]
      rfl
    rw [instr] at r₁
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at r₁
    rw [r₂] at r₁
    exact (Option.some.inj r₁).symm
  · have my := List.mem_of_getElem? hy
    have my' := List.mem_of_getElem? hy'
    rw [← inputAt_before my, ← inputAt_before my']
    obtain ⟨old, new, map⟩ := pairs k D.path.length hk le_rfl
    have endD : D.atStep D.path.length = D := D.atStep_length
    have endD' : D'.atStep (D.path.length+2) = D' := by rw [← len]; exact D'.atStep_length
    have e₁ : HEq (y'.before.inputAt D' (before_earlier my'))
        ((D'.atStep (k+2)).inputAt (D'.atStep (D.path.length+2)) new) := by
      clear map
      revert new
      rw [endD', ← yb']
      intro new
      rfl
    have e₂ : HEq ((D.atStep k).inputAt (D.atStep D.path.length) old)
        (y.before.inputAt D (before_earlier my)) := by
      clear map
      revert old
      rw [endD, ← yb]
      intro old
      rfl
    exact e₁.trans (map.trans e₂)

end Endpoint

namespace Retention

variable {X D D' : Endpoint source}

/-- Every closed start compares along all admitted regimes. -/
theorem Closed.matchesAlongFree_PlacedClosedStart {g : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (c : g.Closed s strict) : g.MatchesAlongFree := by
  cases c with
  | unchanged X => exact identity_matchesAlongFree' X
  | stage here _ => exact here.2.2.1

/-- Free positions outside a set stay outside along equal order embeddings. -/
theorem fresh_of_heq {a b a' b' : ℕ} {f : Fin a ↪o Fin b} {f' : Fin a' ↪o Fin b'}
    (ha : a' = a) (hb : b' = b) (h : HEq f' f) {S : Set ℕ} (fresh : ∀ i, (f i).val ∉ S) :
    ∀ i, (f' i).val ∉ S := by
  subst ha hb
  rw [eq_of_heq h]
  exact fresh

/-- The inserted ordinary inputs, and the free inputs which the comparison does
not retain, are not read by the projection. -/
theorem project_add_placeShift (g : Retention X D) (passive : g.Passive) {S : Set ℕ}
    (fresh : ∀ i, (g.free i).val ∉ S) (x : Space (D.n + D.k)) (ε : ℕ → ℝ)
    (off : ∀ l, l ∉ S → ε (D.n - X.n + l) = 0) :
    g.project (x + placeShift (n := D.n) (k := D.k) (D.n - X.n) ε) = g.project x := by
  funext l
  induction l using Fin.addCases with
  | left i =>
    simp only [project, Fin.append_left, Pi.add_apply, placeShift_left]
    have h := passive.1 i
    rw [if_neg (by omega), add_zero]
  | right j =>
    simp only [project, Fin.append_right, Pi.add_apply, placeShift_right]
    rw [off _ (fresh j), add_zero]

set_option backward.isDefEq.respectTransparency false in
/-- A stage comparison read at the moved anchors, on the moved clock. The common
room is taken anew at the moved anchors from the comparison along all admitted
regimes, so the moved free inputs need not lie in the old room about the old
anchors. -/
theorem SameStage.place {g : Retention X D} {g' : Retention X D'} {s τ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ}
    {S : Set ℕ} (h : g.SameStage s) (along : g.MatchesAlongFree) (passive : g.Passive)
    (fresh : ∀ i, (g.free i).val ∉ S) (hτ : StrictMono τ)
    (off : ∀ a l, l ∉ S → ε a (D.n - X.n + l) = 0)
    (fields : D.FieldsAt D' (fun a => D.anchors.point (τ a) + placeShift (D.n - X.n) (ε a)) τ)
    (input : HEq D'.input D.input)
    (hn : HEq g'.node g.node) (hf : HEq g'.free g.free) (ho : HEq g'.ordinary g.ordinary)
    (hs : HEq g'.slot g.slot) : g'.SameStage (s ∘ τ) := by
  have basic := shift_basic (g := g) (g' := g') fields input hn hf ho hs
  have along' := basic.1 along
  have arrays' : ∀ i, g'.arrays i := fun i => basic.2.2.2.2.1 i (h.2.2.2.2 i)
  obtain ⟨mono, anch, idx, _, _⟩ := h
  obtain ⟨B', H', rfl, _, points, clock⟩ := fields
  rcases g' with ⟨node', free', ord', slot', zero', base', orig', oldF', fN', dep', coef', unused'⟩
  obtain rfl : node' = g.node := eq_of_heq hn
  obtain rfl : free' = g.free := eq_of_heq hf
  obtain rfl : ord' = g.ordinary := eq_of_heq ho
  obtain rfl : slot' = g.slot := eq_of_heq hs
  have anchorsE : H'.endpoint.anchors.point =
      fun a => D.anchors.point (τ a) + placeShift (D.n - X.n) (ε a) := points
  refine sameStage_of_matches _ (mono.comp hτ) along' ?_ ?_ arrays'
  · filter_upwards [hτ.tendsto_atTop.eventually anch] with a ha
    change g.project (H'.endpoint.anchors.point a) = X.anchors.point (s (τ a))
    rw [anchorsE]
    change g.project (D.anchors.point (τ a) + placeShift (n := D.n) (k := D.k) (D.n - X.n) (ε a)) = _
    rw [project_add_placeShift g passive fresh _ _ (off a)]
    exact ha
  · filter_upwards [hτ.tendsto_atTop.eventually idx] with a ha
    change H'.endpoint.index a = X.index (s (τ a))
    rw [clock]
    exact ha

variable {X D D' : Endpoint source}

/-- A prefix of the chart and its copy in the copy, with the comparison of the
first charts read there. -/
private theorem front_place {e : ℕ} {S : Set ℕ} (sc : D.PlaceCopy e S D') {R : Endpoint source}
    (RD : R.Earlier D) :
    ∃ (R' : Endpoint source) (τ : ℕ → ℕ) (ε : ℕ → ℕ → ℝ), StrictMono τ ∧ R'.Earlier D' ∧
      R.FieldsAt R' (fun a => R.anchors.point (τ a) + placeShift e (ε a)) τ ∧ R.PlaceCopy e S R' ∧
      (D.atStep 0).Earlier R ∧ (D.atStep 0).Earlier R' := by
  have hr : R.path.length ≤ D.path.length := RD.length_le
  have eqR : D.atStep R.path.length = R := RD.atStep_length
  have scR := sc.atStep hr
  obtain ⟨len, first, instr, front, stages, pairs⟩ := sc
  obtain ⟨τ, ε, hτ, _, _, fr₀⟩ := stages R.path.length hr
  have fr := Endpoint.place_fields_congr eqR rfl fr₀
  rw [eqR] at scR
  have F₀R : (D.atStep 0).Earlier R := by
    rw [← eqR]
    exact D.atStep_mono (Nat.zero_le _) hr
  have F₀R' : (D.atStep 0).Earlier (D'.atStep (R.path.length+2)) := by
    rw [← first]
    exact D'.atStep_mono (Nat.zero_le _) (by omega)
  exact ⟨_, τ, ε, hτ, D'.atStep_earlier _, fr, scR, F₀R, F₀R'⟩

set_option backward.isDefEq.respectTransparency false in
/-- The start at one stage read at the copy, on the moved clock. -/
theorem FrontStage.place {e : ℕ} {S : Set ℕ} {g : Retention X D} {g' : Retention X D'} {s τ : ℕ → ℕ}
    {ε : ℕ → ℕ → ℝ} (h : g.FrontStage s) (sc : D.PlaceCopy e S D') (size : D.n - X.n = e)
    (fresh : ∀ i, (g.free i).val ∉ S) (hτ : StrictMono τ) (off : ∀ a l, l ∉ S → ε a (e + l) = 0)
    (fields : D.FieldsAt D' (fun a => D.anchors.point (τ a) + placeShift e (ε a)) τ)
    (hn : HEq g'.node g.node) (hf : HEq g'.free g.free) (ho : HEq g'.ordinary g.ordinary)
    (hs : HEq g'.slot g.slot) : g'.FrontStage (s ∘ τ) := by
  subst size
  have input := sc.input
  have basic := shift_basic (g := g) (g' := g') fields input hn hf ho hs
  have nD : D'.n = D.n := fields.n_eq
  obtain ⟨same, passive, along, room, ⟨Q, g₀, ⟨QD, Qfront⟩, fm, ins, maps⟩, rows⟩ := h
  refine ⟨SameStage.place same along passive fresh hτ off fields input hn hf ho hs, basic.2.2.2.1 passive,
    basic.1 along, FrontRoom.shift room fields input sc.2.2.1 hn hf ho hs, ?_, ?_⟩
  · obtain ⟨Q', τq, εq, _, QD', fq, scQ, F₀Q, F₀Q'⟩ := front_place sc QD
    obtain ⟨g₀', h₁, h₂, h₃, h₄⟩ := reanchor_right g₀ fq.same F₀Q F₀Q'
    have basicQ := shift_basic (g := g₀) (g' := g₀') fq scQ.input h₁ h₂ h₃ h₄
    refine ⟨Q', g₀', ⟨QD', fun i hi => ?_⟩, basicQ.2.1 fm, ⟨?_, ?_, basicQ.2.2.2.1 ins.2.2.1, ?_⟩,
      basicQ.2.2.1 maps⟩
    · rw [scQ.2.2.1] at hi
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hi
      rcases hi with rfl | rfl | hi
      · exact .inl trivial
      · exact .inr rfl
      · exact Qfront i hi
    · exact h₁.trans (ins.1.trans hn.symm)
    · exact h₂.trans (ins.2.1.trans hf.symm)
    · rw [fq.n_eq, nD]
      exact ins.2.2.2
  · obtain ⟨R, ⟨RD, Rfront⟩, bound, all⟩ := rows
    obtain ⟨R', τr, εr, _, RD', fr, scR, -, -⟩ := front_place sc RD
    have fields₀ := fields
    obtain ⟨B', H', rfl, _⟩ := fields₀
    refine ⟨R', ⟨RD', fun i hi => ?_⟩, by rw [fr.n_eq]; exact bound, fun i hi => ?_⟩
    · rw [scR.2.2.1] at hi
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hi
      rcases hi with rfl | rfl | hi
      · exact .inl trivial
      · exact .inr rfl
      · exact Rfront i hi
    · have hi' : i ∉ range g.node := by
        rw [← eq_of_heq hn]
        exact hi
      obtain ⟨f, an, row⟩ := all i hi'
      exact ⟨f, an, EndRow.of_fields fr row⟩

/-- The values of two order embeddings equal up to their index types. -/
private theorem slot_val_of_heq' {a b b' : ℕ} {f : Fin a ↪o Fin b} {f' : Fin a ↪o Fin b'}
    (h : HEq f' f) (hb : b' = b) (j : Fin a) : (f' j).val = (f j).val := by
  subst hb
  rw [eq_of_heq h]

set_option backward.isDefEq.respectTransparency false in
/-- A paired operation read at the copies of its stage and of the chart. -/
theorem StepVia.place {p : Retention X D} {p' : Retention X D'} {sub τ : ℕ → ℕ}
    {xD : ℕ → Space (D.n+D.k)} {S : Set ℕ} {x : Position source (X.n+X.k)} {y : Position source (D.n+D.k)}
    {y' : Position source (D'.n+D'.k)} {g : Retention x.before y.before}
    {g' : Retention x.before y'.before} {t τ₁ : ℕ → ℕ} {ε₁ : ℕ → ℕ → ℝ}
    (st : p.StepVia sub x y g t) (alongG : g.MatchesAlongFree) (freshG : ∀ i, (g.free i).val ∉ S)
    (hτ : StrictMono τ) (hτ₁ : StrictMono τ₁)
    (fields : D.FieldsAt D' xD τ)
    (offY : ∀ a l, l ∉ S → ε₁ a (y.before.n - x.before.n + l) = 0)
    (fieldsY : y.before.FieldsAt y'.before
      (fun a => y.before.anchors.point (τ₁ a) + placeShift (y.before.n - x.before.n) (ε₁ a)) τ₁)
    (inputY : HEq y'.before.input y.before.input)
    (instr : y'.instruction = y.instruction) (maps : HEq y'.input y.input)
    (hy : y ∈ D.path) (hy' : y' ∈ D'.path)
    (pn : HEq p'.node p.node) (pf : HEq p'.free p.free) (po : HEq p'.ordinary p.ordinary)
    (ps : HEq p'.slot p.slot)
    (gn : HEq g'.node g.node) (gf : HEq g'.free g.free) (go : HEq g'.ordinary g.ordinary)
    (gs : HEq g'.slot g.slot) :
    p'.StepVia (sub ∘ τ) x y' g' (t ∘ τ₁) := by
  obtain ⟨same, ins, stp, slots, absorb, clock, along, cut⟩ := st
  have same' := SameStage.place same alongG ins.2.2.1 freshG hτ₁ offY fieldsY inputY gn gf go gs
  have basicY := shift_basic (g := g) (g' := g') fieldsY inputY gn gf go gs
  have nY : y'.before.n = y.before.n := fieldsY.n_eq
  have dY : y'.before.d = y.before.d := fieldsY.d_eq
  have nD : D'.n = D.n := fields.n_eq
  have dD : D'.d = D.d := fields.d_eq
  have idx : ∀ a, τ₁ (y'.index a) = y.index (τ a) := by
    intro a
    have e₁ := congrFun (Endpoint.Earlier.index_eq (Endpoint.before_earlier hy)) (τ a)
    have e₂ := congrFun (Endpoint.Earlier.index_eq (Endpoint.before_earlier hy')) a
    rw [Endpoint.indexAt_before hy] at e₁
    rw [Endpoint.indexAt_before hy'] at e₂
    obtain ⟨_, _, _, _, _, c₁⟩ := fields
    obtain ⟨_, _, _, _, _, c₂⟩ := fieldsY
    have c₁a := congrFun c₁ a
    have c₂a := congrFun c₂ (y'.index a)
    apply y.before.history.chain.strict.injective
    change y.before.index (τ₁ (y'.index a)) = y.before.index (y.index (τ a))
    exact c₂a.symm.trans (e₂.symm.trans (c₁a.trans e₁))
  refine ⟨same', ⟨gn.trans (ins.1.trans pn.symm), gf.trans (ins.2.1.trans pf.symm),
    basicY.2.2.2.1 ins.2.2.1, by rw [nY, nD]; exact ins.2.2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [instr]
    exact step_shift fieldsY gn gf go gs stp
  · intro i
    obtain ⟨j, hj, hv⟩ := slots i
    exact ⟨j, hj, by rw [slot_val_of_heq' ps (by rw [dD]), slot_val_of_heq' gs (by rw [dY])]; exact hv⟩
  · revert absorb
    generalize x.instruction = i
    cases i <;> intro h <;> try trivial
    obtain ⟨j, hj, hv⟩ := h
    exact ⟨j, hj, by rw [slot_val_of_heq' ps (by rw [dD]), dY]; exact hv⟩
  · filter_upwards [hτ.tendsto_atTop.eventually clock] with a ha
    change t (τ₁ (y'.index a)) = x.index (sub (τ a))
    rw [idx]
    exact ha
  · obtain ⟨B', H', rfl, _⟩ := fields
    rcases p' with ⟨node', free', ord', slot', zero', base', orig', oldF', fN', dep', coef', unused'⟩
    obtain rfl : node' = p.node := eq_of_heq pn
    obtain rfl : free' = p.free := eq_of_heq pf
    obtain rfl : ord' = p.ordinary := eq_of_heq po
    obtain rfl : slot' = p.slot := eq_of_heq ps
    rcases y' with ⟨b', i', f', s'⟩
    obtain ⟨B'', H'', rfl, _⟩ := fieldsY
    rcases g' with ⟨gnode', gfree', gord', gslot', gzero', gbase', gorig', goldF', gfN', gdep', gcoef', gunused'⟩
    obtain rfl : gnode' = g.node := eq_of_heq gn
    obtain rfl : gfree' = g.free := eq_of_heq gf
    obtain rfl : gord' = g.ordinary := eq_of_heq go
    obtain rfl : gslot' = g.slot := eq_of_heq gs
    obtain rfl : f' = y.input := eq_of_heq maps
    exact along
  · rcases y' with ⟨b', i', f', s'⟩
    obtain ⟨B'', H'', rfl, _⟩ := fieldsY
    rcases g' with ⟨gnode', gfree', gord', gslot', gzero', gbase', gorig', goldF', gfN', gdep', gcoef', gunused'⟩
    obtain rfl : gfree' = g.free := eq_of_heq gf
    obtain rfl : gord' = g.ordinary := eq_of_heq go
    obtain rfl : i' = y.instruction := instr
    exact cut

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The unchanged comparison of a chart is closed at a copy of the chart which
inserts no ordinary input and moves none of its free inputs, on the moved clock:
every operation is paired with itself through the unchanged comparison of the
stage before it. -/
theorem Closed.place_identity {S : Set ℕ} (n : ℕ) :
    ∀ {X D' : Endpoint source} {g' : Retention X D'} {τ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ} {strict : Bool},
    X.path.length ≤ n → X.PlaceCopy 0 S D' → (∀ l < X.k, l ∉ S) → StrictMono τ →
    (∀ a l, l ∉ S → ε a (0 + l) = 0) →
    X.FieldsAt D' (fun a => X.anchors.point (τ a) + placeShift 0 (ε a)) τ →
    HEq g'.node (Retention.identity X).node → HEq g'.free (Retention.identity X).free →
    HEq g'.ordinary (Retention.identity X).ordinary → HEq g'.slot (Retention.identity X).slot →
    g'.Closed (id ∘ τ) strict := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X D' g' τ ε strict hlen sc fresh hτ off fields hn hf ho hs
  have freshI : ∀ i, ((Retention.identity X).free i).val ∉ S := fun i => fresh i.val i.isLt
  have here' : g'.FrontStage (id ∘ τ) :=
    FrontStage.place (identity_frontStage X) sc (Nat.sub_self _) freshI hτ off fields hn hf ho hs
  have len := sc.1
  have diag : ∀ (j k : ℕ), X.path.length - k = j → ∀ front : Bool,
      ClosedPairs g' (id ∘ τ) front true (X.path.drop k) (D'.path.drop (k+2)) strict := by
    intro j
    induction j with
    | zero =>
      intro k hk front
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by rw [len]; omega)]
      exact .nil
    | succ j ihj =>
      intro k hk front
      have hkX : k < X.path.length := by omega
      have hk' : k + 2 < D'.path.length := by rw [len]; omega
      rw [List.drop_eq_getElem_cons hkX, List.drop_eq_getElem_cons hk']
      have hy : X.path[k]? = some X.path[k] := List.getElem?_eq_getElem hkX
      have hy' : D'.path[k+2]? = some D'.path[k+2] := List.getElem?_eq_getElem hk'
      obtain ⟨yb, yb', instr, maps⟩ := sc.position hy hy'
      have hkle : k ≤ X.path.length := hkX.le
      have scK := sc.atStep hkle
      obtain ⟨τk, εk, hτk, offk, -, fk₀⟩ := sc.2.2.2.2.1 k hkle
      have fk := Endpoint.place_fields_congr yb.symm yb'.symm fk₀
      rw [← yb, ← yb'] at scK
      have F₀ : (X.atStep 0).Earlier X.path[k].before := by
        rw [yb]
        exact X.atStep_mono (Nat.zero_le _) hkle
      have F₀' : (X.atStep 0).Earlier D'.path[k+2].before := by
        rw [yb', ← sc.2.1]
        exact D'.atStep_mono (Nat.zero_le _) hk'.le
      have hc : X.path[k] ∈ X.path := List.getElem_mem hkX
      obtain ⟨g₁', h₁, h₂, h₃, h₄⟩ :=
        reanchor_right (Retention.identity X.path[k].before) fk.same F₀ F₀'
      have lenK : X.path[k].before.path.length < n := by
        rw [yb, X.atStep_path_length hkle]
        omega
      have kEq : X.path[k].before.k = X.k := (Endpoint.inputAt_free (Endpoint.before_earlier hc)).1
      have fresh₁ : ∀ l < X.path[k].before.k, l ∉ S := fun l hl => fresh l (by rw [← kEq]; exact hl)
      have closed' : g₁'.Closed (id ∘ τk) strict :=
        ih _ lenK le_rfl scK fresh₁ hτk offk fk h₁ h₂ h₃ h₄
      have room' := FrontRoom.shift (identity_frontRoom X.path[k].before) fk scK.input scK.2.2.1
        h₁ h₂ h₃ h₄
      have fk' : X.path[k].before.FieldsAt D'.path[k+2].before
          (fun a => X.path[k].before.anchors.point (τk a) +
            placeShift (X.path[k].before.n - X.path[k].before.n) (εk a)) τk := by
        rw [Nat.sub_self]
        exact fk
      have offk' : ∀ a l, l ∉ S → εk a (X.path[k].before.n - X.path[k].before.n + l) = 0 := by
        rw [Nat.sub_self]
        exact offk
      have step' := StepVia.place (identity_stepVia X hc) (identity_matchesAlongFree' _)
        (fun i => fresh₁ i.val i.isLt) hτ hτk fields offk' fk' scK.input instr maps hc
        (List.mem_of_getElem? hy') hn hf ho hs h₁ h₂ h₃ h₄
      have dEq : D'.path[k+2].before.d = X.path[k].before.d := fk.d_eq
      have rest' := ihj (k+1) (by omega) false
      exact .pair g₁' (id ∘ τk) closed' room' (Endpoint.before_earlier hc)
        (Endpoint.before_earlier (List.mem_of_getElem? hy')) step' (fun _ => dEq.symm) rest'
  have top := diag X.path.length 0 (by omega) true
  simp only [List.drop_zero, Nat.zero_add] at top
  have h₀ : 0 < D'.path.length := by omega
  have h₁ : 1 < D'.path.length := by omega
  have split : D'.path = D'.path[0] :: D'.path[1] :: D'.path.drop 2 := by
    rw [← List.drop_eq_getElem_cons h₁, ← List.drop_eq_getElem_cons h₀, List.drop_zero]
  have instr := sc.2.2.1
  have i₀ : D'.path[0].instruction = .select := by
    have r : D'.instructions[0]? = some D'.path[0].instruction := by
      rw [Endpoint.instructions, List.getElem?_map, List.getElem?_eq_getElem h₀]
      rfl
    rw [instr] at r
    simp only [List.cons_append, List.getElem?_cons_zero] at r
    exact (Option.some.inj r).symm
  have i₁ : D'.path[1].instruction = .adjust := by
    have r : D'.instructions[1]? = some D'.path[1].instruction := by
      rw [Endpoint.instructions, List.getElem?_map, List.getElem?_eq_getElem h₁]
      rfl
    rw [instr] at r
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero] at r
    exact (Option.some.inj r).symm
  refine .stage here' ?_
  rw [split]
  exact .quiet (cutRecord := QuietCut.of_select i₀) (cutPlaced := fun _ hns _ => absurd i₀ hns)
      (by rw [i₀]; exact ⟨trivial, trivial⟩) (fun _ => .inl rfl)
      (.frontAdjust i₁ top)

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
mutual
/-- A closed start which inserts `e` ordinary inputs in front and retains none
of the moved free inputs is closed at the copy of its new chart, on the moved
clock, with the same comparison data. -/
theorem Closed.place {e : ℕ} {S : Set ℕ} {X D D' : Endpoint source} {g : Retention X D}
    {g' : Retention X D'} {s τ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ} {strict : Bool}
    (c : g.Closed s strict) (size : D.n - X.n = e) (sc : D.PlaceCopy e S D')
    (fresh : ∀ i, (g.free i).val ∉ S) (hτ : StrictMono τ) (off : ∀ a l, l ∉ S → ε a (e + l) = 0)
    (fields : D.FieldsAt D' (fun a => D.anchors.point (τ a) + placeShift e (ε a)) τ)
    (hn : HEq g'.node g.node) (hf : HEq g'.free g.free) (ho : HEq g'.ordinary g.ordinary)
    (hs : HEq g'.slot g.slot) : g'.Closed (s ∘ τ) strict :=
  match c with
  | .unchanged _ => by
    have e0 : e = 0 := by omega
    subst e0
    exact Closed.place_identity _ le_rfl sc (fun l hl hS => fresh ⟨l, hl⟩ hS) hτ off fields hn hf ho hs
  | .stage here pairs => by
    have top := ClosedPairs.place pairs size sc fresh hτ off fields hn hf ho hs 0 List.drop_zero.symm
    have len := sc.1
    have h₀ : 0 < D'.path.length := by omega
    have h₁ : 1 < D'.path.length := by omega
    have split : D'.path = D'.path[0] :: D'.path[1] :: D'.path.drop 2 := by
      rw [← List.drop_eq_getElem_cons h₁, ← List.drop_eq_getElem_cons h₀, List.drop_zero]
    have instr := sc.2.2.1
    have i₀ : D'.path[0].instruction = .select := by
      have r : D'.instructions[0]? = some D'.path[0].instruction := by
        rw [Endpoint.instructions, List.getElem?_map, List.getElem?_eq_getElem h₀]
        rfl
      rw [instr] at r
      simp only [List.cons_append, List.getElem?_cons_zero] at r
      exact (Option.some.inj r).symm
    have i₁ : D'.path[1].instruction = .adjust := by
      have r : D'.instructions[1]? = some D'.path[1].instruction := by
        rw [Endpoint.instructions, List.getElem?_map, List.getElem?_eq_getElem h₁]
        rfl
      rw [instr] at r
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero] at r
      exact (Option.some.inj r).symm
    refine .stage (FrontStage.place here sc size fresh hτ off fields hn hf ho hs) ?_
    rw [split]
    exact .quiet (cutRecord := QuietCut.of_select i₀) (cutPlaced := fun _ hns _ => absurd i₀ hns)
      (by rw [i₀]; exact ⟨trivial, trivial⟩) (fun _ => .inl rfl)
      (.frontAdjust i₁ top)
  termination_by structural c

/-- The pairs of a closed start, from a stage of the new chart on, read at the
copy two operations later. -/
theorem ClosedPairs.place {e : ℕ} {S : Set ℕ} {X D D' : Endpoint source} {g : Retention X D}
    {g' : Retention X D'} {s τ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ} {front last strict : Bool}
    {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
    (c : ClosedPairs g s front last xs ys strict) (size : D.n - X.n = e) (sc : D.PlaceCopy e S D')
    (fresh : ∀ i, (g.free i).val ∉ S) (hτ : StrictMono τ) (off : ∀ a l, l ∉ S → ε a (e + l) = 0)
    (fields : D.FieldsAt D' (fun a => D.anchors.point (τ a) + placeShift e (ε a)) τ)
    (hn : HEq g'.node g.node) (hf : HEq g'.free g.free) (ho : HEq g'.ordinary g.ordinary)
    (hs : HEq g'.slot g.slot) (k : ℕ) (hys : ys = D.path.drop k) :
    ClosedPairs g' (s ∘ τ) front last xs (D'.path.drop (k+2)) strict :=
  match c with
  | .nil => by
    have hk : D.path.length ≤ k := List.drop_eq_nil_iff.mp hys.symm
    rw [List.drop_eq_nil_of_le (by rw [sc.1]; omega)]
    exact .nil
  | .pair (x := x) (y := y) (ys := ys₁) g₁ t closed room old _ step names rest => by
    have hk : k < D.path.length := by
      by_contra hh
      rw [List.drop_eq_nil_of_le (by omega)] at hys
      cases hys
    rw [List.drop_eq_getElem_cons hk] at hys
    obtain ⟨hy₀, hys₁⟩ := List.cons.inj hys
    have hy : D.path[k]? = some y := by rw [hy₀]; exact List.getElem?_eq_getElem hk
    have hk' : k + 2 < D'.path.length := by rw [sc.1]; omega
    have hy' : D'.path[k+2]? = some D'.path[k+2] := List.getElem?_eq_getElem hk'
    rw [List.drop_eq_getElem_cons hk']
    obtain ⟨yb, yb', instr, maps⟩ := sc.position hy hy'
    have hkle : k ≤ D.path.length := hk.le
    have scK := sc.atStep hkle
    obtain ⟨τk, εk, hτk, offk, -, fk₀⟩ := sc.2.2.2.2.1 k hkle
    have fk := Endpoint.place_fields_congr yb.symm yb'.symm fk₀
    rw [← yb, ← yb'] at scK
    have size₁ : y.before.n - x.before.n = e := by rw [step.2.1.2.2.2, size]
    have F₀ : (D.atStep 0).Earlier y.before := by
      rw [yb]
      exact D.atStep_mono (Nat.zero_le _) hkle
    have F₀' : (D.atStep 0).Earlier D'.path[k+2].before := by
      rw [yb', ← sc.2.1]
      exact D'.atStep_mono (Nat.zero_le _) hk'.le
    have fresh₁ : ∀ i, (g₁.free i).val ∉ S :=
      fresh_of_heq (Endpoint.inputAt_free old).1 (Endpoint.inputAt_free (Endpoint.before_earlier
        (List.mem_of_getElem? hy))).1 step.2.1.2.1 fresh
    obtain ⟨g₁', h₁, h₂, h₃, h₄⟩ := reanchor_right g₁ fk.same F₀ F₀'
    have closed' := Closed.place closed size₁ scK fresh₁ hτk offk fk h₁ h₂ h₃ h₄
    have room' := FrontRoom.shift room fk scK.input scK.2.2.1 h₁ h₂ h₃ h₄
    have fk' : y.before.FieldsAt D'.path[k+2].before
        (fun a => y.before.anchors.point (τk a) + placeShift (y.before.n - x.before.n) (εk a)) τk := by
      rw [size₁]
      exact fk
    have offk' : ∀ a l, l ∉ S → εk a (y.before.n - x.before.n + l) = 0 := by
      rw [size₁]
      exact offk
    have step' := StepVia.place step closed.matchesAlongFree_PlacedClosedStart fresh₁ hτ hτk fields offk' fk' scK.input
      instr maps (List.mem_of_getElem? hy) (List.mem_of_getElem? hy') hn hf ho hs h₁ h₂ h₃ h₄
    have dEq : D'.path[k+2].before.d = y.before.d := fk.d_eq
    have rest' := ClosedPairs.place rest size sc fresh hτ off fields hn hf ho hs (k+1) hys₁
    exact .pair g₁' (t ∘ τk) closed' room' old (Endpoint.before_earlier (List.mem_of_getElem? hy'))
      step' (fun h => (names h).trans dEq.symm) rest'
  | .quiet (y := y) (ys := ys₁) (cutRecord := qr) (cutPlaced := cp) extra placed rest => by
    have hk : k < D.path.length := by
      by_contra hh
      rw [List.drop_eq_nil_of_le (by omega)] at hys
      cases hys
    rw [List.drop_eq_getElem_cons hk] at hys
    obtain ⟨hy₀, hys₁⟩ := List.cons.inj hys
    have hy : D.path[k]? = some y := by rw [hy₀]; exact List.getElem?_eq_getElem hk
    have hk' : k + 2 < D'.path.length := by rw [sc.1]; omega
    have hy' : D'.path[k+2]? = some D'.path[k+2] := List.getElem?_eq_getElem hk'
    rw [List.drop_eq_getElem_cons hk']
    obtain ⟨yb, yb', instr, _⟩ := sc.position hy hy'
    have hkle : k ≤ D.path.length := hk.le
    obtain ⟨τk, εk, hτk, offk, smallk, fk₀⟩ := sc.2.2.2.2.1 k hkle
    have fk := Endpoint.place_fields_congr yb.symm yb'.symm fk₀
    have F₀ : (D.atStep 0).Earlier y.before := by
      rw [yb]
      exact D.atStep_mono (Nat.zero_le _) hkle
    have F₀' : (D.atStep 0).Earlier D'.path[k+2].before := by
      rw [yb', ← sc.2.1]
      exact D'.atStep_mono (Nat.zero_le _) hk'.le
    have oldS : ∀ i, (y.before.oldFree i).val ∉ S := by
      intro i
      obtain ⟨_, e₁⟩ := (Endpoint.before_earlier (List.mem_of_getElem? hy)).oldFree
      have v := congrArg Fin.val (e₁ i)
      rw [Fin.val_cast] at v
      rw [v, ← g.oldFree i]
      exact fresh _
    have record : QuietCut D'.path[k+2] := QuietCut.of_fieldsAt qr hτk fk instr F₀ F₀'
      (tendsto_pi_nhds.2 fun l => by
        simpa [RealPacketField.freeInput] using smallk l.val (by rw [← yb]; exact l.isLt))
      (fun a i => by simp [RealPacketField.freeInput, offk a _ (oldS i)])
    have basic := shift_basic (g := g) (g' := g') fields sc.input hn hf ho hs
    exact .quiet (cutRecord := record)
      (cutPlaced := fun hF hns hs => cp (by rw [← instr]; exact hF) (by rw [← instr]; exact hns) hs)
      (by rw [instr]; exact basic.2.2.2.2.2 _ extra) placed
      (ClosedPairs.place rest size sc fresh hτ off fields hn hf ho hs (k+1) hys₁)
  | .frontAdjust (y := y) (ys := ys₁) correction rest => by
    have hk : k < D.path.length := by
      by_contra hh
      rw [List.drop_eq_nil_of_le (by omega)] at hys
      cases hys
    rw [List.drop_eq_getElem_cons hk] at hys
    obtain ⟨hy₀, hys₁⟩ := List.cons.inj hys
    have hy : D.path[k]? = some y := by rw [hy₀]; exact List.getElem?_eq_getElem hk
    have hk' : k + 2 < D'.path.length := by rw [sc.1]; omega
    have hy' : D'.path[k+2]? = some D'.path[k+2] := List.getElem?_eq_getElem hk'
    rw [List.drop_eq_getElem_cons hk']
    obtain ⟨_, _, instr, _⟩ := sc.position hy hy'
    exact .frontAdjust (by rw [instr]; exact correction)
      (ClosedPairs.place rest size sc fresh hτ off fields hn hf ho hs (k+1) hys₁)
  termination_by structural c
end

end Retention

#print axioms Endpoint.PlaceCopy.atStep
#print axioms Endpoint.PlaceCopy.input
#print axioms Endpoint.PlaceCopy.position
#print axioms Retention.Closed.matchesAlongFree_PlacedClosedStart
#print axioms Retention.Closed.place_identity
#print axioms Retention.project_add_placeShift
#print axioms Retention.SameStage.place
#print axioms Retention.FrontStage.place
#print axioms Retention.StepVia.place
#print axioms Retention.Closed.place
#print axioms Retention.ClosedPairs.place

end Hilbert16.CleanRoom
