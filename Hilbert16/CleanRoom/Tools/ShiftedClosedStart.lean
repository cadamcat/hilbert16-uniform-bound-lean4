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
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.PrefixInput
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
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
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionRetainedCalculated
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.ShiftedHistoryReplay
/-! # A closed start carried to its copy with moved inserted inputs

A copy of a chart holds, after its first chart, one selection and one point
correction, and then every stage of the chart with its literal fields at the
anchors moved on the first `e` ordinary inputs, with the same maps between
stages. A closed start of the chart which inserts `e` ordinary inputs in front
is carried to the copy: the selection is a quiet front operation, the
correction a front correction, and every pair is read at the moved stages with
the same comparison data. The moved inputs are the inserted ones, so no
projection, free input or room reads them.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:138–155,233–269`. -/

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
ordinary inputs, with the same maps between every two stages. -/
def ShiftCopy (e : ℕ) (D D' : Endpoint source) : Prop :=
  D'.path.length = D.path.length + 2 ∧ D'.atStep 0 = D.atStep 0 ∧
  D'.instructions = [.select, .adjust] ++ D.instructions ∧
  (∃ h : (D'.atStep 0).Earlier (D'.atStep 2),
    HEq ((D'.atStep 0).inputAt (D'.atStep 2) h) (@id (Space ((D'.atStep 2).n + (D'.atStep 2).k)))) ∧
  (∀ j ≤ D.path.length, ∃ (τ : ℕ → ℕ) (ε : ℕ → ℕ → ℝ), StrictMono τ ∧
    (D.atStep j).FieldsAt (D'.atStep (j+2))
      (fun a => (D.atStep j).anchors.point (τ a) + firstShift e (ε a)) τ) ∧
  ∀ i j, i ≤ j → j ≤ D.path.length →
    ∃ (old : (D.atStep i).Earlier (D.atStep j)) (new : (D'.atStep (i+2)).Earlier (D'.atStep (j+2))),
      HEq ((D'.atStep (i+2)).inputAt (D'.atStep (j+2)) new) ((D.atStep i).inputAt (D.atStep j) old)

theorem FieldsAt.n_eq {U V : Endpoint source} {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}
    (h : U.FieldsAt V x t) : V.n = U.n := by
  obtain ⟨_,_,rfl,_⟩ := h
  rfl

theorem FieldsAt.k_eq {U V : Endpoint source} {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}
    (h : U.FieldsAt V x t) : V.k = U.k := by
  obtain ⟨_,_,rfl,_⟩ := h
  rfl

theorem FieldsAt.d_eq {U V : Endpoint source} {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}
    (h : U.FieldsAt V x t) : V.d = U.d := by
  obtain ⟨_,_,rfl,_⟩ := h
  rfl

theorem FieldsAt.same {U V : Endpoint source} {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}
    (h : U.FieldsAt V x t) : U.SameCalculatedFields V := by
  obtain ⟨B,H,rfl,_⟩ := h
  exact ⟨B,H,rfl⟩

/-- A moved stage receipt is read on equal charts. -/
theorem stage_congr {e : ℕ} {U U' V V' : Endpoint source} (hU : U = U') (hV : V = V')
    (h : ∃ (τ : ℕ → ℕ) (ε : ℕ → ℕ → ℝ), StrictMono τ ∧
      U.FieldsAt V (fun a => U.anchors.point (τ a) + firstShift e (ε a)) τ) :
    ∃ (τ : ℕ → ℕ) (ε : ℕ → ℕ → ℝ), StrictMono τ ∧
      U'.FieldsAt V' (fun a => U'.anchors.point (τ a) + firstShift e (ε a)) τ := by
  subst hU hV
  exact h

/-- A moved chart is read on equal charts. -/
theorem fields_congr {e : ℕ} {U U' V V' : Endpoint source} (hU : U = U') (hV : V = V')
    {τ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ}
    (h : U.FieldsAt V (fun a => U.anchors.point (τ a) + firstShift e (ε a)) τ) :
    U'.FieldsAt V' (fun a => U'.anchors.point (τ a) + firstShift e (ε a)) τ := by
  subst hU hV
  exact h

/-- Equal maps between two pairs of stages are read on equal charts. -/
theorem maps_congr {U U' V V' A A' B B' : Endpoint source} (h₁ : U = U') (h₂ : V = V')
    (h₃ : A = A') (h₄ : B = B')
    (h : ∃ (old : A.Earlier B) (new : U.Earlier V), HEq (U.inputAt V new) (A.inputAt B old)) :
    ∃ (old : A'.Earlier B') (new : U'.Earlier V'), HEq (U'.inputAt V' new) (A'.inputAt B' old) := by
  subst h₁ h₂ h₃ h₄
  exact h

/-- The copy of a prefix is the prefix of the copy. -/
theorem ShiftCopy.atStep {e : ℕ} {D D' : Endpoint source} (h : ShiftCopy e D D') {k : ℕ}
    (hk : k ≤ D.path.length) : ShiftCopy e (D.atStep k) (D'.atStep (k+2)) := by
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
    exact stage_congr (sub j hj).symm (sub' (j+2) (by omega)).symm (stages j (by omega))
  · intro i j hij hj
    rw [lenk] at hj
    exact maps_congr (sub' (i+2) (by omega)).symm (sub' (j+2) (by omega)).symm (sub i (by omega)).symm
      (sub j hj).symm (pairs i j hij (by omega))

private theorem heq_comp₂ {α β γ α' β' γ' : Type} {f : β → γ} {f' : β' → γ'}
    {g : α → β} {g' : α' → β'} (ha : α=α') (hb : β=β') (hc : γ=γ')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ∘ g) (f' ∘ g') := by
  subst α'; subst β'; subst γ'
  rw [eq_of_heq hf,eq_of_heq hg]

/-- The copy reads the root inputs as the chart does. -/
theorem ShiftCopy.input {e : ℕ} {D D' : Endpoint source} (h : ShiftCopy e D D') :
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
  obtain ⟨τ₀, ε₀, _, f₀⟩ := stages 0 (Nat.zero_le _)
  obtain ⟨τL, εL, _, fL⟩ := stages D.path.length le_rfl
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
    (heq_comp₂ rfl rfl sp₀₂ frontMap HEq.rfl).trans tail
  have firstIn : HEq (D'.atStep 0).input (D.atStep 0).input := by rw [first]
  rw [inD', inD, split]
  exact heq_comp₂ spD sp₀ rfl firstIn frontTail

end Endpoint

namespace Retention

/-- The inserted ordinary inputs, which come first, are not read by the
projection. -/
theorem project_add_firstShift {X D : Endpoint source} (g : Retention X D) (passive : g.Passive)
    (x : Space (D.n + D.k)) (ε : ℕ → ℝ) :
    g.project (x + firstShift (n := D.n) (k := D.k) (D.n - X.n) ε) = g.project x := by
  funext l
  induction l using Fin.addCases with
  | left i =>
    simp only [project, Fin.append_left, Pi.add_apply, firstShift_left]
    have h := passive.1 i
    rw [if_neg (by omega), add_zero]
  | right j => simp [project]

/-- A comparison read at a chart with the same calculated fields and the same
first chart. -/
theorem reanchor_right {X D D' F₀ : Endpoint source} (g : Retention X D)
    (same : D.SameCalculatedFields D') (hD : F₀.Earlier D) (hD' : F₀.Earlier D') :
    ∃ g' : Retention X D', HEq g'.node g.node ∧ HEq g'.free g.free ∧ HEq g'.ordinary g.ordinary ∧
      HEq g'.slot g.slot := by
  have nD := hD.oldNode
  have nD' := hD'.oldNode
  obtain ⟨kD, fD⟩ := hD.oldFree
  obtain ⟨kD', fD'⟩ := hD'.oldFree
  obtain ⟨B', H', rfl⟩ := same
  have nEq : H'.endpoint.oldNode = D.oldNode := eq_of_heq (nD'.symm.trans nD)
  have fEq : ∀ j, H'.endpoint.oldFree j = D.oldFree j := by
    intro j
    apply Fin.ext
    have a := congrArg Fin.val (fD j)
    have c := congrArg Fin.val (fD' j)
    simp only [Fin.val_cast] at a c
    exact c.symm.trans a
  let g' : Retention X H'.endpoint :=
    { node := g.node
      free := g.free
      ordinary := g.ordinary
      slot := g.slot
      zero := g.zero
      base := g.base
      original := fun i => by rw [nEq]; exact g.original i
      oldFree := fun i => by rw [fEq]; exact g.oldFree i
      freeNode := g.freeNode
      dependent := g.dependent
      coefficients := g.coefficients
      unused := g.unused }
  exact ⟨g', HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The record of a quiet cut passes to a copy of the chart before it on the
same calculated fields and the same first chart, whose anchors move by a
vanishing amount on the free inputs and keep the original free inputs: the
comparison of the first chart is read at the copy, on the moved clock. -/
theorem _root_.Hilbert16.CleanRoom.QuietCut.of_fieldsAt {N N' : ℕ} {y : Position source N}
    {y' : Position source N'} {F₀ : Endpoint source} (record : QuietCut y)
    {x : ℕ → Space (y.before.n + y.before.k)} {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (fields : y.before.FieldsAt y'.before x τ) (instr : y'.instruction = y.instruction)
    (hD : F₀.Earlier y.before) (hD' : F₀.Earlier y'.before)
    (close : Tendsto (fun a => y.before.field.freeInput (x a) -
      y.before.field.freeInput (y.before.anchors.point (τ a))) atTop (𝓝 0))
    (fixed : ∀ a i, y.before.field.freeInput (x a) (y.before.oldFree i) =
      y.before.field.freeInput (y.before.anchors.point (τ a)) (y.before.oldFree i)) :
    QuietCut y' := by
  rcases y' with ⟨b', i', f', s'⟩
  obtain ⟨B'', H'', hb', _, hB, _⟩ := fields
  subst hb'
  subst hB
  change i' = y.instruction at instr
  subst instr
  intro U W hy
  obtain ⟨M, g, t, ht, cl, orig, rec⟩ := record U W hy
  obtain ⟨g', _, gf, go, _⟩ := reanchor_right g ⟨B'', H'', rfl⟩ hD hD'
  have hp : ∀ z : Space (y.before.n + y.before.k), g'.project z = g.project z := by
    intro z
    rcases g' with ⟨gnode', gfree', gord', gslot', gzero', gbase', gorig', goldF', gfN', gdep', gcoef', gunused'⟩
    obtain rfl : gfree' = g.free := eq_of_heq gf
    obtain rfl : gord' = g.ordinary := eq_of_heq go
    rfl
  have anc : H''.endpoint.anchors.point = B''.point := rfl
  have e1 : ∀ (z : Space (y.before.n + y.before.k)) (l : Fin M.first.k),
      M.first.field.freeInput (g.project z) l = y.before.field.freeInput z (g.free l) := by
    intro z l
    rw [freeInput_project]
  refine ⟨M, g', t ∘ τ, ht.comp hτ, ?_, ?_, fun V => ?_⟩
  · simp only [hp, anc]
    have h1 : Tendsto (fun a => fun l => y.before.field.freeInput (B''.point a) (g.free l) -
        y.before.field.freeInput (y.before.anchors.point (τ a)) (g.free l)) atTop (𝓝 0) :=
      tendsto_pi_nhds.2 fun l => by
        have c := (tendsto_pi_nhds.1 close) (g.free l)
        simpa only [Pi.sub_apply, Pi.zero_apply] using c
    have h2 := cl.comp hτ.tendsto_atTop
    have sum := h1.add h2
    rw [add_zero] at sum
    refine sum.congr fun a => ?_
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, e1]
    exact sub_add_sub_cancel _ _ _
  · filter_upwards [hτ.tendsto_atTop.eventually orig] with a ha i
    simp only [hp, anc]
    have e1 : ∀ z : Space (y.before.n + y.before.k),
        M.first.field.freeInput (g.project z) (M.first.oldFree i) =
          y.before.field.freeInput z (y.before.oldFree i) := by
      intro z
      rw [freeInput_project]
      dsimp only
      rw [g.oldFree]
    rw [e1, fixed a i, ← e1]
    exact ha i
  · filter_upwards [rec V] with a ha adm
    refine ha ?_
    unfold FreeAdmitted at adm ⊢
    rwa [hp] at adm

end Retention

namespace Retention

variable {X D D' : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The comparison data read at a chart with the same calculated fields and
the same root input map keep every comparison which reads no anchors. -/
theorem shift_basic {g : Retention X D} {g' : Retention X D'} {x : ℕ → Space (D.n+D.k)} {t : ℕ → ℕ}
    (fields : D.FieldsAt D' x t) (input : HEq D'.input D.input)
    (hn : HEq g'.node g.node) (hf : HEq g'.free g.free) (ho : HEq g'.ordinary g.ordinary)
    (hs : HEq g'.slot g.slot) :
    (g.MatchesAlongFree → g'.MatchesAlongFree) ∧ (g.FrontMatch → g'.FrontMatch) ∧
    (MapsTo g.project D.field.core.realDomain X.field.core.realDomain →
      MapsTo g'.project D'.field.core.realDomain X.field.core.realDomain) ∧
    (g.Passive → g'.Passive) ∧ (∀ i, g.arrays i → g'.arrays i) ∧
    (∀ i, g.quietWithNames i → g'.quietWithNames i) := by
  obtain ⟨B', H', rfl, _, _, _⟩ := fields
  rcases g' with ⟨node', free', ord', slot', zero', base', orig', oldF', fN', dep', coef', unused'⟩
  obtain rfl : node' = g.node := eq_of_heq hn
  obtain rfl : free' = g.free := eq_of_heq hf
  obtain rfl : ord' = g.ordinary := eq_of_heq ho
  obtain rfl : slot' = g.slot := eq_of_heq hs
  have inp : H'.endpoint.input = D.input := eq_of_heq input
  refine ⟨?along, ?front, fun h => h, fun h => h, fun _ h => h, fun _ h => h⟩
  case along =>
    intro h W
    filter_upwards [h W] with a ha adm
    filter_upwards [ha adm] with z hz
    obtain ⟨d1, d2, d3, d4⟩ := hz
    exact ⟨d1, d2, by rw [inp]; exact d3, d4⟩
  case front =>
    rintro ⟨h, erase, he⟩
    refine ⟨?_, erase, he⟩
    intro W
    filter_upwards [h W] with a ha adm
    filter_upwards [ha adm] with z hz
    obtain ⟨d1, d2, d3, d4⟩ := hz
    exact ⟨d1, d2, by rw [inp]; exact d3, d4⟩

set_option backward.isDefEq.respectTransparency false in
/-- A stage comparison read at the moved anchors, on the moved clock. -/
theorem SameStage.shift {g : Retention X D} {g' : Retention X D'} {s τ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ}
    (h : g.SameStage s) (passive : g.Passive) (hτ : StrictMono τ)
    (fields : D.FieldsAt D' (fun a => D.anchors.point (τ a) + firstShift (D.n - X.n) (ε a)) τ)
    (input : HEq D'.input D.input)
    (hn : HEq g'.node g.node) (hf : HEq g'.free g.free) (ho : HEq g'.ordinary g.ordinary)
    (hs : HEq g'.slot g.slot) : g'.SameStage (s ∘ τ) := by
  obtain ⟨B', H', rfl, _, points, clock⟩ := fields
  rcases g' with ⟨node', free', ord', slot', zero', base', orig', oldF', fN', dep', coef', unused'⟩
  obtain rfl : node' = g.node := eq_of_heq hn
  obtain rfl : free' = g.free := eq_of_heq hf
  obtain rfl : ord' = g.ordinary := eq_of_heq ho
  obtain rfl : slot' = g.slot := eq_of_heq hs
  have inp : H'.endpoint.input = D.input := eq_of_heq input
  obtain ⟨mono, anch, idx, ⟨r, hr, room⟩, arr⟩ := h
  have anchorsE : H'.endpoint.anchors.point =
      fun a => D.anchors.point (τ a) + firstShift (D.n - X.n) (ε a) := points
  refine ⟨mono.comp hτ, ?_, ?_, ⟨r, hr, ?_⟩, arr⟩
  · filter_upwards [hτ.tendsto_atTop.eventually anch] with a ha
    change g.project (H'.endpoint.anchors.point a) = X.anchors.point (s (τ a))
    rw [anchorsE]
    change g.project (D.anchors.point (τ a) + firstShift (n := D.n) (k := D.k) (D.n - X.n) (ε a)) = _
    rw [project_add_firstShift g passive]
    exact ha
  · filter_upwards [hτ.tendsto_atTop.eventually idx] with a ha
    change H'.endpoint.index a = X.index (s (τ a))
    rw [clock]
    exact ha
  · filter_upwards [hτ.tendsto_atTop.eventually room] with a ha
    obtain ⟨ε', hε', all⟩ := ha
    refine ⟨ε', hε', fun z hz hfree => ?_⟩
    have freeEq : H'.endpoint.field.freeInput (H'.endpoint.anchors.point a) =
        D.field.freeInput (D.anchors.point (τ a)) := by
      rw [anchorsE]
      funext j
      change D.anchors.point (τ a) (Fin.natAdd D.n j) + firstShift (n := D.n) (k := D.k) (D.n - X.n) (ε a) (Fin.natAdd D.n j) =
        D.anchors.point (τ a) (Fin.natAdd D.n j)
      rw [firstShift_right, add_zero]
    obtain ⟨d1, d2, d3, d4, d5⟩ := all z hz (by rw [← freeEq]; exact hfree)
    exact ⟨d1, d2, by rw [inp]; exact d3, d4, d5⟩

/-- The front clause of a comparison read at a copy holding a selection and a
correction in front. -/
theorem FrontRoom.shift {g : Retention X D} {g' : Retention X D'} {x : ℕ → Space (D.n+D.k)} {t : ℕ → ℕ}
    (h : g.FrontRoom) (fields : D.FieldsAt D' x t) (input : HEq D'.input D.input)
    (instr : D'.instructions = [.select, .adjust] ++ D.instructions)
    (hn : HEq g'.node g.node) (hf : HEq g'.free g.free) (ho : HEq g'.ordinary g.ordinary)
    (hs : HEq g'.slot g.slot) : g'.FrontRoom := by
  have basic := shift_basic (g := g) (g' := g') fields input hn hf ho hs
  intro front
  obtain ⟨all, fm, maps⟩ := h front
  refine ⟨fun i hi => ?_, basic.2.1 fm, basic.2.2.1 maps⟩
  rw [instr] at hi
  simp only [List.cons_append, List.nil_append, List.mem_cons] at hi
  rcases hi with rfl | rfl | hi
  · exact .inl trivial
  · exact .inr rfl
  · exact all i hi

end Retention

/-- A row is read on the calculated fields alone. -/
theorem EndRow.of_fields {U V : Endpoint source} {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}
    (fields : U.FieldsAt V x t) {e : ℕ} {f : Space e → ℝ} {i : ℕ} (row : EndRow U e f i) :
    EndRow V e f i := by
  obtain ⟨_, _, rfl, _⟩ := fields
  exact row

theorem Endpoint.Earlier.length_le {U V : Endpoint source} (h : U.Earlier V) : U.path.length ≤ V.path.length := by
  have read := congrArg List.length h.instructions_eq
  simp only [List.length_take, Endpoint.instructions, List.length_map] at read
  omega

namespace Retention

variable {X D D' : Endpoint source}

/-- A prefix of the chart and its copy in the copy, with the comparison of the
first charts read there. -/
private theorem front_copy {e : ℕ} (sc : D.ShiftCopy e D') {R : Endpoint source}
    (RD : R.Earlier D) :
    ∃ (R' : Endpoint source) (τ : ℕ → ℕ) (ε : ℕ → ℕ → ℝ), StrictMono τ ∧ R'.Earlier D' ∧
      R.FieldsAt R' (fun a => R.anchors.point (τ a) + firstShift e (ε a)) τ ∧ R.ShiftCopy e R' ∧
      (D.atStep 0).Earlier R ∧ (D.atStep 0).Earlier R' := by
  have hr : R.path.length ≤ D.path.length := RD.length_le
  have eqR : D.atStep R.path.length = R := RD.atStep_length
  have scR := sc.atStep hr
  obtain ⟨len, first, instr, front, stages, pairs⟩ := sc
  obtain ⟨τ, ε, hτ, fr₀⟩ := stages R.path.length hr
  have fr := Endpoint.fields_congr eqR rfl fr₀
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
theorem FrontStage.shift {e : ℕ} {g : Retention X D} {g' : Retention X D'} {s τ : ℕ → ℕ}
    {ε : ℕ → ℕ → ℝ} (h : g.FrontStage s) (sc : D.ShiftCopy e D') (size : D.n - X.n = e)
    (hτ : StrictMono τ)
    (fields : D.FieldsAt D' (fun a => D.anchors.point (τ a) + firstShift e (ε a)) τ)
    (hn : HEq g'.node g.node) (hf : HEq g'.free g.free) (ho : HEq g'.ordinary g.ordinary)
    (hs : HEq g'.slot g.slot) : g'.FrontStage (s ∘ τ) := by
  subst size
  have input := sc.input
  have basic := shift_basic (g := g) (g' := g') fields input hn hf ho hs
  have nD : D'.n = D.n := fields.n_eq
  obtain ⟨same, passive, along, room, ⟨Q, g₀, ⟨QD, Qfront⟩, fm, ins, maps⟩, rows⟩ := h
  refine ⟨SameStage.shift same passive hτ fields input hn hf ho hs, basic.2.2.2.1 passive, basic.1 along,
    FrontRoom.shift room fields input sc.2.2.1 hn hf ho hs, ?_, ?_⟩
  · obtain ⟨Q', τq, εq, _, QD', fq, scQ, F₀Q, F₀Q'⟩ := front_copy sc QD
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
    obtain ⟨R', τr, εr, _, RD', fr, scR, -, -⟩ := front_copy sc RD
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

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of two instructions is read on the calculated fields. -/
theorem step_shift {U V V' : Endpoint source} {g : Retention U V} {g' : Retention U V'}
    {x : ℕ → Space (V.n+V.k)} {t : ℕ → ℕ} (fields : V.FieldsAt V' x t)
    (hn : HEq g'.node g.node) (hf : HEq g'.free g.free)
    (ho : HEq g'.ordinary g.ordinary) (hs : HEq g'.slot g.slot) {i j : Instruction}
    (h : g.step i j) : g'.step i j := by
  obtain ⟨B', H', rfl, _⟩ := fields
  rcases g' with ⟨node', free', ord', slot', zero', base', orig', oldF', fN', dep', coef', unused'⟩
  obtain rfl : node' = g.node := eq_of_heq hn
  obtain rfl : free' = g.free := eq_of_heq hf
  obtain rfl : ord' = g.ordinary := eq_of_heq ho
  obtain rfl : slot' = g.slot := eq_of_heq hs
  exact h

/-- The values of two order embeddings equal up to their index types. -/
private theorem slot_val_of_heq {a b b' : ℕ} {f : Fin a ↪o Fin b} {f' : Fin a ↪o Fin b'}
    (h : HEq f' f) (hb : b' = b) (j : Fin a) : (f' j).val = (f j).val := by
  subst hb
  rw [eq_of_heq h]

end Retention


namespace Endpoint

/-- A position of the chart and the position two later in the copy: the same
instruction, the same map into the end, and the matching stages before them. -/
theorem ShiftCopy.position {e : ℕ} {D D' : Endpoint source} (sc : D.ShiftCopy e D') {k : ℕ}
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

set_option backward.isDefEq.respectTransparency false in
/-- A paired operation read at the copies of its stage and of the chart. -/
theorem StepVia.shift {p : Retention X D} {p' : Retention X D'} {sub τ : ℕ → ℕ}
    {ε : ℕ → ℕ → ℝ} {x : Position source (X.n+X.k)} {y : Position source (D.n+D.k)}
    {y' : Position source (D'.n+D'.k)} {g : Retention x.before y.before}
    {g' : Retention x.before y'.before} {t τ₁ : ℕ → ℕ} {ε₁ : ℕ → ℕ → ℝ}
    (st : p.StepVia sub x y g t) (hτ : StrictMono τ) (hτ₁ : StrictMono τ₁)
    (fields : D.FieldsAt D' (fun a => D.anchors.point (τ a) + firstShift (D.n - X.n) (ε a)) τ)
    (fieldsY : y.before.FieldsAt y'.before
      (fun a => y.before.anchors.point (τ₁ a) + firstShift (y.before.n - x.before.n) (ε₁ a)) τ₁)
    (inputY : HEq y'.before.input y.before.input)
    (instr : y'.instruction = y.instruction) (maps : HEq y'.input y.input)
    (hy : y ∈ D.path) (hy' : y' ∈ D'.path)
    (pn : HEq p'.node p.node) (pf : HEq p'.free p.free) (po : HEq p'.ordinary p.ordinary)
    (ps : HEq p'.slot p.slot)
    (gn : HEq g'.node g.node) (gf : HEq g'.free g.free) (go : HEq g'.ordinary g.ordinary)
    (gs : HEq g'.slot g.slot) :
    p'.StepVia (sub ∘ τ) x y' g' (t ∘ τ₁) := by
  obtain ⟨same, ins, stp, slots, absorb, clock, along, cut⟩ := st
  have same' := SameStage.shift same ins.2.2.1 hτ₁ fieldsY inputY gn gf go gs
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
    exact ⟨j, hj, by rw [slot_val_of_heq ps (by rw [dD]), slot_val_of_heq gs (by rw [dY])]; exact hv⟩
  · revert absorb
    generalize x.instruction = i
    cases i <;> intro h <;> try trivial
    obtain ⟨j, hj, hv⟩ := h
    exact ⟨j, hj, by rw [slot_val_of_heq ps (by rw [dD]), dY]; exact hv⟩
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

end Retention

namespace Retention

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
mutual
/-- A closed start which inserts `e > 0` ordinary inputs in front is closed at
the copy of its new chart, on the moved clock, with the same comparison data. -/
theorem Closed.shift {e : ℕ} (he : 0 < e) {X D D' : Endpoint source} {g : Retention X D}
    {g' : Retention X D'} {s τ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ} {strict : Bool}
    (c : g.Closed s strict) (size : D.n - X.n = e) (sc : D.ShiftCopy e D') (hτ : StrictMono τ)
    (fields : D.FieldsAt D' (fun a => D.anchors.point (τ a) + firstShift e (ε a)) τ)
    (hn : HEq g'.node g.node) (hf : HEq g'.free g.free) (ho : HEq g'.ordinary g.ordinary)
    (hs : HEq g'.slot g.slot) : g'.Closed (s ∘ τ) strict :=
  match c with
  | .unchanged _ => absurd size (by omega)
  | .stage here pairs => by
    have top := ClosedPairs.shift he pairs size sc hτ fields hn hf ho hs 0 List.drop_zero.symm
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
    refine .stage (FrontStage.shift here sc size hτ fields hn hf ho hs) ?_
    rw [split]
    exact .quiet (cutRecord := QuietCut.of_select i₀) (cutPlaced := fun _ hns _ => absurd i₀ hns)
      (by rw [i₀]; exact ⟨trivial, trivial⟩) (fun _ => .inl rfl) (.frontAdjust i₁ top)
  termination_by structural c

/-- The pairs of a closed start, from a stage of the new chart on, read at the
copy two operations later. -/
theorem ClosedPairs.shift {e : ℕ} (he : 0 < e) {X D D' : Endpoint source} {g : Retention X D}
    {g' : Retention X D'} {s τ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ} {front last strict : Bool}
    {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
    (c : ClosedPairs g s front last xs ys strict) (size : D.n - X.n = e) (sc : D.ShiftCopy e D')
    (hτ : StrictMono τ)
    (fields : D.FieldsAt D' (fun a => D.anchors.point (τ a) + firstShift e (ε a)) τ)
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
    obtain ⟨τk, εk, hτk, fk₀⟩ := sc.2.2.2.2.1 k hkle
    have fk := Endpoint.fields_congr yb.symm yb'.symm fk₀
    rw [← yb, ← yb'] at scK
    have size₁ : y.before.n - x.before.n = e := by rw [step.2.1.2.2.2, size]
    have F₀ : (D.atStep 0).Earlier y.before := by
      rw [yb]
      exact D.atStep_mono (Nat.zero_le _) hkle
    have F₀' : (D.atStep 0).Earlier D'.path[k+2].before := by
      rw [yb', ← sc.2.1]
      exact D'.atStep_mono (Nat.zero_le _) hk'.le
    obtain ⟨g₁', h₁, h₂, h₃, h₄⟩ := reanchor_right g₁ fk.same F₀ F₀'
    have closed' := Closed.shift he closed size₁ scK hτk fk h₁ h₂ h₃ h₄
    have room' := FrontRoom.shift room fk scK.input scK.2.2.1 h₁ h₂ h₃ h₄
    have fields' : D.FieldsAt D' (fun a => D.anchors.point (τ a) + firstShift (D.n - X.n) (ε a)) τ := by
      rw [size]
      exact fields
    have fk' : y.before.FieldsAt D'.path[k+2].before
        (fun a => y.before.anchors.point (τk a) + firstShift (y.before.n - x.before.n) (εk a)) τk := by
      rw [size₁]
      exact fk
    have step' := StepVia.shift step hτ hτk fields' fk' scK.input instr maps
      (List.mem_of_getElem? hy) (List.mem_of_getElem? hy') hn hf ho hs h₁ h₂ h₃ h₄
    have dEq : D'.path[k+2].before.d = y.before.d := fk.d_eq
    have rest' := ClosedPairs.shift he rest size sc hτ fields hn hf ho hs (k+1) hys₁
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
    obtain ⟨τk, εk, hτk, fk₀⟩ := sc.2.2.2.2.1 k hkle
    have fk := Endpoint.fields_congr yb.symm yb'.symm fk₀
    have F₀ : (D.atStep 0).Earlier y.before := by
      rw [yb]
      exact D.atStep_mono (Nat.zero_le _) hkle
    have F₀' : (D.atStep 0).Earlier D'.path[k+2].before := by
      rw [yb', ← sc.2.1]
      exact D'.atStep_mono (Nat.zero_le _) hk'.le
    have record : QuietCut D'.path[k+2] := QuietCut.of_fieldsAt qr hτk fk instr F₀ F₀'
      (tendsto_const_nhds.congr fun a => by
        funext l
        simp [RealPacketField.freeInput])
      (fun a i => by simp [RealPacketField.freeInput])
    have basic := shift_basic (g := g) (g' := g') fields sc.input hn hf ho hs
    exact .quiet (cutRecord := record)
      (cutPlaced := fun hF hns hs => cp (by rw [← instr]; exact hF) (by rw [← instr]; exact hns) hs)
      (by rw [instr]; exact basic.2.2.2.2.2 _ extra) placed
      (ClosedPairs.shift he rest size sc hτ fields hn hf ho hs (k+1) hys₁)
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
      (ClosedPairs.shift he rest size sc hτ fields hn hf ho hs (k+1) hys₁)
  termination_by structural c
end

end Retention

#print axioms QuietCut.of_fieldsAt
#print axioms Endpoint.ShiftCopy.atStep
#print axioms Endpoint.ShiftCopy.input
#print axioms Endpoint.ShiftCopy.position
#print axioms Retention.project_add_firstShift
#print axioms Retention.reanchor_right
#print axioms Retention.shift_basic
#print axioms Retention.SameStage.shift
#print axioms Retention.FrontRoom.shift
#print axioms Retention.FrontStage.shift
#print axioms Retention.step_shift
#print axioms Retention.StepVia.shift
#print axioms Retention.Closed.shift
#print axioms Retention.ClosedPairs.shift

end Hilbert16.CleanRoom
