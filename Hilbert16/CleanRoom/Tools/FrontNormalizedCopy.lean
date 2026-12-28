import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.FrontNormalization
import Hilbert16.CleanRoom.Tools.MatchedThicknessPrefix
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.QuietAnchorReading
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SectionResponse
import Hilbert16.CleanRoom.Tools.SectionResponseVisible
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The front normalized calculation read again

A front run of selections and product cuts keeps the counts of the ordinary
inputs and of the names, and reads every input in place. A calculation on a
closed start whose tail after the section holds selections and product cuts is
therefore read again on the normalized start, whose tail holds selections only,
with the cuts as its first changes: the normalized calculation has the same
counts at its start, the same inputs, the same retention maps and the same hits
along a selection of the old end, its list extends the old list by the cuts, and
every shaped old change stands at its place after the cuts on a selection of its
old stage. The charges of a calculation read again need only the named stores of
the start, since the scales at the hits are read at the end.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:35–58,233–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

private theorem front_follows_keeps (tail : List Instruction)
    (all : ∀ i ∈ tail, i.Front) (j : InputPlace) :
    Follows Instruction.keeps tail j j := by
  induction tail with
  | nil => rfl
  | cons i tail ih =>
    have front := all i List.mem_cons_self
    have keep : Instruction.keeps i j j := by
      cases i <;> simp_all [Instruction.Front, Instruction.keeps]
    exact ⟨j, keep, ih (fun i hi => all i (List.mem_cons_of_mem _ hi))⟩

private theorem follows_fits_front : ∀ (tail : List Instruction), (∀ i ∈ tail, i.Front) →
    ∀ a c : ℕ, Follows Instruction.fits tail a c → a = c
  | [], _, _, _, h => h
  | i :: tail, all, a, c, ⟨l, hl, rest⟩ => by
    have front := all i List.mem_cons_self
    have here : a = l := by
      cases i <;> first | exact hl | exact False.elim front
    exact here.trans (follows_fits_front tail (fun j hj => all j (List.mem_cons_of_mem _ hj)) l c rest)

private theorem d_eq_sum (E : Endpoint source) :
    E.d = (E.instructions.map Instruction.scalarStores).sum := by
  rw [← E.scalarStores]
  simp [Position.scalarStores, Endpoint.instructions, List.map_map, Function.comp_def]

variable {K I : Endpoint source}

/-- A front run of selections and product cuts keeps the counts of the ordinary
inputs and of the names. -/
theorem Earlier.front_counts (h : K.Earlier I) (rest : List Instruction)
    (steps : I.instructions = K.instructions ++ rest) (front : ∀ i ∈ rest, i.Front) :
    I.n = K.n ∧ I.d = K.d := by
  constructor
  · obtain ⟨_, fits, _⟩ := I.retained_suffixes K h
    have suffix : I.instructions.drop K.instructions.length = rest := by rw [steps, List.drop_left]
    rw [suffix] at fits
    exact (follows_fits_front rest front K.n I.n fits).symm
  · rw [d_eq_sum I, d_eq_sum K, steps, List.map_append, List.sum_append]
    have zero : (rest.map Instruction.scalarStores).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have fi := front i hi
      cases i <;> first | rfl | exact False.elim fi
    rw [zero, Nat.add_zero]

/-- A front run of selections and product cuts reads every input in place. -/
theorem Earlier.front_input (h : K.Earlier I) (rest : List Instruction)
    (steps : I.instructions = K.instructions ++ rest) (front : ∀ i ∈ rest, i.Front) :
    HEq (K.inputAt I h) (@id (Space (K.n + K.k))) := by
  have hn := (h.front_counts rest steps front).1
  have hk : I.k = K.k := (congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) h.frame_eq).symm
  have maps := I.retained_suffixes K h
  have suffix : I.instructions.drop K.instructions.length = rest := by rw [steps, List.drop_left]
  rw [suffix] at maps
  obtain ⟨_, _, read⟩ := maps
  obtain ⟨Tag', m', k', n', d', F', b', slots', anchors', history'⟩ := I
  change n' = K.n at hn
  change k' = K.k at hk
  subst hn hk
  apply heq_of_eq
  funext x j
  have eq := (read (InputPlace.ofIndex j) (InputPlace.ofIndex j) (front_follows_keeps rest front _)
    (InputPlace.valid_index j)).2 x
  rwa [InputPlace.read_index, InputPlace.read_index] at eq

private theorem foldl_remember_front {M : ℕ} : ∀ (rest : List Instruction), (∀ i ∈ rest, i.Front) →
    ∀ f : ℕ → Option (Space M), rest.foldl Factors.remember f = f
  | [], _, _ => rfl
  | i :: rest, front, f => by
    have fi := front i List.mem_cons_self
    have step : Factors.remember f i = f := by
      cases i <;> first | rfl | exact False.elim fi
    rw [List.foldl_cons, step]
    exact foldl_remember_front rest (fun j hj => front j (List.mem_cons_of_mem _ hj)) f

/-- Selections and product cuts name no stores. -/
theorem named_front (M : ℕ) (ps rest : List Instruction) (front : ∀ i ∈ rest, i.Front) :
    Factors.named M (ps ++ rest) = Factors.named M ps := by
  rw [Factors.named_append]
  exact foldl_remember_front rest front _

end Endpoint

namespace Segment

variable {X J E X' J' E' : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The charges of a calculation read again, from a start with the same named
stores, along the selection: the scales at the hits are read at the end. -/
theorem QuietCopy.charges_end {C : Segment X J E} {D : Segment X' J' E'} {s t : ℕ → ℕ}
    (q : C.QuietCopy D s t) (named : ∀ M, Factors.named M J'.instructions = Factors.named M J.instructions)
    {ρ ρ' : ℕ → ℝ} (width : ∀ a, D.hitScale ρ' a = C.hitScale ρ (t a)) (h : C.chargesAtHits ρ) :
    D.chargesAtHits ρ' := by
  have hD := D.scale_at_suffix (Or.inl rfl) D.sameFlag
  have hC := C.scale_at_suffix (Or.inl rfl) C.sameFlag
  obtain ⟨physical, final, ht, hn, hk, hm, hd, flag, _, _, map, changes, _, _, _, _⟩ := q
  obtain ⟨BX, HX, rfl, _, _, _⟩ := physical
  obtain ⟨BE, HE, rfl, _, pointsE, _⟩ := final
  obtain ⟨Tag', m', k', n', d', F', b', slots', anchors', history'⟩ := J'
  change n' = J.n at hn
  change k' = J.k at hk
  change m' = J.m at hm
  change d' = J.d at hd
  subst hn hk hm hd
  change HEq F' J.F at flag
  obtain rfl := eq_of_heq flag
  have castRfl : (C.changes.map (Change.cast (rfl : J.m = J.m) (rfl : J.k = J.k))) = C.changes := by
    have eq : Change.cast (rfl : J.m = J.m) (rfl : J.k = J.k) = id := funext fun _ => rfl
    rw [eq, List.map_id]
  rw [castRfl] at changes
  intro γ mem
  rw [changes.inventory J.F named] at mem
  refine ((h γ mem).comp_strictMono ht).congr (fun a => ?_) (fun a => width a)
  have eD := congrFun hD a
  have eC := congrFun hC (t a)
  simp only [Function.comp_apply]
  rw [← eD, ← eC]
  funext l
  simp only [Segment.hitAt, Endpoint.inputAt_refl, id]
  change E.field.scale (BE.point a) _ = _
  rw [pointsE]
  rfl

end Segment

namespace Segment

variable {W J Z I E : Endpoint source}

private theorem sig_heq {X Y : Σ m k : ℕ, FlagSignature m k} (h : X = Y) : HEq X.2.2 Y.2.2 := by
  subst h
  rfl

private theorem heq_comp_of_id {α β γ : Type} {f : β → γ} {g : α → β} (hb : β = γ)
    (hf : HEq f (@id γ)) : HEq (f ∘ g) g := by
  subst hb
  rw [eq_of_heq hf]
  rfl

private theorem position_heq {Z D D' : Endpoint source} (p : Retention Z D) (p' : Retention Z D')
    (hn : D'.n = D.n) (hk : D'.k = D.k) (pp : p.Passive) (pp' : p'.Passive) (hf : HEq p'.free p.free) :
    HEq p'.position p.position := by
  obtain ⟨Tag', m', k', n', d', F', b', slots', anchors', history'⟩ := D'
  change n' = D.n at hn
  change k' = D.k at hk
  subst hn hk
  have ef := eq_of_heq hf
  have eo : ∀ j, p'.ordinary j = p.ordinary j := fun j => Fin.ext (by rw [pp'.1 j, pp.1 j])
  apply heq_of_eq
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Retention.position, Fin.addCases_left]
    rw [eo j]
  · simp only [Retention.position, Fin.addCases_right, ef]

private theorem input_heq {Z D D' : Endpoint source} {N N' : ℕ} (p : Retention Z D) (p' : Retention Z D')
    (f : Space N → Space (D.n + D.k)) (f' : Space N' → Space (D'.n + D'.k)) (hN : N' = N)
    (hn : D'.n = D.n) (hk : D'.k = D.k) (pp : p.Passive) (pp' : p'.Passive) (hf : HEq p'.free p.free)
    (hmap : HEq f' f) :
    HEq (fun x => p'.project (f' x)) (fun x => p.project (f x)) := by
  obtain ⟨Tag', m', k', n', d', F', b', slots', anchors', history'⟩ := D'
  change n' = D.n at hn
  change k' = D.k at hk
  subst hn hk hN
  obtain rfl := eq_of_heq hmap
  have ef := eq_of_heq hf
  have eo : ∀ j, p'.ordinary j = p.ordinary j := fun j => Fin.ext (by rw [pp'.1 j, pp.1 j])
  apply heq_of_eq
  funext x i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Retention.project, Fin.append_left]
    rw [eo j]
  · simp only [Retention.project, Fin.append_right, ef]

private theorem slot_heq {a b c : ℕ} (hb : b = a) (hc : c = a) (f : Fin (a+1) ↪o Fin (b+1))
    (g : Fin (a+1) ↪o Fin (c+1)) : HEq f g := by
  subst hb hc
  apply heq_of_eq
  apply OrderEmbedding.range_inj_of_wellFoundedLT.mp
  rw [Set.range_eq_univ.mpr (Finite.injective_iff_surjective.mp f.injective),
    Set.range_eq_univ.mpr (Finite.injective_iff_surjective.mp g.injective)]

private theorem front_changes_length {m' k' : ℕ} (rest : List Instruction) :
    ((rest.map (Instruction.frontChange m' k')).flatMap Change.instructions).length = rest.length := by
  induction rest with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, List.flatMap_cons, List.length_append, ih, List.length_cons]
    rcases i.frontChange_cases (m' := m') (k' := k') with h | ⟨l, U, W, h⟩ <;> rw [h] <;>
      simp only [Change.instructions, List.length_singleton] <;> omega

private theorem front_changes_quiet {m' k' : ℕ} (rest : List Instruction) :
    ∀ c ∈ rest.map (Instruction.frontChange m' k'), c.SelectOrCut := by
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  rcases i.frontChange_cases (m' := m') (k' := k') with h | ⟨l, U, W, h⟩ <;> rw [h] <;> trivial

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- A calculation on a closed start whose tail after the section holds selections
and product cuts, read again on the normalized start whose tail holds selections
only, with the cuts as first changes: the same counts at the start, the same
inputs, retention maps and hits along a selection of the end, the old list
extended by the cuts, every shaped old change at its place after the cuts on a
selection of its old stage, and the same named stores of the start. -/
theorem front_normalized_copy_of_strict (S : Segment Z I E) (strict : StrictMono S.index) (closed : S.retention.Closed S.clock)
    (quiet : S.retention.NoQuietStores)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select) :
    ∃ (U K I₂ E₂ : Endpoint source) (_ : SectionOf U K) (rest : List Instruction) (C : Segment Z I₂ E₂)
      (w : ℕ → ℕ) (q : S.QuietCopy C id w),
      C.retention.Closed C.clock ∧ C.retention.NoQuietStores ∧ C.retention.SectionParents C.clock ∧
      I₂.instructions = K.instructions ++ Instruction.select :: tail ∧ Z.d = I₂.d ∧
      C.index = S.index ∘ w ∧ (∀ i ∈ rest, i.Front) ∧
      C.changes = (rest.filter Instruction.notSelect).map (Instruction.frontChange I₂.m I₂.k) ++
        S.changes.map (Change.cast q.hm.symm q.hk.symm) ∧
      (∀ j c, S.changes[j]? = some c → c.shape.isSome →
        ∃ j' u, C.changes[j']? = some (Change.cast q.hm.symm q.hk.symm c) ∧
          Change.QuietlyExtends (C.changes.take j')
            ((S.changes.map (Change.cast q.hm.symm q.hk.symm)).take j) ∧
          StrictMono u ∧ (S.stage j).SelectedFields (C.stage j') u) ∧
      (∀ M, Factors.named M I₂.instructions = Factors.named M I.instructions) ∧
      (S.ReferenceAligned → C.ReferenceAligned) := by
  obtain ⟨U, K, I₂, E₂, before, qr, t, sec, rest, C, front, σ, w, hm, hk, qcl, ins, names, restSteps,
    restFront, instrI, selK, hσ, idxK, closedC, quietC, parentsC, insC, dZ, changesC, hw, selE, indexC,
    mapsC, idxC, instrE, stagesE⟩ := S.front_normalized_of_strict strict closed quiet sect pick tail steps only
  obtain ⟨hnI, hdI⟩ := before.front_counts rest restSteps restFront
  have hkI : I.k = K.k :=
    (congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) before.frame_eq).symm
  have sel₂ : I₂.n = K.n ∧ I₂.d = K.d ∧ HEq I₂.F K.F := by
    obtain ⟨B, H, rfl, _, _, _⟩ := selK
    exact ⟨rfl, rfl, HEq.rfl⟩
  have hn : I₂.n = I.n := sel₂.1.trans hnI.symm
  have hd : I₂.d = I.d := sel₂.2.1.trans hdI.symm
  have flag : HEq I₂.F I.F := sel₂.2.2.trans (sig_heq before.frame_eq)
  have hb : Space (I.n + I.k) = Space (K.n + K.k) := by rw [hnI, hkI]
  have map : HEq C.atStart S.atStart := by
    refine mapsC.trans ?_
    rw [Endpoint.inputAt_trans before S.earlier]
    exact heq_comp_of_id hb (before.front_input rest restSteps restFront)
  have passS : S.retention.Passive := S.initial.passive_block
  have passC : C.retention.Passive := insC.2.2.1
  have freeH : HEq C.retention.free S.retention.free := insC.2.1.trans ins.2.1
  have nodeH : HEq C.retention.node S.retention.node := insC.1.trans ins.1
  have position : HEq C.retention.position S.retention.position :=
    position_heq S.retention C.retention hn hk.symm passS passC freeH
  have slot : HEq C.retention.slot S.retention.slot :=
    slot_heq dZ.symm (hd.symm.trans dZ.symm) C.retention.slot S.retention.slot
  have hN : E₂.n + E₂.k = E.n + E.k := by
    obtain ⟨B, H, rfl, _, _, _⟩ := selE
    rfl
  have input : HEq C.input S.input :=
    input_heq S.retention C.retention S.atStart C.atStart hN hn hk.symm passS passC freeH map
  have qchanges : Change.QuietlyExtends C.changes (S.changes.map (Change.cast hm hk)) := by
    rw [changesC]
    exact Change.QuietlyExtends.front (front_changes_quiet _) _
  have q : S.QuietCopy C id w :=
    ⟨Endpoint.selectedFields_self Z, selE, hw, hn, hk.symm, hm.symm, hd, flag,
      by rw [indexC]; rfl, input, map, qchanges, position, nodeH, freeH, slot⟩
  have stages : ∀ j c, S.changes[j]? = some c → c.shape.isSome →
      ∃ j' u, C.changes[j']? = some (Change.cast hm hk c) ∧
        Change.QuietlyExtends (C.changes.take j') ((S.changes.map (Change.cast hm hk)).take j) ∧
        StrictMono u ∧ (S.stage j).SelectedFields (C.stage j') u := by
    intro j c hc _
    let fr := (rest.filter Instruction.notSelect).map (Instruction.frontChange I₂.m I₂.k)
    have tk : C.changes.take (fr.length + j) = fr ++ (S.changes.map (Change.cast hm hk)).take j := by
      rw [changesC]
      exact List.take_length_add_append j
    have at_j : C.changes[fr.length + j]? = some (Change.cast hm hk c) := by
      rw [changesC, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_map, hc]
      rfl
    have hl : ((S.changes.take j).flatMap Change.instructions).length ≤
        (S.changes.flatMap Change.instructions).length := by
      have split := congrArg (fun cs => (cs.flatMap Change.instructions).length)
        (List.take_append_drop j S.changes)
      simp only [List.flatMap_append, List.length_append] at split
      omega
    obtain ⟨u, hu, sel⟩ := stagesE _ hl
    refine ⟨fr.length + j, u, at_j, ?_, hu, ?_⟩
    · rw [tk]
      exact Change.QuietlyExtends.front (front_changes_quiet _) _
    · change (E.atStep (I.instructions.length + ((S.changes.take j).flatMap Change.instructions).length)).SelectedFields
        (E₂.atStep (I₂.instructions.length +
          ((C.changes.take (fr.length + j)).flatMap Change.instructions).length)) u
      rw [tk, List.flatMap_append, List.length_append, front_changes_length, ← List.map_take,
        Change.flatMap_cast, ← Nat.add_assoc]
      exact sel
  have named : ∀ M, Factors.named M I₂.instructions = Factors.named M I.instructions := by
    intro M
    have selFront : ∀ i ∈ Instruction.select :: tail, i.Front := by
      intro i hi
      rcases List.mem_cons.mp hi with h | h
      · rw [h]; trivial
      · rw [only i h]; trivial
    rw [instrI, restSteps, Endpoint.named_front M K.instructions _ selFront,
      Endpoint.named_front M K.instructions rest restFront]
  -- a start anchored at its hits stays anchored after the normalization
  have aligned : S.ReferenceAligned → C.ReferenceAligned := by
    intro hS
    have quietRest : ∀ i ∈ I.instructions.drop K.instructions.length, i.keepsInputs := by
      rw [restSteps, List.drop_left]
      intro i hi
      have f := restFront i hi
      cases i <;> first | trivial | exact False.elim f
    have noAdj : Instruction.adjust ∉ I.instructions.drop K.instructions.length := by
      rw [restSteps, List.drop_left]
      intro hi
      exact False.elim (restFront _ hi)
    have kept : K.AnchorsKept I before := Eventually.of_forall (before.anchors_of_quiet quietRest noAdj)
    have hK : K.AnchorsKept E (before.trans S.earlier) :=
      Endpoint.AnchorsKept.trans kept (show I.AnchorsKept E S.earlier from hS)
    obtain ⟨BE, HE, hE, _, ptsE, _⟩ := selE
    subst hE
    obtain ⟨BK, HK, hK2, _, ptsK, _⟩ := selK
    subst hK2
    have map := eq_of_heq mapsC
    filter_upwards [hw.tendsto_atTop.eventually hK] with a ha
    have e := congrFun idxC a
    rw [idxK] at e
    simp only [Function.comp_apply] at e
    show HK.endpoint.inputAt HE.endpoint C.earlier (BE.point a) =
      BK.point (HK.endpoint.indexAt HE.endpoint C.earlier a)
    rw [map, ptsE, ptsK]
    simp only [Function.comp_apply]
    rw [e]
    exact ha
  exact ⟨U, K, I₂, E₂, sec, rest, C, w, q, closedC, quietC, parentsC, instrI, dZ, indexC, restFront,
    changesC, stages, named, aligned⟩

/-- `front_normalized_copy_of_strict` for a calculation with exact hits. -/
theorem front_normalized_copy (S : Segment Z I E) (hits : S.Hits) (closed : S.retention.Closed S.clock)
    (quiet : S.retention.NoQuietStores)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select) :
    ∃ (U K I₂ E₂ : Endpoint source) (_ : SectionOf U K) (rest : List Instruction) (C : Segment Z I₂ E₂)
      (w : ℕ → ℕ) (q : S.QuietCopy C id w),
      C.retention.Closed C.clock ∧ C.retention.NoQuietStores ∧ C.retention.SectionParents C.clock ∧
      I₂.instructions = K.instructions ++ Instruction.select :: tail ∧ Z.d = I₂.d ∧
      C.index = S.index ∘ w ∧ (∀ i ∈ rest, i.Front) ∧
      C.changes = (rest.filter Instruction.notSelect).map (Instruction.frontChange I₂.m I₂.k) ++
        S.changes.map (Change.cast q.hm.symm q.hk.symm) ∧
      (∀ j c, S.changes[j]? = some c → c.shape.isSome →
        ∃ j' u, C.changes[j']? = some (Change.cast q.hm.symm q.hk.symm c) ∧
          Change.QuietlyExtends (C.changes.take j')
            ((S.changes.map (Change.cast q.hm.symm q.hk.symm)).take j) ∧
          StrictMono u ∧ (S.stage j).SelectedFields (C.stage j') u) ∧
      (∀ M, Factors.named M I₂.instructions = Factors.named M I.instructions) ∧
      (S.ReferenceAligned → C.ReferenceAligned) :=
  S.front_normalized_copy_of_strict hits.strict closed quiet sect pick tail steps only

end Segment

#print axioms Endpoint.Earlier.front_counts
#print axioms Endpoint.Earlier.front_input
#print axioms Endpoint.named_front
#print axioms Segment.QuietCopy.charges_end
#print axioms Segment.front_normalized_copy_of_strict
#print axioms Segment.front_normalized_copy

end Hilbert16.CleanRoom
