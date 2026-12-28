import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.FrontExtendValid
import Hilbert16.CleanRoom.Tools.PromotionSelectedAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedChangeAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberLayout
import Hilbert16.CleanRoom.Tools.PromotionSelectedResidualChain
import Hilbert16.CleanRoom.Tools.RegimeIndependentCalculation
import Hilbert16.CleanRoom.Tools.RegimeIndependentStore
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.Retest.PrefixSupport
/-! # A calculation read again with further selections and cuts

A list of changes extends another quietly when it is the other list with
selections and product cuts inserted. Selections and cuts carry no shape, no
restriction and no promotion, and keep every input in its place. A calculation
whose end has the fields of a selection of an old end, whose start has the
counts of the old start, which reads the same inputs, the same retention and the
same hits along the selection, and whose list extends the old list quietly, has
the hits, the layout, the regularity and the stored records of the old
calculation.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:35–58,84–98,233–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Change

/-- A selection or a product cut. -/
def SelectOrCut {m k : ℕ} : Change m k → Prop
  | .select => True
  | .narrow .. => True
  | _ => False

theorem SelectOrCut.shape {m k : ℕ} {c : Change m k} (q : c.SelectOrCut) : c.shape = none := by
  cases c <;> simp_all [SelectOrCut, Change.shape]

/-- The first list is the second with selections and product cuts inserted. -/
inductive QuietlyExtends {m k : ℕ} : List (Change m k) → List (Change m k) → Prop
  | nil : QuietlyExtends [] []
  | keep (c : Change m k) {cs' cs : List (Change m k)} : QuietlyExtends cs' cs →
      QuietlyExtends (c :: cs') (c :: cs)
  | quiet (c : Change m k) {cs' cs : List (Change m k)} : c.SelectOrCut → QuietlyExtends cs' cs →
      QuietlyExtends (c :: cs') cs

namespace QuietlyExtends

variable {m k : ℕ}

theorem refl : ∀ cs : List (Change m k), QuietlyExtends cs cs
  | [] => .nil
  | c :: cs => .keep c (refl cs)

theorem front {pre : List (Change m k)} (hq : ∀ c ∈ pre, c.SelectOrCut) (cs : List (Change m k)) :
    QuietlyExtends (pre ++ cs) cs := by
  induction pre with
  | nil => exact refl cs
  | cons c pre ih =>
    exact .quiet c (hq c (List.mem_cons_self ..)) (ih fun c' h => hq c' (List.mem_cons_of_mem c h))

theorem shapes {cs' cs : List (Change m k)} (h : QuietlyExtends cs' cs) :
    cs'.filterMap Change.shape = cs.filterMap Change.shape := by
  induction h with
  | nil => rfl
  | keep c h ih => rw [List.filterMap_cons, List.filterMap_cons, ih]
  | quiet c q h ih => rw [List.filterMap_cons_none q.shape, ih]

theorem preserves_iff {cs' cs : List (Change m k)} (h : QuietlyExtends cs' cs) (i j : InputPlace) :
    Change.preserves cs' i j ↔ Change.preserves cs i j := by
  unfold Change.preserves
  rw [h.shapes]

theorem noRestriction {cs' cs : List (Change m k)} (h : QuietlyExtends cs' cs)
    (none : ∀ l, Change.restrict l ∉ cs) : ∀ l, Change.restrict l ∉ cs' := by
  induction h with
  | nil => exact none
  | keep c h ih =>
    intro l mem
    rcases List.mem_cons.mp mem with e | mem
    · subst e
      exact none l (List.mem_cons_self ..)
    · exact ih (fun l' h' => none l' (List.mem_cons_of_mem c h')) l mem
  | quiet c q h ih =>
    intro l mem
    rcases List.mem_cons.mp mem with e | mem
    · subst e
      exact q
    · exact ih none l mem

theorem filter_length {cs' cs : List (Change m k)} (h : QuietlyExtends cs' cs) (p : Change m k → Bool)
    (hp : ∀ c, c.SelectOrCut → p c = false) : (cs'.filter p).length = (cs.filter p).length := by
  induction h with
  | nil => rfl
  | keep c h ih => by_cases hc : p c = true <;> simp [List.filter_cons, hc, ih]
  | quiet c q h ih => simp [List.filter_cons, hp c q, ih]

/-- Each old change has a place in the new list, with the new prefix before
it extending the old prefix quietly. -/
theorem old_place {cs' cs : List (Change m k)} (h : QuietlyExtends cs' cs) :
    ∀ {j : ℕ} {c : Change m k}, cs[j]? = some c →
      ∃ j', cs'[j']? = some c ∧ QuietlyExtends (cs'.take j') (cs.take j) := by
  induction h with
  | nil => intro j c hc; simp at hc
  | keep c h ih =>
    intro j c₀ hc
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact ⟨0, by simp, by simpa using QuietlyExtends.nil⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at hc
      obtain ⟨j', at_j, ext⟩ := ih hc
      exact ⟨j' + 1, by rwa [List.getElem?_cons_succ], by
        rw [List.take_succ_cons, List.take_succ_cons]
        exact .keep c ext⟩
  | quiet c q h ih =>
    intro j c₀ hc
    obtain ⟨j', at_j, ext⟩ := ih hc
    exact ⟨j' + 1, by rwa [List.getElem?_cons_succ], by
      rw [List.take_succ_cons]
      exact .quiet c q ext⟩

/-- Each new change is quiet or an old change, with the new prefix before it
extending the old prefix quietly. -/
theorem new_place {cs' cs : List (Change m k)} (h : QuietlyExtends cs' cs) :
    ∀ {j' : ℕ} {c : Change m k}, cs'[j']? = some c →
      c.SelectOrCut ∨ ∃ j, cs[j]? = some c ∧ QuietlyExtends (cs'.take j') (cs.take j) := by
  induction h with
  | nil => intro j c hc; simp at hc
  | keep c h ih =>
    intro j' c₀ hc
    cases j' with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact Or.inr ⟨0, by simp, by simpa using QuietlyExtends.nil⟩
    | succ j' =>
      rw [List.getElem?_cons_succ] at hc
      rcases ih hc with q | ⟨j, at_j, ext⟩
      · exact Or.inl q
      · exact Or.inr ⟨j + 1, by rwa [List.getElem?_cons_succ], by
          rw [List.take_succ_cons, List.take_succ_cons]
          exact .keep c ext⟩
  | quiet c q h ih =>
    intro j' c₀ hc
    cases j' with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact Or.inl q
    | succ j' =>
      rw [List.getElem?_cons_succ] at hc
      rcases ih hc with q' | ⟨j, at_j, ext⟩
      · exact Or.inl q'
      · exact Or.inr ⟨j, at_j, by
          rw [List.take_succ_cons]
          exact .quiet c q ext⟩

end QuietlyExtends

private theorem cast_rfl_list {m k : ℕ} (h₁ : m = m) (h₂ : k = k) (cs : List (Change m k)) :
    cs.map (Change.cast h₁ h₂) = cs := by
  have eq : Change.cast h₁ h₂ = id := funext fun _ => rfl
  rw [eq, List.map_id]

/-- Two places of shaped changes after prefixes with the same shapes are one place. -/
theorem shaped_place_unique {cs : List (Change m k)} {j₁ j₂ : ℕ} {c₁ c₂ : Change m k}
    (h₁ : cs[j₁]? = some c₁) (h₂ : cs[j₂]? = some c₂) (s₁ : c₁.shape.isSome) (s₂ : c₂.shape.isSome)
    (e : (cs.take j₁).filterMap Change.shape = (cs.take j₂).filterMap Change.shape) : j₁ = j₂ := by
  have grow : ∀ {i j : ℕ} {c : Change m k}, cs[i]? = some c → c.shape.isSome → i < j →
      ((cs.take i).filterMap Change.shape).length < ((cs.take j).filterMap Change.shape).length := by
    intro i j c hi hs hij
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨sh, hsh⟩ := Option.isSome_iff_exists.mp hs
    rw [List.take_add, List.filterMap_append, List.length_append, List.drop_eq_getElem_cons hlt, hget,
      List.take_succ_cons, List.filterMap_cons, hsh]
    simp
  rcases lt_trichotomy j₁ j₂ with h | h | h
  · exact absurd (congrArg List.length e) (grow h₁ s₁ h).ne
  · exact h
  · exact absurd (congrArg List.length e).symm (grow h₂ s₂ h).ne

theorem SelectOrCut.named {c : Change m k} (hc : c.SelectOrCut) (M : ℕ) (ps : List Instruction) :
    Factors.named M (ps ++ c.instructions) = Factors.named M ps := by
  cases c <;> simp_all [SelectOrCut, Change.instructions, Factors.named_append, Factors.remember]

theorem SelectOrCut.change_nil {c : Change m k} (hc : c.SelectOrCut) (F : FlagSignature m k)
    (ps : List Instruction) : Factors.change F ps c = [] := by
  cases c <;> simp_all [SelectOrCut, Factors.change, Factors.widthCosts, Factors.scan, Factors.charge,
    Change.instructions]

theorem scan_congr {m k : ℕ} (F : FlagSignature m k) :
    ∀ (l ps ps' : List Instruction), (∀ M, Factors.named M ps = Factors.named M ps') →
      Factors.scan F ps l = Factors.scan F ps' l
  | [], _, _, _ => rfl
  | a :: rest, ps, ps', h => by
    simp only [Factors.scan]
    congr 1
    · cases a <;> simp only [Factors.charge, PacketFormula.exposed, h]
    · exact scan_congr F rest _ _ (fun M => by rw [Factors.named_append, Factors.named_append, h M])

theorem change_congr {m k : ℕ} (F : FlagSignature m k) {ps ps' : List Instruction}
    (h : ∀ M, Factors.named M ps = Factors.named M ps') (c : Change m k) :
    Factors.change F ps c = Factors.change F ps' c := by
  unfold Factors.change
  rw [scan_congr F _ ps ps' h]

/-- A quietly extended list carries the same charges after starts with the
same named stores. -/
theorem QuietlyExtends.inventory {cs' cs : List (Change m k)} (h : QuietlyExtends cs' cs)
    (F : FlagSignature m k) :
    ∀ {ps' ps : List Instruction}, (∀ M, Factors.named M ps' = Factors.named M ps) →
      Factors.inventory F ps' cs' = Factors.inventory F ps cs := by
  induction h with
  | nil => intro _ _ _; rfl
  | keep c h ih =>
    intro ps' ps e
    simp only [Factors.inventory]
    rw [change_congr F e c, ih (ps' := ps' ++ c.instructions) (ps := ps ++ c.instructions)
      (fun M => by rw [Factors.named_append, Factors.named_append, e M])]
  | quiet c q h ih =>
    intro ps' ps e
    simp only [Factors.inventory]
    rw [q.change_nil F ps', List.nil_append]
    exact ih (fun M => by rw [q.named M ps', e M])

end Change

/-- Moderate charges stay moderate along a selection. -/
theorem Factors.moderate.comp_strictMono {m : ℕ} {γ : Space m} {scale : ℕ → Space m} {r : ℕ → ℝ}
    (h : Factors.moderate γ scale r) {t : ℕ → ℕ} (ht : StrictMono t) :
    Factors.moderate γ (scale ∘ t) (r ∘ t) := by
  obtain ⟨N, ev⟩ := h
  exact ⟨N, ht.tendsto_atTop.eventually ev⟩

theorem Factors.moderate.congr {m : ℕ} {γ : Space m} {scale scale' : ℕ → Space m} {r r' : ℕ → ℝ}
    (h : Factors.moderate γ scale r) (hs : ∀ a, scale' a = scale a) (hr : ∀ a, r' a = r a) :
    Factors.moderate γ scale' r' := by
  have e₁ : scale' = scale := funext hs
  have e₂ : r' = r := funext hr
  subst e₁ e₂
  exact h

/-- An endpoint is a selection of itself. -/
theorem Endpoint.selectedFields_self (U : Endpoint source) : U.SelectedFields U id :=
  ⟨U.anchors, U.history, rfl, rfl, rfl, rfl⟩

namespace Segment

variable {X J E X' J' E' : Endpoint source}

/-- A calculation read again along a selection of its end, from a start with the
same counts, with the same inputs, retention and hits, and with selections and
product cuts inserted in its list. -/
structure QuietCopy (C : Segment X J E) (D : Segment X' J' E') (s t : ℕ → ℕ) : Prop where
  physical : X.SelectedFields X' s
  final : E.SelectedFields E' t
  strict : StrictMono t
  hn : J'.n = J.n
  hk : J'.k = J.k
  hm : J'.m = J.m
  hd : J'.d = J.d
  flag : HEq J'.F J.F
  index : s ∘ D.index = C.index ∘ t
  input : HEq D.input C.input
  map : HEq D.atStart C.atStart
  changes : Change.QuietlyExtends D.changes (C.changes.map (Change.cast hm.symm hk.symm))
  position : HEq D.retention.position C.retention.position
  node : HEq D.retention.node C.retention.node
  free : HEq D.retention.free C.retention.free
  slot : HEq D.retention.slot C.retention.slot

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The hits of the calculation read again. -/
theorem QuietCopy.hits {C : Segment X J E} {D : Segment X' J' E'} {s t : ℕ → ℕ}
    (q : C.QuietCopy D s t) (hs : StrictMono s) (hC : C.Hits) : D.Hits := by
  obtain ⟨physical, final, ht, hn, hk, hm, hd, _, index, input, _, _, _, node, free, slot⟩ := q
  obtain ⟨BX, HX, rfl, _, pointsX, _⟩ := physical
  obtain ⟨BE, HE, rfl, _, pointsE, _⟩ := final
  obtain ⟨Tag', m', k', n', d', F', b', slots', anchors', history'⟩ := J'
  change n' = J.n at hn
  change k' = J.k at hk
  change m' = J.m at hm
  change d' = J.d at hd
  subst hn hk hm hd
  have sameInput := eq_of_heq input
  have sameNode := eq_of_heq node
  have sameFree := eq_of_heq free
  have sameSlot := eq_of_heq slot
  refine ⟨hC.slots, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sameInput]
    exact hC.analytic
  · rw [sameInput]
    exact hC.inside
  · intro x hx i
    have e : D.oldNode i = C.oldNode i := by
      unfold Segment.oldNode
      rw [sameNode]
      rfl
    rw [e, sameInput]
    exact hC.current x hx i
  · intro x hx j
    have e : D.oldFree j = C.oldFree j := by
      unfold Segment.oldFree
      rw [sameFree]
      rfl
    rw [e, sameInput]
    exact hC.explicit x hx j
  · intro i x hx
    have e : D.outputSlot i hC.slots = C.outputSlot i hC.slots := by
      unfold Segment.outputSlot
      rw [sameSlot]
      rfl
    rw [e, sameInput]
    exact hC.values i x hx
  · have both : StrictMono (s ∘ D.index) := by
      rw [index]
      exact hC.strict.comp ht
    exact fun a b hab => hs.lt_iff_lt.mp (both hab)
  · intro a
    rw [sameInput]
    change C.input (BE.point a) = BX.point (D.index a)
    rw [pointsE, pointsX]
    change C.input (E.anchors.point (t a)) = X.anchors.point ((s ∘ D.index) a)
    rw [index]
    exact hC.exact_hit (t a)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4400000 in
/-- The layout of the calculation read again: the same permutation, records
and exogenous inputs, and the old anchor, square, domain and output along the
selection. It is regular once its changes are admitted. -/
theorem QuietCopy.layout {C : Segment X J E} {D : Segment X' J' E'} {s t : ℕ → ℕ} {e r : ℕ}
    (q : C.QuietCopy D s t) (hits : D.Hits) (L : Layout C e r) (regular : L.Regular) :
    ∃ M : Layout D e r, HEq M.perm L.perm ∧ HEq M.records L.records ∧ HEq M.exogenous L.exogenous ∧
      HEq M.anchor (L.anchor ∘ t) ∧ HEq M.square (L.square ∘ t) ∧ HEq M.domain (L.domain ∘ t) ∧
      HEq M.output (L.output ∘ t) ∧
      ((∀ j c, D.changes[j]? = some c → D.validChange j c) → M.Regular) := by
  obtain ⟨physical, final, ht, hn, hk, hm, hd, _, index, input, map, changes, position, _, free, _⟩ := q
  obtain ⟨BX, HX, rfl, _, pointsX, _⟩ := physical
  obtain ⟨BE, HE, rfl, _, pointsE, _⟩ := final
  obtain ⟨Tag', m', k', n', d', F', b', slots', anchors', history'⟩ := J'
  change n' = J.n at hn
  change k' = J.k at hk
  change m' = J.m at hm
  change d' = J.d at hd
  subst hn hk hm hd
  rw [Change.cast_rfl_list] at changes
  have sameMap := eq_of_heq map
  have sameInput := eq_of_heq input
  have samePosition := eq_of_heq position
  have sameFree := eq_of_heq free
  have sameOld : ∀ j, D.oldFree j = C.oldFree j := fun j => by
    unfold Segment.oldFree
    rw [sameFree]
    rfl
  let M : Layout D e r :=
    { perm := L.perm
      old := fun j => by
        change L.perm (Fin.natAdd (X.n+e) j) = Fin.natAdd E.n (D.oldFree j)
        rw [sameOld]
        exact L.old j
      records := L.records
      exogenous := L.exogenous
      added := fun l => by rw [samePosition]; exact L.added l
      disjoint := L.disjoint
      passive := fun i => (changes.preserves_iff _ _).mpr (L.passive i)
      free_records := fun i j h x hx => by
        change D.atStart x (L.records i) = E.field.freeInput x (Fin.cast D.sameFree j)
        rw [sameMap]
        exact L.free_records i j h x hx
      bounded_records := fun i j h => by
        obtain ⟨f, adm, positive, read⟩ := L.bounded_records i j h
        have adm' : Stage.wellFormed E.slots BE f := by
          unfold Stage.wellFormed at adm ⊢
          rw [pointsE]
          exact PacketFormula.Admissible.comp ht.tendsto_atTop f adm
        refine ⟨f, adm', ?_, ?_⟩
        · rcases positive with ord | ⟨ok, pos⟩
          · exact Or.inl ord
          · have ok' : (HE.packet f).isSome := by
              change (f.interpret E.slots BE).isSome
              rw [← PacketFormula.interpret_regime_irrel E.slots E.anchors BE f]
              exact ok
            refine Or.inr ⟨ok', ?_⟩
            change ((f.interpret E.slots BE).get ok').Positive
            rw [← Stage.interpreted_regime_irrel E.slots E.anchors BE f ok ok']
            exact pos
        · intro x hx
          change D.atStart x (L.records i) = E.history.value f x
          rw [sameMap]
          exact read x hx }
  have anchor (a : ℕ) : M.anchor a = L.anchor (t a) := by
    funext j
    change BE.point a (L.perm (Fin.castAdd X.k j)) = E.anchors.point (t a) (L.perm (Fin.castAdd X.k j))
    rw [pointsE]
    rfl
  have assemble (a : ℕ) : M.assemble a = L.assemble (t a) := by
    funext z j
    change Fin.append z (X.field.freeInput (BX.point (D.index a))) (L.perm.symm j) = _
    rw [pointsX]
    change Fin.append z (X.field.freeInput (X.anchors.point ((s ∘ D.index) a))) (L.perm.symm j) = _
    rw [index]
    rfl
  have square (a : ℕ) : M.square a = L.square (t a) := by
    funext z
    simp only [Layout.square, Layout.physical, assemble, sameInput]
    rfl
  have domain (a : ℕ) : M.domain a = L.domain (t a) := by
    unfold Layout.domain
    rw [assemble]
    rfl
  have output (a : ℕ) : M.output a = L.output (t a) := by
    funext z j
    simp only [Layout.output, Layout.record, assemble, sameMap]
    rfl
  refine ⟨M, HEq.rfl, HEq.rfl, HEq.rfl, heq_of_eq (funext anchor), heq_of_eq (funext square),
    heq_of_eq (funext domain), heq_of_eq (funext output), ?_⟩
  intro admitted
  refine ⟨hits, ?_, admitted, ?_, ?_⟩
  · have old := regular.2.1
    unfold Segment.noRestriction at old ⊢
    exact changes.noRestriction old
  · have count := changes.filter_length (fun c => match c with | .promotion .. => true | _ => false)
      (fun c qc => by cases c <;> simp_all [Change.SelectOrCut])
    have e1 : (D.changes.filter (fun c => match c with | .promotion .. => true | _ => false)).length = r := by
      rw [count]
      exact (regular.2.2.2.1.trans (congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl)))).symm
    exact e1.symm.trans (congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl)))
  · filter_upwards [ht.tendsto_atTop.eventually regular.2.2.2.2] with a ha
    rw [square, anchor]
    exact ha

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The stored records of the calculation read again. -/
theorem QuietCopy.stores {C : Segment X J E} {D : Segment X' J' E'} {s t : ℕ → ℕ}
    (q : C.QuietCopy D s t) (h : C.StoresRecords) : D.StoresRecords := by
  obtain ⟨physical, final, _, hn, hk, hm, hd, _, _, _, _, changes, position, _, _, _⟩ := q
  obtain ⟨BX, HX, rfl, _, _, _⟩ := physical
  obtain ⟨BE, HE, rfl, _, _, _⟩ := final
  obtain ⟨Tag', m', k', n', d', F', b', slots', anchors', history'⟩ := J'
  change n' = J.n at hn
  change k' = J.k at hk
  change m' = J.m at hm
  change d' = J.d at hd
  subst hn hk hm hd
  rw [Change.cast_rfl_list] at changes
  have samePosition := eq_of_heq position
  intro j hj
  rw [samePosition] at hj
  obtain ⟨t₀, d, l, z, at_t, keep⟩ := h j hj
  obtain ⟨t', at_t', ext⟩ := changes.old_place at_t
  exact ⟨t', d, l, z, at_t', (ext.preserves_iff _ _).mpr keep⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The admission of the changes of the calculation read again, from the
admission of the old changes, the selections of the stages before the old
changes and the scaling centers on the new stages. -/
theorem QuietCopy.validChange {C : Segment X J E} {D : Segment X' J' E'} {s t : ℕ → ℕ}
    (q : C.QuietCopy D s t)
    (stages : ∀ j c, C.changes[j]? = some c → c.shape.isSome →
      ∃ j' u, D.changes[j']? = some (Change.cast q.hm.symm q.hk.symm c) ∧
        Change.QuietlyExtends (D.changes.take j') ((C.changes.map (Change.cast q.hm.symm q.hk.symm)).take j) ∧
        StrictMono u ∧ (C.stage j).SelectedFields (D.stage j') u)
    (scale : ∀ j' c', D.changes[j']? = some c' → D.SelectedScalingAdmission j' c')
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c) :
    ∀ j' c', D.changes[j']? = some c' → D.validChange j' c' := by
  obtain ⟨physical, final, _, hn, hk, hm, hd, flag, _, _, _, changes, position, node, free, _⟩ := q
  obtain ⟨BX, HX, rfl, _, _, _⟩ := physical
  obtain ⟨BE, HE, rfl, _, _, _⟩ := final
  obtain ⟨Tag', m', k', n', d', F', b', slots', anchors', history'⟩ := J'
  change n' = J.n at hn
  change k' = J.k at hk
  change m' = J.m at hm
  change d' = J.d at hd
  subst hn hk hm hd
  change HEq F' J.F at flag
  obtain rfl := eq_of_heq flag
  rw [Change.cast_rfl_list] at changes stages
  have samePosition := eq_of_heq position
  have sameNode := eq_of_heq node
  have sameFree := eq_of_heq free
  intro j' c' at_j'
  rcases changes.new_place at_j' with quiet | ⟨j, at_j, ext⟩
  · cases c' <;> simp only [Change.SelectOrCut] at quiet <;> trivial
  have stageAt : c'.shape.isSome → ∃ u, StrictMono u ∧ (C.stage j).SelectedFields (D.stage j') u := by
    intro sh
    obtain ⟨i, u, at_i, ext_i, hu, stage⟩ := stages j c' at_j sh
    have at_i' : D.changes[i]? = some c' := at_i
    have same : i = j' := Change.shaped_place_unique at_i' at_j' sh sh (ext_i.shapes.trans ext.shapes.symm)
    subst same
    exact ⟨u, hu, stage⟩
  have v := valid j c' at_j
  have structural : D.structuralIndex j' = C.structuralIndex j := by
    unfold Segment.structuralIndex
    rw [ext.shapes]
  cases c' <;> try exact True.intro
  case thickness b₀ u₀ floor =>
    obtain ⟨u, hu, stage⟩ := stageAt rfl
    obtain ⟨w, eq, reg⟩ := v
    obtain ⟨w', same, reg'⟩ := w.regular_on_selected_fields reg stage hu
    exact ⟨w', same.trans eq, reg'⟩
  case scaling d₀ b₀ u₀ ν strict l positive v₀ =>
    obtain ⟨u, hu, stage⟩ := stageAt rfl
    obtain ⟨corr, w, eq, reg, _⟩ := v
    obtain ⟨w', same, reg'⟩ := w.regular_on_selected_fields reg stage hu
    exact ⟨corr.on_selected_fields stage hu, w', same.trans eq, reg', scale j' _ at_j' w' (same.trans eq)⟩
  case promotion d₀ b₀ p v₀ =>
    obtain ⟨u, hu, stage⟩ := stageAt rfl
    obtain ⟨corr, w, ξ, z, eq, eqξ, eqz, reg, chain, q₀, mem, trace⟩ := v
    obtain ⟨w', same, reg'⟩ := w.regular_on_selected_fields reg stage hu
    have copy {U V : Endpoint source} {t : ℕ → ℕ}
        (sel : U.SelectedFields V t) (ξ : Fin (U.n+U.k)) :
        ∃ ξ' : Fin (V.n+V.k), HEq ξ' ξ ∧
          InputPlace.ofIndex (n := V.n) (k := V.k) ξ' = InputPlace.ofIndex (n := U.n) (k := U.k) ξ := by
      obtain ⟨_, _, rfl, _, _, _⟩ := sel
      exact ⟨ξ, HEq.rfl, rfl⟩
    obtain ⟨ξ', sameξ, place⟩ := copy stage ξ
    obtain ⟨z', samez, _⟩ := copy stage z
    refine ⟨corr.on_selected_fields stage hu, w', ξ', z', same.trans eq, sameξ.trans eqξ, samez.trans eqz, reg',
      ?_, q₀, ?_, ?_⟩
    · intro first
      have h := chain (structural ▸ first)
      have moved := h.1.frame_transfer (ret := C.retention) (ret' := D.retention) rfl HEq.rfl
        (fun a a' e mem => by obtain rfl := eq_of_heq e; rwa [sameNode] at mem)
        (fun a a' e mem => by obtain rfl := eq_of_heq e; rwa [sameFree] at mem)
      exact ⟨moved.on_selected_fields (Endpoint.selectedFields_self _) (Endpoint.selectedFields_self _) stage hu
          HEq.rfl HEq.rfl HEq.rfl same sameξ,
        h.2.on_selected_fields stage hu same sameξ samez⟩
    · rw [samePosition]
      exact mem
    · rw [place]
      exact (ext.preserves_iff _ _).mpr trace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The charges of the calculation read again, from a start with the same named
stores and scales, along the selection. -/
theorem QuietCopy.charges {C : Segment X J E} {D : Segment X' J' E'} {s t : ℕ → ℕ}
    (q : C.QuietCopy D s t) (named : ∀ M, Factors.named M J'.instructions = Factors.named M J.instructions)
    (scales : HEq J'.field.scale J.field.scale) {ρ ρ' : ℕ → ℝ}
    (width : ∀ a, D.hitScale ρ' a = C.hitScale ρ (t a)) (h : C.chargesAtHits ρ) : D.chargesAtHits ρ' := by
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
  rw [Change.cast_rfl_list] at changes
  have sameMap := eq_of_heq map
  have sameScale := eq_of_heq scales
  intro γ mem
  rw [changes.inventory J.F named] at mem
  refine ((h γ mem).comp_strictMono ht).congr (fun a => ?_) (fun a => width a)
  simp only [Function.comp_apply]
  rw [sameScale, sameMap]
  change J.field.scale (C.atStart (BE.point a)) = _
  rw [pointsE]
  rfl

#print axioms QuietCopy.validChange
#print axioms QuietCopy.charges
#print axioms Change.QuietlyExtends.old_place
#print axioms Change.QuietlyExtends.new_place
#print axioms QuietCopy.hits
#print axioms QuietCopy.layout
#print axioms QuietCopy.stores

end Segment

end Hilbert16.CleanRoom
