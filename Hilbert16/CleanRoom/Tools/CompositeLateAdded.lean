import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ClosedAddedInputs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedStillAlong
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.FrontCompositeAlignment
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.ZeroAfterAnchors
/-! # The inputs which a composite start adds, read along its clock

A composite of two closed retests adds two blocks of inputs: those which the
second adds, which the smaller block holds along its clock, and those which the
first adds, which the old chart of the second holds still from its third stage
on. Along the clock, the composite start holds both at their values at every
earlier stage after which every correction is late. A closed pairing after its
front run pairs an old operation which does not open with the first new one,
so the composite ends with a restriction whenever its old chart does.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,233–262,654–656`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- An operation which keeps a first block of ordinary inputs keeps every
smaller first block. -/
theorem KeepsFirst.mono {e e' : ℕ} (le : e' ≤ e) {i : Instruction} (h : KeepsFirst e i) :
    KeepsFirst e' i := by
  cases i
  all_goals first
    | trivial
    | exact fun x j hj => h x j (lt_of_lt_of_le hj le)
    | exact le_trans le h

/-- `Retention.passesAdded_after` between two stages, for a smaller first block. -/
theorem Retention.passesAdded_between {U W' : Endpoint source} (r : Retention U W')
    (keep : ∀ q ∈ W'.path, KeepsFirst (W'.n - U.n) q.instruction) {L : ℕ} {S : InputPlace → Prop}
    (still : W'.StillAfter L S) (ord : ∀ l < W'.n - U.n, S (.ordinary l))
    (fr : ∀ j ∈ r.freshFree, S (.free j)) {p p' e : ℕ} (hL : L ≤ p) (he : e ≤ W'.n - U.n)
    (hp : e ≤ (W'.atStep p).n) (hpp : p ≤ p') (hpW : p' ≤ W'.path.length) :
    (W'.atStep p).PassesAdded (W'.atStep p') (W'.atStep_mono hpp hpW) e r.freshFree := by
  have keep' : ∀ q ∈ W'.path, KeepsFirst e q.instruction := fun q hq => (keep q hq).mono he
  have full := W'.passesAdded_steps (p := p) (e := e) (fresh := r.freshFree)
    (p' - p) (by omega)
    (fun c h₁ h₂ => by
      have h := Endpoint.size_from keep' hp (c - p) (by omega)
      rwa [Nat.add_sub_cancel' h₁] at h)
    (fun c i _ _ read => by
      intro N b' c' L' hi j' small
      have mem : i ∈ W'.instructions := by
        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp read
        exact heq ▸ List.getElem_mem hlt
      simp only [Endpoint.instructions, List.mem_map] at mem
      obtain ⟨q, hq, eq⟩ := mem
      have kept := keep' q hq
      rw [eq, hi] at kept
      exact keepsFirst_affine kept j' small)
    (fun c h₁ _ read a => by
      obtain ⟨o, f⟩ := still.keepsInputsAt ord fr (hL.trans h₁) read a
      exact ⟨fun l l' hl small => o l l' hl (lt_of_lt_of_le small he), f⟩)
  exact full.congr rfl (by rw [Nat.add_sub_cancel' hpp]) _

/-- A step maps an operation which opens only from one which opens. -/
theorem Retention.step.opens_left {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (h : g.step i j) (hj : j.Opens) : i.Opens := by
  rcases h with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, -⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, -⟩ | ⟨_, _, _, _, rfl, rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals exact hj

/-- After the front run, a strict closed pairing pairs an old operation which
does not open with the first new operation, which does not open either. -/
theorem Retention.ClosedPairs.head_not_opens {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {last : Bool} :
    ∀ {front : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    Retention.ClosedPairs p s front last xs ys true → front = false →
    ∀ {x : Position source (X.n+X.k)} {rest : List (Position source (X.n+X.k))}, xs = x :: rest →
    ¬ x.instruction.Opens → ∃ (y : Position source (D.n+D.k)) (ys' : List (Position source (D.n+D.k))),
      ys = y :: ys' ∧ ¬ y.instruction.Opens
  | _, _, _, .nil, _, _, _, h, _ => by cases h
  | _, _, _, .pair _ _ _ _ _ _ st _ _, _, _, _, h, no => by
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact ⟨_, _, rfl, fun o => no (st.2.2.1.opens_left o)⟩
  | _, _, _, .quiet _ placed _, hf, _, _, h, no => by
    rcases placed rfl with h' | ⟨_, h'⟩ | ⟨x', xs', h', opens⟩
    · exact absurd (hf.symm.trans h') Bool.false_ne_true
    · rw [h] at h'
      exact absurd h' (List.cons_ne_nil _ _)
    · rw [h] at h'
      obtain ⟨rfl, -⟩ := List.cons.inj h'
      exact absurd opens no
  | _, _, _, .frontAdjust _ _, hf, _, _, _, _ => Bool.noConfusion hf

/-- The position of a path at the length of an earlier stage. -/
theorem Endpoint.position_at {E D : Endpoint source} (h : E.Earlier D) {i : Instruction}
    (hi : D.instructions[E.path.length]? = some i) :
    ∃ x ∈ D.path, x.before = E ∧ x.instruction = i ∧
      D.path.drop E.path.length = x :: D.path.drop (E.path.length + 1) := by
  rw [Endpoint.instructions, List.getElem?_map] at hi
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
  have mem : x ∈ D.path := List.mem_of_getElem? hx
  have len : x.before.path.length = E.path.length := D.ordered _ _ hx
  have hxD : x.before.Earlier D := Endpoint.before_earlier mem
  have eqb : x.before = E := by
    have e := hxD.atStep_length
    rw [len, h.atStep_length] at e
    exact e.symm
  obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.mp hx
  refine ⟨x, mem, eqb, rfl, ?_⟩
  rw [List.drop_eq_getElem_cons lt, get]

/-- A composite ends with a restriction whenever its old chart does, when each
of its parts does. -/
theorem Retention.LastKind.trans {X X' J : Endpoint source} {q₁ : Retention X X'} {q₂ : Retention X' J}
    (h₁ : q₁.LastKind) (h₂ : q₂.LastKind) (p : Retention X J) : p.LastKind := fun l hl => by
  obtain ⟨l₁, e₁⟩ := h₁ l hl
  exact h₂ l₁ e₁

/-- Along the clock of the smaller block read through the composite start, the
composite of two closed retests holds the inputs it adds at their values at
every earlier stage after which every correction is late: those which the
second adds by the smaller block, those which the first adds by the old chart
of the second, which opens with a selection and a correction and holds them
still from its third stage on. -/
theorem Retention.composite_lateAddedAlong {X X' J D I' : Endpoint source}
    {q₁ : Retention X X'} {q₂ : Retention X' J} {t₂ : ℕ → ℕ} (p : Retention X J)
    (pfree : ∀ i, (p.free i).val = (q₂.free (q₁.free i)).val)
    (closed₂ : q₂.Closed t₂) (quiet₂ : q₂.NoQuietStores) (passive₂ : q₂.Passive)
    (sel : X'.instructions[0]? = some .select) (adj : X'.instructions[1]? = some .adjust)
    (pass : ∀ c, 2 ≤ c → c ≤ X'.path.length → ∀ e', e' ≤ X'.n - X.n → e' ≤ (X'.atStep c).n →
      (X'.atStep c).PassesAdded X' (X'.atStep_earlier c) e' q₁.freshFree)
    {B : Retention D I'} {σB : ℕ → ℕ} (lateB : B.LateAddedAlong σB) (hσB : Tendsto σB atTop atTop)
    (later₂ : J.Earlier I') (cnt₂ : J.n - X'.n = I'.n - D.n) (freshEq₂ : q₂.freshFree = B.freshFree)
    (lateAt : ∀ c, J.path.length ≤ c → I'.instructions[c]? = some .adjust → I'.LateAt c) :
    p.LateAddedAlong (J.indexAt I' later₂ ∘ σB) := by
  intro W₀ h₀ lateW
  have h₀' : W₀.Earlier I' := h₀.trans later₂
  have pre : I'.instructions.take J.path.length = J.instructions := later₂.instructions_eq
  have lateW' : ∀ c, W₀.path.length ≤ c → I'.instructions[c]? = some .adjust → I'.LateAt c := by
    intro c hc adjc
    by_cases hcJ : J.path.length ≤ c
    · exact lateAt c hcJ adjc
    · have lt : c < J.path.length := Nat.lt_of_not_le hcJ
      have atc : J.instructions[c]? = some .adjust := by
        rw [← pre, List.getElem?_take_of_lt lt]
        exact adjc
      obtain ⟨c', hc', i, hi, li⟩ := lateW c hc atc
      refine ⟨c', hc', i, ?_, li⟩
      rw [← pre, List.getElem?_take_of_lt (by omega)] at hi
      exact hi
  have hJ := lateB J later₂ lateAt
  have hW := lateB W₀ h₀' lateW'
  have still := closed₂.still_along quiet₂ sel adj pass h₀ lateW
  have tend : Tendsto (J.indexAt I' later₂ ∘ σB) atTop atTop :=
    (Endpoint.indexAt_strictMono later₂).tendsto_atTop.comp hσB
  have leX : X.n ≤ X'.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q₁.ordinary
  have leJ : X'.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q₂.ordinary
  have kJ : J.k = I'.k := later₂.counts.2
  filter_upwards [hJ, hW, tend.eventually still] with a hJa hWa hSa
  obtain ⟨oJ, fJ⟩ := hJa
  obtain ⟨oW, fW⟩ := hWa
  obtain ⟨oS, fS⟩ := hSa
  have idx : W₀.indexAt I' h₀' (σB a) = W₀.indexAt J h₀ (J.indexAt I' later₂ (σB a)) :=
    congrFun (Endpoint.indexAt_trans h₀ later₂) (σB a)
  refine ⟨fun l l' hl hlt => ?_, fun j j' hj hfr => ?_⟩
  · by_cases hB : l.val < J.n - X'.n
    · -- an input which the second retest adds
      have lI : l.val < I'.n := by omega
      have e₁ := oJ l' ⟨l.val, lI⟩ hl.symm (by omega)
      have e₂ := oW l ⟨l.val, lI⟩ rfl (by omega)
      rw [Function.comp_apply, ← e₁, e₂, idx]
    · -- an input which the first retest adds
      have hl₂ : J.n - X'.n ≤ l.val := Nat.le_of_not_lt hB
      obtain ⟨i, hi⟩ : ∃ i : Fin X'.n, i.val = l.val - (J.n - X'.n) := ⟨⟨_, by omega⟩, rfl⟩
      have qi : (q₂.ordinary i).val = l.val := by
        rw [passive₂.1 i]
        omega
      have e := oS l i qi.symm (by omega)
      have hl' : l' = q₂.ordinary i := Fin.ext (by rw [hl, qi])
      rw [hl']
      exact e
  · have hfr' : ∀ i, (p.free i).val ≠ j.val := hfr
    by_cases hB : j.val ∈ B.freshFree
    · -- a free input which the second retest adds
      have jI : j.val < I'.k := by
        have := j'.isLt
        omega
      have e₁ := fJ j' ⟨j.val, jI⟩ hj.symm (by rw [hj]; exact hB)
      have e₂ := fW j ⟨j.val, jI⟩ rfl hB
      rw [Function.comp_apply, ← e₁, e₂, idx]
    · -- a free input which the first retest adds
      rw [← freshEq₂] at hB
      have hB' : ∃ w, (q₂.free w).val = j.val := by
        by_contra hn
        push Not at hn
        exact hB hn
      obtain ⟨w, hw⟩ := hB'
      have hw₁ : w.val ∈ q₁.freshFree := by
        show ∀ i, (q₁.free i).val ≠ w.val
        intro i hi
        apply hfr' i
        rw [pfree i, ← hw, Fin.ext hi]
      have e := fS j w hw.symm hw₁
      have hj' : j' = q₂.free w := Fin.ext (by rw [hj, hw])
      rw [hj']
      exact e

#print axioms KeepsFirst.mono
#print axioms Retention.passesAdded_between
#print axioms Retention.step.opens_left
#print axioms Retention.ClosedPairs.head_not_opens
#print axioms Endpoint.position_at
#print axioms Retention.LastKind.trans
#print axioms Retention.composite_lateAddedAlong

end Hilbert16.CleanRoom
