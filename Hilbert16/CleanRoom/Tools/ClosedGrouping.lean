import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # The pairs of a closed pairing grouped by the old changes

A change of more than one operation holds no adjustment and no restriction, so
a quiet run of a closed pairing outside its front run stands between two old
changes or after the last one. The pairs of each change are then consecutive,
and the pairing is aligned with the old changes.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Every change has an operation. -/
theorem Change.instructions_ne_nil {M K : ℕ} (c : Change M K) : c.instructions ≠ [] := by
  cases c <;> simp [Change.instructions, Replacement.regular, Replacement.thickness,
    Replacement.withFresh, Replacement.system, Replacement.promotion]

/-- Only the first operation of a change may be an adjustment or a restriction. -/
theorem Change.tail_not_opens {M K : ℕ} (c : Change M K) :
    ∀ i ∈ c.instructions.tail, ¬ i.Opens := by
  cases c <;> simp [Change.instructions, Replacement.regular, Replacement.thickness,
    Replacement.withFresh, Replacement.system, Replacement.promotion, Instruction.Opens]
  all_goals
    rintro i (⟨j, rfl⟩ | rfl) <;> intro h <;> exact h

private theorem changes_nil {M K : ℕ} (cs : List (Change M K))
    (h : [] = cs.flatMap Change.instructions) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    rw [List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 c.instructions_ne_nil

private theorem move_not_quiet {a d : ℕ} {u : Space a} {v : Space d} (move : Move u v) :
    ¬ Retention.quiet move.instruction := by
  cases move <;> simp [Retention.quiet, Move.instruction]

/-- A quiet actual operation is a quiet change of its frame. -/
theorem ActualStep.quietIn {U U' : Endpoint source} {i : Instruction} {M K : ℕ}
    (h : ActualStep U U' i) (q : Retention.quiet i) (hm : U.m = M) (hk : U.k = K) :
    Instruction.QuietIn M K i := by
  cases h with
  | absorb U f adm ok pos can =>
    subst hm
    subst hk
    exact ⟨.store f, rfl, trivial⟩
  | narrow E U W cut points =>
    subst hk
    exact ⟨.narrow U W, rfl, trivial⟩
  | select U s grows => exact ⟨.select, rfl, trivial⟩
  | move U M' ok points => exact absurd q (move_not_quiet M')
  | solve => exact q.elim
  | adjust => exact q.elim

/-- The operation at a position of a path is an actual operation of its chart. -/
theorem Endpoint.actual_of_mem {E : Endpoint source} {x : Position source (E.n+E.k)}
    (hx : x ∈ E.path) : ∃ U', ActualStep x.before U' x.instruction := by
  obtain ⟨i, hi, read⟩ := List.mem_iff_getElem.mp hx
  have get : E.path[i]? = some x := by rw [List.getElem?_eq_getElem hi, read]
  have ri : E.instructions[i]? = some x.instruction := by
    rw [Endpoint.instructions, List.getElem?_map, get]
    rfl
  have first : E.atStep i = x.before := by simp [Endpoint.atStep, get]
  have act := E.each_actual i x.instruction ri
  rw [first] at act
  exact ⟨_, act⟩

namespace Retention

section Grouping

variable {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
  {R : Instruction → Instruction → Prop} {Q : Instruction → Prop}
  {xs₀ : List (Position source (X.n+X.k))} {ys₀ : List (Position source (D.n+D.k))}

/-- Outside the front run, old operations none of which opens are paired
consecutively, with no quiet operation between them. -/
theorem ClosedPairs.take_pairs {last : Bool}
    (pairR : ∀ x ∈ xs₀, ∀ y ∈ ys₀, ∀ (g : Retention x.before y.before) (t : ℕ → ℕ),
      p.StepVia s x y g t → x.before.d = y.before.d → R x.instruction y.instruction) :
    ∀ (l rest : List Instruction) {xs : List (Position source (X.n+X.k))}
      {ys : List (Position source (D.n+D.k))}, xs ⊆ xs₀ → ys ⊆ ys₀ →
      ClosedPairs p s false last xs ys → (∀ i ∈ l, ¬ i.Opens) →
      xs.map Position.instruction = l ++ rest →
      ∃ ys₁ ys₂, ys = ys₁ ++ ys₂ ∧ List.Forall₂ R l (ys₁.map Position.instruction) ∧
        (xs.drop l.length).map Position.instruction = rest ∧
        ClosedPairs p s false last (xs.drop l.length) ys₂
  | [], _, _, ys, _, _, h, _, eq => ⟨[], ys, rfl, .nil, by simpa using eq, h⟩
  | _ :: _, _, _, _, _, _, .nil, _, eq => by simp at eq
  | i :: l, rest, _, _, hx, hy, .pair g t _ _ _ _ st nm more, nopen, eq => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at eq
    obtain ⟨ys₁, ys₂, rfl, fa, map, pairs⟩ := ClosedPairs.take_pairs pairR l rest
      (fun _ h => hx (List.mem_cons_of_mem _ h)) (fun _ h => hy (List.mem_cons_of_mem _ h)) more
      (fun j hj => nopen j (List.mem_cons_of_mem _ hj)) eq.2
    refine ⟨_ :: ys₁, ys₂, rfl, .cons ?_ fa, map, pairs⟩
    rw [← eq.1]
    exact pairR _ (hx (List.mem_cons_self ..)) _ (hy (List.mem_cons_self ..)) g t st (nm rfl)
  | i :: l, rest, _, _, _, _, .quiet _ placed _, nopen, eq => by
    rcases placed rfl with h | ⟨_, h⟩ | ⟨x, xs', hxs, op⟩
    · exact Bool.noConfusion h
    · subst h
      simp at eq
    · subst hxs
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at eq
      exact absurd (eq.1 ▸ op) (nopen i (List.mem_cons_self ..))

/-- A closed pairing past its front run whose old operations are those of a
list of changes is aligned with the changes: each change pairs its operations
consecutively, and quiet operations stand between changes. -/
theorem ClosedPairs.changeAligned {M K : ℕ} {last : Bool}
    (pairR : ∀ x ∈ xs₀, ∀ y ∈ ys₀, ∀ (g : Retention x.before y.before) (t : ℕ → ℕ),
      p.StepVia s x y g t → x.before.d = y.before.d → R x.instruction y.instruction)
    (quietQ : ∀ y ∈ ys₀, p.quietWithNames y.instruction → Q y.instruction) :
    ∀ (N : ℕ) (cs : List (Change M K)) {xs : List (Position source (X.n+X.k))}
      {ys : List (Position source (D.n+D.k))}, ys.length + xs.length ≤ N → xs ⊆ xs₀ → ys ⊆ ys₀ →
      ClosedPairs p s false last xs ys → xs.map Position.instruction = cs.flatMap Change.instructions →
      ChangeAligned R Q cs (ys.map Position.instruction) := by
  intro N
  induction N with
  | zero =>
    intro cs xs ys size _ _ h eq
    cases h with
    | nil =>
      rw [changes_nil cs eq]
      exact .nil
    | quiet => simp at size
    | pair => simp at size
  | succ N ih =>
    intro cs xs ys size hx hy h eq
    cases h with
    | nil =>
      rw [changes_nil cs eq]
      exact .nil
    | quiet e _ rest =>
      exact .quiet (quietQ _ (hy (List.mem_cons_self ..)) e)
        (ih cs (by simp only [List.length_cons] at size; omega) hx
          (fun _ h => hy (List.mem_cons_of_mem _ h)) rest eq)
    | @pair _ _ _ _ _ _ _ x y xs' ys' g t _ _ _ _ st nm rest =>
      cases cs with
      | nil => simp at eq
      | cons c cs' =>
        obtain ⟨h₀, tl, hc⟩ := List.exists_cons_of_ne_nil c.instructions_ne_nil
        rw [List.flatMap_cons, hc, List.map_cons, List.cons_append, List.cons.injEq] at eq
        have nopen : ∀ i ∈ tl, ¬ i.Opens := fun i hi => c.tail_not_opens i (by rw [hc]; exact hi)
        obtain ⟨ys₁, ys₂, rfl, fa, map, pairs⟩ := ClosedPairs.take_pairs pairR tl _
          (fun _ h => hx (List.mem_cons_of_mem _ h)) (fun _ h => hy (List.mem_cons_of_mem _ h)) rest
          nopen eq.2
        have tail := ih cs'
          (by simp only [List.length_cons, List.length_append, List.length_drop] at size ⊢; omega)
          (fun _ h => hx (List.mem_cons_of_mem _ (List.mem_of_mem_drop h)))
          (fun _ h => hy (List.mem_cons_of_mem _ (List.mem_append_right _ h))) pairs map
        have head : List.Forall₂ R c.instructions (y.instruction :: ys₁.map Position.instruction) := by
          rw [hc]
          refine .cons ?_ fa
          rw [← eq.1]
          exact pairR x (hx (List.mem_cons_self ..)) y (hy (List.mem_cons_self ..)) g t st (nm rfl)
        have whole := ChangeAligned.change (Q := Q) head tail
        simpa only [List.map_cons, List.map_append, List.cons_append] using whole

end Grouping

/-- A pair between charts with the same number of names is a lifted operation. -/
theorem StepVia.lifted {E K J : Endpoint source} {p : Retention E K} {sub : ℕ → ℕ}
    {x : Position source (E.n+E.k)} {y : Position source (K.n+K.k)}
    {g : Retention x.before y.before} {t : ℕ → ℕ}
    (st : p.StepVia sub x y g t) (hx : x ∈ E.path) (hy : y ∈ K.path) (later : J.Earlier K)
    (count : x.before.d = y.before.d) :
    LiftedInstruction source (K.n-E.n) J.m J.k x.instruction y.instruction := by
  obtain ⟨_, ins, step, _⟩ := st
  obtain ⟨_, old⟩ := Endpoint.actual_of_mem hx
  obtain ⟨_, new⟩ := Endpoint.actual_of_mem hy
  have earlier : y.before.Earlier K := K.before_earlier hy
  exact ⟨_, _, _, _, g, ins.2.2.1, ins.2.2.2,
    earlier.current.choose.symm.trans later.current.choose,
    (Endpoint.inputAt_free earlier).choose.trans (Endpoint.inputAt_free later).choose.symm,
    step, old, new, count⟩

/-- A quiet position of a later chart is a quiet change of the frame of an
earlier one. -/
theorem quietWithNames.quietIn {E K J : Endpoint source} {p : Retention E K}
    {y : Position source (K.n+K.k)} (q : p.quietWithNames y.instruction) (hy : y ∈ K.path)
    (later : J.Earlier K) : Instruction.QuietIn J.m J.k y.instruction := by
  obtain ⟨_, new⟩ := Endpoint.actual_of_mem hy
  have earlier : y.before.Earlier K := K.before_earlier hy
  exact new.quietIn q.1 (earlier.current.choose.symm.trans later.current.choose)
    ((Endpoint.inputAt_free earlier).choose.trans (Endpoint.inputAt_free later).choose.symm)

/-- The later operations of a closed pairing, after a chart `J` of the new
calculation, are aligned with the old changes after the matched chart. -/
theorem ClosedPairs.aligned_suffix {E K I J : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}
    {last : Bool}
    (pairs : ClosedPairs p s false last (E.path.drop I.path.length) (K.path.drop J.path.length))
    (later : J.Earlier K) {M K' : ℕ} (cs : List (Change M K'))
    (expands : (E.path.drop I.path.length).map Position.instruction = cs.flatMap Change.instructions) :
    ChangeAligned (LiftedInstruction source (K.n-E.n) J.m J.k) (Instruction.QuietIn J.m J.k) cs
      (K.instructions.drop J.path.length) := by
  rw [Endpoint.instructions, ← List.map_drop]
  exact ClosedPairs.changeAligned (xs₀ := E.path) (ys₀ := K.path)
    (fun _ hx _ hy _ _ st nm => st.lifted hx hy later nm)
    (fun y hy q => q.quietIn hy later) _ cs le_rfl (List.drop_subset _ _) (List.drop_subset _ _)
    pairs expands

end Retention

#print axioms Change.instructions_ne_nil
#print axioms Change.tail_not_opens
#print axioms ActualStep.quietIn
#print axioms Endpoint.actual_of_mem
#print axioms Retention.ClosedPairs.take_pairs
#print axioms Retention.ClosedPairs.changeAligned
#print axioms Retention.StepVia.lifted
#print axioms Retention.quietWithNames.quietIn
#print axioms Retention.ClosedPairs.aligned_suffix

end Hilbert16.CleanRoom
