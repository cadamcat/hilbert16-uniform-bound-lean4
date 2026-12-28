import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.ClosedBlocks
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontCore
import Hilbert16.CleanRoom.Tools.ClosedGrouping
import Hilbert16.CleanRoom.Tools.ClosedReplay
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
/-! # A completed prefix replayed on a closed start with quiet cuts in front

On a closed start whose quiet cuts stand in the front run, the start of a
completed prefix has a closed start at its partner of the same kind, and the
old changes are replayed after it change by change. The pairing after the
partner is past its front run, so the quiet changes between the replayed ones
are selections and stores, never cuts.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A pairing is one for weaker relations. -/
theorem PairedPaths.imp {α β : Type*} {R R' : α → β → Prop} {Q Q' : β → Prop}
    (hR : ∀ x y, R x y → R' x y) (hQ : ∀ y, Q y → Q' y) {xs : List α} {ys : List β}
    (h : PairedPaths R Q xs ys) : PairedPaths R' Q' xs ys := by
  induction h with
  | nil => exact .nil
  | pair r _ ih => exact .pair (hR _ _ r) ih
  | quiet q _ ih => exact .quiet (hQ _ q) ih

private theorem changes_nil'' {M K : ℕ} (cs : List (Change M K))
    (h : [] = cs.flatMap Change.instructions) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    rw [List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 c.instructions_ne_nil

section Blocks

variable {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
  {R : Position source (X.n+X.k) → Position source (D.n+D.k) → Prop}
  {Q : Position source (D.n+D.k) → Prop}
  {xs₀ : List (Position source (X.n+X.k))} {ys₀ : List (Position source (D.n+D.k))}

/-- Outside the front run, old operations none of which opens are paired
consecutively; the pairs are kept. -/
theorem ClosedPairsFront.take_blocks {last : Bool}
    (pairR : ∀ x ∈ xs₀, ∀ y ∈ ys₀, ∀ (g : Retention x.before y.before) (t : ℕ → ℕ),
      ClosedFront g t → g.FrontRoom → p.StepVia s x y g t → x.before.d = y.before.d → R x y) :
    ∀ (l rest : List Instruction) {xs : List (Position source (X.n+X.k))}
      {ys : List (Position source (D.n+D.k))}, xs ⊆ xs₀ → ys ⊆ ys₀ →
      ClosedPairsFront p s false last xs ys → (∀ i ∈ l, ¬ i.Opens) →
      xs.map Position.instruction = l ++ rest →
      ∃ ys₁ ys₂, ys = ys₁ ++ ys₂ ∧ List.Forall₂ R (xs.take l.length) ys₁ ∧
        (xs.drop l.length).map Position.instruction = rest ∧
        ClosedPairsFront p s false last (xs.drop l.length) ys₂
  | [], _, _, ys, _, _, h, _, eq => ⟨[], ys, rfl, .nil, by simpa using eq, h⟩
  | _ :: _, _, _, _, _, _, .nil, _, eq => by simp at eq
  | i :: l, rest, _, _, hx, hy, .pair g t cl rm _ _ st nm more, nopen, eq => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at eq
    obtain ⟨ys₁, ys₂, rfl, fa, map, pairs⟩ := ClosedPairsFront.take_blocks pairR l rest
      (fun _ h => hx (List.mem_cons_of_mem _ h)) (fun _ h => hy (List.mem_cons_of_mem _ h)) more
      (fun j hj => nopen j (List.mem_cons_of_mem _ hj)) eq.2
    exact ⟨_ :: ys₁, ys₂, rfl,
      .cons (pairR _ (hx (List.mem_cons_self ..)) _ (hy (List.mem_cons_self ..)) g t cl rm st (nm rfl)) fa,
      map, pairs⟩
  | i :: l, rest, _, _, _, _, .quiet _ placed _ _, nopen, eq => by
    rcases placed rfl with h | ⟨_, h⟩ | ⟨x, xs', hxs, op⟩
    · exact Bool.noConfusion h
    · subst h
      simp at eq
    · subst hxs
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at eq
      exact absurd (eq.1 ▸ op) (nopen i (List.mem_cons_self ..))

/-- A closed pairing with quiet cuts in front, past its front run, whose old
operations are those of a list of changes, cut into blocks: the old operations
of each change paired with consecutive new ones, and single quiet new
operations between, none of them a cut. -/
theorem ClosedPairsFront.blocks_late {M K : ℕ} {last : Bool}
    (pairR : ∀ x ∈ xs₀, ∀ y ∈ ys₀, ∀ (g : Retention x.before y.before) (t : ℕ → ℕ),
      ClosedFront g t → g.FrontRoom → p.StepVia s x y g t → x.before.d = y.before.d → R x y)
    (quietQ : ∀ y ∈ ys₀, p.quietWithNames y.instruction → ¬ y.instruction.IsCut → Q y) :
    ∀ (N : ℕ) (cs : List (Change M K)) {xs : List (Position source (X.n+X.k))}
      {ys : List (Position source (D.n+D.k))}, ys.length + xs.length ≤ N → xs ⊆ xs₀ → ys ⊆ ys₀ →
      ClosedPairsFront p s false last xs ys → xs.map Position.instruction = cs.flatMap Change.instructions →
      ∃ (xbs : List (List (Position source (X.n+X.k)))) (ybs : List (List (Position source (D.n+D.k)))),
        xs = xbs.flatten ∧ ys = ybs.flatten ∧ xbs.length = cs.length ∧
        PairedPaths (fun (cx : Change M K × List (Position source (X.n+X.k))) yb =>
            cx.2.map Position.instruction = cx.1.instructions ∧ List.Forall₂ R cx.2 yb)
          (fun yb => ∃ y, yb = [y] ∧ Q y) (cs.zip xbs) ybs := by
  intro N
  induction N with
  | zero =>
    intro cs xs ys size _ _ h eq
    cases h with
    | nil =>
      rw [changes_nil'' cs eq]
      exact ⟨[], [], rfl, rfl, rfl, .nil⟩
    | quiet => simp at size
    | pair => simp at size
  | succ N ih =>
    intro cs xs ys size hx hy h eq
    cases h with
    | nil =>
      rw [changes_nil'' cs eq]
      exact ⟨[], [], rfl, rfl, rfl, .nil⟩
    | @quiet _ _ _ _ _ _ _ y _ ys' _ e _ inF rest =>
      obtain ⟨xbs, ybs, hxs, hys, len, pp⟩ := ih cs
        (by simp only [List.length_cons] at size; omega) hx
        (fun _ h => hy (List.mem_cons_of_mem _ h)) rest eq
      refine ⟨xbs, [y] :: ybs, hxs, by rw [List.flatten_cons, ← hys]; rfl, len,
        .quiet ⟨y, rfl, quietQ _ (hy (List.mem_cons_self ..)) e (fun c => Bool.noConfusion (inF c))⟩ pp⟩
    | @pair _ _ _ _ _ _ _ x y xs' ys' g t cl rm _ _ st nm rest =>
      cases cs with
      | nil => simp at eq
      | cons c cs' =>
        obtain ⟨h₀, tl, hc⟩ := List.exists_cons_of_ne_nil c.instructions_ne_nil
        rw [List.flatMap_cons, hc, List.map_cons, List.cons_append, List.cons.injEq] at eq
        have nopen : ∀ i ∈ tl, ¬ i.Opens := fun i hi => c.tail_not_opens i (by rw [hc]; exact hi)
        obtain ⟨ys₁, ys₂, rfl, fa, map, pairs⟩ := ClosedPairsFront.take_blocks pairR tl _
          (fun _ h => hx (List.mem_cons_of_mem _ h)) (fun _ h => hy (List.mem_cons_of_mem _ h)) rest
          nopen eq.2
        obtain ⟨xbs, ybs, hxs, hys, len, pp⟩ := ih cs'
          (by simp only [List.length_cons, List.length_append, List.length_drop] at size ⊢; omega)
          (fun _ h => hx (List.mem_cons_of_mem _ (List.mem_of_mem_drop h)))
          (fun _ h => hy (List.mem_cons_of_mem _ (List.mem_append_right _ h))) pairs map
        have instr : (x :: xs'.take tl.length).map Position.instruction = c.instructions := by
          rw [hc, List.map_cons, eq.1, List.map_take, eq.2,
            List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
        refine ⟨(x :: xs'.take tl.length) :: xbs, (y :: ys₁) :: ybs, ?_, ?_, by simp [len],
          .pair ⟨instr, .cons (pairR x (hx (List.mem_cons_self ..)) y (hy (List.mem_cons_self ..))
            g t cl rm st (nm rfl)) fa⟩ pp⟩
        · rw [List.flatten_cons, ← hxs, List.cons_append, List.take_append_drop]
        · rw [List.flatten_cons, ← hys, List.cons_append]

end Blocks

/-- A completed prefix replayed on a closed start with quiet cuts in front: the
start of the prefix has a closed start with quiet cuts in front at its partner,
and the old changes are replayed there change by change, the quiet changes
between them holding no cut. -/
theorem ClosedFront.replayed_blocks {E K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}
    (here : p.FrontStage s) (pairs : ClosedPairsFront p s true true E.path K.path)
    {X I : Endpoint source} (B : Segment X I E) :
    ∃ (J : Endpoint source) (later : J.Earlier K) (q : Retention I J) (t : ℕ → ℕ),
      q.ClosedFront t ∧ q.FrontRoom ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧
      (∀ᶠ a in atTop, t (J.indexAt K later a) = I.indexAt E B.earlier (s a)) ∧
      (p.AlongFree fun z => q.project (J.inputAt K later z) = I.inputAt E B.earlier (p.project z)) ∧
      (p.NoQuietStores → q.NoQuietStores) ∧
      ClosedPairsFront p s false true (E.path.drop I.path.length) (K.path.drop J.path.length) ∧
      ∀ {u : ℕ → ℕ}, (B.retention.compose q).Starts (B.clock ∘ u) →
        ∃ C : Segment X J K, C.retention = B.retention.compose q ∧ C.clock = B.clock ∘ u ∧
          C.earlier = later ∧ p.ReplayedBy s q B C ∧
          PairedPaths (LiftedReplay source (K.n-E.n) q.free)
            (fun c => c.Quiet ∧ ∀ i ∈ c.instructions, ¬ i.IsCut) B.changes C.changes := by
  obtain ⟨J, later, q, t, closed, room, ins, slots, clock, maps, suffix, quiet⟩ :=
    ClosedFront.ancestor here pairs B.earlier
  obtain ⟨xbs, ybs, hxs, hys, lx, pp⟩ := ClosedPairsFront.blocks_late (xs₀ := E.path) (ys₀ := K.path)
    (R := fun x y => x ∈ E.path ∧ y ∈ K.path ∧ p.StepPair s x y)
    (Q := fun y => y ∈ K.path ∧ p.quietWithNames y.instruction ∧ ¬ y.instruction.IsCut)
    (fun x hx y hy g t cl rm st nm => ⟨hx, hy, g, t, cl.toClosed, rm, st, nm⟩)
    (fun y hy q nc => ⟨hy, q, nc⟩)
    _ B.changes le_rfl (List.drop_subset _ _) (List.drop_subset _ _) suffix
    B.suffix_instructions
  obtain ⟨ds, ly, rp⟩ := replay_blocks (e := K.n-E.n) (M := J.m) (K := J.k) q.free
    Position.instruction Position.instruction
    (fun x y r => by
      obtain ⟨hx, hy, _, _, _, _, st, nm⟩ := r
      exact st.lifted hx hy later nm)
    (fun y r => r.2.1.quietIn r.1 later) pp
  have spelled : ∀ dy ∈ ds.zip ybs, dy.2.map Position.instruction = dy.1.instructions := by
    intro dy hdy
    rcases rp.target_mem dy hdy with qd | ⟨_, _, r⟩
    · exact qd.2.1
    · exact r.2.2.1
  have build : ds.flatMap Change.instructions = K.instructions.drop J.path.length := by
    rw [flatMap_of_zip Change.instructions Position.instruction ds ybs ly spelled, ← hys,
      Endpoint.instructions, List.map_drop]
  have expands : J.instructions ++ ds.flatMap Change.instructions = K.instructions := by
    rw [build, ← later.instructions_eq, List.take_append_drop]
  have rpCut := rp.imp (Q' := fun dy : Change J.m J.k × List (Position source (K.n+K.k)) =>
      (dy.1.Quiet ∧ ∀ i ∈ dy.1.instructions, ¬ i.IsCut) ∧ dy.2.map Position.instruction = dy.1.instructions ∧
        ∃ y, dy.2 = [y] ∧ (y ∈ K.path ∧ p.quietWithNames y.instruction ∧ ¬ y.instruction.IsCut))
    (fun _ _ h => h) (fun dy ⟨qd, sp, y, e, m, qw, nc⟩ => ⟨⟨qd, fun i hi => by
      rw [← sp, e] at hi
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hi
      rw [hi]
      exact nc⟩, sp, y, e, m, qw, nc⟩)
  obtain ⟨σ, _, last, _, pre, _⟩ := blocks_index Position.instruction Position.instruction
    Change.instructions Change.instructions
    (Qd := fun d : Change J.m J.k => d.Quiet ∧ ∀ i ∈ d.instructions, ¬ i.IsCut)
    (Q := fun y : Position source (K.n+K.k) => y ∈ K.path ∧ p.quietWithNames y.instruction ∧ ¬ y.instruction.IsCut)
    lx ly rpCut
  have whole := pre B.changes.length le_rfl
  rw [List.take_length, last, List.take_length] at whole
  refine ⟨J, later, q, t, closed, room, ins, slots, clock, maps, quiet rfl, suffix, fun {u} start => ?_⟩
  let flags : K.m = J.m := later.current.choose
  let free : J.k = K.k := (Endpoint.inputAt_free later).choose
  exact ⟨{ retention := B.retention.compose q
           clock := B.clock ∘ u
           initial := start
           earlier := later
           sameFlag := flags.symm
           sameFree := free
           changes := ds
           expands := expands }, rfl, rfl, rfl,
    replayedBy_of_blocks hxs hys lx ly
      (rp.imp (fun _ _ h => h) (fun _ ⟨qd, sp, y, e, m, qw, _⟩ => ⟨qd, sp, y, e, m, qw⟩)), whole⟩

#print axioms PairedPaths.imp
#print axioms ClosedPairsFront.take_blocks
#print axioms ClosedPairsFront.blocks_late
#print axioms ClosedFront.replayed_blocks

end Hilbert16.CleanRoom.Retention
