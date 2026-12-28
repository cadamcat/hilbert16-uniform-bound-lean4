import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The last instruction of a closed start at an earlier chart

In a strict closed pairing, no quiet operation stands directly before an old
operation which does not open, after the front run: the partners of such an
operation and of the old operation before it follow each other, and they are
paired by a step. So the closed start at the chart before such an operation
ends with a restriction whenever that chart does.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem cons_eq_append_singleton {α : Type*} {a b : α} {l l₀ : List α}
    (h : a :: l = l₀ ++ [b]) : (l = [] ∧ b = a ∧ l₀ = []) ∨ ∃ l₀', l = l₀' ++ [b] ∧ l₀ = a :: l₀' := by
  cases l₀ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    exact .inl ⟨h.2, h.1.symm, rfl⟩
  | cons c l₀' =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact .inr ⟨l₀', h.2, by rw [h.1]⟩

/-- A split of a closed pairing at an old operation which does not open: when
strict, no new operation stands between the partners of it and of the old
operation before it, and those two partners are paired by a step. -/
theorem ClosedPairs.split_prev {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool} :
    ∀ {front last : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p s front last xs ys strict → ∀ x ∈ xs, ∃ (xs₁ xs₂ : List (Position source (X.n+X.k)))
      (ys₁ ys₂ : List (Position source (D.n+D.k))) (y : Position source (D.n+D.k))
      (g : Retention x.before y.before) (t : ℕ → ℕ), xs = xs₁ ++ x :: xs₂ ∧ ys = ys₁ ++ y :: ys₂ ∧
        g.Closed t strict ∧ g.FrontRoom ∧ p.StepVia s x y g t ∧ (strict = true → x.before.d = y.before.d) ∧
        ClosedPairs p s false last xs₂ ys₂ strict ∧
        (strict = true → front = false → ¬ x.instruction.Opens → xs₁ = [] → ys₁ = []) ∧
        (strict = true → ¬ x.instruction.Opens → ∀ x₀ xs₀, xs₁ = xs₀ ++ [x₀] →
          ∃ (y₀ : Position source (D.n+D.k)) (ys₀ : List (Position source (D.n+D.k)))
            (g₀ : Retention x₀.before y₀.before), ys₁ = ys₀ ++ [y₀] ∧ g₀.step x₀.instruction y₀.instruction)
  | _, _, _, _, .nil, x, hx => by simp at hx
  | _, _, _, _, .pair (x := x') (y := y') (xs := xs') (ys := ys') g t closed room _ _ step nm rest, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · refine ⟨[], xs', [], ys', _, g, t, rfl, rfl, closed, room, step, nm, rest,
        fun _ _ _ _ => rfl, fun _ _ x₀ xs₀ e => ?_⟩
      cases xs₀ <;> simp at e
    · obtain ⟨xs₁, xs₂, ys₁, ys₂, y, g', t', eqx, eqy, closed', room', step', nm', rest', A, B⟩ :=
        rest.split_prev x hx'
      refine ⟨x' :: xs₁, xs₂, y' :: ys₁, ys₂, y, g', t', by rw [eqx]; rfl, by rw [eqy]; rfl,
        closed', room', step', nm', rest', (fun _ _ _ e => nomatch e), fun hs no x₀ xs₀ e => ?_⟩
      rcases cons_eq_append_singleton e with ⟨e₁, rfl, rfl⟩ | ⟨xs₀', e₁, rfl⟩
      · rw [A hs rfl no e₁]
        exact ⟨y', [], g, rfl, step.2.2.1⟩
      · obtain ⟨y₀, ys₀, g₀, e₂, st⟩ := B hs no x₀ xs₀' e₁
        exact ⟨y₀, y' :: ys₀, g₀, by rw [e₂]; rfl, st⟩
  | _, _, _, _, .quiet (y := y') extra placed rest, x, hx => by
    obtain ⟨xs₁, xs₂, ys₁, ys₂, y, g', t', eqx, eqy, closed', room', step', nm', rest', A, B⟩ :=
      rest.split_prev x hx
    refine ⟨xs₁, xs₂, y' :: ys₁, ys₂, y, g', t', eqx, by rw [eqy]; rfl, closed', room', step', nm', rest',
      fun hs hf no e => ?_, fun hs no x₀ xs₀ e => ?_⟩
    · subst e
      rcases placed hs with h | ⟨_, h⟩ | ⟨x₁, xs₁', h, opens⟩
      · exact absurd (hf.symm.trans h) Bool.false_ne_true
      · rw [eqx] at h; simp at h
      · rw [eqx] at h
        simp only [List.nil_append, List.cons.injEq] at h
        rw [← h.1] at opens
        exact absurd opens no
    · obtain ⟨y₀, ys₀, g₀, e₂, st⟩ := B hs no x₀ xs₀ e
      exact ⟨y₀, y' :: ys₀, g₀, by rw [e₂]; rfl, st⟩
  | _, _, _, _, .frontAdjust (y := y') _ rest, x, hx => by
    obtain ⟨xs₁, xs₂, ys₁, ys₂, y, g', t', eqx, eqy, closed', room', step', nm', rest', A, B⟩ :=
      rest.split_prev x hx
    refine ⟨xs₁, xs₂, y' :: ys₁, ys₂, y, g', t', eqx, by rw [eqy]; rfl, closed', room', step', nm', rest',
      fun _ hf _ _ => Bool.noConfusion hf, fun hs no x₀ xs₀ e => ?_⟩
    obtain ⟨y₀, ys₀, g₀, e₂, st⟩ := B hs no x₀ xs₀ e
    exact ⟨y₀, y' :: ys₀, g₀, by rw [e₂]; rfl, st⟩

private theorem before_length_lt {N : ℕ} {ps : List (Position source N)} (ordered : Position.Ordered ps)
    {x : Position source N} (hx : x ∈ ps) :
    x.before.path.length < ps.length ∧ ps[x.before.path.length]? = some x := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
  have at_i : ps[i]? = some x := by rw [List.getElem?_eq_getElem hi, e]
  rw [ordered _ _ at_i]
  exact ⟨hi, at_i⟩

private theorem before_instructions {E : Endpoint source} {xs₁ xs₂ : List (Position source (E.n+E.k))}
    {x : Position source (E.n+E.k)} (hx : x ∈ E.path) (eq : E.path = xs₁ ++ x :: xs₂) :
    x.before.instructions = xs₁.map Position.instruction := by
  have at_i : E.path[xs₁.length]? = some x := by rw [eq]; simp
  have len := E.ordered _ _ at_i
  rw [← (Endpoint.before_earlier hx).instructions_eq, len, Endpoint.instructions, eq, List.map_append]
  exact List.take_left' (by simp)

/-- The chart before the partner of an old operation which does not open ends
with a restriction whenever the chart before the old operation does. -/
private theorem lastKind_at {X D : Endpoint source}
    {xs₁ xs₂ : List (Position source (X.n+X.k))} {ys₁ ys₂ : List (Position source (D.n+D.k))}
    {x : Position source (X.n+X.k)} {y : Position source (D.n+D.k)} (hx : x ∈ X.path) (hy : y ∈ D.path)
    (eqx : X.path = xs₁ ++ x :: xs₂) (eqy : D.path = ys₁ ++ y :: ys₂) (g : Retention x.before y.before)
    (B : ∀ x₀ xs₀, xs₁ = xs₀ ++ [x₀] →
      ∃ (y₀ : Position source (D.n+D.k)) (ys₀ : List (Position source (D.n+D.k)))
        (g₀ : Retention x₀.before y₀.before), ys₁ = ys₀ ++ [y₀] ∧ g₀.step x₀.instruction y₀.instruction) :
    g.LastKind := by
  intro l last
  rw [before_instructions hx eqx] at last
  rw [before_instructions hy eqy]
  have ne : xs₁ ≠ [] := by
    rintro rfl
    simp at last
  obtain ⟨xs₀, x₀, rfl⟩ : ∃ xs₀ x₀, xs₁ = xs₀ ++ [x₀] := ⟨_, _, (List.dropLast_append_getLast ne).symm⟩
  obtain ⟨y₀, ys₀, g₀, rfl, st⟩ := B x₀ xs₀ rfl
  have hx₀ : x₀.instruction = .restrict l := by simpa using last
  obtain ⟨l', hl'⟩ := st.restrict_left hx₀
  exact ⟨l', by simp [hl']⟩

private theorem drop_at {N : ℕ} {ps xs₁ xs₂ : List (Position source N)} {x : Position source N}
    (ordered : Position.Ordered ps) (eq : ps = xs₁ ++ x :: xs₂) :
    ps.drop x.before.path.length = x :: xs₂ := by
  have at_i : ps[xs₁.length]? = some x := by rw [eq]; simp
  rw [ordered _ _ at_i, eq]
  simp

/-- `Closed.ancestor`, and when strict, the closed start at the chart before
an old operation which does not open ends with a restriction whenever that
chart does. -/
theorem Closed.ancestor_last {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (here : p.FrontStage s) (pairs : ClosedPairs p s true true X.path D.path strict)
    {X' : Endpoint source} (h : X'.Earlier X) :
    ∃ (I : Endpoint source) (before : I.Earlier D) (q : Retention X' I) (t : ℕ → ℕ),
      q.Closed t strict ∧ q.FrontRoom ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧
      (∀ᶠ a in atTop, t (I.indexAt D before a) = X'.indexAt X h (s a)) ∧
      (p.AlongFree fun z => q.project (I.inputAt D before z) = X'.inputAt X h (p.project z)) ∧
      ClosedPairs p s false true (X.path.drop X'.path.length) (D.path.drop I.path.length) strict ∧
      (strict = true → p.NoQuietStores → q.NoQuietStores) ∧
      (strict = true → ∀ x ∈ X.path, x.before = X' → ¬ x.instruction.Opens → q.LastKind) := by
  rcases h with rfl | ⟨x, hx, rfl⟩
  · have hD : D.Earlier D := Or.inl rfl
    have hX : X'.Earlier X' := Or.inl rfl
    refine ⟨D, hD, p, s, .stage here pairs, here.2.2.2.1, ⟨HEq.rfl, HEq.rfl, here.2.1, rfl⟩,
      fun i => ⟨i, rfl, rfl⟩, ?_, ?_, ?_, fun _ => id, fun _ x hx e _ => ?_⟩
    · change ∀ᶠ a in atTop, s (D.indexAt D hD a) = X'.indexAt X' hX (s a)
      rw [Endpoint.indexAt_refl hD, Endpoint.indexAt_refl hX]
      exact Eventually.of_forall fun _ => rfl
    · change p.AlongFree fun z => p.project (D.inputAt D hD z) = X'.inputAt X' hX (p.project z)
      rw [Endpoint.inputAt_refl hD, Endpoint.inputAt_refl hX]
      intro W
      exact Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
    · simp only [List.drop_length]
      exact .nil
    · have lt := (before_length_lt X'.ordered hx).1
      rw [e] at lt
      exact absurd lt (lt_irrefl _)
  · obtain ⟨xs₁, xs₂, ys₁, ys₂, y, g, t, eqx, eqy, closed, room, step, nm, rest, _, B⟩ :=
      pairs.split_prev x hx
    have hy : y ∈ D.path := by rw [eqy]; simp
    have whole := step
    obtain ⟨_, keep, _, slots, _, clock, maps, _⟩ := step
    refine ⟨y.before, Endpoint.before_earlier hy, g, t, closed, room, keep, slots, ?_, ?_, ?_,
      fun hs _ => noQuietStores_of_count g (nm hs), fun hs x' hx' e no => ?_⟩
    · change ∀ᶠ a in atTop, t (y.before.indexAt D (Endpoint.before_earlier hy) a) =
        x.before.indexAt X (Endpoint.before_earlier hx) (s a)
      rw [Endpoint.indexAt_before hy, Endpoint.indexAt_before hx]
      exact clock
    · change p.AlongFree fun z => g.project (y.before.inputAt D (Endpoint.before_earlier hy) z) =
        x.before.inputAt X (Endpoint.before_earlier hx) (p.project z)
      rw [Endpoint.inputAt_before hy, Endpoint.inputAt_before hx]
      exact maps
    · rw [drop_at X.ordered eqx, drop_at D.ordered eqy]
      exact .pair g t closed room (Endpoint.before_earlier hx) (Endpoint.before_earlier hy) whole nm rest
    · have at' := (before_length_lt X.ordered hx').2
      rw [e] at at'
      obtain rfl : x' = x := Option.some.inj (at'.symm.trans (before_length_lt X.ordered hx).2)
      exact lastKind_at hx hy eqx eqy g (B hs no)


#print axioms ClosedPairs.split_prev
#print axioms Closed.ancestor_last

end Hilbert16.CleanRoom.Retention
