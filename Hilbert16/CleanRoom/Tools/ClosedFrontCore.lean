import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageCompose
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # Closed starts with quiet cuts in front: earlier charts, composites

The closed start at an earlier chart, the composite of two closed starts and
the weak form keep the quiet cuts of the new chart in the front run, at every
pair. A paired operation which is a cut is paired with a cut, so a quiet cut of
the composite read through a quiet cut of the first start stands in its front
run; a quiet cut of the second start stands in its front run, which lies in the
front run of the first.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–131,233–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A paired operation which is a cut is paired with a cut. -/
theorem _root_.Hilbert16.CleanRoom.Retention.step.isCut {E D : Endpoint source} {g : Retention E D}
    {i j : Instruction} (step : g.step i j) (cut : j.IsCut) : i.IsCut := by
  rcases step with ⟨_,_,hj⟩ | ⟨_,_,_,_,_,hj,_⟩ | ⟨_,_,_,hj⟩ |
    ⟨_,_,_,_,_,hj,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,hj,_⟩ |
    ⟨_,_,_,_,hi,hj,_,_⟩ | ⟨_,hj⟩ | ⟨_,hj⟩
  all_goals first
    | (rw [hj] at cut; exact False.elim cut)
    | (rw [hi]; trivial)

/-- Each old operation of a closed pairing with quiet cuts in front has a
partner, through a closed stage comparison with quiet cuts in front, with the
rest paired after both. -/
theorem ClosedPairsFront.split {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} :
    ∀ {front last : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairsFront p s front last xs ys strict → ∀ x ∈ xs, ∃ (xs₁ xs₂ : List (Position source (X.n+X.k)))
      (ys₁ ys₂ : List (Position source (D.n+D.k))) (y : Position source (D.n+D.k))
      (g : Retention x.before y.before) (t : ℕ → ℕ), xs = xs₁ ++ x :: xs₂ ∧ ys = ys₁ ++ y :: ys₂ ∧
        g.ClosedFront t strict ∧ g.FrontRoomAt flag.stored ∧ p.StepVia s x y g t ∧
        (strict = true → x.before.d = y.before.d) ∧
        ClosedPairsFront p s false last xs₂ ys₂ strict
  | _, _, _, _, .nil, x, hx => by simp at hx
  | _, _, _, _, .pair (x := x') (xs := xs') (ys := ys') g t closed room _ _ step nm rest, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨[], xs', [], ys', _, g, t, rfl, rfl, closed, room, step, nm, rest⟩
    · obtain ⟨xs₁, xs₂, ys₁, ys₂, y, g', t', eqx, eqy, closed', room', step', nm', rest'⟩ :=
        rest.split x hx'
      exact ⟨x' :: xs₁, xs₂, _ :: ys₁, ys₂, y, g', t', by rw [eqx]; rfl, by rw [eqy]; rfl,
        closed', room', step', nm', rest'⟩
  | _, _, _, _, .quiet (y := y') extra _ _ rest, x, hx => by
    obtain ⟨xs₁, xs₂, ys₁, ys₂, y, g', t', eqx, eqy, closed', room', step', nm', rest'⟩ := rest.split x hx
    exact ⟨xs₁, xs₂, y' :: ys₁, ys₂, y, g', t', eqx, by rw [eqy]; rfl, closed', room', step', nm', rest'⟩
  | _, _, _, _, .frontAdjust (y := y') _ rest, x, hx => by
    obtain ⟨xs₁, xs₂, ys₁, ys₂, y, g', t', eqx, eqy, closed', room', step', nm', rest'⟩ := rest.split x hx
    exact ⟨xs₁, xs₂, y' :: ys₁, ys₂, y, g', t', eqx, by rw [eqy]; rfl, closed', room', step', nm', rest'⟩

private theorem drop_at' {N : ℕ} {ps xs₁ xs₂ : List (Position source N)} {x : Position source N}
    (ordered : Position.Ordered ps) (eq : ps = xs₁ ++ x :: xs₂) :
    ps.drop x.before.path.length = x :: xs₂ := by
  have at_i : ps[xs₁.length]? = some x := by rw [eq]; simp
  rw [ordered _ _ at_i, eq]
  simp

/-- A closed start with quiet cuts in front contains one of the same strength
for each earlier chart, at the partner of its operation, with the later
operations paired after both with quiet cuts in front. -/
theorem ClosedFront.ancestorAt [flag : StoreFlag] {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} (here : p.FrontStageAt flag.stored s)
    (pairs : ClosedPairsFront p s true true X.path D.path strict)
    {X' : Endpoint source} (h : X'.Earlier X) :
    ∃ (I : Endpoint source) (before : I.Earlier D) (q : Retention X' I) (t : ℕ → ℕ),
      q.ClosedFront t strict ∧ q.FrontRoomAt flag.stored ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧
      (∀ᶠ a in atTop, t (I.indexAt D before a) = X'.indexAt X h (s a)) ∧
      (p.AlongFree fun z => q.project (I.inputAt D before z) = X'.inputAt X h (p.project z)) ∧
      ClosedPairsFront p s false true (X.path.drop X'.path.length) (D.path.drop I.path.length) strict ∧
      (strict = true → p.NoQuietStores → q.NoQuietStores) := by
  rcases h with rfl | ⟨x, hx, rfl⟩
  · have hD : D.Earlier D := Or.inl rfl
    have hX : X'.Earlier X' := Or.inl rfl
    refine ⟨D, hD, p, s, .stage here pairs, here.frontRoom, ⟨HEq.rfl, HEq.rfl, here.passive, rfl⟩,
      fun i => ⟨i, rfl, rfl⟩, ?_, ?_, ?_, fun _ => id⟩
    · change ∀ᶠ a in atTop, s (D.indexAt D hD a) = X'.indexAt X' hX (s a)
      rw [Endpoint.indexAt_refl hD, Endpoint.indexAt_refl hX]
      exact Eventually.of_forall fun _ => rfl
    · change p.AlongFree fun z => p.project (D.inputAt D hD z) = X'.inputAt X' hX (p.project z)
      rw [Endpoint.inputAt_refl hD, Endpoint.inputAt_refl hX]
      intro W
      exact Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
    · simp only [List.drop_length]
      exact .nil
  · obtain ⟨xs₁, xs₂, ys₁, ys₂, y, g, t, eqx, eqy, closed, room, step, nm, rest⟩ := pairs.split x hx
    have hy : y ∈ D.path := by rw [eqy]; simp
    have whole := step
    obtain ⟨_, keep, _, slots, _, clock, maps, _⟩ := step
    refine ⟨y.before, Endpoint.before_earlier hy, g, t, closed, room, keep, slots, ?_, ?_, ?_,
      fun hs _ => noQuietStores_of_count g (nm hs)⟩
    · change ∀ᶠ a in atTop, t (y.before.indexAt D (Endpoint.before_earlier hy) a) =
        x.before.indexAt X (Endpoint.before_earlier hx) (s a)
      rw [Endpoint.indexAt_before hy, Endpoint.indexAt_before hx]
      exact clock
    · change p.AlongFree fun z => g.project (y.before.inputAt D (Endpoint.before_earlier hy) z) =
        x.before.inputAt X (Endpoint.before_earlier hx) (p.project z)
      rw [Endpoint.inputAt_before hy, Endpoint.inputAt_before hx]
      exact maps
    · rw [drop_at' X.ordered eqx, drop_at' D.ordered eqy]
      exact .pair g t closed room (Endpoint.before_earlier hx) (Endpoint.before_earlier hy) whole nm rest

/-- `ClosedFront.ancestorAt` with the flag down. -/
theorem ClosedFront.ancestor {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} (here : p.FrontStage s)
    (pairs : ClosedPairsFront p s true true X.path D.path strict)
    {X' : Endpoint source} (h : X'.Earlier X) :
    ∃ (I : Endpoint source) (before : I.Earlier D) (q : Retention X' I) (t : ℕ → ℕ),
      q.ClosedFront t strict ∧ q.FrontRoom ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧
      (∀ᶠ a in atTop, t (I.indexAt D before a) = X'.indexAt X h (s a)) ∧
      (p.AlongFree fun z => q.project (I.inputAt D before z) = X'.inputAt X h (p.project z)) ∧
      ClosedPairsFront p s false true (X.path.drop X'.path.length) (D.path.drop I.path.length) strict ∧
      (strict = true → p.NoQuietStores → q.NoQuietStores) :=
  ClosedFront.ancestorAt (flag := .keep) here pairs h

private theorem placed_weaken' {X : Endpoint source} {front l₁ l₂ : Bool}
    {xs : List (Position source (X.n+X.k))}
    (h : front = true ∨ (l₁ = true ∧ xs = []) ∨ ∃ x xs', xs = x :: xs' ∧ x.instruction.Opens) :
    front = true ∨ ((l₁ || l₂) = true ∧ xs = []) ∨ ∃ x xs', xs = x :: xs' ∧ x.instruction.Opens :=
  h.imp id (Or.imp (fun ⟨e, hx⟩ => ⟨by rw [e]; rfl, hx⟩) id)

/-- Two closed starts with quiet cuts in front in succession, when admission
passes through every pair of starts at one stage of which the second is closed:
the second matches along its admitted regimes and admission passes through it. -/
theorem ClosedFront.cut_admits [flag : StoreFlag] {strict : Bool}
    (admits : ∀ {X I J : Endpoint source} (p : Retention X I) (q : Retention I J) {t : ℕ → ℕ},
      q.FrontStageAt flag.stored t → ClosedPairs q t true true I.path J.path strict → p.AdmitsThrough q)
    {X D J : Endpoint source} {p : Retention X D} {q : Retention D J} {s t : ℕ → ℕ}
    (first : p.ClosedFront (flag := .keep) s strict) (second : q.ClosedFront t strict) :
    q.MatchesAlongFree ∧ p.AdmitsThrough q := by
  cases second with
  | unchanged _ => exact ⟨identity_matchesAlongFree' _, admitsThrough_identity p⟩
  | stage here₂ pairs₂ =>
    cases first with
    | unchanged _ => exact ⟨here₂.matchesAlongFree, identity_admitsThrough _ q⟩
    | stage _ _ => exact ⟨here₂.matchesAlongFree, admits p q here₂ pairs₂.toPairs⟩

mutual
/-- A closed start with quiet cuts in front with the flag down is one with either flag. -/
theorem ClosedFront.raise [flag : StoreFlag] {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} (h : p.ClosedFront (flag := .keep) s strict) : p.ClosedFront s strict :=
  match h with
  | .unchanged (flag := .keep) X => .unchanged X
  | .stage (flag := .keep) here pairs => .stage (FrontStage.flag here) (ClosedPairsFront.raise pairs)
  termination_by structural h

/-- A closed pairing with quiet cuts in front with the flag down is one with either flag. -/
theorem ClosedPairsFront.raise [flag : StoreFlag] {X D : Endpoint source} {p : Retention X D}
    {s : ℕ → ℕ} {front last strict : Bool} {xs : List (Position source (X.n+X.k))}
    {ys : List (Position source (D.n+D.k))}
    (h : ClosedPairsFront (flag := .keep) p s front last xs ys strict) :
    ClosedPairsFront p s front last xs ys strict :=
  match h with
  | .nil (flag := .keep) => .nil
  | .pair (flag := .keep) g t c r o n st nm rest =>
    .pair g t (ClosedFront.raise c) (FrontRoom.flag r) o n st nm (ClosedPairsFront.raise rest)
  | .quiet (flag := .keep) (cutRecord := q) e placed inF rest =>
    .quiet (cutRecord := q) e placed inF (ClosedPairsFront.raise rest)
  | .frontAdjust (flag := .keep) c rest => .frontAdjust c (ClosedPairsFront.raise rest)
  termination_by structural h
end

mutual
/-- Two closed starts with quiet cuts in front, of one strength, compose. -/
theorem ClosedFront.compose [flag : StoreFlag] {strict : Bool}
    (admits : ∀ {X I J : Endpoint source} (p : Retention X I) (q : Retention I J) {t : ℕ → ℕ},
      q.FrontStageAt flag.stored t → ClosedPairs q t true true I.path J.path strict → p.AdmitsThrough q)
    {X D J : Endpoint source} {p : Retention X D} {q : Retention D J} {s t : ℕ → ℕ}
    (first : p.ClosedFront (flag := .keep) s strict) (second : q.ClosedFront t strict) :
    (p.compose q).ClosedFront (s ∘ t) strict :=
  match first, second with
  | .unchanged (flag := .keep) _, second => second
  | first, .unchanged _ => first.raise
  | .stage (flag := .keep) here₁ pairs₁, .stage here₂ pairs₂ =>
    have admit := admits p q here₂ pairs₂.toPairs
    .stage (FrontStageAt.compose here₁ here₂ pairs₂.toPairs admit)
      (ClosedPairsFront.compose admits pairs₁ pairs₂ id here₂.sameStage here₂.matchesAlongFree admit)
  termination_by structural second

/-- Two closed pairings with quiet cuts in front, of one strength, compose. -/
theorem ClosedPairsFront.compose [flag : StoreFlag] {strict : Bool}
    (admits : ∀ {X I J : Endpoint source} (p : Retention X I) (q : Retention I J) {t : ℕ → ℕ},
      q.FrontStageAt flag.stored t → ClosedPairs q t true true I.path J.path strict → p.AdmitsThrough q)
    {X D J : Endpoint source} {p : Retention X D} {q : Retention D J} {s t : ℕ → ℕ}
    {front₁ front₂ last₁ last₂ : Bool}
    {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
    {zs : List (Position source (J.n+J.k))}
    (first : ClosedPairsFront (flag := .keep) p s front₁ last₁ xs ys strict)
    (second : ClosedPairsFront q t front₂ last₂ ys zs strict)
    (coherent : front₂ = true → front₁ = true)
    (stage : q.SameStage t) (hh : q.MatchesAlongFree) (transfer : p.AdmitsThrough q) :
    ClosedPairsFront (p.compose q) (s ∘ t) front₁ (last₁ || last₂) xs zs strict :=
  match first, second with
  | first, .quiet (cutRecord := r) extra placed inF rest =>
    .quiet (cutRecord := r) (quietWithNames_compose_right extra)
      (fun hs => match placed hs with
       | .inl f => .inl (coherent f)
       | .inr (.inl ⟨e, hys⟩) => .inr (.inl ⟨by rw [e, Bool.or_true], first.toPairs.source_nil hys⟩)
       | .inr (.inr ⟨_, _, eq, opens⟩) => placed_weaken' (first.toPairs.placed_through hs eq opens))
      (fun cut => coherent (inF cut))
      (ClosedPairsFront.compose admits first rest coherent stage hh transfer)
  | first, .frontAdjust c rest => by
    obtain rfl := coherent rfl
    exact .frontAdjust c (ClosedPairsFront.compose admits first rest coherent stage hh transfer)
  | .nil (flag := .keep), .nil => .nil
  | .pair (flag := .keep) g₁ t₁ c₁ room₁ hx hy st₁ nm₁ r₁, .pair g₂ t₂ c₂ room₂ _ hz st₂ nm₂ r₂ =>
    .pair (g₁.compose g₂) (t₁ ∘ t₂) (ClosedFront.compose admits c₁ c₂) (FrontRoom.composeAt room₁ room₂) hx hz
      (st₁.compose st₂ hx hy hz stage hh transfer (ClosedFront.cut_admits admits c₁ c₂))
      (fun hs => (nm₁ hs).trans (nm₂ hs))
      (ClosedPairsFront.compose admits r₁ r₂ id stage hh transfer)
  | .quiet (flag := .keep) (cutRecord := rz) e₁ placed₁ inF₁ r₁, .pair g₂ t₂ c₂ _ _ _ st₂ _ r₂ =>
    .quiet (cutRecord := QuietCut.compose rz st₂.1 st₂.2.2.1 st₂.2.2.2.2.2.2.2
        (Closed.admits_any admits c₂.toClosed).1 (Closed.admits_any admits c₂.toClosed).2)
      (quietWithNames_compose_left e₁ st₂.embedded) (fun hs => placed_weaken' (placed₁ hs))
      (fun cut => inF₁ (st₂.2.2.1.isCut cut))
      (ClosedPairsFront.compose admits r₁ r₂ (fun h => Bool.noConfusion h) stage hh transfer)
  | .frontAdjust (flag := .keep) c r₁, .pair g₂ t₂ _ _ _ _ st₂ _ r₂ =>
    .frontAdjust (st₂.2.2.1.adjust_of_adjust c)
      (ClosedPairsFront.compose admits r₁ r₂ (fun _ => rfl) stage hh transfer)
  termination_by structural second
end

mutual
/-- A closed start with quiet cuts in front, of either strength, is a weak one. -/
theorem ClosedFront.weaken {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.ClosedFront s strict) : p.ClosedFront s false :=
  match h with
  | .unchanged X => .unchanged X
  | .stage here pairs => .stage here (ClosedPairsFront.weaken pairs)
  termination_by structural h

/-- A closed pairing with quiet cuts in front, of either strength, is a weak one. -/
theorem ClosedPairsFront.weaken {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool}
    {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
    (h : ClosedPairsFront p s front last xs ys strict) : ClosedPairsFront p s front last xs ys false :=
  match h with
  | .nil => .nil
  | .pair g t c r o n st _ rest =>
    .pair g t (ClosedFront.weaken c) r o n st (fun e => Bool.noConfusion e) (ClosedPairsFront.weaken rest)
  | .quiet (cutRecord := r) e _ inF rest => .quiet (cutRecord := r) e (fun e => Bool.noConfusion e) inF (ClosedPairsFront.weaken rest)
  | .frontAdjust c rest => .frontAdjust c (ClosedPairsFront.weaken rest)
  termination_by structural h
end

#print axioms Retention.step.isCut
#print axioms ClosedPairsFront.split
#print axioms ClosedFront.ancestor
#print axioms ClosedFront.cut_admits
#print axioms ClosedFront.compose
#print axioms ClosedFront.weaken

#print axioms ClosedFront.raise

end Hilbert16.CleanRoom.Retention
