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
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComposedRecipeReceipts
import Hilbert16.CleanRoom.Tools.ComposedRetainedStages
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.FrontRows
import Hilbert16.CleanRoom.Tools.IncludedComposition
import Hilbert16.CleanRoom.Tools.RestrictionMatchesAlong
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetainedRecipeSteps
import Hilbert16.CleanRoom.Tools.StageCompose
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Transport
/-! # The closed start at an earlier chart, and the composite of two

The start at an earlier chart is the stage comparison of its paired operation,
with the later operations paired after both. Two closed starts compose stage by
stage; the front chart of the composite is the chart matched to the front chart
of the first.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

section StoredChain

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- An operation of a front run is one of a front run with stores. -/
theorem Instruction.frontStored_of_front {i : Instruction} (h : i.Front ∨ i = .adjust) : i.FrontStored := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- A selection, a cut, a correction or a store keeps every first block. -/
theorem keepsFirst_of_frontStored {e : ℕ} {i : Instruction} (h : i.FrontStored) : KeepsFirst e i := by
  rcases h with h | h | ⟨_, _, _, _, f, rfl⟩
  · exact keepsFirst_of_front (Or.inl h)
  · exact keepsFirst_of_front (Or.inr h)
  · trivial

/-- A row read at a stage of a front run with stores stays a row at every later
stage of the run. -/
theorem EndRow.forward_stored {Q R : Endpoint source} (hQR : Q.Earlier R)
    (front : ∀ i ∈ R.instructions, i.FrontStored) {e : ℕ} {f : Space e → ℝ} {i : ℕ}
    (row : EndRow Q e f i) : EndRow R e f i :=
  StageChain.rows_kept_from R.history.chain hQR
    (fun q hq => keepsFirst_of_frontStored (front _ (List.mem_map.mpr ⟨q, hq, rfl⟩))) row

/-- INDUCTION. A front run with stores keeps the number of ordinary inputs. -/
theorem StageChain.n_eq_of_frontStored {free : Fin k₀ ↪o Fin k}
    {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} (H : StageChain source free Y B) {Q : Endpoint source}
    (hQ : Q.Earlier H.endpoint)
    (front : ∀ q ∈ H.endpoint.path, q.instruction.FrontStored) :
    Q.n = H.endpoint.n := by
  induction H with
  | start =>
    rcases hQ with eq | ⟨p, hp, _⟩
    · rw [eq]
    · cases hp
  | @absorb _ _ _ _ Y B H ready g adm ok pos can ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.absorb ready g adm ok pos can).endpoint) rfl hQ
      with eq | earlier
    · rw [eq]
    · exact ih earlier (forall_append (E := H.endpoint) (Pr := fun i => i.FrontStored) front).1
  | @move _ _ _ _ _ _ Y B H M ok points ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.move M ok points).endpoint) rfl hQ with eq | _
    · rw [eq]
    · have last := (forall_append (E := H.endpoint) (Pr := fun i => i.FrontStored) front).2
      cases M <;> simp [Instruction.FrontStored, Instruction.Front, Move.instruction] at last
  | @implicit _ _ _ _ _ _ Y B H idx ready reg ok s strict along ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.implicit idx ready reg ok s strict along).endpoint) rfl hQ
      with eq | _
    · rw [eq]
    · have last := (forall_append (E := H.endpoint) (Pr := fun i => i.FrontStored) front).2
      simp [Instruction.FrontStored, Instruction.Front] at last
  | adjust H offset small fixed ok ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.adjust offset small fixed ok).endpoint) rfl hQ
      with eq | earlier
    · rw [eq]
    · exact ih earlier (forall_append (E := H.endpoint) (Pr := fun i => i.FrontStored) front).1
  | narrow H U W h points ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.narrow U W h points).endpoint) rfl hQ with eq | earlier
    · rw [eq]
    · exact ih earlier (forall_append (E := H.endpoint) (Pr := fun i => i.FrontStored) front).1
  | subsequence H s strict ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.subsequence s strict).endpoint) rfl hQ with eq | earlier
    · rw [eq]
    · exact ih earlier (forall_append (E := H.endpoint) (Pr := fun i => i.FrontStored) front).1

/-- Two front charts with stores of one chart hold the same number of ordinary
inputs. -/
theorem Endpoint.n_eq_of_frontStored {Q R : Endpoint source} (hQR : Q.Earlier R)
    (front : ∀ i ∈ R.instructions, i.FrontStored) : Q.n = R.n :=
  StageChain.n_eq_of_frontStored R.history.chain hQR
    (fun q hq => front _ (List.mem_map.mpr ⟨q, hq, rfl⟩))

/-- `Endpoint.n_eq_of_front` with the flag. -/
theorem Endpoint.n_eq_of_frontAt {w : Bool} {Q R : Endpoint source} (hQR : Q.Earlier R)
    (front : ∀ i ∈ R.instructions, i.FrontAt w) : Q.n = R.n := by
  cases w
  · exact Endpoint.n_eq_of_front hQR front
  · exact Endpoint.n_eq_of_frontStored hQR front

/-- `EndRow.forward` with the flag. -/
theorem EndRow.forward_at {w : Bool} {Q R : Endpoint source} (hQR : Q.Earlier R)
    (front : ∀ i ∈ R.instructions, i.FrontAt w) {e : ℕ} {f : Space e → ℝ} {i : ℕ}
    (row : EndRow Q e f i) : EndRow R e f i := by
  cases w
  · exact EndRow.forward hQR front row
  · exact EndRow.forward_stored hQR front row

end StoredChain

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Each old operation of a closed pairing has a partner, through a closed
stage comparison, with the rest paired after both. -/
theorem ClosedPairs.split {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} :
    ∀ {front last : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p s front last xs ys strict → ∀ x ∈ xs, ∃ (xs₁ xs₂ : List (Position source (X.n+X.k)))
      (ys₁ ys₂ : List (Position source (D.n+D.k))) (y : Position source (D.n+D.k))
      (g : Retention x.before y.before) (t : ℕ → ℕ), xs = xs₁ ++ x :: xs₂ ∧ ys = ys₁ ++ y :: ys₂ ∧
        g.Closed t strict ∧ g.FrontRoomAt flag.stored ∧ p.StepVia s x y g t ∧
        (strict = true → x.before.d = y.before.d) ∧
        ClosedPairs p s false last xs₂ ys₂ strict
  | _, _, _, _, .nil, x, hx => by simp at hx
  | _, _, _, _, .pair (x := x') (xs := xs') (ys := ys') g t closed room _ _ step nm rest, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨[], xs', [], ys', _, g, t, rfl, rfl, closed, room, step, nm, rest⟩
    · obtain ⟨xs₁, xs₂, ys₁, ys₂, y, g', t', eqx, eqy, closed', room', step', nm', rest'⟩ :=
        rest.split x hx'
      exact ⟨x' :: xs₁, xs₂, _ :: ys₁, ys₂, y, g', t', by rw [eqx]; rfl, by rw [eqy]; rfl,
        closed', room', step', nm', rest'⟩
  | _, _, _, _, .quiet (y := y') extra _ rest, x, hx => by
    obtain ⟨xs₁, xs₂, ys₁, ys₂, y, g', t', eqx, eqy, closed', room', step', nm', rest'⟩ := rest.split x hx
    exact ⟨xs₁, xs₂, y' :: ys₁, ys₂, y, g', t', eqx, by rw [eqy]; rfl, closed', room', step', nm', rest'⟩
  | _, _, _, _, .frontAdjust (y := y') _ rest, x, hx => by
    obtain ⟨xs₁, xs₂, ys₁, ys₂, y, g', t', eqx, eqy, closed', room', step', nm', rest'⟩ := rest.split x hx
    exact ⟨xs₁, xs₂, y' :: ys₁, ys₂, y, g', t', eqx, by rw [eqy]; rfl, closed', room', step', nm', rest'⟩

private theorem drop_at {N : ℕ} {ps xs₁ xs₂ : List (Position source N)} {x : Position source N}
    (ordered : Position.Ordered ps) (eq : ps = xs₁ ++ x :: xs₂) :
    ps.drop x.before.path.length = x :: xs₂ := by
  have at_i : ps[xs₁.length]? = some x := by rw [eq]; simp
  rw [ordered _ _ at_i, eq]
  simp

/-- A closed start contains a closed start of the same strength for each
earlier chart, at the partner of its operation, with the later operations
paired after both. When strict, a start without quiet stores has one there. -/
theorem Closed.ancestorAt [flag : StoreFlag] {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} (here : p.FrontStageAt flag.stored s) (pairs : ClosedPairs p s true true X.path D.path strict)
    {X' : Endpoint source} (h : X'.Earlier X) :
    ∃ (I : Endpoint source) (before : I.Earlier D) (q : Retention X' I) (t : ℕ → ℕ),
      q.Closed t strict ∧ q.FrontRoomAt flag.stored ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧
      (∀ᶠ a in atTop, t (I.indexAt D before a) = X'.indexAt X h (s a)) ∧
      (p.AlongFree fun z => q.project (I.inputAt D before z) = X'.inputAt X h (p.project z)) ∧
      ClosedPairs p s false true (X.path.drop X'.path.length) (D.path.drop I.path.length) strict ∧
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
    · rw [drop_at X.ordered eqx, drop_at D.ordered eqy]
      exact .pair g t closed room (Endpoint.before_earlier hx) (Endpoint.before_earlier hy) whole nm rest

/-- `Closed.ancestorAt` with the flag down. -/
theorem Closed.ancestor {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} (here : p.FrontStage s) (pairs : ClosedPairs p s true true X.path D.path strict)
    {X' : Endpoint source} (h : X'.Earlier X) :
    ∃ (I : Endpoint source) (before : I.Earlier D) (q : Retention X' I) (t : ℕ → ℕ),
      q.Closed t strict ∧ q.FrontRoom ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧
      (∀ᶠ a in atTop, t (I.indexAt D before a) = X'.indexAt X h (s a)) ∧
      (p.AlongFree fun z => q.project (I.inputAt D before z) = X'.inputAt X h (p.project z)) ∧
      ClosedPairs p s false true (X.path.drop X'.path.length) (D.path.drop I.path.length) strict ∧
      (strict = true → p.NoQuietStores → q.NoQuietStores) :=
  Closed.ancestorAt (flag := .keep) here pairs h

/-- A closed start is a start of a segment. -/
theorem Closed.starts {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.Closed s strict) : p.Starts s := by
  cases h with
  | unchanged X => exact .inl ⟨rfl, HEq.rfl, rfl⟩
  | stage here pairs =>
    obtain ⟨stage, pass, _, _, ⟨Q, g, front, compared, insertion, _⟩, _⟩ := here
    exact .inr ⟨⟨stage, pass, .inr (EmbeddedFreeSteps.at_anchors_adjust (p := p) pairs.forget stage)⟩,
      stage.formulas, stage.leading, ⟨Q, g, front, compared, insertion⟩⟩

/-- Comparisons along admitted regimes compose when admission by the composite
passes to the second. -/
theorem MatchesAlongFree.compose_admits {E D K : Endpoint source} {g : Retention E D}
    {h : Retention D K} (hg : g.MatchesAlongFree) (hh : h.MatchesAlongFree)
    (admit : g.AdmitsThrough h) : (g.compose h).MatchesAlongFree := by
  have both := AlongFree.compose
    (test₁ := fun y => y ∈ D.field.core.realDomain ∧ g.project y ∈ E.field.core.realDomain ∧
      D.input y = E.input (g.project y) ∧ g.matchesAt y)
    (test₂ := fun x => x ∈ K.field.core.realDomain ∧ h.project x ∈ D.field.core.realDomain ∧
      K.input x = D.input (h.project x) ∧ h.matchesAt x) hg hh hh admit
  show (g.compose h).AlongFree fun x => x ∈ K.field.core.realDomain ∧
    (g.compose h).project x ∈ E.field.core.realDomain ∧ K.input x = E.input ((g.compose h).project x) ∧
    (g.compose h).matchesAt x
  refine both.mono fun x ⟨hx, gx⟩ => ?_
  rw [compose_project, Function.comp_apply]
  refine ⟨hx.1, gx.2.1, hx.2.2.1.trans gx.2.2.1, fun i => ?_, fun i => ?_⟩
  · rw [compose_project, Function.comp_apply]
    exact (hx.2.2.2.1 (g.node i)).trans (gx.2.2.2.1 i)
  · rw [compose_project, Function.comp_apply]
    exact (hx.2.2.2.2 (g.slot i)).trans (gx.2.2.2.2 i)

/-- The front clause composes. -/
theorem FrontRoom.compose {X I J : Endpoint source} {p : Retention X I} {q : Retention I J}
    (hp : p.FrontRoom) (hq : q.FrontRoom) : (p.compose q).FrontRoom := by
  intro front
  obtain ⟨frontI, match₁, room₁⟩ := hp front
  obtain ⟨frontJ, match₂, room₂⟩ := hq frontI
  refine ⟨frontJ, FrontMatch.compose_included match₁ match₂ room₂, ?_⟩
  rw [compose_project]
  exact room₁.comp room₂

/-- The front clause composes with the flag of the second factor; the first
has the flag down. -/
theorem FrontRoom.composeAt {w : Bool} {X I J : Endpoint source} {p : Retention X I} {q : Retention I J}
    (hp : p.FrontRoom) (hq : q.FrontRoomAt w) : (p.compose q).FrontRoomAt w := by
  refine FrontRoomAt.intro fun front => ?_
  obtain ⟨frontI, match₁, room₁⟩ := hp front
  obtain ⟨frontJ, match₂, room₂⟩ := hq.apply frontI
  refine ⟨frontJ, FrontMatch.compose_included match₁ match₂ room₂, ?_⟩
  rw [compose_project]
  exact room₁.comp room₂

/-- The front clause with the flag down holds with either flag. -/
theorem FrontRoom.flag {w : Bool} {X D : Endpoint source} {p : Retention X D} (h : p.FrontRoom) :
    p.FrontRoomAt w :=
  FrontRoomAt.intro fun all => by
    obtain ⟨front, m, mp⟩ := h all
    exact ⟨fun i hi => Instruction.frontAt_of_front (front i hi), m, mp⟩

/-- The rows of a composite of two starts at one stage. The nodes which the
second start adds have its rows; a node which the first adds is read through
the start of the second at the front chart of the first rows, where the old
first block sits after the block the second inserts. Both are read at the later
of the two front charts. Source: `05-elimination.tex:100–131,233–269`. -/
theorem FrontRows.compose {X I J : Endpoint source} {p : Retention X I} {q : Retention I J}
    {t : ℕ → ℕ} {strict : Bool} (rows₁ : p.FrontRows) (second : q.FrontStage t)
    (pairs : ClosedPairs q t true true I.path J.path strict) : (p.compose q).FrontRows := by
  obtain ⟨R₁, ⟨R₁I, R₁front⟩, bound₁, all₁⟩ := rows₁
  have whole := second
  obtain ⟨_, _, _, _, _, R₂, ⟨R₂J, R₂front⟩, _, all₂⟩ := second
  obtain ⟨J'', b, h, _, _, roomH, insH, _⟩ := Closed.ancestor whole pairs R₁I
  obtain ⟨frontJ'', matchH, inclH⟩ := roomH R₁front
  have hPass : h.Passive := insH.2.2.1
  have sizeH : J''.n - R₁.n = J.n - I.n := insH.2.2.2
  have nXI : X.n ≤ I.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have nIJ : I.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  have nRJ : R₁.n ≤ J''.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding h.ordinary
  have boundJ'' : J.n - X.n ≤ J''.n := by omega
  obtain ⟨mI, _⟩ := R₁I.current
  obtain ⟨mJ, _⟩ := b.current
  obtain ⟨R, RJ, Rfront, fromR₂, fromJ'', boundR⟩ : ∃ R : Endpoint source, R.Earlier J ∧
      (∀ i ∈ R.instructions, i.Front ∨ i = .adjust) ∧ R₂.Earlier R ∧ J''.Earlier R ∧ J.n - X.n ≤ R.n := by
    rcases Endpoint.Earlier.compare R₂J b with h₂ | h₂
    · exact ⟨J'', b, frontJ'', h₂, Or.inl rfl, boundJ''⟩
    · refine ⟨R₂, R₂J, R₂front, Or.inl rfl, h₂, ?_⟩
      have := Endpoint.n_eq_of_front h₂ R₂front
      omega
  refine ⟨R, ⟨RJ, Rfront⟩, boundR, fun i hi => ?_⟩
  by_cases hq : ∃ j, q.node j = i
  · obtain ⟨j, rfl⟩ := hq
    have hj : j ∉ range p.node := by
      rintro ⟨l, rfl⟩
      exact hi ⟨l, rfl⟩
    obtain ⟨f, an, row⟩ := all₁ j hj
    let j' : Fin R₁.m := Fin.cast mI j
    have rowJ'' : EndRow J'' (J''.n - R₁.n + (I.n - X.n))
        (fun y => f fun t => y ⟨J''.n - R₁.n + t.val, Nat.add_lt_add_left t.isLt _⟩) (q.node j).val := by
      intro l hl dep
      have hlj : l = h.node j' := by
        apply Fin.ext
        rw [hl, node_val_of_heq' mI.symm mJ.symm insH.1.symm j]
      subst hlj
      have dep₁ : j' ∉ range R₁.F.freeNode := by
        rintro ⟨v, hv⟩
        apply dep
        exact ⟨h.free v, by rw [← h.freeNode v, hv]⟩
      exact RowAlong.through h hPass matchH.1 inclH dep₁ (row j' rfl dep₁)
    exact EndRow.exists_cast (by omega : J''.n - R₁.n + (I.n - X.n) = J.n - X.n)
      (analyticAt_restrict (fun t : Fin (I.n - X.n) => (⟨J''.n - R₁.n + t.val,
        Nat.add_lt_add_left t.isLt _⟩ : Fin (J''.n - R₁.n + (I.n - X.n)))) an)
      (EndRow.forward fromJ'' Rfront rowJ'')
  · obtain ⟨f, an, row⟩ := all₂ i (fun ⟨j, hj⟩ => hq ⟨j, hj⟩)
    have le : J.n - I.n ≤ J.n - X.n := by omega
    exact ⟨_, analyticAt_restrict (Fin.castLE le) an, (EndRow.forward fromR₂ Rfront row).widen le boundR⟩

/-- `FrontRows.compose` with the flag of the second factor. -/
theorem FrontRows.composeAt [flag : StoreFlag] {X I J : Endpoint source} {p : Retention X I}
    {q : Retention I J} {t : ℕ → ℕ} {strict : Bool} (rows₁ : p.FrontRows) (second : q.FrontStageAt flag.stored t)
    (pairs : ClosedPairs q t true true I.path J.path strict) : (p.compose q).FrontRowsAt flag.stored := by
  obtain ⟨R₁, ⟨R₁I, R₁front⟩, bound₁, all₁⟩ := rows₁
  have whole := second
  obtain ⟨_, _, _, _, _, R₂, ⟨R₂J, R₂front⟩, _, all₂⟩ := second.unfold
  obtain ⟨J'', b, h, _, _, roomH, insH, _⟩ := Closed.ancestorAt whole pairs R₁I
  obtain ⟨frontJ'', matchH, inclH⟩ := roomH.apply R₁front
  have hPass : h.Passive := insH.2.2.1
  have sizeH : J''.n - R₁.n = J.n - I.n := insH.2.2.2
  have nXI : X.n ≤ I.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have nIJ : I.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  have nRJ : R₁.n ≤ J''.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding h.ordinary
  have boundJ'' : J.n - X.n ≤ J''.n := by omega
  obtain ⟨mI, _⟩ := R₁I.current
  obtain ⟨mJ, _⟩ := b.current
  obtain ⟨R, RJ, Rfront, fromR₂, fromJ'', boundR⟩ : ∃ R : Endpoint source, R.Earlier J ∧
      (∀ i ∈ R.instructions, i.FrontAt flag.stored) ∧ R₂.Earlier R ∧ J''.Earlier R ∧ J.n - X.n ≤ R.n := by
    rcases Endpoint.Earlier.compare R₂J b with h₂ | h₂
    · exact ⟨J'', b, frontJ'', h₂, Or.inl rfl, boundJ''⟩
    · refine ⟨R₂, R₂J, R₂front, Or.inl rfl, h₂, ?_⟩
      have := Endpoint.n_eq_of_frontAt h₂ R₂front
      omega
  refine ⟨R, ⟨RJ, Rfront⟩, boundR, fun i hi => ?_⟩
  by_cases hq : ∃ j, q.node j = i
  · obtain ⟨j, rfl⟩ := hq
    have hj : j ∉ range p.node := by
      rintro ⟨l, rfl⟩
      exact hi ⟨l, rfl⟩
    obtain ⟨f, an, row⟩ := all₁ j hj
    let j' : Fin R₁.m := Fin.cast mI j
    have rowJ'' : EndRow J'' (J''.n - R₁.n + (I.n - X.n))
        (fun y => f fun t => y ⟨J''.n - R₁.n + t.val, Nat.add_lt_add_left t.isLt _⟩) (q.node j).val := by
      intro l hl dep
      have hlj : l = h.node j' := by
        apply Fin.ext
        rw [hl, node_val_of_heq' mI.symm mJ.symm insH.1.symm j]
      subst hlj
      have dep₁ : j' ∉ range R₁.F.freeNode := by
        rintro ⟨v, hv⟩
        apply dep
        exact ⟨h.free v, by rw [← h.freeNode v, hv]⟩
      exact RowAlong.through h hPass matchH.1 inclH dep₁ (row j' rfl dep₁)
    exact EndRow.exists_cast (by omega : J''.n - R₁.n + (I.n - X.n) = J.n - X.n)
      (analyticAt_restrict (fun t : Fin (I.n - X.n) => (⟨J''.n - R₁.n + t.val,
        Nat.add_lt_add_left t.isLt _⟩ : Fin (J''.n - R₁.n + (I.n - X.n)))) an)
      (EndRow.forward_at fromJ'' Rfront rowJ'')
  · obtain ⟨f, an, row⟩ := all₂ i (fun ⟨j, hj⟩ => hq ⟨j, hj⟩)
    have le : J.n - I.n ≤ J.n - X.n := by omega
    exact ⟨_, analyticAt_restrict (Fin.castLE le) an, (EndRow.forward_at fromR₂ Rfront row).widen le boundR⟩

/-- The starts at one stage compose, the front chart of the composite being the
chart matched to the front chart of the first start. -/
theorem FrontStage.compose {X I J : Endpoint source} {p : Retention X I} {q : Retention I J}
    {s t : ℕ → ℕ} {strict : Bool} (first : p.FrontStage s) (second : q.FrontStage t)
    (pairs : ClosedPairs q t true true I.path J.path strict) (admit : p.AdmitsThrough q) :
    (p.compose q).FrontStage (s ∘ t) := by
  obtain ⟨stage₁, pass₁, along₁, room₁, ⟨Q, g, ⟨hQ, frontQ⟩, match₁, ins₁, maps₁⟩, rows₁⟩ := first
  have whole := second
  obtain ⟨stage₂, pass₂, along₂, room₂, _⟩ := second
  obtain ⟨J', b, h, _, _, roomH, insH, _⟩ := Closed.ancestor whole pairs hQ
  obtain ⟨frontJ', matchH, inclH⟩ := roomH frontQ
  refine ⟨stage₁.compose stage₂, Retention.compose_passive p q pass₁ pass₂,
    along₁.compose_admits along₂ admit, room₁.compose room₂, ⟨J', g.compose h, ⟨b, frontJ'⟩,
    FrontMatch.compose_included match₁ matchH inclH,
    ins₁.compose insH X.first_earlier hQ b, ?_⟩, rows₁.compose whole pairs⟩
  rw [compose_project]
  exact maps₁.comp inclH

/-- `FrontStage.compose` with the flag of the second factor; the first has the
flag down, and the composite carries the flag of the second. -/
theorem FrontStageAt.compose [flag : StoreFlag] {X I J : Endpoint source} {p : Retention X I}
    {q : Retention I J} {s t : ℕ → ℕ} {strict : Bool} (first : p.FrontStage s)
    (second : q.FrontStageAt flag.stored t)
    (pairs : ClosedPairs q t true true I.path J.path strict) (admit : p.AdmitsThrough q) :
    (p.compose q).FrontStageAt flag.stored (s ∘ t) := by
  obtain ⟨stage₁, pass₁, along₁, room₁, ⟨Q, g, ⟨hQ, frontQ⟩, match₁, ins₁, maps₁⟩, rows₁⟩ := first
  have whole := second
  obtain ⟨stage₂, pass₂, along₂, room₂, _⟩ := second.unfold
  obtain ⟨J', b, h, _, _, roomH, insH, _⟩ := Closed.ancestorAt whole pairs hQ
  obtain ⟨frontJ', matchH, inclH⟩ := roomH.apply frontQ
  refine FrontStageAt.fold ⟨stage₁.compose stage₂, Retention.compose_passive p q pass₁ pass₂,
    along₁.compose_admits along₂ admit, FrontRoom.composeAt room₁ room₂, ⟨J', g.compose h, ⟨b, frontJ'⟩,
    FrontMatch.compose_included match₁ matchH inclH,
    ins₁.compose insH X.first_earlier hQ b, ?_⟩, rows₁.composeAt whole pairs⟩
  rw [compose_project]
  exact maps₁.comp inclH

/-- A step from a cut pairs it with a cut. -/
private theorem step_narrow_right {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (h : g.step i j) {U : Set (Space E.n)} {W : Set (Space E.k)} (hi : i = .narrow U W) :
    ∃ (U' : Set (Space D.n)) (W' : Set (Space D.k)), j = .narrow U' W' := by
  subst hi
  rcases h with ⟨_, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  all_goals first | exact ⟨_, _, rfl⟩ | cases h

private theorem admitted_of_compose {E D K : Endpoint source} {g : Retention E D} {h : Retention D K}
    {z : Space (K.n+K.k)} (adm : (g.compose h).FreeAdmitted z) : g.FreeAdmitted (h.project z) := by
  unfold FreeAdmitted at adm ⊢
  rwa [compose_project, Function.comp_apply] at adm

/-- Records of two cuts in succession compose, when the second comparison
matches along its admitted regimes and admission passes through it: a regime
of the last chart projects, along a subsequence, to a regime of the middle one. -/
theorem CutTube.compose {E D K : Endpoint source} {g : Retention E D} {h : Retention D K}
    {i j l : Instruction} (first : g.CutTube i j) (second : h.CutTube j l) (step : g.step i j)
    (hh : h.MatchesAlongFree) (transfer : g.AdmitsThrough h) : (g.compose h).CutTube i l := by
  intro U W U'' W'' hi hl V
  obtain ⟨U', W', hj⟩ := step_narrow_right step hi
  have later : ∀ᶠ a in atTop, (g.compose h).FreeAdmitted (V.point a) →
      E.field.freeInput ((g.compose h).project (V.point a)) ∈ W →
      D.field.freeInput (h.project (V.point a)) ∈ W' := by
    apply eventually_of_subseq
    intro φ hφ
    by_cases freq : ∃ᶠ a in atTop, (g.compose h).FreeAdmitted (V.point (φ a))
    · obtain ⟨ψ, hψ, adm⟩ := extraction_of_frequently_atTop freq
      let V' := reindex V (φ ∘ ψ) (hφ.comp hψ)
      have near : ∀ᶠ a in atTop, h.project (V'.point a) ∈ D.field.core.realDomain ∧
          ∀ᶠ x in 𝓝 (V'.point a), x ∈ K.field.core.realDomain ∧
            h.project x ∈ D.field.core.realDomain ∧ K.input x = D.input (h.project x) ∧
            h.matchesAt x := by
        filter_upwards [hh V', transfer V'] with a nearA move
        have inside := nearA (move (adm a))
        exact ⟨inside.self_of_nhds.2.1, inside⟩
      obtain ⟨s, _, V₁, eq⟩ := projected_regime_of V' near
      refine ⟨ψ ∘ s, ?_⟩
      have cmp := first U W U' W' hi hj V₁
      rw [eq] at cmp
      filter_upwards [cmp] with a ha _ hW
      refine ha (admitted_of_compose (adm (s a))) ?_
      rw [compose_project] at hW
      exact hW
    · rw [not_frequently] at freq
      obtain ⟨N, hN⟩ := eventually_atTop.mp freq
      refine ⟨fun a => a + N, Eventually.of_forall fun a adm => ?_⟩
      exact ((hN _ (Nat.le_add_left N a)) adm).elim
  filter_upwards [second U' W' U'' W'' hj hl V, later, transfer V] with a h₂ hl' ht adm hW
  exact h₂ (ht adm) (hl' adm hW)

/-- A cut of the new chart is paired with a cut. -/
private theorem step_narrow_left {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (h : g.step i j) {U' : Set (Space D.n)} {W' : Set (Space D.k)} (hj : j = .narrow U' W') :
    ∃ (U : Set (Space E.n)) (W : Set (Space E.k)), i = .narrow U W := by
  subst hj
  rcases h with ⟨_, -, h⟩ | ⟨_, _, _, _, -, h, -⟩ | ⟨_, _, -, h⟩ | ⟨_, _, _, _, -, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, _, rfl, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  all_goals first | exact ⟨_, _, rfl⟩ | cases h

set_option backward.isDefEq.respectTransparency false in
/-- The record of a quiet cut passes to the cut paired with it through a later
comparison which matches along its admitted regimes and through which every
admission passes: a regime of the later chart admitted to the first chart
projects, along a subsequence, to a regime of the chart of the quiet cut.
Source: `05-elimination.tex:110–115,139–143,624–626`. -/
theorem _root_.Hilbert16.CleanRoom.QuietCut.compose {N N' : ℕ} {z : Position source N}
    {y : Position source N'} {g : Retention z.before y.before} {t : ℕ → ℕ} (record : QuietCut z)
    (same : g.SameStage t) (step : g.step z.instruction y.instruction)
    (cut : g.CutTube z.instruction y.instruction) (hh : g.MatchesAlongFree)
    (transfer : ∀ {E : Endpoint source} (h : Retention E z.before), h.AdmitsThrough g) : QuietCut y := by
  intro U'' W'' hy
  obtain ⟨U, W, hz⟩ := step_narrow_left step hy
  obtain ⟨M, gz, tz, htz, close, orig, rec⟩ := record U W hz
  have hits : ∀ᶠ a in atTop, (gz.compose g).project (y.before.anchors.point a) =
      gz.project (z.before.anchors.point (t a)) := by
    filter_upwards [same.2.1] with a ha
    rw [compose_project, Function.comp_apply, ha]
  refine ⟨M, gz.compose g, tz ∘ t, htz.comp same.1, ?_, ?_, fun V => ?_⟩
  · refine (close.comp same.1.tendsto_atTop).congr' ?_
    filter_upwards [hits] with a ha
    simp only [Function.comp_apply, ha]
  · filter_upwards [hits, same.1.tendsto_atTop.eventually orig] with a ha hb
    intro i
    rw [ha]
    exact hb i
  · have later : ∀ᶠ a in atTop, (gz.compose g).FreeAdmitted (V.point a) →
        z.before.field.freeInput (g.project (V.point a)) ∈ W := by
      apply eventually_of_subseq
      intro φ hφ
      by_cases freq : ∃ᶠ a in atTop, (gz.compose g).FreeAdmitted (V.point (φ a))
      · obtain ⟨ψ, hψ, adm⟩ := extraction_of_frequently_atTop freq
        let V' := reindex V (φ ∘ ψ) (hφ.comp hψ)
        have near : ∀ᶠ a in atTop, g.project (V'.point a) ∈ z.before.field.core.realDomain ∧
            ∀ᶠ x in 𝓝 (V'.point a), x ∈ y.before.field.core.realDomain ∧
              g.project x ∈ z.before.field.core.realDomain ∧ y.before.input x = z.before.input (g.project x) ∧
              g.matchesAt x := by
          filter_upwards [hh V', transfer gz V'] with a nearA move
          have inside := nearA (move (adm a))
          exact ⟨inside.self_of_nhds.2.1, inside⟩
        obtain ⟨s, _, V₁, eq⟩ := projected_regime_of V' near
        refine ⟨ψ ∘ s, ?_⟩
        have cmp := rec V₁
        rw [eq] at cmp
        filter_upwards [cmp] with a ha _
        exact ha (admitted_of_compose (adm (s a)))
      · rw [not_frequently] at freq
        obtain ⟨N₀, hN⟩ := eventually_atTop.mp freq
        refine ⟨fun a => a + N₀, Eventually.of_forall fun a adm => ?_⟩
        exact ((hN _ (Nat.le_add_left N₀ a)) adm).elim
    filter_upwards [cut U W U'' W'' hz hy V, later, transfer gz V] with a h₂ hl ht adm
    exact h₂ (ht adm) (hl adm)

set_option backward.isDefEq.respectTransparency false in
/-- Two paired operations compose through the composed stage comparison. -/
theorem StepVia.compose {X I J : Endpoint source} {p : Retention X I} {q : Retention I J}
    {s t : ℕ → ℕ} {x : Position source (X.n+X.k)} {y : Position source (I.n+I.k)}
    {z : Position source (J.n+J.k)} {g₁ : Retention x.before y.before} {g₂ : Retention y.before z.before}
    {t₁ t₂ : ℕ → ℕ} (first : p.StepVia s x y g₁ t₁) (second : q.StepVia t y z g₂ t₂)
    (hx : x.before.Earlier X) (hy : y.before.Earlier I) (hz : z.before.Earlier J)
    (stage : q.SameStage t) (hh : q.MatchesAlongFree) (transfer : p.AdmitsThrough q)
    (inner : g₂.MatchesAlongFree ∧ g₁.AdmitsThrough g₂) :
    (p.compose q).StepVia (s ∘ t) x z (g₁.compose g₂) (t₁ ∘ t₂) := by
  obtain ⟨same₁,keep₁,step₁,slots₁,store₁,clock₁,maps₁,cut₁⟩ := first
  obtain ⟨same₂,keep₂,step₂,slots₂,store₂,clock₂,maps₂,cut₂⟩ := second
  refine ⟨same₁.compose same₂, keep₁.compose keep₂ hx hy hz, step₁.compose step₂,
    SlotsAlong.compose slots₁ slots₂, EmbeddedFreeStep.compose_store step₁ store₁ store₂, ?_, ?_,
    cut₁.compose cut₂ step₁ inner.1 inner.2⟩
  · filter_upwards [stage.1.tendsto_atTop.eventually clock₁, clock₂] with a h₁ h₂
    simp only [Function.comp_apply]
    rw [h₂, h₁]
  · refine (AlongFree.compose maps₁ maps₂ hh transfer).mono fun u ⟨e₂, e₁⟩ => ?_
    simp only [compose_project, Function.comp_apply]
    rw [e₂]
    exact e₁

/-- The unchanged comparison matches its chart with itself on the open room. -/
theorem identity_matchesAlongFree' (D : Endpoint source) : (Retention.identity D).MatchesAlongFree := by
  intro W
  refine Eventually.of_forall fun a _ => ?_
  filter_upwards [D.field.core.realDomain_open.mem_nhds (W.admissible a)] with x hx
  refine ⟨hx, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · rw [Retention.identity_project]
    exact hx
  · rw [Retention.identity_project]
  · rw [Retention.identity_project]
    rfl
  · rw [Retention.identity_project]
    rfl

/-- Admission passes from the unchanged comparison to any later one. -/
theorem identity_admitsThrough (E : Endpoint source) {D : Endpoint source} (q : Retention E D) :
    (Retention.identity E).AdmitsThrough q :=
  fun _ => Eventually.of_forall fun _ adm => by
    unfold FreeAdmitted at adm ⊢
    rwa [compose_project, Function.comp_apply, Retention.identity_project] at adm

/-- Admission passes to the unchanged comparison of the later chart. -/
theorem admitsThrough_identity {E D : Endpoint source} (p : Retention E D) :
    p.AdmitsThrough (Retention.identity D) :=
  fun W => Eventually.of_forall fun a _ => by
    unfold FreeAdmitted
    rw [Retention.identity_project]
    exact ((D.field.core.real_domain_product _).mp (W.admissible a)).2

/-- Two closed starts in succession, when admission passes through every pair of
starts at one stage of which the second is closed: the second matches along its
admitted regimes and admission passes through it. -/
theorem Closed.cut_admits [flag : StoreFlag] {strict : Bool}
    (admits : ∀ {X I J : Endpoint source} (p : Retention X I) (q : Retention I J) {t : ℕ → ℕ},
      q.FrontStageAt flag.stored t → ClosedPairs q t true true I.path J.path strict → p.AdmitsThrough q)
    {X D J : Endpoint source} {p : Retention X D} {q : Retention D J} {s t : ℕ → ℕ}
    (first : p.Closed (flag := .keep) s strict) (second : q.Closed t strict) :
    q.MatchesAlongFree ∧ p.AdmitsThrough q := by
  cases second with
  | unchanged _ => exact ⟨identity_matchesAlongFree' _, admitsThrough_identity p⟩
  | stage here₂ pairs₂ =>
    cases first with
    | unchanged _ => exact ⟨here₂.matchesAlongFree, identity_admitsThrough _ q⟩
    | stage _ _ => exact ⟨here₂.matchesAlongFree, admits p q here₂ pairs₂⟩

/-- A closed comparison matches along its admitted regimes, and every admission
passes through it, when admission passes through every closed stage comparison. -/
theorem Closed.admits_any [flag : StoreFlag] {strict : Bool}
    (admits : ∀ {X I J : Endpoint source} (p : Retention X I) (q : Retention I J) {t : ℕ → ℕ},
      q.FrontStageAt flag.stored t → ClosedPairs q t true true I.path J.path strict → p.AdmitsThrough q)
    {D J : Endpoint source} {q : Retention D J} {t : ℕ → ℕ} (second : q.Closed t strict) :
    q.MatchesAlongFree ∧ ∀ {E : Endpoint source} (h : Retention E D), h.AdmitsThrough q := by
  cases second with
  | unchanged _ => exact ⟨identity_matchesAlongFree' _, fun h => admitsThrough_identity h⟩
  | stage here pairs => exact ⟨here.matchesAlongFree, fun h => admits h q here pairs⟩

/-- A paired operation which may hold quiet operations in front of it is paired
with one which may. -/
theorem _root_.Hilbert16.CleanRoom.Retention.step.opens {E D : Endpoint source} {g : Retention E D}
    {i j : Instruction} (step : g.step i j) (opens : j.Opens) : i.Opens := by
  rcases step with ⟨_,_,hj⟩ | ⟨_,_,_,_,_,hj,_⟩ | ⟨_,_,_,hj⟩ |
    ⟨_,_,_,_,hi,hj,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,hj,_⟩ |
    ⟨_,_,_,_,hi,hj,_,_⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
  all_goals first
    | (rw [hj] at opens; exact False.elim opens)
    | (rw [hi]; trivial)

/-- The partner of a correction is a correction. -/
theorem _root_.Hilbert16.CleanRoom.Retention.step.adjust_of_adjust {E D : Endpoint source}
    {g : Retention E D} {i j : Instruction} (step : g.step i j) (hi : i = .adjust) : j = .adjust := by
  rcases step with ⟨_,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all

/-- A pairing whose new list is empty has an empty old list. -/
theorem ClosedPairs.source_nil {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} {xs : List (Position source (X.n+X.k))}
    {zs : List (Position source (D.n+D.k))} (first : ClosedPairs p s front last xs zs strict)
    (eq : zs = []) : xs = [] := by
  subst eq
  cases first
  rfl

/-- A quiet operation of the second start stands where the first, strict start
may hold quiet operations. -/
theorem ClosedPairs.placed_through {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} {xs : List (Position source (X.n+X.k))} {zs : List (Position source (D.n+D.k))}
    (first : ClosedPairs p s front last xs zs strict) (hs : strict = true) {y : Position source (D.n+D.k)}
    {ys : List (Position source (D.n+D.k))} (eq : zs = y :: ys) (opens : y.instruction.Opens) :
    front = true ∨ (last = true ∧ xs = []) ∨ ∃ x xs', xs = x :: xs' ∧ x.instruction.Opens := by
  subst eq
  cases first with
  | pair g t _ _ _ _ step _ _ => exact .inr (.inr ⟨_, _, rfl, step.2.2.1.opens opens⟩)
  | quiet _ placed _ => exact placed hs
  | frontAdjust _ _ => exact .inl rfl

private theorem placed_weaken {X : Endpoint source} {front l₁ l₂ : Bool}
    {xs : List (Position source (X.n+X.k))}
    (h : front = true ∨ (l₁ = true ∧ xs = []) ∨ ∃ x xs', xs = x :: xs' ∧ x.instruction.Opens) :
    front = true ∨ ((l₁ || l₂) = true ∧ xs = []) ∨ ∃ x xs', xs = x :: xs' ∧ x.instruction.Opens :=
  h.imp id (Or.imp (fun ⟨e, hx⟩ => ⟨by rw [e]; rfl, hx⟩) id)

/-- The old partner of a new cut is a cut. -/
theorem _root_.Hilbert16.CleanRoom.Retention.step.cut_left {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (h : g.step i j) (hF : j.Front) (hns : j ≠ .select) : i.Front ∧ i ≠ .select := by
  rcases h with ⟨_, -, rfl⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, -, rfl⟩ | ⟨_, _, _, _, -, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, -, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  all_goals first
    | exact absurd rfl hns
    | exact ⟨trivial, fun h => Instruction.noConfusion h⟩
    | (simp [Instruction.Front] at hF)

/-- The new partner of an old selection is a selection. -/
theorem _root_.Hilbert16.CleanRoom.Retention.step.select_left {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (h : g.step i j) (hi : i = .select) : j = .select := by
  subst hi
  rcases h with ⟨_, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  all_goals first | exact h | cases h

/-- A quiet operation which opens and is not a selection is a product cut. -/
theorem _root_.Hilbert16.CleanRoom.Retention.quietWithNames.cut_front {X D : Endpoint source} {p : Retention X D} {i : Instruction}
    (extra : p.quietWithNames i) (opens : i.Opens) (nsel : i ≠ .select) : i.Front := by
  have q := extra.1
  cases i <;> simp_all [Retention.quiet, Instruction.Opens, Instruction.Front]

/-- A quiet cut of the second start stands where the first, strict start may
hold quiet cuts. -/
theorem ClosedPairs.cutPlaced_through {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} {xs : List (Position source (X.n+X.k))} {zs : List (Position source (D.n+D.k))}
    (first : ClosedPairs p s front last xs zs strict) (hs : strict = true) {y : Position source (D.n+D.k)}
    {ys : List (Position source (D.n+D.k))} (eq : zs = y :: ys) (opens : y.instruction.Opens)
    (nsel : y.instruction ≠ .select) :
    front = true ∨ ∃ x xs', xs = x :: xs' ∧ x.instruction.Opens ∧ x.instruction ≠ .select := by
  subst eq
  cases first with
  | pair g t _ _ _ _ step _ _ =>
    exact .inr ⟨_, _, rfl, step.2.2.1.opens opens, fun h => nsel (step.2.2.1.select_left h)⟩
  | @quiet _ _ _ _ _ _ _ _ _ _ _ cp extra _ _ => exact cp (extra.cut_front opens nsel) nsel hs
  | frontAdjust _ _ => exact .inl rfl

mutual
/-- A closed start with the flag down is one with either flag. -/
theorem Closed.raise [flag : StoreFlag] {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} (h : p.Closed (flag := .keep) s strict) : p.Closed s strict :=
  match h with
  | .unchanged (flag := .keep) X => .unchanged X
  | .stage (flag := .keep) here pairs => .stage (FrontStage.flag here) (ClosedPairs.raise pairs)
  termination_by structural h

/-- A closed pairing with the flag down is one with either flag. -/
theorem ClosedPairs.raise [flag : StoreFlag] {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
    (h : ClosedPairs (flag := .keep) p s front last xs ys strict) : ClosedPairs p s front last xs ys strict :=
  match h with
  | .nil (flag := .keep) => .nil
  | .pair (flag := .keep) g t c r o n st nm rest =>
    .pair g t (Closed.raise c) (FrontRoom.flag r) o n st nm (ClosedPairs.raise rest)
  | .quiet (flag := .keep) (cutRecord := q) (cutPlaced := cp) e placed rest =>
    .quiet (cutRecord := q) (cutPlaced := cp) e placed (ClosedPairs.raise rest)
  | .frontAdjust (flag := .keep) c rest => .frontAdjust c (ClosedPairs.raise rest)
  termination_by structural h
end

mutual
/-- Two closed starts of one strength compose, when admission passes through
every pair of starts at one stage of which the second is closed.
Placement and equal numbers of names are read only for strict starts. -/
theorem Closed.compose [flag : StoreFlag] {strict : Bool}
    (admits : ∀ {X I J : Endpoint source} (p : Retention X I) (q : Retention I J) {t : ℕ → ℕ},
      q.FrontStageAt flag.stored t → ClosedPairs q t true true I.path J.path strict → p.AdmitsThrough q)
    {X D J : Endpoint source} {p : Retention X D} {q : Retention D J} {s t : ℕ → ℕ}
    (first : p.Closed (flag := .keep) s strict) (second : q.Closed t strict) :
    (p.compose q).Closed (s ∘ t) strict :=
  match first, second with
  | .unchanged (flag := .keep) _, second => second
  | first, .unchanged _ => first.raise
  | .stage (flag := .keep) here₁ pairs₁, .stage here₂ pairs₂ =>
    have admit := admits p q here₂ pairs₂
    .stage (FrontStageAt.compose here₁ here₂ pairs₂ admit)
      (ClosedPairs.compose admits pairs₁ pairs₂ id here₂.sameStage here₂.matchesAlongFree admit)
  termination_by structural second

/-- Two closed pairings of one strength compose. -/
theorem ClosedPairs.compose [flag : StoreFlag] {strict : Bool}
    (admits : ∀ {X I J : Endpoint source} (p : Retention X I) (q : Retention I J) {t : ℕ → ℕ},
      q.FrontStageAt flag.stored t → ClosedPairs q t true true I.path J.path strict → p.AdmitsThrough q)
    {X D J : Endpoint source} {p : Retention X D} {q : Retention D J} {s t : ℕ → ℕ}
    {front₁ front₂ last₁ last₂ : Bool}
    {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
    {zs : List (Position source (J.n+J.k))}
    (first : ClosedPairs (flag := .keep) p s front₁ last₁ xs ys strict)
    (second : ClosedPairs q t front₂ last₂ ys zs strict)
    (coherent : front₂ = true → front₁ = true)
    (stage : q.SameStage t) (hh : q.MatchesAlongFree) (transfer : p.AdmitsThrough q) :
    ClosedPairs (p.compose q) (s ∘ t) front₁ (last₁ || last₂) xs zs strict :=
  match first, second with
  | first, .quiet (cutRecord := r) (cutPlaced := cp) extra placed rest =>
    .quiet (cutRecord := r)
      (cutPlaced := fun hF hns hs => match cp hF hns hs with
       | .inl f => .inl (coherent f)
       | .inr ⟨_, _, eq, opens, nsel⟩ => first.cutPlaced_through hs eq opens nsel)
      (quietWithNames_compose_right extra)
      (fun hs => match placed hs with
       | .inl f => .inl (coherent f)
       | .inr (.inl ⟨e, hys⟩) => .inr (.inl ⟨by rw [e, Bool.or_true], first.source_nil hys⟩)
       | .inr (.inr ⟨_, _, eq, opens⟩) => placed_weaken (first.placed_through hs eq opens))
      (ClosedPairs.compose admits first rest coherent stage hh transfer)
  | first, .frontAdjust c rest => by
    obtain rfl := coherent rfl
    exact .frontAdjust c (ClosedPairs.compose admits first rest coherent stage hh transfer)
  | .nil (flag := .keep), .nil => .nil
  | .pair (flag := .keep) g₁ t₁ c₁ room₁ hx hy st₁ nm₁ r₁, .pair g₂ t₂ c₂ room₂ _ hz st₂ nm₂ r₂ =>
    .pair (g₁.compose g₂) (t₁ ∘ t₂) (Closed.compose admits c₁ c₂) (FrontRoom.composeAt room₁ room₂) hx hz
      (st₁.compose st₂ hx hy hz stage hh transfer (Closed.cut_admits admits c₁ c₂))
      (fun hs => (nm₁ hs).trans (nm₂ hs))
      (ClosedPairs.compose admits r₁ r₂ id stage hh transfer)
  | .quiet (flag := .keep) (cutRecord := rz) (cutPlaced := cp₁) e₁ placed₁ r₁, .pair g₂ t₂ c₂ _ _ _ st₂ _ r₂ =>
    .quiet (cutRecord := QuietCut.compose rz st₂.1 st₂.2.2.1 st₂.2.2.2.2.2.2.2
        (Closed.admits_any admits c₂).1 (Closed.admits_any admits c₂).2)
      (cutPlaced := fun hF hns hs => cp₁ (st₂.2.2.1.cut_left hF hns).1 (st₂.2.2.1.cut_left hF hns).2 hs)
      (quietWithNames_compose_left e₁ st₂.embedded) (fun hs => placed_weaken (placed₁ hs))
      (ClosedPairs.compose admits r₁ r₂ (fun h => Bool.noConfusion h) stage hh transfer)
  | .frontAdjust (flag := .keep) c r₁, .pair g₂ t₂ _ _ _ _ st₂ _ r₂ =>
    .frontAdjust (st₂.2.2.1.adjust_of_adjust c)
      (ClosedPairs.compose admits r₁ r₂ (fun _ => rfl) stage hh transfer)
  termination_by structural second
end

mutual
/-- A closed start of either strength, in particular a strict one, is a weak one. -/
theorem Closed.weaken {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.Closed s strict) : p.Closed s false :=
  match h with
  | .unchanged X => .unchanged X
  | .stage here pairs => .stage here (ClosedPairs.weaken pairs)
  termination_by structural h

/-- A closed pairing of either strength is a weak one. -/
theorem ClosedPairs.weaken {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool}
    {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
    (h : ClosedPairs p s front last xs ys strict) : ClosedPairs p s front last xs ys false :=
  match h with
  | .nil => .nil
  | .pair g t c r o n st _ rest =>
    .pair g t (Closed.weaken c) r o n st (fun e => Bool.noConfusion e) (ClosedPairs.weaken rest)
  | .quiet (cutRecord := r) e _ rest =>
    .quiet (cutRecord := r) (cutPlaced := fun _ _ e => Bool.noConfusion e) e (fun e => Bool.noConfusion e)
      (ClosedPairs.weaken rest)
  | .frontAdjust c rest => .frontAdjust c (ClosedPairs.weaken rest)
  termination_by structural h
end

#print axioms Retention.step.adjust_of_adjust
#print axioms ClosedPairs.split
#print axioms Closed.ancestor
#print axioms Closed.starts
#print axioms MatchesAlongFree.compose_admits
#print axioms FrontRoom.compose
#print axioms FrontStage.compose
#print axioms CutTube.compose
#print axioms QuietCut.compose
#print axioms Closed.admits_any
#print axioms StepVia.compose
#print axioms Closed.cut_admits
#print axioms Retention.step.opens
#print axioms ClosedPairs.source_nil
#print axioms ClosedPairs.placed_through
#print axioms ClosedPairs.cutPlaced_through
#print axioms Closed.compose
#print axioms ClosedPairs.compose
#print axioms Closed.weaken
#print axioms ClosedPairs.weaken

#print axioms FrontRoom.composeAt
#print axioms FrontRoom.flag
#print axioms FrontRows.composeAt
#print axioms FrontStageAt.compose
#print axioms Closed.raise
#print axioms ClosedPairs.raise
#print axioms Endpoint.n_eq_of_frontAt
#print axioms EndRow.forward_at

end Hilbert16.CleanRoom.Retention
