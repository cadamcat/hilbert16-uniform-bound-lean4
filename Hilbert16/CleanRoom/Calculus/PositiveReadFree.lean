import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveFreeLeaf
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveReadCases
import Hilbert16.CleanRoom.Calculus.PositiveReadPlace
import Hilbert16.CleanRoom.Calculus.PositiveReadSequence
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveZeroPackets
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # The decay after a free derivative along one sequence, read in one band

The leaf of the earliest free index of a word has one exponent `a > 0` at the node of the index (a dummy exponent below
every positive child there). Along a subsequence of usable target points of a band `b` at or before the node, with the
symbol jets read growing at one exponent `G ≥ 0` at the scale of the band `b` itself along the whole sequence, a placed
terminal family at that leaf and placed prefixed leaves of the exponent `a + (L + 1) G` at the band `b` bound the word
jets of the zero-prefix raw of `b` by `M exp (-a Re Z_node) + K exp (-a Re Z_b)`: the leaf bounds the zero-prefix raw
of the packet of the word, and the deleted terms are measured at the band's own scale, where the symbol growth is read
(`CoreConfiguration.freeBound_along_of_placed`). Both terms beat every weight `exp (w f_node)` far out, since
`Re Z_r ≥ exp f_r / (1 + f_r) ^ N` and `f_r ≥ f_node ≥ 0` for `b ≤ r ≤ node` at ready points
(`weightedDecay_of_bound`, `weightedDecay_of_two`). Source: `03-separation.tex:1409–1427`; `04-calculus.tex:494–537,575–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours Hilbert16.OwningSymbols
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m}

/-- A terminal family at the leaf with one exponent `a` at a node (in the prefix before the last band, as the last
exponent at the last band, with zero coordinates before it) of the packet of a word, anchored at the points of a
sequence, with the clauses of the source and the points placed. -/
def FreeLeafPlaced (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (word : List (ComplexDerivativeSlot (n + k))) (node : Fin m) (a : ℝ) (sign : Bool) (b : Fin m) (i : ℕ → c.ι)
    (z : ℕ → ℂ) : Prop :=
  ∃ (p : Fin m) (last : p.val + 1 = m) (ell : Space m) (e : ℝ)
    (T : ControlledTerminalFamily (Dc.data word).pathSupply p ell e last),
    ((node < p ∧ ell = Pi.single node a ∧ e = 0) ∨ (node = p ∧ (∀ i : Fin m, i < p → ell i = 0) ∧ e = a)) ∧
    ∀ q, (z q).re = T.anchor q ∧
      SourcePointClauses (c.O.family.test (i q)) (c.O.evaluation (i q)) (T.isolated q) sign b (z q) 0 ∧
      TerminalPlace (T.isolated q) sign b (z q)

/-- Along a subsequence of usable target points of a band `b` at or before a node, with small errors of the members
eventually, representatives along the whole sequence and the symbol jets read growing at one exponent `G ≥ 0` at the
scale of the band `b` along it, a placed leaf of one exponent `a` at the node and placed prefixed leaves of the
exponent `a + (L + 1) G` at the band `b` bound the word jets of the zero-prefix raw of `b` by
`M exp (-a Re Z_node) + K exp (-a Re Z_b)`. -/
theorem CoreConfiguration.freeBound_along_of_placed (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word.length ≤ wordBound c.request') {sign : Bool}
    {b node : Fin m} (hbn : b ≤ node) {a : ℝ} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (reps : BandRepresentatives c Dc sign b i z) {G : ℝ} (hG : 0 ≤ G)
    (growth : ∀ w slot (l : Fin m), w.length < wordBound c.request' → l ∈ mixedBands hm b.castSucc →
      ∀ α : Space b.val, (α = 0 ∨ FirstNegative α) → Dc.ReadLabel (wordBound c.request') α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) α →
      ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 l)
        (prefixFamily (Dc.symbols w slot l) l 0) sign b.castSucc α,
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ wordBound c.request' →
        ExpGrowthAt G (fun q => germJet ((Dc.symbols w slot l).raw sign ⟨b.castSucc, p.val.2⟩)
          ((c.O.evaluation (i q)).lift sign b) ((c.O.family.test (i q)).input (z q)) u)
          (fun q => (((c.O.family.test (i q)).geometry.determination sign b).scale b (z q)).re))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (usable : ∀ q, z (ψ q) ∈ usablePacketBand (c.O.family.test (i (ψ q))) sign b)
    (target : ∀ q, ForwardTarget c.A far (i (ψ q)) (z (ψ q)))
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i (ψ q))).geometry.error.value (z (ψ q)).re ≤ 1 / 10)
    (free : FreeLeafPlaced c Dc word node a sign b (fun q => i (ψ q)) (fun q => z (ψ q)))
    (leaves : PrefixLeavesPlaced c Dc (wordBound c.request') (a + ((wordBound c.request' : ℝ) + 1) * G) sign b b
      (fun q => i (ψ q)) (fun q => z (ψ q))) :
    ∃ M K : ℝ, ∀ᶠ q in atTop, ‖((c.O.evaluation (i (ψ q))).raw sign ⟨b.castSucc, 0⟩).jet word (z (ψ q))‖ ≤
      M * Real.exp (-a * (((c.O.family.test (i (ψ q))).geometry.determination sign b).scale node (z (ψ q))).re) +
      K * Real.exp (-a * (((c.O.family.test (i (ψ q))).geometry.determination sign b).scale b (z (ψ q))).re) := by
  by_cases reach : reachableRawPrefix C.tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) (0 : Space b.castSucc.val)
  swap
  · -- past a missing zero branch the zero raw of the band vanishes, and with it its jets at the placed points
    refine ⟨0, 0, ?_⟩
    obtain ⟨p, last, ell, e, T, shape, per⟩ := free
    filter_upwards [errO] with q herr
    have cl := c.supplyClauses_of_placed Dc cover word (T.isolated q) (usable q) (target q) herr (per q).2.1
    rw [cl.2.2.2.2.1, germJet_eq_zero_of_vanishes (branches.zeroRaw_vanishes reach), norm_zero]
    simp
  set L := wordBound c.request'
  set Z : ℕ → ℝ := fun q => (((c.O.family.test (i q)).geometry.determination sign b).scale b (z q)).re with hZdef
  set Zn : ℕ → ℝ := fun q => (((c.O.family.test (i q)).geometry.determination sign b).scale node (z q)).re
    with hZndef
  have hZψ : ∀ᶠ q in atTop, 0 ≤ Z (ψ q) :=
    Filter.Eventually.of_forall fun q =>
      ((c.O.family.test (i (ψ q))).geometry.scale_re_positive le_rfl (usable q).1).le
  have values := c.valuesAt_of_placed Dc cover (L := L) le_rfl (fun q => i (ψ q)) (fun q => z (ψ q))
    usable target errO leaves
  have dec := Dc.decayAt_word_of (L := L) (A := a + ((L : ℝ) + 1) * G) (G := G) (sign := sign) (e := b.castSucc)
    (t := fun q => (c.O.evaluation (i (ψ q))).lift sign b)
    (x := fun q => (c.O.family.test (i (ψ q))).input (z (ψ q))) (Z := fun q => Z (ψ q)) reach hG hZψ
    ⟨fun w slot α hw hα hnp hreach => hψ.tendsto_atTop.eventually (reps w slot α hw hα hnp hreach),
      fun w α hw hreach hneg hnp => values w α hw hreach hneg hnp,
      fun w slot l hw hl α hα hnp hreach p u hu =>
        (growth w slot l hw hl α hα hnp hreach p u hu).comp_strictMono hψ⟩ word hword
  have ha : a + ((L : ℝ) + 1) * G - ((L : ℝ) + 1) * G = a := by ring
  rw [ha] at dec
  obtain ⟨K, hK⟩ := dec
  obtain ⟨p, last, ell, e, T, shape, per⟩ := free
  have domain : ∀ q, z (ψ q) ∈ T.domain q := fun q => by
    refine ⟨⟨sign, (per q).2.2.1⟩, ?_⟩
    show T.left q < (z (ψ q)).re
    rw [(per q).1]
    linarith [T.window_room q]
  have selects : ∀ q, T.value q (z (ψ q)) = (T.isolated q).value sign (z (ψ q)) := fun q =>
    terminal_value_eq_isolated T q sign (per q).2.2.1.1
  have leafBound : ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖(((T.isolated q).next.evaluation ()).raw sign ⟨b.castSucc, 0⟩).jet [] (z (ψ q))‖ ≤
        M * Real.exp (-a * (((T.isolated q).next.test.geometry.determination sign b).scale node (z (ψ q))).re) := by
    rcases shape with ⟨hnp, rfl, rfl⟩ | ⟨rfl, hell, rfl⟩
    · exact exists_raw_le_of_single T sign hbn hnp (fun q => z (ψ q)) domain selects
        (fun q => (per q).2.2.2.1) (fun q => (per q).2.2.2.2.1) (fun q => (per q).2.2.2.2.2.2)
        (fun q => (per q).2.2.2.2.2.1) (fun q => (per q).2.1.2.2.2.2.2.2.1 (z (ψ q)) (per q).2.2.1.1)
        (fun q => (per q).2.1.2.2.2.2.2.2.2.1)
    · exact exists_raw_le_of_last hell T sign hbn (fun q => z (ψ q)) domain selects
        (fun q => (per q).2.2.2.1) (fun q => (per q).2.2.2.2.1) (fun q => (per q).2.2.2.2.2.2)
        (fun q => (per q).2.2.2.2.2.1) (fun q => (per q).2.1.2.2.2.2.2.2.1 (z (ψ q)) (per q).2.2.1.1)
        (fun q => (per q).2.1.2.2.2.2.2.2.2.1)
  obtain ⟨M, hM⟩ := leafBound
  refine ⟨M, K, ?_⟩
  filter_upwards [hM, hK, errO] with q hq hk herr
  have cl := c.supplyClauses_of_placed Dc cover word (T.isolated q) (usable q) (target q) herr (per q).2.1
  rw [cl.2.2.2.2.2 node] at hq
  set X := (((T.isolated q).next.evaluation ()).raw sign ⟨b.castSucc, 0⟩).jet [] (z (ψ q))
  set Y := ((c.O.evaluation (i (ψ q))).raw sign ⟨b.castSucc, 0⟩).jet word (z (ψ q))
  have hXY : ‖X - Y‖ ≤ K * Real.exp (-a * Z (ψ q)) := by
    show ‖X - Y‖ ≤ _
    rw [show X = _ from cl.2.2.2.1, show Y = _ from cl.2.2.2.2.1]
    exact hk
  calc ‖Y‖ = ‖X - (X - Y)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖X‖ + ‖X - Y‖ := norm_sub_le _ _
    _ ≤ M * Real.exp (-a * Zn (ψ q)) + K * Real.exp (-a * Z (ψ q)) := add_le_add hq hXY

/-- At a point of the room of a band `b`, ready at the level `q`, for a band `b ≤ r ≤ node`: `f_r ≥ q`,
`0 ≤ f_node ≤ f_r`, and the retained buffer `Re Z_r ≥ exp f_r / (1 + f_r) ^ N` with the family's buffer bound. -/
theorem CoreConfiguration.absorb_facts (c : CoreConfiguration D continuation room words) {sign : Bool}
    {b r node : Fin m} (hbr : b ≤ r) (hrn : r ≤ node) (i : c.ι) (z : ℂ) (q : ℕ)
    (roomO : z ∈ ((c.O.family.test i).geometry.room sign b).domain)
    (ready : (rateGapLevelThreshold m q).Ready (c.A.test i).path z.re) :
    (q : ℝ) ≤ (c.O.family.test i).path.referenceLog r z.re ∧
      (c.O.family.test i).path.referenceLog node z.re ≤ (c.O.family.test i).path.referenceLog r z.re ∧
      0 ≤ (c.O.family.test i).path.referenceLog node z.re ∧
      Real.exp ((c.O.family.test i).path.referenceLog r z.re) /
          (1 + (c.O.family.test i).path.referenceLog r z.re) ^ c.O.family.bufferBound ≤
        (((c.O.family.test i).geometry.determination sign b).scale r z).re := by
  set Ot := c.O.family.test i
  set u := z.re
  have hpath : (c.A.test i).path.referenceLog = Ot.path.referenceLog := (c.O.same_inputs i).2.1
  have logn : (q : ℝ) ≤ Ot.path.referenceLog node u := by
    have := rateGapLevelThreshold_log_ge ready node
    rwa [hpath] at this
  have logr : (q : ℝ) ≤ Ot.path.referenceLog r u := by
    have := rateGapLevelThreshold_log_ge ready r
    rwa [hpath] at this
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hgf : Ot.path.referenceLog node u ≤ Ot.path.referenceLog r u := by
    rcases lt_or_eq_of_le hrn with h | h
    · have gap := rateGapLevelThreshold_gap_ge ready h
      rw [hpath] at gap
      linarith
    · rw [h]
  have buffer := Ot.geometry.retained_buffer sign b r z hbr roomO
  have hscale : Ot.path.scale r u = Real.exp (Ot.path.referenceLog r u) := rfl
  have hbase : 1 ≤ 1 + Ot.path.referenceLog r u := by linarith
  have hpowle : (1 + Ot.path.referenceLog r u) ^ Ot.geometry.bufferPower ≤
      (1 + Ot.path.referenceLog r u) ^ c.O.family.bufferBound :=
    pow_le_pow_right₀ hbase (c.O.family.buffer_bound _)
  refine ⟨logr, hgf, by linarith, le_trans ?_ buffer⟩
  rw [hscale]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith) _) hpowle

/-- A bound `K exp (-a Re Z_r)` with `a > 0` at points of the room of a band `b ≤ r ≤ node`, ready at the levels `q`,
beats every weight `exp (w f_node)`: at ready points `f_r ≥ f_node ≥ 0`, and the retained buffer gives
`Re Z_r ≥ exp f_r / (1 + f_r) ^ N`. -/
theorem CoreConfiguration.weightedDecay_of_bound_at (c : CoreConfiguration D continuation room words) {sign : Bool}
    {b r node : Fin m} (hbr : b ≤ r) (hrn : r ≤ node) {a : ℝ} (ha : 0 < a) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (roomO : ∀ q, z q ∈ ((c.O.family.test (i q)).geometry.room sign b).domain)
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) (Y : ℕ → ℂ)
    (bound : ∃ K : ℝ, ∀ᶠ q in atTop, ‖Y q‖ ≤
      K * Real.exp (-a * (((c.O.family.test (i q)).geometry.determination sign b).scale r (z q)).re))
    (weight : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q in atTop, Real.exp (weight * (c.O.family.test (i q)).path.referenceLog node (z q).re) * ‖Y q‖ ≤ η := by
  obtain ⟨K, hK⟩ := bound
  obtain ⟨F₀, absorb⟩ := exists_log_absorb c.O.family.bufferBound K weight ha hη
  filter_upwards [hK, tendsto_natCast_atTop_atTop.eventually_ge_atTop F₀] with q hq hF
  obtain ⟨logr, hgf, hg0, hS⟩ := c.absorb_facts hbr hrn (i q) (z q) q (roomO q) (ready q)
  calc Real.exp (weight * (c.O.family.test (i q)).path.referenceLog node (z q).re) * ‖Y q‖ ≤
        Real.exp (weight * (c.O.family.test (i q)).path.referenceLog node (z q).re) *
          (K * Real.exp (-a * (((c.O.family.test (i q)).geometry.determination sign b).scale r (z q)).re)) :=
        mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
    _ ≤ η := absorb _ _ _ (hF.trans logr) hgf hg0 hS

/-- A bound `K exp (-a Re Z_node)` with `a > 0` at points of the room of a band at or before the node, ready at the
levels `q`, beats every weight `exp (w f_node)`. -/
theorem CoreConfiguration.weightedDecay_of_bound (c : CoreConfiguration D continuation room words) {sign : Bool}
    {b node : Fin m} (hbn : b ≤ node) {a : ℝ} (ha : 0 < a) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (roomO : ∀ q, z q ∈ ((c.O.family.test (i q)).geometry.room sign b).domain)
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) (Y : ℕ → ℂ)
    (bound : ∃ K : ℝ, ∀ᶠ q in atTop, ‖Y q‖ ≤
      K * Real.exp (-a * (((c.O.family.test (i q)).geometry.determination sign b).scale node (z q)).re))
    (weight : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q in atTop, Real.exp (weight * (c.O.family.test (i q)).path.referenceLog node (z q).re) * ‖Y q‖ ≤ η :=
  c.weightedDecay_of_bound_at hbn le_rfl ha i z roomO ready Y bound weight hη

/-- A bound `M exp (-a Re Z_node) + K exp (-a Re Z_b)` with `a > 0` at points of the room of a band `b` at or before
the node, ready at the levels `q`, beats every weight `exp (w f_node)`. -/
theorem CoreConfiguration.weightedDecay_of_two (c : CoreConfiguration D continuation room words) {sign : Bool}
    {b node : Fin m} (hbn : b ≤ node) {a : ℝ} (ha : 0 < a) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (roomO : ∀ q, z q ∈ ((c.O.family.test (i q)).geometry.room sign b).domain)
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) (Y : ℕ → ℂ)
    (bound : ∃ M K : ℝ, ∀ᶠ q in atTop, ‖Y q‖ ≤
      M * Real.exp (-a * (((c.O.family.test (i q)).geometry.determination sign b).scale node (z q)).re) +
      K * Real.exp (-a * (((c.O.family.test (i q)).geometry.determination sign b).scale b (z q)).re))
    (weight : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q in atTop, Real.exp (weight * (c.O.family.test (i q)).path.referenceLog node (z q).re) * ‖Y q‖ ≤ η := by
  obtain ⟨M, K, hMK⟩ := bound
  obtain ⟨F₁, absorb₁⟩ := exists_log_absorb c.O.family.bufferBound M weight ha (half_pos hη)
  obtain ⟨F₂, absorb₂⟩ := exists_log_absorb c.O.family.bufferBound K weight ha (half_pos hη)
  filter_upwards [hMK, tendsto_natCast_atTop_atTop.eventually_ge_atTop (max F₁ F₂)] with q hq hF
  obtain ⟨logn, hgn, hg0, hSn⟩ := c.absorb_facts hbn le_rfl (i q) (z q) q (roomO q) (ready q)
  obtain ⟨logb, hgb, -, hSb⟩ := c.absorb_facts le_rfl hbn (i q) (z q) q (roomO q) (ready q)
  have e₁ := absorb₁ _ _ _ (((le_max_left _ _).trans hF).trans logn) hgn hg0 hSn
  have e₂ := absorb₂ _ _ _ (((le_max_right _ _).trans hF).trans logb) hgb hg0 hSb
  have hE := (Real.exp_pos (weight * (c.O.family.test (i q)).path.referenceLog node (z q).re)).le
  have e₃ := mul_le_mul_of_nonneg_left hq hE
  rw [mul_add] at e₃
  linarith

#print axioms CoreConfiguration.freeBound_along_of_placed
#print axioms CoreConfiguration.absorb_facts
#print axioms CoreConfiguration.weightedDecay_of_bound_at
#print axioms CoreConfiguration.weightedDecay_of_bound
#print axioms CoreConfiguration.weightedDecay_of_two

end Hilbert16.CleanRoom
