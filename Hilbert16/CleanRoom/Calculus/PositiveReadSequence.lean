import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDecay
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveGrowthExponent
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveReadPlace
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveWordDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveZeroPackets
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # The bound of the word jets along one sequence, read in one band

Along one sequence of usable target points of a band `b` of the response, with representatives of the derivative raws
and exponential growth of the finitely many symbol jets read by the chain, the order of the choices is: first one
growth exponent `G ≥ 0` along the whole sequence; then the exponent `A = (L + 1) G` for the prefixed leaves; then a
subsequence with placed terminal families at the zero leaf of the word and at the prefixed leaves of exponent `A`.
Along it the values at the negative labels decay at `A`, the deleted terms at `A - (L + 1) G = 0`, so they are bounded,
and the zero leaf bounds the word jets of the zero-prefix raw of `b`. Source: `03-separation.tex:1128–1209,1335–1354`;
`04-calculus.tex:494–537,561–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours Hilbert16.OwningSymbols
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m}

/-- Exponential growth at one exponent passes to subsequences. -/
theorem ExpGrowthAt.comp_strictMono {a : ℝ} {g : ℕ → ℂ} {Z : ℕ → ℝ} (h : ExpGrowthAt a g Z) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : ExpGrowthAt a (fun q => g (ψ q)) (fun q => Z (ψ q)) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, hψ.tendsto_atTop.eventually hM⟩

/-- Along a subsequence of usable target points of a band `b` with small errors of the members eventually, with
representatives along the whole sequence and the symbol jets read growing at one exponent `G ≥ 0` along it, placed
terminal families at the zero leaf of a word and at the prefixed leaves of the exponent `(L + 1) G` bound the word jets
of the zero-prefix raw of `b` along the subsequence. -/
theorem CoreConfiguration.bounded_along_of_placed (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word.length ≤ wordBound c.request') {sign : Bool}
    {b : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (reps : ∀ w slot (α : Space b.val), w.length < wordBound c.request' → (α = 0 ∨ FirstNegative α) →
      Dc.ReadLabel (wordBound c.request') α → reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) α →
      ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨b.castSucc, α⟩)
        ((c.O.evaluation (i q)).lift sign b) ((c.O.family.test (i q)).input (z q))))
    {G : ℝ} (hG : 0 ≤ G)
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
    (zero : ZeroLeafPlaced c Dc word sign b (fun q => i (ψ q)) (fun q => z (ψ q)))
    (leaves : PrefixLeavesPlaced c Dc (wordBound c.request') (((wordBound c.request' : ℝ) + 1) * G) sign b b
      (fun q => i (ψ q)) (fun q => z (ψ q))) :
    ∃ M : ℝ, ∀ᶠ q in atTop, ‖((c.O.evaluation (i (ψ q))).raw sign ⟨b.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ M := by
  by_cases reach : reachableRawPrefix C.tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) (0 : Space b.castSucc.val)
  swap
  · -- past a missing zero branch the zero raw of the band vanishes, and with it its jets at the placed points
    refine ⟨0, ?_⟩
    obtain ⟨p, last, T, hbp, per⟩ := zero
    filter_upwards [errO] with q herr
    have cl := c.supplyClauses_of_placed Dc cover word (T.isolated q) (usable q) (target q) herr (per q).2.1
    rw [cl.2.2.2.2.1, germJet_eq_zero_of_vanishes (branches.zeroRaw_vanishes reach), norm_zero]
  set L := wordBound c.request'
  set Z : ℕ → ℝ := fun q => (((c.O.family.test (i q)).geometry.determination sign b).scale b (z q)).re with hZdef
  have hZψ : ∀ᶠ q in atTop, 0 ≤ Z (ψ q) :=
    Filter.Eventually.of_forall fun q =>
      ((c.O.family.test (i (ψ q))).geometry.scale_re_positive le_rfl (usable q).1).le
  have values := c.valuesAt_of_placed Dc cover (L := L) le_rfl (fun q => i (ψ q)) (fun q => z (ψ q))
    usable target errO leaves
  have dec := Dc.decayAt_word_of (L := L) (A := ((L : ℝ) + 1) * G) (G := G) (sign := sign) (e := b.castSucc)
    (t := fun q => (c.O.evaluation (i (ψ q))).lift sign b)
    (x := fun q => (c.O.family.test (i (ψ q))).input (z (ψ q))) (Z := fun q => Z (ψ q)) reach hG hZψ
    ⟨fun w slot α hw hα hnp hreach => hψ.tendsto_atTop.eventually (reps w slot α hw hα hnp hreach),
      fun w α hw hreach hneg hnp => values w α hw hreach hneg hnp,
      fun w slot l hw hl α hα hnp hreach p u hu =>
        (growth w slot l hw hl α hα hnp hreach p u hu).comp_strictMono hψ⟩ word hword
  have hzero : ((L : ℝ) + 1) * G - ((L : ℝ) + 1) * G = 0 := sub_self _
  rw [hzero] at dec
  obtain ⟨B, hB⟩ := dec
  refine c.bounded_of_zeroPlaced Dc cover (fun q => i (ψ q)) (fun q => z (ψ q)) usable target errO zero
    ⟨B, hB.mono fun q hq => ?_⟩
  simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hq

/-- Along usable target points of a band `b` with small errors of the members eventually, representatives and growth
of the symbol jets read, and for every exponent a subsequence with placed terminal families at the zero leaf of a word
and at the prefixed leaves of that exponent at the band `b`, the word jets of the zero-prefix raw of `b` are eventually
bounded along a subsequence. -/
theorem CoreConfiguration.exists_subseq_bounded_of_band (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word.length ≤ wordBound c.request') {sign : Bool}
    {b : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (reps : ∀ w slot (α : Space b.val), w.length < wordBound c.request' → (α = 0 ∨ FirstNegative α) →
      Dc.ReadLabel (wordBound c.request') α → reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) α →
      ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨b.castSucc, α⟩)
        ((c.O.evaluation (i q)).lift sign b) ((c.O.family.test (i q)).input (z q))))
    (growth : ∀ w slot (l : Fin m), w.length < wordBound c.request' → l ∈ mixedBands hm b.castSucc →
      ∀ α : Space b.val, (α = 0 ∨ FirstNegative α) → Dc.ReadLabel (wordBound c.request') α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) α →
      ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 l)
        (prefixFamily (Dc.symbols w slot l) l 0) sign b.castSucc α,
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ wordBound c.request' →
        ExpGrowth (fun q => germJet ((Dc.symbols w slot l).raw sign ⟨b.castSucc, p.val.2⟩)
          ((c.O.evaluation (i q)).lift sign b) ((c.O.family.test (i q)).input (z q)) u)
          (fun q => (((c.O.family.test (i q)).geometry.determination sign b).scale b (z q)).re))
    (source : ∀ A : ℝ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ZeroLeafPlaced c Dc word sign b (fun q => i (ψ q))
      (fun q => z (ψ q)) ∧ PrefixLeavesPlaced c Dc (wordBound c.request') A sign b b (fun q => i (ψ q))
        (fun q => z (ψ q))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖((c.O.evaluation (i (ψ q))).raw sign ⟨b.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ M := by
  have hZ : ∀ᶠ q in atTop, 0 ≤ (((c.O.family.test (i q)).geometry.determination sign b).scale b (z q)).re :=
    Filter.Eventually.of_forall fun q => ((c.O.family.test (i q)).geometry.scale_re_positive le_rfl (usable q).1).le
  obtain ⟨G, hG, hGall⟩ := Dc.exists_growth_exponent (wordBound c.request') sign b.castSucc
    (fun q => (c.O.evaluation (i q)).lift sign b) (fun q => (c.O.family.test (i q)).input (z q)) _ hZ growth
  obtain ⟨ψ, hψ, zero, leaves⟩ := source (((wordBound c.request' : ℝ) + 1) * G)
  exact ⟨ψ, hψ, c.bounded_along_of_placed Dc branches cover hword i z reps hG hGall hψ (fun q => usable (ψ q))
    (fun q => target (ψ q)) (hψ.tendsto_atTop.eventually errO) zero leaves⟩

#print axioms ExpGrowthAt.comp_strictMono
#print axioms CoreConfiguration.bounded_along_of_placed
#print axioms CoreConfiguration.exists_subseq_bounded_of_band

end Hilbert16.CleanRoom
