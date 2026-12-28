import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveFreeFixed
import Hilbert16.CleanRoom.Calculus.PositiveGapTransfer
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveInsideLimit
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveInsideTerminal
import Hilbert16.CleanRoom.Calculus.PositiveInsideWords
import Hilbert16.CleanRoom.Calculus.PositiveJointCases
import Hilbert16.CleanRoom.Calculus.PositiveJointFixed
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveJointSource
import Hilbert16.CleanRoom.Calculus.PositiveReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveReadCases
import Hilbert16.CleanRoom.Calculus.PositiveReadFixed
import Hilbert16.CleanRoom.Calculus.PositiveReadFree
import Hilbert16.CleanRoom.Calculus.PositiveReadPlace
import Hilbert16.CleanRoom.Calculus.PositiveReadSequence
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalShift
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PositiveZeroPackets
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBoundedWindows
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.ExponentialMonomial.Pending.OrdinaryCoefficientRoomZero
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.Retest.FormalArray
/-! # The limits inside the contours on the joint route

Along a sequence of inside points the joint source places, along a subsequence, the zero leaf of the packet of a word
and the prefixed leaves of one exponent at the band of the points (case A) or at the band before, at points of its
fringe (case B). The zero leaf is carried by the slow tests of the certified family of the word, so along a further
reindexing it has a real limit with the ordinary window and the terminal window limits: the zero-prefix value of the
band of the packet of the word converges together with the zero coefficient of that packet at the ordinary value, which
is the jet of the word of the zero coefficient of the packet (named premise on the chain, `ZeroCoefficientJets`). With
the prefixed leaves at `(L + 1) G + 1` the deleted terms decay at the exponent `1` of the band scale, which tends to
infinity at the levels `q`, so the jets of the word of the zero-prefix raw of the band of the response converge with it;
in case B the gap of the response carries the limit to the band of the points. Every subsequence having such a further
subsequence, the limits hold along the whole sequence.
Source: `03-separation.tex:1128–1209,1288–1299,1335–1354,1409–1427`; `04-calculus.tex:494–537,561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- The zero coefficients of the packets of the ordinary words up to a length on a set: at every point whose ordinary
part lies in the set, the zero coefficient of the packet of the word there is the jet of the word of the zero
coefficient of the packet. -/
def ZeroCoefficientJetsOn (Dc : DerivativeChain C hm) (L : ℕ) (V : Set (ComplexSpace n)) : Prop :=
  ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L → OrdinaryDerivativeWord w →
    ∀ y : ComplexSpace (n + k), (fun l => y (Fin.castAdd k l)) ∈ V →
      complexIndependentJet w (ordinaryCoefficientExtension (C.coefficient true 0).value) y =
        ((Dc.packet w).coefficient true 0).value (fun l => y (Fin.castAdd k l))

/-- A sequence of nonnegative reals at most every positive bound eventually tends to zero. -/
theorem tendsto_zero_of_eventually_le {f : ℕ → ℝ} (nonneg : ∀ q, 0 ≤ f q)
    (small : ∀ η : ℝ, 0 < η → ∀ᶠ q in atTop, f q ≤ η) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun q => lt_of_lt_of_le ha (nonneg q), fun a ha => ?_⟩
  filter_upwards [small (a / 2) (half_pos ha)] with q hq
  linarith

/-- Along points of a band placed on a leaf, the jets of a word of the zero-prefix raw of the band of the response are
the jets of the word of the zero-prefix raw of the packet at the lifts and inputs, eventually. -/
theorem CoreConfiguration.eventually_jet_eq_of_placedUsing {mode : TerminalStripMode} (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (word : List (ComplexDerivativeSlot (n + k))) {sign : Bool} {b : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (placed : LeafPlacedAtUsing mode c Dc (word, 0, 0) sign b i z) :
    ∀ᶠ q in atTop, ((c.O.evaluation (i q)).raw sign ⟨b.castSucc, 0⟩).jet word (z q) =
      germJet (C.raw sign ⟨b.castSucc, 0⟩) ((c.O.evaluation (i q)).lift sign b) ((c.O.family.test (i q)).input (z q))
        word := by
  obtain ⟨T, -, per⟩ := placed
  filter_upwards [errO] with q herr
  exact (c.supplyClauses_of_placed Dc cover word (T.isolated q) (usable q) (target q) herr
    (SourcePointClauses.of_eq (μ' := 0) (by funext l; rfl) (per q).2.1)).2.2.2.2.1

theorem CoreConfiguration.eventually_jet_eq_of_placed (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (word : List (ComplexDerivativeSlot (n + k))) {sign : Bool} {b : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (placed : LeafPlacedAt c Dc (word, 0, 0) sign b i z) :
    ∀ᶠ q in atTop, ((c.O.evaluation (i q)).raw sign ⟨b.castSucc, 0⟩).jet word (z q) =
      germJet (C.raw sign ⟨b.castSucc, 0⟩) ((c.O.evaluation (i q)).lift sign b) ((c.O.family.test (i q)).input (z q))
        word :=
  c.eventually_jet_eq_of_placedUsing (mode := .slow) Dc cover word i z usable target errO placed

/-- Along usable target points of a band with small errors eventually, the zero leaf of the packet of an ordinary word
placed and carried by selected tests gives, along a subsequence, the convergence of the zero-prefix value of the band of
the packet of the word together with the jet of the word of the zero coefficient at the inputs. -/
theorem CoreConfiguration.exists_subseq_zero_limitUsing {mode : TerminalStripMode} (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {Lc : ℕ} {V : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc Lc V) (inV : room ⊆ V)
    {word : List (ComplexDerivativeSlot (n + k))} (hlen : word.length ≤ Lc)
    (ordinary : OrdinaryDerivativeWord word) {sign : Bool} {b : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (zero : LeafPlacedAtUsing mode c Dc (word, 0, 0) sign b i z) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun q => ‖germJet ((Dc.packet word).raw sign ⟨b.castSucc, 0⟩) ((c.O.evaluation (i (σ q))).lift sign b)
          ((c.O.family.test (i (σ q))).input (z (σ q))) [] -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((c.O.family.test (i (σ q))).input (z (σ q)))‖) atTop (𝓝 0) := by
  obtain ⟨T, strip, per⟩ := zero
  obtain ⟨σ, hσ, t, window, limits⟩ := TerminalStripMode.exists_localWindow strip
  set T' := ControlledTerminalFamily.reindex T σ hσ.tendsto_atTop with hT'
  have hb : b ≤ lastBand hm := lastBand_ge hm b
  have src : ∀ q, SourcePointClauses (c.O.family.test (i (σ q))) (c.O.evaluation (i (σ q))) (T'.isolated q) sign b
      (z (σ q)) 0 := fun q => SourcePointClauses.of_eq (by funext l; rfl) (per (σ q)).2.1
  have place : ∀ q, TerminalPlace (T'.isolated q) sign b (z (σ q)) := fun q => (per (σ q)).2.2
  have anchor : ∀ q, (z (σ q)).re = T'.anchor q := fun q => (per (σ q)).1
  have hleft : ∀ q, T'.left q < (z (σ q)).re := fun q => by
    rw [anchor q]
    linarith [T'.window_room q]
  have domain : ∀ q, z (σ q) ∈ T'.domain q := fun q => ⟨⟨sign, (place q).1⟩, hleft q⟩
  have hS := tendsto_raw_of_terminal_in_band T' limits sign b hb (fun q => z (σ q)) domain anchor
    (fun q => terminal_value_eq_isolated T' q sign (place q).1.1) (fun q => (place q).2.1)
    (fun q => (place q).2.2.1) (fun q => (place q).2.2.2.1)
    (fun q => (src q).2.2.2.2.2.2.1 (z (σ q)) (place q).1.1) (fun q => (src q).2.2.2.2.2.2.2.1)
    (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds (fun q h collar => absurd collar ((place q).2.2.2.2 h))
  have hcoef : T'.coefficient true t = ((Dc.packet word).coefficient true 0).value (fun l => (t l : ℂ)) := by
    unfold ControlledTerminalFamily.coefficient
    refine congrArg (fun e : Space m => ((Dc.packet word).coefficient true e).value (fun l => (t l : ℂ))) ?_
    funext l
    simp only [Function.update]
    split <;> simp
  rw [hcoef] at hS
  have exponentZero : Function.update (0 : Space m) (lastBand hm) (0 : ℝ) = 0 := Function.update_eq_self _ _
  have mem := T'.coefficient_room true window.target_room
  rw [exponentZero] at mem
  have continuous := (((Dc.packet word).coefficient true 0).analytic _ mem).continuousAt
  have hord := window.tendsto_at_column (fun q => z (σ q)) (fun q => subset_closure (domain q)) anchor
  have hcl : Tendsto (fun q => ((Dc.packet word).coefficient true 0).value
      ((T'.isolated q).next.test.ordinary.value (z (σ q)))) atTop
      (𝓝 (((Dc.packet word).coefficient true 0).value (fun l => (t l : ℂ)))) :=
    continuous.tendsto.comp hord
  have hdiff := (hS.sub hcl).norm
  rw [sub_self, norm_zero] at hdiff
  have hupd : Function.update (0 : Space m) (lastBand hm) (0 : ℝ) = 0 := Function.update_eq_self _ _
  refine ⟨σ, hσ, hdiff.congr' ?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually errO] with q herr
  have cl := c.supplyClauses_of_placed Dc cover word (T'.isolated q) (usable (σ q)) (target (σ q)) herr (src q)
  have hinput : (T'.isolated q).next.test.input (z (σ q)) = (c.O.family.test (i (σ q))).input (z (σ q)) :=
    (src q).2.2.2.1
  have hpart : (fun l => (c.O.family.test (i (σ q))).input (z (σ q)) (Fin.castAdd k l)) =
      (T'.isolated q).next.test.ordinary.value (z (σ q)) := by
    rw [← hinput]
    funext l
    simp only [PacketTest.input, Fin.append_left]
  have hcompact := T'.ordinary_range q sign (z (σ q)) (subset_closure (place q).1) (hleft q)
  have hdom := T'.coefficient_room true hcompact
  have hdom' : (fun l => (c.O.family.test (i (σ q))).input (z (σ q)) (Fin.castAdd k l)) ∈
      ((Dc.packet word).coefficient true 0).domain := by
    rw [hpart]
    have e : Function.update ((word, (0 : Space m), (0 : ℝ)).2.1) (lastBand hm) (word, (0 : Space m), (0 : ℝ)).2.2 =
        (0 : Space m) := hupd
    rw [e] at hdom
    exact hdom
  have hV : (fun l => (c.O.family.test (i (σ q))).input (z (σ q)) (Fin.castAdd k l)) ∈ V := by
    have hrange := ((c.O.family.test (i (σ q))).room_ordinary_range (usable (σ q)).1).2
    have hpart' : (fun l => (c.O.family.test (i (σ q))).input (z (σ q)) (Fin.castAdd k l)) =
        (c.O.family.test (i (σ q))).ordinary.value (z (σ q)) := by
      funext l
      simp only [PacketTest.input, Fin.append_left]
    rw [hpart']
    exact inV (c.closed (subset_closure hrange))
  have hjet := coeffs word hlen ordinary _ hV
  rw [hpart] at hjet
  show ‖(((T'.isolated q).next.evaluation ()).raw sign ⟨b.castSucc, 0⟩).jet [] (z (σ q)) -
      ((Dc.packet word).coefficient true 0).value ((T'.isolated q).next.test.ordinary.value (z (σ q)))‖ = _
  rw [cl.2.2.2.1, hjet]

theorem CoreConfiguration.exists_subseq_zero_limit (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {Lc : ℕ} {V : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc Lc V) (inV : room ⊆ V)
    {word : List (ComplexDerivativeSlot (n + k))} (hlen : word.length ≤ Lc)
    (ordinary : OrdinaryDerivativeWord word) {sign : Bool} {b : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (zero : LeafPlacedAt c Dc (word, 0, 0) sign b i z) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun q => ‖germJet ((Dc.packet word).raw sign ⟨b.castSucc, 0⟩) ((c.O.evaluation (i (σ q))).lift sign b)
          ((c.O.family.test (i (σ q))).input (z (σ q))) [] -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((c.O.family.test (i (σ q))).input (z (σ q)))‖) atTop (𝓝 0) :=
  c.exists_subseq_zero_limitUsing (mode := .slow) Dc cover coeffs inV hlen ordinary i z usable target errO zero

/-- At the points of a band ready at the levels `q`, an exponentially small term `M exp (-p Re Z_bb)` tends to zero. -/
theorem CoreConfiguration.tendsto_exp_scale (c : CoreConfiguration D continuation room words) {sign : Bool} {b : Fin m}
    (i : ℕ → c.ι) (z : ℕ → ℂ) (roomO : ∀ q, z q ∈ ((c.O.family.test (i q)).geometry.room sign b).domain)
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) {M p : ℝ} (hp : 0 < p)
    {f : ℕ → ℝ} (nonneg : ∀ q, 0 ≤ f q)
    (bound : ∀ᶠ q in atTop, f q ≤ M * Real.exp (-p * (((c.O.family.test (i q)).geometry.determination sign b).scale b
      (z q)).re)) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_le nonneg fun η hη => ?_
  obtain ⟨F₀, absorb⟩ := exists_log_absorb c.O.family.bufferBound M 0 hp hη
  filter_upwards [bound, tendsto_natCast_atTop_atTop.eventually_ge_atTop F₀] with q hq hF
  obtain ⟨logq, -, -, buffer⟩ := c.absorb_facts le_rfl le_rfl (i q) (z q) q (roomO q) (ready q)
  have h := absorb _ 0 _ (hF.trans logq) (by linarith) le_rfl buffer
  rw [mul_zero, Real.exp_zero, one_mul] at h
  linarith

/-- At a point of the room of a band whose zero prefix is not reachable, the jets of the zero coefficient vanish at the
input: the coefficient of the zero leaf is absent at the missing zero branch, and the two signs agree on the box. -/
theorem CoreConfiguration.zeroCoefficient_jet_eq_zero (c : CoreConfiguration D continuation room words)
    {sign : Bool} {b : Fin m}
    (unreach : ¬ reachableRawPrefix C.tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) (0 : Space b.castSucc.val))
    {i : c.ι} {z : ℂ} (hz : z ∈ ((c.O.family.test i).geometry.room sign b).domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
      ((c.O.family.test i).input z) = 0 := by
  obtain ⟨l, hl⟩ : ∃ l : Fin b.castSucc.val, (0 : ℝ) ∉
      C.tree.children sign ⟨l.val, lt_of_lt_of_le l.isLt (Nat.lt_succ_iff.mp b.castSucc.isLt)⟩ 0 := by
    by_contra h
    push_neg at h
    exact unreach fun l => h l
  set R := (D.plan c.Q).working
  have zero := Hilbert16.ExponentialMonomial.ordinaryCoefficient_zero_on_room (C.coefficient sign 0) R.ordinary
    (subset_closure.trans (c.coefficients sign)) (C.tree.absent_leaf sign 0 _ hl)
  let projection : ComplexSpace (n + k) → ComplexSpace n := fun x i => x (Fin.castAdd k i)
  have openProjection : IsOpen (projection ⁻¹' R.ordinary.larger) :=
    R.ordinary.larger_open.preimage (continuous_pi fun i => continuous_apply (Fin.castAdd k i))
  have hit : (c.O.family.test i).input z ∈ projection ⁻¹' R.ordinary.larger := by
    simpa only [projection, Set.mem_preimage, PacketTest.input, Fin.append_left] using
      ((c.O.family.test i).room_ordinary_range hz).2
  have toTrue : ∀ y ∈ R.ordinary.larger, (C.coefficient sign 0).value y = (C.coefficient true 0).value y := by
    intro y hy
    cases sign
    · exact (c.agree (subset_closure hy)).symm
    · rfl
  have same : ordinaryCoefficientExtension (C.coefficient true 0).value =ᶠ[𝓝 ((c.O.family.test i).input z)]
      fun _ => (0 : ℂ) := by
    filter_upwards [openProjection.mem_nhds hit] with x hp
    exact (toTrue _ hp).symm.trans (zero hp)
  exact complexIndependentJet_eq_zero_of_eventually same word

#print axioms CoreConfiguration.zeroCoefficient_jet_eq_zero

/-- Along usable target points of a band ready at the levels `q`, with representatives and the growth at `G`, a placed
zero leaf carried by selected tests and placed prefixed leaves at `(L + 1) G + 1` along a subsequence give, along a further
subsequence, the convergence of the jets of an ordinary word of the zero-prefix raw of the band of the response together
with the jets of the word of the zero coefficient at the inputs. -/
theorem CoreConfiguration.exists_subseq_limit_of_placedUsing {mode : TerminalStripMode} (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {Lc : ℕ} {V : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc Lc V) (hLc : wordBound c.request' ≤ Lc)
    (inV : room ⊆ V) {word : List (ComplexDerivativeSlot (n + k))}
    (hword : word.length ≤ wordBound c.request') (ordinary : OrdinaryDerivativeWord word) {sign : Bool} {b : Fin m}
    (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (reps : BandRepresentatives c Dc sign b i z) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandFiberGrowthWith c Dc G sign b b i z) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (zero : LeafPlacedAtUsing mode c Dc (word, 0, 0) sign b (fun q => i (ψ q)) (fun q => z (ψ q)))
    (leaves : PrefixLeavesPlaced c Dc (wordBound c.request') (((wordBound c.request' : ℝ) + 1) * G + 1) sign b b
      (fun q => i (ψ q)) (fun q => z (ψ q))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun q => ‖((c.O.evaluation (i (ψ (σ q)))).raw sign ⟨b.castSucc, 0⟩).jet word (z (ψ (σ q))) -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((c.O.family.test (i (ψ (σ q)))).input (z (ψ (σ q))))‖) atTop (𝓝 0) := by
  by_cases reach : reachableRawPrefix C.tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) (0 : Space b.castSucc.val)
  swap
  · -- past a missing zero branch the zero raw of the band and the zero coefficient vanish, with their jets
    refine ⟨id, strictMono_id, ?_⟩
    have jets := c.eventually_jet_eq_of_placedUsing (mode := mode) Dc cover word (fun q => i (ψ q)) (fun q => z (ψ q))
      (fun q => usable (ψ q)) (fun q => target (ψ q)) (hψ.tendsto_atTop.eventually errO) zero
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [jets] with q hq
    simp only [id]
    rw [hq, germJet_eq_zero_of_vanishes (branches.zeroRaw_vanishes reach),
      c.zeroCoefficient_jet_eq_zero reach (usable (ψ q)).1 word, sub_zero, norm_zero]
  set L := wordBound c.request'
  set Z : ℕ → ℝ := fun q => (((c.O.family.test (i q)).geometry.determination sign b).scale b (z q)).re with hZdef
  have errψ := hψ.tendsto_atTop.eventually errO
  have hZψ : ∀ᶠ q in atTop, 0 ≤ Z (ψ q) :=
    Filter.Eventually.of_forall fun q =>
      ((c.O.family.test (i (ψ q))).geometry.scale_re_positive le_rfl (usable (ψ q)).1).le
  have values := c.valuesAt_of_placed Dc cover (L := L) le_rfl (fun q => i (ψ q)) (fun q => z (ψ q))
    (fun q => usable (ψ q)) (fun q => target (ψ q)) errψ leaves
  have dec := Dc.decayAt_word_of (L := L) (A := ((L : ℝ) + 1) * G + 1) (G := G) (sign := sign) (e := b.castSucc)
    (t := fun q => (c.O.evaluation (i (ψ q))).lift sign b)
    (x := fun q => (c.O.family.test (i (ψ q))).input (z (ψ q))) (Z := fun q => Z (ψ q)) reach hG hZψ
    ⟨fun w slot α hw hα hnp hreach => hψ.tendsto_atTop.eventually (reps w slot α hw hα hnp hreach),
      fun w α hw hreach hneg hnp => values w α hw hreach hneg hnp,
      fun w slot l hw hl α hα hnp hreach p u hu =>
        (growth w slot l hw hl α hα hnp hreach p u hu).comp_strictMono hψ⟩ word hword
  have hone : ((L : ℝ) + 1) * G + 1 - ((L : ℝ) + 1) * G = 1 := by ring
  rw [hone] at dec
  obtain ⟨M, hM⟩ := dec
  -- the deleted terms tend to zero
  have deleted : Tendsto (fun q => ‖germJet ((Dc.packet word).raw sign ⟨b.castSucc, 0⟩)
      ((c.O.evaluation (i (ψ q))).lift sign b) ((c.O.family.test (i (ψ q))).input (z (ψ q))) [] -
      germJet (C.raw sign ⟨b.castSucc, 0⟩) ((c.O.evaluation (i (ψ q))).lift sign b)
        ((c.O.family.test (i (ψ q))).input (z (ψ q))) word‖) atTop (𝓝 0) :=
    c.tendsto_exp_scale (fun q => i (ψ q)) (fun q => z (ψ q)) (fun q => (usable (ψ q)).1)
      (fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast hψ.id_le q) (ready (ψ q))) one_pos
      (fun q => norm_nonneg _) hM
  -- the zero leaf
  obtain ⟨σ, hσ, lim⟩ := c.exists_subseq_zero_limitUsing (mode := mode) Dc cover coeffs inV (hword.trans hLc) ordinary (fun q => i (ψ q))
    (fun q => z (ψ q)) (fun q => usable (ψ q)) (fun q => target (ψ q)) errψ zero
  have jets := c.eventually_jet_eq_of_placedUsing (mode := mode) Dc cover word (fun q => i (ψ q)) (fun q => z (ψ q))
    (fun q => usable (ψ q)) (fun q => target (ψ q)) errψ zero
  refine ⟨σ, hσ, ?_⟩
  have both := (deleted.comp hσ.tendsto_atTop).add lim
  rw [add_zero] at both
  refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg _) ?_ both
  filter_upwards [hσ.tendsto_atTop.eventually jets] with q hq
  simp only [Function.comp_apply]
  rw [hq]
  set X := germJet (C.raw sign ⟨b.castSucc, 0⟩) ((c.O.evaluation (i (ψ (σ q)))).lift sign b)
    ((c.O.family.test (i (ψ (σ q)))).input (z (ψ (σ q)))) word
  set Y := germJet ((Dc.packet word).raw sign ⟨b.castSucc, 0⟩) ((c.O.evaluation (i (ψ (σ q)))).lift sign b)
    ((c.O.family.test (i (ψ (σ q)))).input (z (ψ (σ q)))) []
  set W := complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
    ((c.O.family.test (i (ψ (σ q)))).input (z (ψ (σ q))))
  calc ‖X - W‖ = ‖(Y - W) - (Y - X)‖ := by congr 1; ring
    _ ≤ ‖Y - W‖ + ‖Y - X‖ := norm_sub_le _ _
    _ = ‖Y - X‖ + ‖Y - W‖ := add_comm _ _

theorem CoreConfiguration.exists_subseq_limit_of_placed (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {Lc : ℕ} {V : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc Lc V) (hLc : wordBound c.request' ≤ Lc)
    (inV : room ⊆ V) {word : List (ComplexDerivativeSlot (n + k))}
    (hword : word.length ≤ wordBound c.request') (ordinary : OrdinaryDerivativeWord word) {sign : Bool} {b : Fin m}
    (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (reps : BandRepresentatives c Dc sign b i z) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandFiberGrowthWith c Dc G sign b b i z) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (zero : LeafPlacedAt c Dc (word, 0, 0) sign b (fun q => i (ψ q)) (fun q => z (ψ q)))
    (leaves : PrefixLeavesPlaced c Dc (wordBound c.request') (((wordBound c.request' : ℝ) + 1) * G + 1) sign b b
      (fun q => i (ψ q)) (fun q => z (ψ q))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun q => ‖((c.O.evaluation (i (ψ (σ q)))).raw sign ⟨b.castSucc, 0⟩).jet word (z (ψ (σ q))) -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((c.O.family.test (i (ψ (σ q)))).input (z (ψ (σ q))))‖) atTop (𝓝 0) :=
  c.exists_subseq_limit_of_placedUsing (mode := .slow) Dc branches cover coeffs hLc inV hword ordinary
    i z usable target ready errO reps hG growth hψ zero leaves

/-- Along target points of the fringe of a band `bnd` before the band `j = bnd + 1`, ready at the levels `q`, a limit of
the jets of a word of the zero-prefix raw of `bnd` is a limit of those of `j`, by the gap of the response. -/
theorem CoreConfiguration.tendsto_next_of_gapOn (c : CoreConfiguration D continuation room words)
    {on : c.ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn c.request' c.O on) {word : List (ComplexDerivativeSlot (n + k))}
    (hword : word ∈ c.request'.derivatives) {sign : Bool} {bnd j : Fin m} (hj : bnd.val + 1 = j.val)
    (i : ℕ → c.ι) (z : ℕ → ℂ) (W : ℕ → ℂ)
    (fringe : ∀ q, z q ∈ ((c.O.family.test (i q)).geometry.room sign bnd).fringe)
    (inside : ∀ q, on (i q) (z q))
    (target : ∀ far : RateThreshold m, CommonFar c.A far →
      ∀ᶠ q in atTop, ForwardTarget c.A far (i q) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (limit : Tendsto (fun q => ‖((c.O.evaluation (i q)).raw sign ⟨bnd.castSucc, 0⟩).jet word (z q) - W q‖) atTop
      (𝓝 0)) :
    Tendsto (fun q => ‖((c.O.evaluation (i q)).raw sign ⟨j.castSucc, 0⟩).jet word (z q) - W q‖) atTop (𝓝 0) := by
  obtain ⟨M, p, far, hM, hp, common, gap⟩ := gaps
  have small : Tendsto (fun q => ‖((c.O.evaluation (i q)).raw sign ⟨bnd.castSucc, 0⟩).jet word (z q) -
      ((c.O.evaluation (i q)).raw sign ⟨j.castSucc, 0⟩).jet word (z q)‖) atTop (𝓝 0) := by
    refine c.tendsto_exp_scale i z (fun q => (fringe q).1) ready (M := M) hp (fun q => norm_nonneg _) ?_
    filter_upwards [target far common] with q htg
    have h := gap word hword (i q) sign bnd (z q) (fringe q) htg (inside q)
    rwa [nextZeroPrefixJet_of_lt _ _ sign bnd j hj] at h
  have both := small.add limit
  rw [add_zero] at both
  refine squeeze_zero (fun q => norm_nonneg _) (fun q => ?_) both
  set X := ((c.O.evaluation (i q)).raw sign ⟨bnd.castSucc, 0⟩).jet word (z q)
  set Y := ((c.O.evaluation (i q)).raw sign ⟨j.castSucc, 0⟩).jet word (z q)
  calc ‖Y - W q‖ = ‖(X - W q) - (X - Y)‖ := by congr 1; ring
    _ ≤ ‖X - W q‖ + ‖X - Y‖ := norm_sub_le _ _
    _ = ‖X - Y‖ + ‖X - W q‖ := add_comm _ _


theorem CoreConfiguration.tendsto_next_of_gap (c : CoreConfiguration D continuation room words)
    (gaps : ZeroPrefixGaps c.request' c.O) {word : List (ComplexDerivativeSlot (n + k))}
    (hword : word ∈ c.request'.derivatives) {sign : Bool} {bnd j : Fin m} (hj : bnd.val + 1 = j.val)
    (i : ℕ → c.ι) (z : ℕ → ℂ) (W : ℕ → ℂ)
    (fringe : ∀ q, z q ∈ ((c.O.family.test (i q)).geometry.room sign bnd).fringe)
    (target : ∀ far : RateThreshold m, CommonFar c.A far →
      ∀ᶠ q in atTop, ForwardTarget c.A far (i q) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (limit : Tendsto (fun q => ‖((c.O.evaluation (i q)).raw sign ⟨bnd.castSucc, 0⟩).jet word (z q) - W q‖) atTop
      (𝓝 0)) :
    Tendsto (fun q => ‖((c.O.evaluation (i q)).raw sign ⟨j.castSucc, 0⟩).jet word (z q) - W q‖) atTop (𝓝 0) :=
  c.tendsto_next_of_gapOn (gaps.on (fun _ _ => True)) hword hj i z W fringe (fun _ => trivial) target ready limit

/-- Along a sequence of inside points of one side and band, ready at the levels `q`, the jets of an ordinary word of the
zero-prefix raws of the response converge together with the jets of the word of the zero coefficient along a
subsequence, from the joint transport into a box, the terminal families at the read leaves of the exponent
`(L + 1) G + 1`, the representatives, the growth at `G`, the gaps and the zero coefficients of the chain. -/
theorem CoreConfiguration.exists_subseq_inside_limit_jointUsing {mode : TerminalStripMode} (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {Lw : ℕ} {V : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc Lw V)
    (hLc : wordBound c.request' ≤ Lw) (inV : room ⊆ V) {box : Set (ComplexSpace n)}
    (cert : JointCertifiedAlongUsing mode c Dc (wordBound c.request') box Lf Lc)
    (hterm : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
        {((wordBound c.request' : ℝ) + 1) * G + 1},
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc)
    {word : List (ComplexDerivativeSlot (n + k))} (hmem : word ∈ c.request'.derivatives)
    (ordinary : OrdinaryDerivativeWord word) (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
      Tendsto (fun q => ‖((c.O.evaluation (i (χ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (χ q)) -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((c.O.family.test (i (χ q))).input (z (χ q)))‖) atTop (𝓝 0) := by
  set L := wordBound c.request'
  set A : ℝ := ((L : ℝ) + 1) * G + 1 with hA
  have hword : word.length ≤ L := length_le_wordBound hmem
  obtain ⟨errO, targets⟩ := c.eventually_err_and_targets i z inside ready
  have target : ∀ q, ForwardTarget c.A far (i q) (z q) := fun q => (inside q).2.2.1
  obtain ⟨ψ, hψ, cases⟩ := c.jointSource_generalUsing (mode := mode) Dc cert (fun x hx => hx.1) hterm sign j i z inside ready lead
    (word, 0, 0) id A A (bandLeaves_subset_readLeaves hword (Set.mem_singleton _) (Set.mem_singleton A))
    (fun _ _ => bandLeaves_subset_readLeaves hword (Set.mem_singleton _) (Set.mem_singleton A))
  rcases cases with ⟨zero, leaves⟩ | ⟨bnd, hb, fr, zero, leaves⟩
  · -- case A: band `j`
    have repsJ := reps sign j i z (fun q => ⟨(inside q).1, target q⟩) ready
    have growthJ := growth sign j i z (fun q => ⟨(inside q).1, target q⟩) ready
    obtain ⟨σ, hσ, lim⟩ := c.exists_subseq_limit_of_placedUsing (mode := mode) Dc branches cover coeffs hLc inV hword ordinary i z
      (fun q => (inside q).1) target ready errO repsJ hG growthJ hψ zero leaves
    exact ⟨fun q => ψ (σ q), hψ.comp hσ, lim⟩
  · -- case B: the band before, then the gap
    have usableB : ∀ q, z (ψ q) ∈ usablePacketBand (c.O.family.test (i (ψ q))) sign bnd := fun q =>
      ⟨(fr q).1, (fr q).2.2⟩
    have readyψ : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i (ψ q))).path (z (ψ q)).re := fun q =>
      rateGapLevelThreshold_ready_mono (by exact_mod_cast hψ.id_le q) (ready (ψ q))
    have repsB := reps sign bnd (fun q => i (ψ q)) (fun q => z (ψ q)) (fun q => ⟨usableB q, target (ψ q)⟩) readyψ
    have growthB := growth sign bnd (fun q => i (ψ q)) (fun q => z (ψ q)) (fun q => ⟨usableB q, target (ψ q)⟩)
      readyψ
    obtain ⟨σ, hσ, lim⟩ := c.exists_subseq_limit_of_placedUsing (mode := mode) Dc branches cover coeffs hLc inV hword ordinary
      (fun q => i (ψ q)) (fun q => z (ψ q)) usableB (fun q => target (ψ q)) readyψ (hψ.tendsto_atTop.eventually errO)
      repsB hG growthB (ψ := id) strictMono_id zero leaves
    refine ⟨fun q => ψ (σ q), hψ.comp hσ, ?_⟩
    exact c.tendsto_next_of_gap gaps hmem hb (fun q => i (ψ (σ q))) (fun q => z (ψ (σ q)))
      (fun q => complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
        ((c.O.family.test (i (ψ (σ q)))).input (z (ψ (σ q)))))
      (fun q => fr (σ q)) (fun far' common => (hψ.comp hσ).tendsto_atTop.eventually (targets far' common))
      (fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (hψ.comp hσ).id_le q) (ready (ψ (σ q)))) lim

theorem CoreConfiguration.exists_subseq_inside_limit_joint (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {Lw : ℕ} {V : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc Lw V)
    (hLc : wordBound c.request' ≤ Lw) (inV : room ⊆ V) {box : Set (ComplexSpace n)}
    (cert : JointCertifiedAlong c Dc (wordBound c.request') box Lf Lc)
    (hterm : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
        {((wordBound c.request' : ℝ) + 1) * G + 1},
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAt (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc)
    {word : List (ComplexDerivativeSlot (n + k))} (hmem : word ∈ c.request'.derivatives)
    (ordinary : OrdinaryDerivativeWord word) (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
      Tendsto (fun q => ‖((c.O.evaluation (i (χ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (χ q)) -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((c.O.family.test (i (χ q))).input (z (χ q)))‖) atTop (𝓝 0) :=
  c.exists_subseq_inside_limit_jointUsing (mode := .slow) Dc branches cover gaps reps hG growth coeffs hLc inV
    cert hterm hmem ordinary sign j i z inside ready lead

/-- The limits inside the contours along sequences from limits along subsequences of every sequence of one side and
band. -/
theorem insideLimitSequences_of_subseq {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} (common : CommonFar A far)
    (along : ∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word → ∀ (sign : Bool) (j : Fin m) (i : ℕ → ι)
      (z : ℕ → ℂ), (∀ q, InsidePoint O far (i q, sign, j) (z q)) →
      (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (z q).re) →
      (∀ q : ℕ, Lf ≤ familyLead A (i q) (z q)) →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧
        Tendsto (fun q => ‖((O.evaluation (i (χ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (χ q)) -
          complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
            ((O.family.test (i (χ q))).input (z (χ q)))‖) atTop (𝓝 0)) :
    InsideLimitSequences asked O Lf := by
  refine ⟨far, common, fun word hword ordinary η hη x z inside ready lead => ?_⟩
  have hall : ∀ c : Bool × Fin m, ∀ᶠ q in atTop, (x q).2 = c →
      ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q) -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((O.family.test (x q).1).input (z q))‖ ≤ η := by
    intro c
    have key : ∀ (y : ι × Bool × Fin m) (w : ℂ), y.2 = c →
        ‖((O.evaluation y.1).raw c.1 ⟨c.2.castSucc, 0⟩).jet word w -
          complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
            ((O.family.test y.1).input w)‖ ≤ η →
        ‖((O.evaluation y.1).raw y.2.1 ⟨y.2.2.castSucc, 0⟩).jet word w -
          complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
            ((O.family.test y.1).input w)‖ ≤ η := by
      rintro ⟨y₁, y₂⟩ w rfl h
      exact h
    refine eventually_of_further_subsequence (fun q => (x q).2 = c →
      ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q) -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((O.family.test (x q).1).input (z q))‖ ≤ η) (fun φ hφ => ?_)
    by_cases hfreq : ∃ᶠ q in atTop, (x (φ q)).2 = c
    · obtain ⟨ψ₀, hψ₀, hc⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hx : ∀ q, x (φ (ψ₀ q)) = ((x (φ (ψ₀ q))).1, c.1, c.2) := fun q => Prod.ext rfl (hc q)
      have insideC : ∀ q, InsidePoint O far ((x (φ (ψ₀ q))).1, c.1, c.2) (z (φ (ψ₀ q))) := fun q => by
        rw [← hx q]
        exact inside _
      have readyC : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (x (φ (ψ₀ q))).1).path (z (φ (ψ₀ q))).re :=
        fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (hφ.comp hψ₀).id_le q) (ready _)
      have leadC : ∀ q : ℕ, Lf ≤ familyLead A (x (φ (ψ₀ q))).1 (z (φ (ψ₀ q))) :=
        fun q => lead _
      obtain ⟨χ, hχ, lim⟩ := along word hword ordinary c.1 c.2 (fun q => (x (φ (ψ₀ q))).1) (fun q => z (φ (ψ₀ q)))
        insideC readyC leadC
      refine ⟨ψ₀ ∘ χ, hψ₀.comp hχ, ?_⟩
      filter_upwards [(tendsto_order.1 lim).2 η hη] with q hq
      intro hcls
      exact key _ _ hcls hq.le
    · refine ⟨id, strictMono_id, ?_⟩
      rw [Filter.not_frequently] at hfreq
      filter_upwards [hfreq] with q hq h
      exact absurd h hq
  filter_upwards [Filter.eventually_all.2 hall] with q hq
  exact hq _ rfl

/-- The limits inside the contours along sequences on the joint route. -/
theorem CoreConfiguration.insideLimitSequences_of_fixedPremisesUsing {mode : TerminalStripMode} (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {Lw : ℕ} {V : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc Lw V)
    (hLc : wordBound c.request' ≤ Lw) (inV : room ⊆ V) {box : Set (ComplexSpace n)}
    (cert : JointCertifiedAlongUsing mode c Dc (wordBound c.request') box Lf Lc)
    (hterm : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
        {((wordBound c.request' : ℝ) + 1) * G + 1},
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc) :
    InsideLimitSequences c.request' c.O Lf :=
  insideLimitSequences_of_subseq common fun _ hmem ordinary sign j i z inside ready lead =>
    c.exists_subseq_inside_limit_jointUsing (mode := mode) Dc branches cover gaps reps hG growth coeffs hLc inV cert hterm hmem ordinary
      sign j i z inside ready lead

theorem CoreConfiguration.insideLimitSequences_of_fixedPremises (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {Lw : ℕ} {V : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc Lw V)
    (hLc : wordBound c.request' ≤ Lw) (inV : room ⊆ V) {box : Set (ComplexSpace n)}
    (cert : JointCertifiedAlong c Dc (wordBound c.request') box Lf Lc)
    (hterm : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
        {((wordBound c.request' : ℝ) + 1) * G + 1},
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAt (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc) :
    InsideLimitSequences c.request' c.O Lf :=
  c.insideLimitSequences_of_fixedPremisesUsing (mode := .slow) Dc branches common cover gaps reps hG growth coeffs
    hLc inV cert hterm

#print axioms ZeroCoefficientJetsOn
#print axioms tendsto_zero_of_eventually_le
#print axioms CoreConfiguration.eventually_jet_eq_of_placedUsing
#print axioms CoreConfiguration.eventually_jet_eq_of_placed
#print axioms CoreConfiguration.exists_subseq_zero_limitUsing
#print axioms CoreConfiguration.exists_subseq_zero_limit
#print axioms CoreConfiguration.tendsto_exp_scale
#print axioms CoreConfiguration.exists_subseq_limit_of_placedUsing
#print axioms CoreConfiguration.exists_subseq_limit_of_placed
#print axioms CoreConfiguration.tendsto_next_of_gap
#print axioms CoreConfiguration.exists_subseq_inside_limit_jointUsing
#print axioms CoreConfiguration.exists_subseq_inside_limit_joint
#print axioms insideLimitSequences_of_subseq
#print axioms CoreConfiguration.insideLimitSequences_of_fixedPremisesUsing
#print axioms CoreConfiguration.insideLimitSequences_of_fixedPremises

end Hilbert16.CleanRoom
