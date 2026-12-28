import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveFreeFixed
import Hilbert16.CleanRoom.Calculus.PositiveFreeJoint
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointCases
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveLimitJoint
import Hilbert16.CleanRoom.Calculus.PositiveReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveReadCases
import Hilbert16.CleanRoom.Calculus.PositiveReadFixed
import Hilbert16.CleanRoom.Calculus.PositiveReadFree
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBoundedJointSource
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
/-! # Bounds, limits and free derivatives on prepared leaf families

These readers apply the joint leaf placement using the selected word
families of one marked lift.
Source: `03-separation.tex:1211–1299,1335–1427`; `04-calculus.tex:540–605`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {continuation : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}
  {hm : 0 < m} {Lf Lc : ℝ}

private theorem readLeaf_lastCoordinate {Dc : DerivativeChain C hm} {L : ℕ} {As : Set ℝ}
    {x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ}
    (hx : x ∈ ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As) : x.2.1 (lastBand hm) = x.2.2 :=
  (readLeaves_good (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact ⟨rfl, Or.inl rfl⟩) hx).1

private theorem freeLeaf_lastCoordinate {Dc : DerivativeChain C hm} {L : ℕ} {a : ℝ}
    {x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ} (hx : x ∈ FreeLeaves Dc L a) :
    x.2.1 (lastBand hm) = x.2.2 := by
  obtain ⟨_, l, _, coords⟩ := hx
  rw [coords]
  exact freeLeafAt_last hm (F.freeNode l) a

/-- The joint source of the bounds at one exponent of the prefixed leaves, from the joint transport into a box and the
terminal families along certified families at the read leaves of the zero leaves and that exponent, for requests with
their boxes in the box. -/
theorem CoreConfiguration.jointBoundSourceAt_preparedBounded (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {A : ℝ}
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))} {A}) Lf Lc) :
    JointBoundSourceAt c Dc far A Lf := by
  intro sign j i z inside ready lead word hmem _
  have hw : (word, (0 : Space m), (0 : ℝ)).1.length ≤ wordBound c.request' := length_le_wordBound hmem
  obtain ⟨ψ, hψ, h⟩ := c.jointSource_preparedBounded Dc (fun x hx => hx.1) cert (fun x hx => readLeaf_lastCoordinate hx) sign j i z inside ready lead
    (word, 0, 0) id A A (bandLeaves_subset_readLeaves hw (Set.mem_singleton _) (Set.mem_singleton A))
    (fun _ _ => bandLeaves_subset_readLeaves hw (Set.mem_singleton _) (Set.mem_singleton A))
  refine ⟨ψ, hψ, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨bnd, hb, fr, h1, h2⟩
  · exact Or.inl ⟨h1.zero, h2⟩
  · exact Or.inr ⟨bnd, hb, fr, h1.zero, h2⟩

/-- The bounds inside the contours along sequences from the joint transport into a box, the terminal families at the
read leaves for requests with their boxes in the box, the representatives, the growth at an exponent `G`, and the gaps
of the response. -/
theorem CoreConfiguration.insideBoundSequences_preparedBoundedOn (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {on : c.ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn c.request' c.O on)
    (past : ∀ i z, Lf ≤ familyLead c.A i z → on i z) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G)
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {((wordBound c.request' : ℝ) + 1) * G}) Lf Lc) :
    InsideBoundSequences c.request' c.O Lf :=
  c.insideBoundSequences_of_joint_withOn Dc branches common cover gaps past reps hG growth
    (c.jointBoundSourceAt_preparedBounded Dc cert)


theorem CoreConfiguration.insideBoundSequences_preparedBounded (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G)
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {((wordBound c.request' : ℝ) + 1) * G}) Lf Lc) :
    InsideBoundSequences c.request' c.O Lf :=
  c.insideBoundSequences_preparedBoundedOn Dc branches common cover (gaps.on (fun _ _ => True))
    (fun _ _ _ => trivial) reps hG growth cert

/-- The joint source of the decay after a free derivative at one exponent of the prefixed leaves, with the leaf of
exponent `a` at the node of the free index, from the joint transport into a box and the terminal families along
certified families at the read leaves of the zero leaves and that exponent and at the free leaves of `a`, for requests
with their boxes in the box. -/
theorem CoreConfiguration.jointFreeSourceAt_preparedBounded (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {a A : ℝ}
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))} {A} ∪ FreeLeaves Dc (wordBound c.request') a) Lf Lc) :
    JointFreeSourceAt c Dc far a A Lf := by
  intro word hmem l earliest sign j i z inside ready lead
  have hw : word.length ≤ wordBound c.request' := length_le_wordBound hmem
  have hjn : j ≤ F.freeNode l := (inside 0).1
  have hx₀ : (word, freeLeafAt hm (F.freeNode l) a) ∈ FreeLeaves Dc (wordBound c.request') a :=
    ⟨hw, l, earliest, rfl⟩
  have sub : ∀ b' : Fin m, bandLeaves Dc (wordBound c.request') (word, freeLeafAt hm (F.freeNode l) a) sign b' b' A ⊆
      ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))} {A} ∪ FreeLeaves Dc (wordBound c.request') a := by
    intro b'
    rintro x (rfl | ⟨w, α, hw', hr, hfn, hn, rfl⟩)
    · exact Or.inr hx₀
    · exact Or.inl ⟨hw', Or.inr ⟨sign, b', b', α, A, rfl, hr, hfn, hn, rfl⟩⟩
  obtain ⟨ψ, hψ, h⟩ := c.jointSource_preparedBounded Dc (fun x hx => hx.elim (fun h => h.1) (fun h => h.1)) cert
    (fun x hx => hx.elim readLeaf_lastCoordinate freeLeaf_lastCoordinate)
    sign j i z (fun q => (inside q).2) ready lead (word, freeLeafAt hm (F.freeNode l) a) id A A (sub j)
    (fun bnd _ => sub bnd)
  refine ⟨ψ, hψ, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨bnd, hb, fr, h1, h2⟩
  · exact Or.inl ⟨h1.freeAt hjn, h2⟩
  · have hbn : bnd ≤ F.freeNode l := (Fin.le_def.mpr (by omega)).trans hjn
    exact Or.inr ⟨bnd, hb, fr, h1.freeAt hbn, h2⟩

/-- The decay after a free derivative inside the contours along sequences from the joint transport into a box, the
terminal families at the read leaves and the free leaves for requests with their boxes in the box, the representatives,
the growth at an exponent `G`, and the gaps of the response. -/
theorem CoreConfiguration.insideFreeSequences_preparedBoundedOn (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {on : c.ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn c.request' c.O on)
    (past : ∀ i z, Lf ≤ familyLead c.A i z → on i z) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {a : ℝ} (ha : 0 < a)
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {a + ((wordBound c.request' : ℝ) + 1) * G} ∪ FreeLeaves Dc (wordBound c.request') a) Lf Lc) :
    InsideFreeSequences c.request' c.O Lf :=
  c.insideFreeSequences_of_joint_withOn Dc branches common cover gaps past reps hG growth
    (c.jointFreeSourceAt_preparedBounded Dc cert) ha


theorem CoreConfiguration.insideFreeSequences_preparedBounded (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {a : ℝ} (ha : 0 < a)
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {a + ((wordBound c.request' : ℝ) + 1) * G} ∪ FreeLeaves Dc (wordBound c.request') a) Lf Lc) :
    InsideFreeSequences c.request' c.O Lf :=
  c.insideFreeSequences_preparedBoundedOn Dc branches common cover (gaps.on (fun _ _ => True))
    (fun _ _ _ => trivial) reps hG growth ha cert

/-- Along a sequence of inside points of one side and band, ready at the levels `q`, the jets of an ordinary word of the
zero-prefix raws of the response converge together with the jets of the word of the zero coefficient along a
subsequence, from the joint transport into a box, the terminal families at the read leaves of the exponent
`(L + 1) G + 1`, the representatives, the growth at `G`, the gaps and the zero coefficients of the chain. -/
theorem CoreConfiguration.exists_subseq_inside_limit_preparedBoundedOn (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {on : c.ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn c.request' c.O on)
    (past : ∀ i z, Lf ≤ familyLead c.A i z → on i z) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {Lw : ℕ} {V : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc Lw V)
    (hLc : wordBound c.request' ≤ Lw) (inV : room ⊆ V)
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {((wordBound c.request' : ℝ) + 1) * G + 1}) Lf Lc)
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
  obtain ⟨ψ, hψ, cases⟩ := c.jointSource_preparedBounded Dc (fun x hx => hx.1) cert (fun x hx => readLeaf_lastCoordinate hx) sign j i z inside ready lead
    (word, 0, 0) id A A (bandLeaves_subset_readLeaves hword (Set.mem_singleton _) (Set.mem_singleton A))
    (fun _ _ => bandLeaves_subset_readLeaves hword (Set.mem_singleton _) (Set.mem_singleton A))
  rcases cases with ⟨zero, leaves⟩ | ⟨bnd, hb, fr, zero, leaves⟩
  · -- case A: band `j`
    have repsJ := reps sign j i z (fun q => ⟨(inside q).1, target q⟩) ready
    have growthJ := growth sign j i z (fun q => ⟨(inside q).1, target q⟩) ready
    obtain ⟨σ, hσ, lim⟩ := c.exists_subseq_limit_of_placedUsing (mode := .bounded) Dc branches cover coeffs hLc inV hword ordinary i z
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
    obtain ⟨σ, hσ, lim⟩ := c.exists_subseq_limit_of_placedUsing (mode := .bounded) Dc branches cover coeffs hLc inV hword ordinary
      (fun q => i (ψ q)) (fun q => z (ψ q)) usableB (fun q => target (ψ q)) readyψ (hψ.tendsto_atTop.eventually errO)
      repsB hG growthB (ψ := id) strictMono_id zero leaves
    refine ⟨fun q => ψ (σ q), hψ.comp hσ, ?_⟩
    exact c.tendsto_next_of_gapOn gaps hmem hb (fun q => i (ψ (σ q))) (fun q => z (ψ (σ q)))
      (fun q => complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
        ((c.O.family.test (i (ψ (σ q)))).input (z (ψ (σ q)))))
      (fun q => fr (σ q)) (fun q => past _ _ (lead (ψ (σ q))))
      (fun far' common => (hψ.comp hσ).tendsto_atTop.eventually (targets far' common))
      (fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (hψ.comp hσ).id_le q) (ready (ψ (σ q)))) lim


theorem CoreConfiguration.exists_subseq_inside_limit_preparedBounded (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {Lw : ℕ} {V : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc Lw V)
    (hLc : wordBound c.request' ≤ Lw) (inV : room ⊆ V)
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {((wordBound c.request' : ℝ) + 1) * G + 1}) Lf Lc)
    {word : List (ComplexDerivativeSlot (n + k))} (hmem : word ∈ c.request'.derivatives)
    (ordinary : OrdinaryDerivativeWord word) (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
      Tendsto (fun q => ‖((c.O.evaluation (i (χ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (χ q)) -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((c.O.family.test (i (χ q))).input (z (χ q)))‖) atTop (𝓝 0) :=
  c.exists_subseq_inside_limit_preparedBoundedOn Dc branches cover (gaps.on (fun _ _ => True))
    (fun _ _ _ => trivial) reps hG growth coeffs hLc inV cert hmem ordinary sign j i z inside ready lead

theorem CoreConfiguration.insideLimitSequences_preparedBoundedOn (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {on : c.ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn c.request' c.O on)
    (past : ∀ i z, Lf ≤ familyLead c.A i z → on i z) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {Lw : ℕ} {V : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc Lw V)
    (hLc : wordBound c.request' ≤ Lw) (inV : room ⊆ V)
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {((wordBound c.request' : ℝ) + 1) * G + 1}) Lf Lc) :
    InsideLimitSequences c.request' c.O Lf :=
  insideLimitSequences_of_subseq common fun _ hmem ordinary sign j i z inside ready lead =>
    c.exists_subseq_inside_limit_preparedBoundedOn Dc branches cover gaps past reps hG growth coeffs hLc inV cert hmem ordinary
      sign j i z inside ready lead


theorem CoreConfiguration.insideLimitSequences_preparedBounded (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {Lw : ℕ} {V : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc Lw V)
    (hLc : wordBound c.request' ≤ Lw) (inV : room ⊆ V)
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {((wordBound c.request' : ℝ) + 1) * G + 1}) Lf Lc) :
    InsideLimitSequences c.request' c.O Lf :=
  c.insideLimitSequences_preparedBoundedOn Dc branches common cover (gaps.on (fun _ _ => True))
    (fun _ _ _ => trivial) reps hG growth coeffs hLc inV cert

#print axioms CoreConfiguration.insideBoundSequences_preparedBounded
#print axioms CoreConfiguration.insideFreeSequences_preparedBounded
#print axioms CoreConfiguration.insideLimitSequences_preparedBounded

end Hilbert16.CleanRoom
