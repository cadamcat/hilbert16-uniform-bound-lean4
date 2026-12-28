import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveGapTransfer
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveInsideWords
import Hilbert16.CleanRoom.Calculus.PositiveReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveReadCases
import Hilbert16.CleanRoom.Calculus.PositiveReadSequence
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSubseqJoint
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The bounds inside the contours with the growth exponent fixed by the words

The bounds inside the contours along sequences (`insideBoundSequences_of_joint`) with the growth of the symbol jets read
at an exponent `G` fixed before the sequences: the prefixed leaves are asked at the one exponent `(L + 1) G` with `L`
the bound of the words, at both bands of the two cases; the representatives are read as before.
Source: `03-separation.tex:149–156,1335–1354,1409–1427`; `04-calculus.tex:52–54,494–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours Hilbert16.OwningSymbols
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- The representatives read by the decay at usable target points (named premise, the first part of `BandReads`). -/
def BandRepReads (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm) (far : RateThreshold m) :
    Prop :=
  ∀ (sign : Bool) (b : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b ∧
      ForwardTarget c.A far (i q) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    BandRepresentatives c Dc sign b i z

/-- The growth of the symbol jets read by the decay at usable target points with the exponent `G`, at the scale of
the band read. -/
def BandGrowthWith (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) (G : ℝ) : Prop :=
  ∀ (sign : Bool) (b : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b ∧
      ForwardTarget c.A far (i q) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    BandFiberGrowthWith c Dc G sign b b i z

/-- The growth exponent fixed by the words gives the growth of a grown configuration whose words are within the bound. -/
theorem GrowthFixedByWords.growthWith {Dc : DerivativeChain C hm} {L : ℕ} {G : ℝ}
    (h : ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b)
      (c : CoreConfiguration D continuation room words) (far : RateThreshold m), wordBound c.request' ≤ L → c.Grown →
      ∀ (sign : Bool) (b : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
        (∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b ∧
          ForwardTarget c.A far (i q) (z q)) →
        (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
        BandFiberGrowthWith c Dc G sign b b i z)
    (c : CoreConfiguration D continuation room words) (far : RateThreshold m) (hL : wordBound c.request' ≤ L)
    (grown : c.Grown) :
    BandGrowthWith c Dc far G :=
  h room words c far hL grown

/-- The joint source of the bounds at one exponent of the prefixed leaves (`JointBoundSource` at `A = A'`). -/
def JointBoundSourceAt (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) (A : ℝ) (Lf : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint c.O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) →
    ∀ word ∈ c.request'.derivatives, OrdinaryDerivativeWord word →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((ZeroLeafPlaced c Dc word sign j (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') A sign j j (fun q => i (ψ q)) (fun q => z (ψ q))) ∨
      ∃ bnd : Fin m, bnd.val + 1 = j.val ∧
        (∀ q, z (ψ q) ∈ ((c.O.family.test (i (ψ q))).geometry.room sign bnd).fringe) ∧
        ZeroLeafPlaced c Dc word sign bnd (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') A sign bnd bnd (fun q => i (ψ q)) (fun q => z (ψ q)))

/-- Along usable target points of a band, with small errors eventually, representatives and the symbol jets growing at
the exponent `G`, a placed zero leaf and placed prefixed leaves at `(L + 1) G` bound the word jets of the zero-prefix raw
along a subsequence (`exists_subseq_bounded_of_band` with the exponent given). -/
theorem CoreConfiguration.exists_subseq_bounded_of_band_with (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word.length ≤ wordBound c.request') {sign : Bool}
    {b : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (reps : BandRepresentatives c Dc sign b i z) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandFiberGrowthWith c Dc G sign b b i z)
    (source : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ZeroLeafPlaced c Dc word sign b (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
      PrefixLeavesPlaced c Dc (wordBound c.request') (((wordBound c.request' : ℝ) + 1) * G) sign b b
        (fun q => i (ψ q)) (fun q => z (ψ q))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖((c.O.evaluation (i (ψ q))).raw sign ⟨b.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ M := by
  obtain ⟨ψ, hψ, zero, leaves⟩ := source
  exact ⟨ψ, hψ, c.bounded_along_of_placed Dc branches cover hword i z reps hG growth hψ (fun q => usable (ψ q))
    (fun q => target (ψ q)) (hψ.tendsto_atTop.eventually errO) zero leaves⟩

/-- The two cases on the fringe of the band before with the growth exponent given and one exponent of the prefixed
leaves at both bands (`exists_subseq_bounded_of_cases` with the exponent given). -/
theorem CoreConfiguration.exists_subseq_bounded_of_cases_withOn (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {on : c.ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn c.request' c.O on)
    {word : List (ComplexDerivativeSlot (n + k))} (hmem : word ∈ c.request'.derivatives) {sign : Bool}
    {bnd j : Fin m} (hj : bnd.val + 1 = j.val) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign j)
    (fringe : ∀ q, z q ∈ ((c.O.family.test (i q)).geometry.room sign bnd).fringe)
    (inside : ∀ q, on (i q) (z q))
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (targets : ∀ far' : RateThreshold m, CommonFar c.A far' →
      ∀ᶠ q in atTop, ForwardTarget c.A far' (i q) (z q))
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (repsJ : BandRepresentatives c Dc sign j i z) {G : ℝ} (hG : 0 ≤ G)
    (growthJ : BandFiberGrowthWith c Dc G sign j j i z)
    (repsB : BandRepresentatives c Dc sign bnd i z) (growthB : BandFiberGrowthWith c Dc G sign bnd bnd i z)
    (source : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((ZeroLeafPlaced c Dc word sign j (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') (((wordBound c.request' : ℝ) + 1) * G) sign j j
          (fun q => i (ψ q)) (fun q => z (ψ q))) ∨
      (ZeroLeafPlaced c Dc word sign bnd (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') (((wordBound c.request' : ℝ) + 1) * G) sign bnd bnd
          (fun q => i (ψ q)) (fun q => z (ψ q))))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖((c.O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ M := by
  have hword := length_le_wordBound hmem
  have usableB : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign bnd := fun q =>
    ⟨(fringe q).1, (fringe q).2.2⟩
  obtain ⟨ψ, hψ, cases⟩ := source
  refine ⟨ψ, hψ, ?_⟩
  rcases cases with ⟨zero, leaves⟩ | ⟨zero, leaves⟩
  · exact c.bounded_along_of_placed Dc branches cover hword i z repsJ hG growthJ hψ (fun q => usable (ψ q))
      (fun q => target (ψ q)) (hψ.tendsto_atTop.eventually errO) zero leaves
  · have hB := c.bounded_along_of_placed Dc branches cover hword i z repsB hG growthB hψ (fun q => usableB (ψ q))
      (fun q => target (ψ q)) (hψ.tendsto_atTop.eventually errO) zero leaves
    exact bounded_next_of_gapOn gaps hmem hj (fun q => i (ψ q)) (fun q => z (ψ q))
      (Filter.Eventually.of_forall fun q => fringe (ψ q)) (fun q => inside (ψ q))
      (fun far' common => hψ.tendsto_atTop.eventually (targets far' common)) hB


theorem CoreConfiguration.exists_subseq_bounded_of_cases_with (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O)
    {word : List (ComplexDerivativeSlot (n + k))} (hmem : word ∈ c.request'.derivatives) {sign : Bool}
    {bnd j : Fin m} (hj : bnd.val + 1 = j.val) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign j)
    (fringe : ∀ q, z q ∈ ((c.O.family.test (i q)).geometry.room sign bnd).fringe)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (targets : ∀ far' : RateThreshold m, CommonFar c.A far' →
      ∀ᶠ q in atTop, ForwardTarget c.A far' (i q) (z q))
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (repsJ : BandRepresentatives c Dc sign j i z) {G : ℝ} (hG : 0 ≤ G)
    (growthJ : BandFiberGrowthWith c Dc G sign j j i z)
    (repsB : BandRepresentatives c Dc sign bnd i z) (growthB : BandFiberGrowthWith c Dc G sign bnd bnd i z)
    (source : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((ZeroLeafPlaced c Dc word sign j (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') (((wordBound c.request' : ℝ) + 1) * G) sign j j
          (fun q => i (ψ q)) (fun q => z (ψ q))) ∨
      (ZeroLeafPlaced c Dc word sign bnd (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') (((wordBound c.request' : ℝ) + 1) * G) sign bnd bnd
          (fun q => i (ψ q)) (fun q => z (ψ q))))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖((c.O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ M :=
  c.exists_subseq_bounded_of_cases_withOn Dc branches cover (gaps.on (fun _ _ => True)) hmem hj i z usable fringe (fun _ => trivial) target targets errO repsJ hG growthJ repsB growthB source

/-- Along a sequence of inside points of one side and band, ready at the levels `q`, the word jets of the zero-prefix
raws of the response are eventually bounded along a subsequence, from the representatives, the growth at the exponent
`G` and the joint source at `(L + 1) G`. -/
theorem CoreConfiguration.exists_subseq_inside_bounded_joint_withOn (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {on : c.ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn c.request' c.O on)
    (past : ∀ i z, Lf ≤ familyLead c.A i z → on i z) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G)
    (source : JointBoundSourceAt c Dc far (((wordBound c.request' : ℝ) + 1) * G) Lf)
    {word : List (ComplexDerivativeSlot (n + k))} (hmem : word ∈ c.request'.derivatives)
    (ordinary : OrdinaryDerivativeWord word) (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖((c.O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ M := by
  have hword := length_le_wordBound hmem
  -- the same along every subsequence
  have sub : ∀ ψ₀ : ℕ → ℕ, StrictMono ψ₀ →
      (∀ q, InsidePoint c.O far (i (ψ₀ q), sign, j) (z (ψ₀ q))) ∧
      (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i (ψ₀ q))).path (z (ψ₀ q)).re) ∧
      (∀ q : ℕ, Lf ≤ familyLead c.A (i (ψ₀ q)) (z (ψ₀ q))) := fun ψ₀ hψ₀ =>
    ⟨fun q => inside (ψ₀ q), fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast hψ₀.id_le q) (ready (ψ₀ q)),
      fun q => lead (ψ₀ q)⟩
  -- reading band `j` alone along a subsequence whose points avoid the case of the band before
  have bandJ : ∀ ψ₀ : ℕ → ℕ, StrictMono ψ₀ →
      (∀ q (bnd : Fin m), bnd.val + 1 = j.val →
        z (ψ₀ q) ∉ ((c.O.family.test (i (ψ₀ q))).geometry.room sign bnd).fringe) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ, ∀ᶠ q in atTop,
        ‖((c.O.evaluation (i (ψ₀ (ψ q)))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ₀ (ψ q)))‖ ≤ M := by
    intro ψ₀ hψ₀ avoid
    obtain ⟨insideψ, readyψ, leadψ⟩ := sub ψ₀ hψ₀
    obtain ⟨errψ, -⟩ := c.eventually_err_and_targets (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q)) insideψ readyψ
    have repsJ := reps sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨(insideψ q).1, (insideψ q).2.2.1⟩) readyψ
    have growthJ := growth sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨(insideψ q).1, (insideψ q).2.2.1⟩) readyψ
    refine c.exists_subseq_bounded_of_band_with Dc branches cover hword (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => (insideψ q).1) (fun q => (insideψ q).2.2.1) errψ repsJ hG growthJ ?_
    obtain ⟨ψ, hψ, cases⟩ := source sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q)) insideψ readyψ leadψ word hmem
      ordinary
    refine ⟨ψ, hψ, ?_⟩
    rcases cases with h | ⟨bnd, hb, fr, -⟩
    · exact h
    · exact absurd (fr 0) (avoid (ψ 0) bnd hb)
  by_cases hj0 : j.val = 0
  · exact bandJ id strictMono_id (fun q bnd hb => absurd hb (by omega))
  set bnd : Fin m := ⟨j.val - 1, by omega⟩ with hbnd
  have hj : bnd.val + 1 = j.val := by simp only [hbnd]; omega
  have hbeq : ∀ bnd' : Fin m, bnd'.val + 1 = j.val → bnd' = bnd := fun bnd' h => Fin.ext (by simp only [hbnd]; omega)
  obtain ⟨ψ₀, hψ₀, split⟩ := exists_subseq_cases
    (fun q => z q ∈ ((c.O.family.test (i q)).geometry.room sign bnd).fringe)
  rcases split with onFringe | offFringe
  · obtain ⟨insideψ, readyψ, leadψ⟩ := sub ψ₀ hψ₀
    obtain ⟨errψ, targetsψ⟩ := c.eventually_err_and_targets (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q)) insideψ readyψ
    have repsJ := reps sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨(insideψ q).1, (insideψ q).2.2.1⟩) readyψ
    have growthJ := growth sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨(insideψ q).1, (insideψ q).2.2.1⟩) readyψ
    have repsB := reps sign bnd (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨⟨(onFringe q).1, (onFringe q).2.2⟩, (insideψ q).2.2.1⟩) readyψ
    have growthB := growth sign bnd (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨⟨(onFringe q).1, (onFringe q).2.2⟩, (insideψ q).2.2.1⟩) readyψ
    obtain ⟨ψ, hψ, M, hM⟩ := c.exists_subseq_bounded_of_cases_withOn Dc branches cover gaps hmem hj (fun q => i (ψ₀ q))
      (fun q => z (ψ₀ q)) (fun q => (insideψ q).1) onFringe (fun q => past (i (ψ₀ q)) (z (ψ₀ q)) (leadψ q)) (fun q => (insideψ q).2.2.1) targetsψ errψ repsJ hG
      growthJ repsB growthB (by
        obtain ⟨ψ, hψ, cases⟩ := source sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q)) insideψ readyψ leadψ word
          hmem ordinary
        refine ⟨ψ, hψ, ?_⟩
        rcases cases with h | ⟨bnd', hb', -, zero, leaves⟩
        · exact Or.inl h
        · obtain rfl := hbeq bnd' hb'
          exact Or.inr ⟨zero, leaves⟩)
    exact ⟨fun q => ψ₀ (ψ q), hψ₀.comp hψ, M, hM⟩
  · obtain ⟨ψ, hψ, M, hM⟩ := bandJ ψ₀ hψ₀ (fun q bnd' hb' => by
      obtain rfl := hbeq bnd' hb'
      exact offFringe q)
    exact ⟨fun q => ψ₀ (ψ q), hψ₀.comp hψ, M, hM⟩


theorem CoreConfiguration.exists_subseq_inside_bounded_joint_with (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G)
    (source : JointBoundSourceAt c Dc far (((wordBound c.request' : ℝ) + 1) * G) Lf)
    {word : List (ComplexDerivativeSlot (n + k))} (hmem : word ∈ c.request'.derivatives)
    (ordinary : OrdinaryDerivativeWord word) (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖((c.O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ M :=
  c.exists_subseq_inside_bounded_joint_withOn Dc branches cover (gaps.on (fun _ _ => True)) (fun _ _ _ => trivial) reps hG growth source hmem ordinary sign j i z inside ready lead

/-- The bounds inside the contours along sequences, from the representatives, the growth at an exponent `G` and the joint
source of placed leaves at `(L + 1) G`, with the gaps of the response.
Source: `03-separation.tex:1335–1354,1409–1427`; `04-calculus.tex:52–54,561–571`. -/
theorem CoreConfiguration.insideBoundSequences_of_subseq (c : CoreConfiguration D continuation room words) {far : RateThreshold m} (common : CommonFar c.A far)
    (subseq : ∀ word ∈ c.request'.derivatives, OrdinaryDerivativeWord word →
      ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
        (∀ q, InsidePoint c.O far (i q, sign, j) (z q)) →
        (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
        (∀ q, Lf ≤ familyLead c.A (i q) (z q)) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ, ∀ᶠ q in atTop,
          ‖((c.O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ M) :
    InsideBoundSequences c.request' c.O Lf := by
  refine ⟨far, common, fun word hword ordinary x z inside ready lead => ?_⟩
  by_contra hbound
  push Not at hbound
  have hfreq : ∀ r : ℕ, ∃ᶠ q in atTop,
      (r : ℝ) < ‖((c.O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q)‖ :=
    fun r => hbound r
  obtain ⟨φ, hφ, big⟩ := Filter.extraction_forall_of_frequently hfreq
  obtain ⟨cl, hcl⟩ := exists_frequently_class (fun q => (x (φ q)).2)
  obtain ⟨ψ₀, hψ₀, hcls⟩ := Filter.extraction_of_frequently_atTop hcl
  have hx : ∀ q, x (φ (ψ₀ q)) = ((x (φ (ψ₀ q))).1, cl.1, cl.2) := fun q => Prod.ext rfl (hcls q)
  have insideC : ∀ q, InsidePoint c.O far ((x (φ (ψ₀ q))).1, cl.1, cl.2) (z (φ (ψ₀ q))) := fun q => by
    rw [← hx q]
    exact inside _
  have readyC : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (x (φ (ψ₀ q))).1).path (z (φ (ψ₀ q))).re :=
    fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (hφ.comp hψ₀).id_le q) (ready _)
  have leadC : ∀ q : ℕ, Lf ≤ familyLead c.A (x (φ (ψ₀ q))).1 (z (φ (ψ₀ q))) :=
    fun q => lead _
  obtain ⟨χ, hχ, M, bounded⟩ := subseq word hword
    ordinary cl.1 cl.2 (fun q => (x (φ (ψ₀ q))).1) (fun q => z (φ (ψ₀ q))) insideC readyC leadC
  have grow : ∀ᶠ q : ℕ in atTop, M < (q : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨q, hb, hgrow⟩ := (bounded.and grow).exists
  have hbig := big (ψ₀ (χ q))
  have hle : (q : ℝ) ≤ (ψ₀ (χ q) : ℝ) := by exact_mod_cast (hψ₀.comp hχ).id_le q
  have key : ∀ (y : c.ι × Bool × Fin m) (w : ℂ), y.2 = cl →
      ‖((c.O.evaluation y.1).raw y.2.1 ⟨y.2.2.castSucc, 0⟩).jet word w‖ =
        ‖((c.O.evaluation y.1).raw cl.1 ⟨cl.2.castSucc, 0⟩).jet word w‖ := by
    rintro ⟨y₁, y₂⟩ w rfl
    rfl
  have heq := key (x (φ (ψ₀ (χ q)))) (z (φ (ψ₀ (χ q)))) (hcls (χ q))
  rw [heq] at hbig
  linarith


/-- Use the placed joint leaves along each fixed band of the sequence. -/
theorem CoreConfiguration.insideBoundSequences_of_joint_withOn (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {on : c.ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn c.request' c.O on)
    (past : ∀ i z, Lf ≤ familyLead c.A i z → on i z) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G)
    (source : JointBoundSourceAt c Dc far (((wordBound c.request' : ℝ) + 1) * G) Lf) :
    InsideBoundSequences c.request' c.O Lf :=
  c.insideBoundSequences_of_subseq common (fun _ hword => c.exists_subseq_inside_bounded_joint_withOn Dc branches cover gaps past reps hG growth source hword)


theorem CoreConfiguration.insideBoundSequences_of_joint_with (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G)
    (source : JointBoundSourceAt c Dc far (((wordBound c.request' : ℝ) + 1) * G) Lf) :
    InsideBoundSequences c.request' c.O Lf :=
  c.insideBoundSequences_of_joint_withOn Dc branches common cover (gaps.on (fun _ _ => True)) (fun _ _ _ => trivial) reps hG growth source

#print axioms BandRepReads
#print axioms BandGrowthWith
#print axioms JointBoundSourceAt
#print axioms CoreConfiguration.exists_subseq_bounded_of_band_with
#print axioms CoreConfiguration.exists_subseq_bounded_of_cases_with
#print axioms CoreConfiguration.exists_subseq_inside_bounded_joint_with
#print axioms CoreConfiguration.insideBoundSequences_of_joint_with

end Hilbert16.CleanRoom
