import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveGapTransfer
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveReadCases
import Hilbert16.CleanRoom.Calculus.PositiveReadFixed
import Hilbert16.CleanRoom.Calculus.PositiveReadFree
import Hilbert16.CleanRoom.Calculus.PositiveReadFreeAssembly
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSubseqJoint
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The decay after a free derivative with the growth exponent fixed by the words

The decay after a free derivative inside the contours along sequences (`insideFreeSequences_of_joint`) with the growth
of the symbol jets read at an exponent `G` fixed before the sequences: the leaf of the free index has one exponent
`a > 0` at its node, and the prefixed leaves of the band read are asked at the one exponent `a + (L + 1) G` with `L` the
bound of the words, at both bands of the two cases; the representatives are read as before.
Source: `03-separation.tex:149–156,1409–1427`; `04-calculus.tex:494–537,575–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours Hilbert16.OwningSymbols
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- The joint source of the decay after a free derivative at one exponent `A` of the prefixed leaves, with the leaf of
exponent `a` at the node of the free index (`JointFreeSource` at `A = A'`). -/
def JointFreeSourceAt (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) (a A : ℝ) (Lf : ℝ) : Prop :=
  ∀ word ∈ c.request'.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, j ≤ F.freeNode l ∧ InsidePoint c.O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((FreeLeafPlaced c Dc word (F.freeNode l) a sign j (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') A sign j j (fun q => i (ψ q)) (fun q => z (ψ q))) ∨
      ∃ bnd : Fin m, bnd.val + 1 = j.val ∧
        (∀ q, z (ψ q) ∈ ((c.O.family.test (i (ψ q))).geometry.room sign bnd).fringe) ∧
        FreeLeafPlaced c Dc word (F.freeNode l) a sign bnd (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') A sign bnd bnd (fun q => i (ψ q)) (fun q => z (ψ q)))

/-- The two cases on the fringe of the band before with the growth exponent given and one exponent `a + (L + 1) G` of
the prefixed leaves at both bands (`exists_subseq_freeDecay_of_cases` with the exponent given). -/
theorem CoreConfiguration.exists_subseq_freeDecay_of_cases_withOn (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {on : c.ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn c.request' c.O on)
    {word : List (ComplexDerivativeSlot (n + k))} (hmem : word ∈ c.request'.derivatives) {sign : Bool}
    {bnd j node : Fin m} (hj : bnd.val + 1 = j.val) (hjn : j ≤ node) {a : ℝ} (ha : 0 < a) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign j)
    (fringe : ∀ q, z q ∈ ((c.O.family.test (i q)).geometry.room sign bnd).fringe)
    (inside : ∀ q, on (i q) (z q))
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (targets : ∀ far' : RateThreshold m, CommonFar c.A far' →
      ∀ᶠ q in atTop, ForwardTarget c.A far' (i q) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (repsJ : BandRepresentatives c Dc sign j i z) {G : ℝ} (hG : 0 ≤ G)
    (growthJ : BandFiberGrowthWith c Dc G sign j j i z)
    (repsB : BandRepresentatives c Dc sign bnd i z) (growthB : BandFiberGrowthWith c Dc G sign bnd bnd i z)
    (source : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((FreeLeafPlaced c Dc word node a sign j (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') (a + ((wordBound c.request' : ℝ) + 1) * G) sign j j
          (fun q => i (ψ q)) (fun q => z (ψ q))) ∨
      (FreeLeafPlaced c Dc word node a sign bnd (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') (a + ((wordBound c.request' : ℝ) + 1) * G) sign bnd bnd
          (fun q => i (ψ q)) (fun q => z (ψ q))))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (weight η : ℝ), 0 < η → ∀ᶠ q in atTop,
      Real.exp (weight * (c.O.family.test (i (ψ q))).path.referenceLog node (z (ψ q)).re) *
        ‖((c.O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ η := by
  have hword := length_le_wordBound hmem
  have hbj : bnd ≤ j := Fin.le_def.mpr (by omega)
  have hbn : bnd ≤ node := hbj.trans hjn
  have usableB : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign bnd := fun q =>
    ⟨(fringe q).1, (fringe q).2.2⟩
  obtain ⟨ψ, hψ, cases⟩ := source
  have readyψ : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i (ψ q))).path (z (ψ q)).re := fun q =>
    rateGapLevelThreshold_ready_mono (by exact_mod_cast hψ.id_le q) (ready (ψ q))
  refine ⟨ψ, hψ, fun weight η hη => ?_⟩
  rcases cases with ⟨free, leaves⟩ | ⟨free, leaves⟩
  · have hK := c.freeBound_along_of_placed Dc branches cover hword hjn i z repsJ hG growthJ hψ
      (fun q => usable (ψ q)) (fun q => target (ψ q)) (hψ.tendsto_atTop.eventually errO) free leaves
    exact c.weightedDecay_of_two hjn ha (fun q => i (ψ q)) (fun q => z (ψ q)) (fun q => (usable (ψ q)).1) readyψ
      _ hK weight hη
  · have hK := c.freeBound_along_of_placed Dc branches cover hword hbn i z repsB hG growthB hψ
      (fun q => usableB (ψ q)) (fun q => target (ψ q)) (hψ.tendsto_atTop.eventually errO) free leaves
    have decB : ∀ η' : ℝ, 0 < η' → ∀ᶠ q in atTop,
        Real.exp (weight * (c.O.family.test (i (ψ q))).path.referenceLog node (z (ψ q)).re) *
          ‖((c.O.evaluation (i (ψ q))).raw sign ⟨bnd.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ η' := fun η' hη' =>
      c.weightedDecay_of_two hbn ha (fun q => i (ψ q)) (fun q => z (ψ q)) (fun q => (usableB (ψ q)).1) readyψ
        _ hK weight hη'
    exact freeDecay_next_of_gapOn gaps hmem hj hjn weight (fun q => i (ψ q)) (fun q => z (ψ q))
      (fun q => fringe (ψ q)) (fun q => inside (ψ q)) (fun far' common => hψ.tendsto_atTop.eventually (targets far' common)) readyψ decB η hη


theorem CoreConfiguration.exists_subseq_freeDecay_of_cases_with (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O)
    {word : List (ComplexDerivativeSlot (n + k))} (hmem : word ∈ c.request'.derivatives) {sign : Bool}
    {bnd j node : Fin m} (hj : bnd.val + 1 = j.val) (hjn : j ≤ node) {a : ℝ} (ha : 0 < a) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign j)
    (fringe : ∀ q, z q ∈ ((c.O.family.test (i q)).geometry.room sign bnd).fringe)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (targets : ∀ far' : RateThreshold m, CommonFar c.A far' →
      ∀ᶠ q in atTop, ForwardTarget c.A far' (i q) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (repsJ : BandRepresentatives c Dc sign j i z) {G : ℝ} (hG : 0 ≤ G)
    (growthJ : BandFiberGrowthWith c Dc G sign j j i z)
    (repsB : BandRepresentatives c Dc sign bnd i z) (growthB : BandFiberGrowthWith c Dc G sign bnd bnd i z)
    (source : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((FreeLeafPlaced c Dc word node a sign j (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') (a + ((wordBound c.request' : ℝ) + 1) * G) sign j j
          (fun q => i (ψ q)) (fun q => z (ψ q))) ∨
      (FreeLeafPlaced c Dc word node a sign bnd (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') (a + ((wordBound c.request' : ℝ) + 1) * G) sign bnd bnd
          (fun q => i (ψ q)) (fun q => z (ψ q))))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (weight η : ℝ), 0 < η → ∀ᶠ q in atTop,
      Real.exp (weight * (c.O.family.test (i (ψ q))).path.referenceLog node (z (ψ q)).re) *
        ‖((c.O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ η :=
  c.exists_subseq_freeDecay_of_cases_withOn Dc branches cover (gaps.on (fun _ _ => True)) hmem hj hjn ha i z usable fringe (fun _ => trivial) target targets ready errO repsJ hG growthJ repsB growthB source

/-- Along a sequence of inside points of one side and a band at or before the node of the earliest free index of a
word, ready at the levels `q`, along one subsequence the word jets of the zero-prefix raws of the response beat every
weight `exp (w f_node)`, from the representatives, the growth at an exponent `G` and a joint source of placed leaves at
one exponent `a + (L + 1) G`. -/
theorem CoreConfiguration.exists_subseq_inside_free_joint_withOn (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {on : c.ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn c.request' c.O on)
    (past : ∀ i z, Lf ≤ familyLead c.A i z → on i z) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {a : ℝ}
    (source : JointFreeSourceAt c Dc far a (a + ((wordBound c.request' : ℝ) + 1) * G) Lf) (ha : 0 < a)
    {word : List (ComplexDerivativeSlot (n + k))} (hmem : word ∈ c.request'.derivatives) {l : Fin k}
    (earliest : EarliestFreeDerivative (F := F) word l) (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, j ≤ F.freeNode l ∧ InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (weight η : ℝ), 0 < η → ∀ᶠ q in atTop,
      Real.exp (weight * (c.O.family.test (i (ψ q))).path.referenceLog (F.freeNode l) (z (ψ q)).re) *
        ‖((c.O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ η := by
  have hword := length_le_wordBound hmem
  have hjn : j ≤ F.freeNode l := (inside 0).1
  have sub : ∀ ψ₀ : ℕ → ℕ, StrictMono ψ₀ →
      (∀ q, j ≤ F.freeNode l ∧ InsidePoint c.O far (i (ψ₀ q), sign, j) (z (ψ₀ q))) ∧
      (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i (ψ₀ q))).path (z (ψ₀ q)).re) ∧
      (∀ q : ℕ, Lf ≤ familyLead c.A (i (ψ₀ q)) (z (ψ₀ q))) := fun ψ₀ hψ₀ =>
    ⟨fun q => inside (ψ₀ q), fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast hψ₀.id_le q) (ready (ψ₀ q)),
      fun q => lead (ψ₀ q)⟩
  have bandJ : ∀ ψ₀ : ℕ → ℕ, StrictMono ψ₀ →
      (∀ q (bnd : Fin m), bnd.val + 1 = j.val →
        z (ψ₀ q) ∉ ((c.O.family.test (i (ψ₀ q))).geometry.room sign bnd).fringe) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (weight η : ℝ), 0 < η → ∀ᶠ q in atTop,
        Real.exp (weight * (c.O.family.test (i (ψ₀ (ψ q)))).path.referenceLog (F.freeNode l) (z (ψ₀ (ψ q))).re) *
          ‖((c.O.evaluation (i (ψ₀ (ψ q)))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ₀ (ψ q)))‖ ≤ η := by
    intro ψ₀ hψ₀ avoid
    obtain ⟨insideψ, readyψ, leadψ⟩ := sub ψ₀ hψ₀
    obtain ⟨errψ, -⟩ := c.eventually_err_and_targets (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => (insideψ q).2) readyψ
    have repsJ := reps sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨(insideψ q).2.1, (insideψ q).2.2.2.1⟩) readyψ
    have growthJ := growth sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨(insideψ q).2.1, (insideψ q).2.2.2.1⟩) readyψ
    obtain ⟨ψ, hψ, cases⟩ := source word hmem l earliest sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q)) insideψ
      readyψ leadψ
    rcases cases with ⟨free, leaves⟩ | ⟨bnd, hb, fr, -⟩
    · have readyψψ : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i (ψ₀ (ψ q)))).path (z (ψ₀ (ψ q))).re :=
        fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast hψ.id_le q) (readyψ (ψ q))
      have hK := c.freeBound_along_of_placed Dc branches cover hword hjn (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
        repsJ hG growthJ hψ (fun q => (insideψ (ψ q)).2.1) (fun q => (insideψ (ψ q)).2.2.2.1)
        (hψ.tendsto_atTop.eventually errψ) free leaves
      exact ⟨ψ, hψ, fun weight η hη => c.weightedDecay_of_two hjn ha (fun q => i (ψ₀ (ψ q)))
        (fun q => z (ψ₀ (ψ q))) (fun q => (insideψ (ψ q)).2.1.1) readyψψ _ hK weight hη⟩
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
    obtain ⟨errψ, targetsψ⟩ := c.eventually_err_and_targets (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => (insideψ q).2) readyψ
    have repsJ := reps sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨(insideψ q).2.1, (insideψ q).2.2.2.1⟩) readyψ
    have growthJ := growth sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨(insideψ q).2.1, (insideψ q).2.2.2.1⟩) readyψ
    have repsB := reps sign bnd (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨⟨(onFringe q).1, (onFringe q).2.2⟩, (insideψ q).2.2.2.1⟩) readyψ
    have growthB := growth sign bnd (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨⟨(onFringe q).1, (onFringe q).2.2⟩, (insideψ q).2.2.2.1⟩) readyψ
    have hbn : bnd ≤ F.freeNode l := (Fin.le_def.mpr (by omega)).trans hjn
    obtain ⟨ψ, hψ, small⟩ := c.exists_subseq_freeDecay_of_cases_withOn Dc branches cover gaps hmem hj hjn ha
      (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q)) (fun q => (insideψ q).2.1) onFringe (fun q => past (i (ψ₀ q)) (z (ψ₀ q)) (leadψ q)) (fun q => (insideψ q).2.2.2.1)
      targetsψ readyψ errψ repsJ hG growthJ repsB growthB (by
        obtain ⟨ψ, hψ, cases⟩ := source word hmem l earliest sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
          insideψ readyψ leadψ
        refine ⟨ψ, hψ, ?_⟩
        rcases cases with h | ⟨bnd', hb', -, free, leaves⟩
        · exact Or.inl h
        · obtain rfl := hbeq bnd' hb'
          exact Or.inr ⟨free, leaves⟩)
    exact ⟨fun q => ψ₀ (ψ q), hψ₀.comp hψ, small⟩
  · obtain ⟨ψ, hψ, small⟩ := bandJ ψ₀ hψ₀ (fun q bnd' hb' => by
      obtain rfl := hbeq bnd' hb'
      exact offFringe q)
    exact ⟨fun q => ψ₀ (ψ q), hψ₀.comp hψ, small⟩


theorem CoreConfiguration.exists_subseq_inside_free_joint_with (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {a : ℝ}
    (source : JointFreeSourceAt c Dc far a (a + ((wordBound c.request' : ℝ) + 1) * G) Lf) (ha : 0 < a)
    {word : List (ComplexDerivativeSlot (n + k))} (hmem : word ∈ c.request'.derivatives) {l : Fin k}
    (earliest : EarliestFreeDerivative (F := F) word l) (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, j ≤ F.freeNode l ∧ InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (weight η : ℝ), 0 < η → ∀ᶠ q in atTop,
      Real.exp (weight * (c.O.family.test (i (ψ q))).path.referenceLog (F.freeNode l) (z (ψ q)).re) *
        ‖((c.O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ η :=
  c.exists_subseq_inside_free_joint_withOn Dc branches cover (gaps.on (fun _ _ => True)) (fun _ _ _ => trivial) reps hG growth source ha hmem earliest sign j i z inside ready lead

/-- The decay after a free derivative inside the contours along sequences, from a joint source of placed leaves with
the representatives, the growth at an exponent `G` at usable target points and the gaps of the response.
Source: `04-calculus.tex:577–605`. -/
theorem CoreConfiguration.insideFreeSequences_of_subseq (c : CoreConfiguration D continuation room words) {far : RateThreshold m} (common : CommonFar c.A far)
    (subseq : ∀ word ∈ c.request'.derivatives, ∀ l, EarliestFreeDerivative (F := F) word l →
      ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
        (∀ q, j ≤ F.freeNode l ∧ InsidePoint c.O far (i q, sign, j) (z q)) →
        (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
        (∀ q, Lf ≤ familyLead c.A (i q) (z q)) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (weight η : ℝ), 0 < η → ∀ᶠ q in atTop,
          Real.exp (weight * (c.O.family.test (i (ψ q))).path.referenceLog (F.freeNode l) (z (ψ q)).re) *
            ‖((c.O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ η) :
    InsideFreeSequences c.request' c.O Lf := by
  refine ⟨far, common, fun word hword l earliest weight η hη x z inside ready lead => ?_⟩
  have hall : ∀ cl : Bool × Fin m, ∀ᶠ q in atTop, (x q).2 = cl →
      Real.exp (weight * (c.O.family.test (x q).1).path.referenceLog (F.freeNode l) (z q).re) *
        ‖((c.O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q)‖ ≤ η := by
    intro cl
    have key : ∀ (y : c.ι × Bool × Fin m) (w : ℂ), y.2 = cl →
        Real.exp (weight * (c.O.family.test y.1).path.referenceLog (F.freeNode l) w.re) *
          ‖((c.O.evaluation y.1).raw cl.1 ⟨cl.2.castSucc, 0⟩).jet word w‖ ≤ η →
        Real.exp (weight * (c.O.family.test y.1).path.referenceLog (F.freeNode l) w.re) *
          ‖((c.O.evaluation y.1).raw y.2.1 ⟨y.2.2.castSucc, 0⟩).jet word w‖ ≤ η := by
      rintro ⟨y₁, y₂⟩ w rfl h
      exact h
    refine eventually_of_further_subsequence (fun q => (x q).2 = cl →
      Real.exp (weight * (c.O.family.test (x q).1).path.referenceLog (F.freeNode l) (z q).re) *
        ‖((c.O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q)‖ ≤ η) (fun φ hφ => ?_)
    by_cases hfreq : ∃ᶠ q in atTop, (x (φ q)).2 = cl
    · obtain ⟨ψ₀, hψ₀, hc⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hx : ∀ q, x (φ (ψ₀ q)) = ((x (φ (ψ₀ q))).1, cl.1, cl.2) := fun q => Prod.ext rfl (hc q)
      have insideC : ∀ q, cl.2 ≤ F.freeNode l ∧
          InsidePoint c.O far ((x (φ (ψ₀ q))).1, cl.1, cl.2) (z (φ (ψ₀ q))) := fun q => by
        have h := inside (φ (ψ₀ q))
        rw [hx q] at h
        exact h
      have readyC : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (x (φ (ψ₀ q))).1).path (z (φ (ψ₀ q))).re :=
        fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (hφ.comp hψ₀).id_le q) (ready _)
      have leadC : ∀ q : ℕ, Lf ≤ familyLead c.A (x (φ (ψ₀ q))).1 (z (φ (ψ₀ q))) :=
        fun q => lead _
      obtain ⟨χ, hχ, small⟩ := subseq word hword l earliest
        cl.1 cl.2 (fun q => (x (φ (ψ₀ q))).1) (fun q => z (φ (ψ₀ q))) insideC readyC leadC
      refine ⟨ψ₀ ∘ χ, hψ₀.comp hχ, ?_⟩
      filter_upwards [small weight η hη] with q hq
      intro hcls
      exact key _ _ hcls hq
    · refine ⟨id, strictMono_id, ?_⟩
      rw [Filter.not_frequently] at hfreq
      filter_upwards [hfreq] with q hq h
      exact absurd h hq
  filter_upwards [Filter.eventually_all.2 hall] with q hq
  exact hq _ rfl


/-- Use the placed joint leaves along each fixed band of the sequence. -/
theorem CoreConfiguration.insideFreeSequences_of_joint_withOn (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {on : c.ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn c.request' c.O on)
    (past : ∀ i z, Lf ≤ familyLead c.A i z → on i z) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {a : ℝ}
    (source : JointFreeSourceAt c Dc far a (a + ((wordBound c.request' : ℝ) + 1) * G) Lf) (ha : 0 < a) :
    InsideFreeSequences c.request' c.O Lf :=
  c.insideFreeSequences_of_subseq common (fun _ hword _ => c.exists_subseq_inside_free_joint_withOn Dc branches cover gaps past reps hG growth source ha hword)


theorem CoreConfiguration.insideFreeSequences_of_joint_with (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {a : ℝ}
    (source : JointFreeSourceAt c Dc far a (a + ((wordBound c.request' : ℝ) + 1) * G) Lf) (ha : 0 < a) :
    InsideFreeSequences c.request' c.O Lf :=
  c.insideFreeSequences_of_joint_withOn Dc branches common cover (gaps.on (fun _ _ => True)) (fun _ _ _ => trivial) reps hG growth source ha

#print axioms JointFreeSourceAt
#print axioms CoreConfiguration.exists_subseq_freeDecay_of_cases_with
#print axioms CoreConfiguration.exists_subseq_inside_free_joint_with
#print axioms CoreConfiguration.insideFreeSequences_of_joint_with

end Hilbert16.CleanRoom
