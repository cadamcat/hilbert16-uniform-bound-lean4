import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedInputs
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveInsideWords
import Hilbert16.CleanRoom.Calculus.PositiveReadCases
import Hilbert16.CleanRoom.Calculus.PositiveReadFreeCases
import Hilbert16.CleanRoom.Calculus.PositiveReadSequence
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSideParts
import Hilbert16.CleanRoom.Calculus.PositiveSubseqJoint
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The bounds inside the contours from a joint source of placed leaves

Along a sequence of inside points of one side and band `j`, ready at the levels `q`, first a subsequence lies in the
member's fringe of the band before at every point or at none (`exists_subseq_cases`). Off that fringe (and at the first
band) the joint source can only read band `j`; on it, the growth exponents at both bands are fixed and the joint source
reads band `j` or the band before, carried over by the gap (`CoreConfiguration.exists_subseq_bounded_of_cases`). So a
joint source of placed leaves, with representatives and growth at usable target points and the gaps of the response,
gives the bounds inside the contours along sequences (`CoreConfiguration.insideBoundSequences_of_joint`).
Source: `03-separation.tex:1128–1209,1335–1354`; `04-calculus.tex:95–109,494–537,561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours Hilbert16.OwningSymbols
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- The representatives and the growth read by the decay at usable target points (named premise): along every
sequence of usable target points of one side and band ready at the levels `q`, the representatives of the derivative
raws and the growth of the symbol jets read at the band, at the scale of the band itself. -/
def BandReads (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm) (far : RateThreshold m) :
    Prop :=
  ∀ (sign : Bool) (b : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b ∧
      ForwardTarget c.A far (i q) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    BandRepresentatives c Dc sign b i z ∧ BandFiberGrowthAt c Dc sign b b i z

/-- The joint source of the bounds (named premise): along every sequence of inside points of one side and band `j`
ready at the levels `q`, for every ordinary word of the request and every pair of exponents, a subsequence and placed
terminal families at the zero leaf of the word and at the prefixed leaves, all at band `j` with the first exponent, or
all at the band before with the second, at points in the member's fringe of that band. -/
def JointBoundSource (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) (Lf : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint c.O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) →
    ∀ word ∈ c.request'.derivatives, OrdinaryDerivativeWord word → ∀ A A' : ℝ,
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((ZeroLeafPlaced c Dc word sign j (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') A sign j j (fun q => i (ψ q)) (fun q => z (ψ q))) ∨
      ∃ bnd : Fin m, bnd.val + 1 = j.val ∧
        (∀ q, z (ψ q) ∈ ((c.O.family.test (i (ψ q))).geometry.room sign bnd).fringe) ∧
        ZeroLeafPlaced c Dc word sign bnd (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') A' sign bnd bnd (fun q => i (ψ q)) (fun q => z (ψ q)))

/-- Along inside points ready at the levels `q`, the members' errors are eventually at most `1 / 10`, and the points
are eventually targets of every common threshold. -/
theorem CoreConfiguration.eventually_err_and_targets (c : CoreConfiguration D continuation room words)
    {far : RateThreshold m} {sign : Bool} {j : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) :
    (∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10) ∧
    ∀ far' : RateThreshold m, CommonFar c.A far' →
      ∀ᶠ q in atTop, ForwardTarget c.A far' (i q) (z q) := by
  refine ⟨?_, fun far' common => ?_⟩
  · filter_upwards [c.eventually_side_parts one_pos i (fun q => (z q).re) ready] with q hq
    exact (hq (((c.O.family.test (i q)).geometry).commonStart_lt_of_mem_room (inside q).1.1)).1
  · filter_upwards [eventually_ready_of_levels (P := fun q => (c.A.test (i q)).path) (u := fun q => (z q).re) ready
      far' common] with q hq
    exact ⟨(inside q).2.2.1.1, (inside q).2.2.1.2.1, hq⟩

/-- Along a sequence of inside points of one side and band, ready at the levels `q`, the word jets of the zero-prefix
raws of the response are eventually bounded along a subsequence, from a joint source of placed leaves. -/
theorem CoreConfiguration.exists_subseq_inside_bounded_joint (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reads : BandReads c Dc far) (source : JointBoundSource c Dc far Lf)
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
    obtain ⟨repsJ, growthJ⟩ := reads sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨(insideψ q).1, (insideψ q).2.2.1⟩) readyψ
    refine c.exists_subseq_bounded_of_band Dc branches cover hword (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => (insideψ q).1) (fun q => (insideψ q).2.2.1) errψ repsJ growthJ (fun A => ?_)
    obtain ⟨ψ, hψ, cases⟩ := source sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q)) insideψ readyψ leadψ word hmem
      ordinary A 0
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
    obtain ⟨repsJ, growthJ⟩ := reads sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨(insideψ q).1, (insideψ q).2.2.1⟩) readyψ
    obtain ⟨repsB, growthB⟩ := reads sign bnd (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q))
      (fun q => ⟨⟨(onFringe q).1, (onFringe q).2.2⟩, (insideψ q).2.2.1⟩) readyψ
    obtain ⟨ψ, hψ, M, hM⟩ := c.exists_subseq_bounded_of_cases Dc branches cover gaps hmem hj (fun q => i (ψ₀ q))
      (fun q => z (ψ₀ q)) (fun q => (insideψ q).1) onFringe (fun q => (insideψ q).2.2.1) targetsψ errψ repsJ
      growthJ repsB growthB (fun A A' => by
        obtain ⟨ψ, hψ, cases⟩ := source sign j (fun q => i (ψ₀ q)) (fun q => z (ψ₀ q)) insideψ readyψ leadψ word
          hmem ordinary A A'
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

/-- The bounds inside the contours along sequences, from a joint source of placed leaves with the representatives and
the growth at usable target points and the gaps of the response: a sequence with unbounded jets has a subsequence of
one class along which they grow beyond every bound, while a further subsequence stays bounded.
Source: `03-separation.tex:1335–1354,1409–1427`; `04-calculus.tex:52–54,561–571`. -/
theorem CoreConfiguration.insideBoundSequences_of_joint (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reads : BandReads c Dc far) (source : JointBoundSource c Dc far Lf) :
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
  obtain ⟨χ, hχ, M, bounded⟩ := c.exists_subseq_inside_bounded_joint Dc branches cover gaps reads source hword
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

#print axioms CoreConfiguration.eventually_err_and_targets
#print axioms CoreConfiguration.exists_subseq_inside_bounded_joint
#print axioms CoreConfiguration.insideBoundSequences_of_joint

end Hilbert16.CleanRoom
