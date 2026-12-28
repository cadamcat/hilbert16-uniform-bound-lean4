import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.SectionBounds
import Hilbert16.CleanRoom.SectionDifferentiated
import Hilbert16.CleanRoom.SectionEvaluations
import Hilbert16.CleanRoom.SectionRequests
import Hilbert16.CleanRoom.SectionRuleBounds
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPlan
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionTest
import Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplay.Blocks
/-! # Joint estimates and replies on the zero section

A list request restricts to the zero section member by member. The joint estimates of the old
members along a pushed family restrict to joint estimates of the restricted members along the
family itself: the differentiated bounds of each member restrict, the threshold, the join weight and
the safe columns are kept, every restricted source is an old source, and the losses at it are the
old losses of the embedded words. The reply of an answered request restricts with the seeds pushed,
the truncations pulled back, the good inputs read on the section and the growth constants of the
thickened requests.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–134,407–429,1077–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryProducers Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-! ### Single evaluations -/

section Single

variable {C : PacketCore Tag F (n + 1) 0} {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
  {reqs : List (Set (ComplexSpace n))} {T : PacketTest F n (0 : Space n) (sectionRequest W reqs)}

/-- A safe column of the pushed test is safe for the restricted evaluation. -/
theorem sectionSafeColumn {E : PacketEvaluation C (sectionTest T)} {H : RateThreshold m} {K u : ℝ}
    (safe : SafeColumn E H K u) : SafeColumn (sectionEvaluation E) H K u :=
  ⟨fun sign j α word hw z hz hre hready hdem => safe.growth sign j α _ (embed_mem hw) z hz hre hready hdem,
    fun sign j hj α hexc word hw z hz hz' hready hdem hwin =>
      safe.entering sign j hj α hexc _ (embed_mem hw) z hz hz' hready hdem hwin,
    fun sign j α l hl word hw z hz hre hready hdem =>
      safe.background_growth sign j α l hl _ (embed_mem hw) z hz hre hready hdem,
    fun sign j hj α l hl hexc word hw z hz hz' hready hdem hwin =>
      safe.background_entering sign j hj α l hl hexc _ (embed_mem hw) z hz hz' hready hdem hwin⟩

/-- Column growth of the pushed test restricts. -/
theorem sectionColumnGrowth {E : PacketEvaluation C (sectionTest T)} {K : ℝ} {z : ℂ}
    (h : ColumnGrowth W E K z) : ColumnGrowth (sectionRequest W reqs) (sectionEvaluation E) K z where
  raw sign j α word hw here demand inside := h.raw sign j α _ (embed_mem hw) here demand inside
  background sign j α l asked word hw here demand inside :=
    h.background sign j α l asked _ (embed_mem hw) here demand inside

/-- The real source path of a pushed test is the section of the real source path of the test. -/
theorem packetRealSourcePath_section (u : ℝ) :
    packetRealSourcePath (sectionTest T) u = sectionInputMap (packetRealSourcePath T u) := by
  rw [sectionInputMap_apply]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [packetRealSourcePath, sectionTest, PacketTest.unrequire, sectionPacketTest, thickenOrdinaryTest, sectionInputPoint, ordinaryZeroSection]
    · simp [packetRealSourcePath, sectionTest, PacketTest.unrequire, sectionPacketTest, thickenOrdinaryTest, sectionInputPoint, ordinaryZeroSection,
        sourceBlock]
  · simp [packetRealSourcePath, sectionTest, PacketTest.unrequire, sectionPacketTest, sectionInputPoint, unknownBlock]

end Single

/-! ### Families at the items of a member -/

section Items

variable {Q : PacketRequest m (n + 1) k (0 : Space (n + 1))} {ι : Type}

/-- A family of the restricted controls at the restricted items of an old member, with given named requirements. -/
abbrev itemsFamily (A : ControlledPacketTests F (0 : Space n) (pullbackPacketRequest Q) ι)
    (S : PacketRequest m (n + 1) k (0 : Space (n + 1))) (r : List (Set (ComplexSpace n))) :
    ControlledPacketTests F (0 : Space n) (sectionRequest (Q.withItems S) r) ι :=
  A.withItems (sectionRequest S r)

theorem push_withItems (A : ControlledPacketTests F (0 : Space n) (pullbackPacketRequest Q) ι)
    (S : PacketRequest m (n + 1) k (0 : Space (n + 1))) (r : List (Set (ComplexSpace n))) :
    (pushControlledTests A).withItems S = pushFamily (itemsFamily A S r) := rfl

end Items

/-! ### Requests of a list and their cuts -/

/-- A list request restricted to the zero section. -/
def sectionListRequest {v : ℕ} (W : ListRequest m (n + 1) k v (0 : Space (n + 1)))
    (reqs : Fin v → List (Set (ComplexSpace n))) : ListRequest m n k v (0 : Space n) :=
  ⟨pullbackPacketRequest W.controls, fun e => sectionRequest (W.items e) (reqs e)⟩

theorem sectionListRequest_member {v : ℕ} (W : ListRequest m (n + 1) k v (0 : Space (n + 1)))
    (reqs : Fin v → List (Set (ComplexSpace n))) (e : Fin v) :
    (sectionListRequest W reqs).member e = sectionRequest (W.member e) (reqs e) := rfl

/-- Working cuts restrict with their truncations pulled back. -/
def sectionCuts {K : PacketCore Tag F (n + 1) 0} {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {r : List (Set (ComplexSpace n))} (cuts : WorkingCuts K W) : WorkingCuts (sectionCore K) (sectionRequest W r) where
  truncation t ht := pullbackPrefixTruncation (cuts.truncation t ht)
  truncation_terms t ht := cuts.truncation_terms t ht
  child_use t ht a ha := cuts.child_use t ht a ha
  backgroundTruncation l sign j t ht matchAt := pullbackPrefixTruncation (cuts.backgroundTruncation l sign j t ht matchAt)
  backgroundTruncation_terms l sign j t ht matchAt := cuts.backgroundTruncation_terms l sign j t ht matchAt
  background_child_use l sign j t ht matchAt a ha := cuts.background_child_use l sign j t ht matchAt a ha

/-- The old request of the growth of a restricted request below a member: the thickened demands, with the
controls and the room of the member. -/
def growthRequest (Q' : PacketRequest m n k (0 : Space n)) (W : PacketRequest m (n + 1) k (0 : Space (n + 1))) :
    PacketRequest m (n + 1) k (0 : Space (n + 1)) :=
  { thickenPacketRequest Q' with
    minimumSideWeight := W.minimumSideWeight
    minimumSideWeight_positive := W.minimumSideWeight_positive
    maximumJoinEpsilon := W.maximumJoinEpsilon
    maximumJoinEpsilon_positive := W.maximumJoinEpsilon_positive
    jetOrder := W.jetOrder
    taylorOrder := W.taylorOrder
    backstep := W.backstep
    backstep_positive := W.backstep_positive
    ordinary := W.ordinary
    ordinaryDomainRequirements := [] }

theorem growthRequest_refines {Q' : PacketRequest m n k (0 : Space n)} {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {r : List (Set (ComplexSpace n))} (h : Q'.Refines (sectionRequest W r)) : (growthRequest Q' W).Refines W := by
  obtain ⟨hlabels, hjoins, hwords, huses, -, -, htrans, hnorm, -, -, -, -, -, -⟩ := h
  refine ⟨hlabels, hjoins, ?_, huses, le_rfl, fun _ => le_rfl, htrans, hnorm, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl, fun U hU => absurd hU (List.not_mem_nil)⟩
  intro w hw
  obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
  exact embed_mem (hwords hw')

theorem growthRequest_shape (Q' : PacketRequest m n k (0 : Space n)) (W : PacketRequest m (n + 1) k (0 : Space (n + 1))) :
    (growthRequest Q' W).SameGrowthShape (thickenPacketRequest Q') :=
  ⟨rfl, rfl, rfl, rfl⟩

section Growth

variable {C : PacketCore Tag F (n + 1) 0} {Q : PacketRequest m (n + 1) k (0 : Space (n + 1))} {ι : Type}
  {qr : List (Set (ComplexSpace n))} {A : ControlledPacketTests F (0 : Space n) (sectionRequest Q qr) ι}
  {E : ∀ i, PacketEvaluation C ((pushFamily A).test i)}

/-- Label growth of the old request of a restricted request restricts to the restricted request. -/
theorem sectionLabelGrowth {Q' : PacketRequest m n k (0 : Space n)} {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {K : ℝ} (h : PacketLabelGrowth (pushFamily A) E (growthRequest Q' W) K) :
    PacketLabelGrowth A (sectionEvaluations A E) Q' K := by
  obtain ⟨H, hH, P⟩ := h
  have emb : ∀ {word}, word ∈ Q'.derivatives →
      word.map (embedZeroSectionSlot n k) ∈ (growthRequest Q' W).derivatives := fun hw =>
    (mem_thicken_derivatives Q' _).mpr hw
  exact ⟨H, hH,
    { raw_growth := fun i sign j α word hw z hz => P.raw_growth i sign j α _ (emb hw) z hz
      side_growth := fun i sign j α word hw z hz hdem => P.side_growth i sign j α _ (emb hw) z hz hdem
      background_raw_growth := fun i sign j α l hl word hw z hz hwin hdem =>
        P.background_raw_growth i sign j α l hl _ (emb hw) z hz hwin hdem
      background_raw_side := fun i sign j α l hl word hw z hz hwin hdem =>
        P.background_raw_side i sign j α l hl _ (emb hw) z hz hwin hdem }⟩

end Growth

/-! ### Losses between members -/

section Cross

variable {Q S S' : PacketRequest m (n + 1) k (0 : Space (n + 1))} {ι : Type} {sr sr' : List (Set (ComplexSpace n))}
  {A : ControlledPacketTests F (0 : Space n) (pullbackPacketRequest Q) ι}
  {K K' : PacketCore Tag F (n + 1) 0}
  {E : ∀ i, PacketEvaluation K ((pushFamily (itemsFamily A S sr)).test i)}
  {E' : ∀ i, PacketEvaluation K' ((pushFamily (itemsFamily A S' sr')).test i)}

theorem sectionDifferentiatedBounds_normalization_jet
    (B : DifferentiatedPacketBounds (pushFamily (itemsFamily A S sr)) E) (i : ι) (sign : Bool)
    (r : NormalizationRequest m) (hr : r ∈ (sectionRequest (Q.withItems S) sr).normalizations)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((sectionDifferentiatedBounds (itemsFamily A S sr) E B).fixedSourceLossData.normalization i sign r hr).jet word z =
      (B.fixedSourceLossData.normalization i sign r hr).jet (word.map (embedZeroSectionSlot n k)) z :=
  sectionFixedData_normalization_jet B.fixedSourceLossData i sign r hr word z

theorem sectionLossFactors {B : DifferentiatedPacketBounds (pushFamily (itemsFamily A S sr)) E}
    {ε c : ℝ} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} {cost : ℝ}
    (h : NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData ε c i sign j z cost) :
    NumericalLossFactorsAt (sectionDifferentiatedBounds (itemsFamily A S sr) E B).toUniformPacketBounds
      (sectionDifferentiatedBounds (itemsFamily A S sr) E B).fixedSourceLossData ε c i sign j z cost := by
  refine ⟨fun sign' α hdem word hw hdom => h.1 sign' α hdem _ (embed_mem hw) hdom,
    fun sign' j' α l hl word hw hdem hdom => h.2.1 sign' j' α l hl _ (embed_mem hw) hdem hdom,
    fun l word hw => h.2.2.1 l _ (embed_mem hw), fun r hr hband word hw => ?_⟩
  rw [sectionDifferentiatedBounds_normalization_jet]
  exact h.2.2.2 r hr hband _ (embed_mem hw)

theorem sectionJoinLossFactors {B : DifferentiatedPacketBounds (pushFamily (itemsFamily A S sr)) E}
    {ε c w : ℝ} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (h : NumericalJoinLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData ε c w i sign j z) :
    NumericalJoinLossFactorsAt (sectionDifferentiatedBounds (itemsFamily A S sr) E B).toUniformPacketBounds
      (sectionDifferentiatedBounds (itemsFamily A S sr) E B).fixedSourceLossData ε c w i sign j z := by
  refine ⟨fun r hr hband word hw hz => ?_, fun r hr hband word hw hz => ?_, sectionJoinFactors h.2.2⟩
  · rw [sectionDifferentiatedBounds_normalization_jet]
    exact h.1 r hr hband _ (embed_mem hw) hz
  · rw [sectionDifferentiatedBounds_normalization_jet]
    exact h.2.1 r hr hband _ (embed_mem hw) hz

/-- The losses of one member at the sources of another restrict. The old data are read at the items of the members.
-/
theorem sectionCrossLoss {E₀ : ∀ i, PacketEvaluation K (((pushControlledTests A).withItems S).test i)}
    {E₀' : ∀ i, PacketEvaluation K' (((pushControlledTests A).withItems S').test i)}
    (B₀ : DifferentiatedPacketBounds ((pushControlledTests A).withItems S) E₀)
    (B₀' : DifferentiatedPacketBounds ((pushControlledTests A).withItems S') E₀')
    (src : PacketSourceIndex (sectionDifferentiatedBounds (itemsFamily A S' sr') E₀' B₀').toUniformPacketBounds)
    {H : RateThreshold m} {ε c w : ℝ}
    (h : CrossLossBetween B₀ B₀'
      (oldSource (W := Q.withItems S') (A := itemsFamily A S' sr') (E := E₀') (U := B₀'.toUniformPacketBounds) src)
      H ε c w) :
    CrossLossBetween (A := A) (S := sectionRequest S sr) (S' := sectionRequest S' sr')
      (sectionDifferentiatedBounds (itemsFamily A S sr) E₀ B₀) (sectionDifferentiatedBounds (itemsFamily A S' sr') E₀' B₀')
      src H ε c w :=
  ⟨fun hnone z hz hready =>
      sectionLossFactors (A := A) (S := S) (sr := sr) (E := E₀) (B := B₀)
        (h.1 ((joinIndex_oldSource (W := Q.withItems S') (A := itemsFamily A S' sr') (E := E₀')
          (U := B₀'.toUniformPacketBounds) src).symm.trans hnone) z
          (active_oldSource (W := Q.withItems S') (A := itemsFamily A S' sr') (E := E₀')
            (U := B₀'.toUniformPacketBounds) hz).2 hready),
    fun j hj z hz hready =>
      sectionJoinLossFactors (A := A) (S := S) (sr := sr) (E := E₀) (B := B₀)
        (h.2 j ((joinIndex_oldSource (W := Q.withItems S') (A := itemsFamily A S' sr') (E := E₀')
          (U := B₀'.toUniformPacketBounds) src).symm.trans hj) z
          (active_oldSource (W := Q.withItems S') (A := itemsFamily A S' sr') (E := E₀')
            (U := B₀'.toUniformPacketBounds) hz).2 hready)⟩

end Cross

/-! ### Joint estimates -/

section Own

variable {C : PacketCore Tag F (n + 1) 0} {v : ℕ} {W : ListRequest m (n + 1) k v (0 : Space (n + 1))} {ι : Type}
  {A : ControlledPacketTests F (0 : Space n) (pullbackPacketRequest W.controls) ι} {L : Fin v → FrameAtom C}
  (reqs : Fin v → List (Set (ComplexSpace n)))

/-- The own losses of a member restrict, with a larger additive constant. -/
theorem sectionOwnLosses {S : PacketRequest m (n + 1) k (0 : Space (n + 1))} {sr : List (Set (ComplexSpace n))}
    {K : PacketCore Tag F (n + 1) 0}
    {E : ∀ i, PacketEvaluation K ((pushFamily (itemsFamily A S sr)).test i)}
    {B : DifferentiatedPacketBounds (pushFamily (itemsFamily A S sr)) E} (h : NumericalSourceLossesOn E B) :
    NumericalSourceLossesOn (sectionEvaluations (itemsFamily A S sr) E) (sectionDifferentiatedBounds (itemsFamily A S sr) E B) := by
  intro ε hε
  obtain ⟨Kc, H, hK, hfar, hL⟩ := h ε hε
  obtain ⟨Kr, -, hrule⟩ := visibleRule_logPlusNorm_le (n + k) (sectionRequest (W.controls.withItems S) sr).derivatives
  exact ⟨max Kc Kr, H, le_max_of_le_left hK, hfar,
    sectionNumericalLoss B.fixedSourceLossData hrule (le_max_left _ _) (le_max_right _ _) hL⟩

/-- The restricted bounds of a member. -/
abbrev memberBounds (J : OwnEstimates W (pushControlledTests A) L) (e : Fin v) :
    DifferentiatedPacketBounds (itemsFamily A (W.items e) (reqs e)) (sectionEvaluations (itemsFamily A (W.items e) (reqs e)) (J.evaluation e)) :=
  sectionDifferentiatedBounds (itemsFamily A (W.items e) (reqs e)) (J.evaluation e) (J.bounds e)

/-- The old source of a restricted source of a member. -/
abbrev memberSource (J : OwnEstimates W (pushControlledTests A) L) {e : Fin v}
    (src : PacketSourceIndex (memberBounds reqs J e).toUniformPacketBounds) : PacketSourceIndex (J.bounds e).toUniformPacketBounds :=
  oldSource (W := W.member e) (A := itemsFamily A (W.items e) (reqs e)) (E := J.evaluation e)
    (U := (J.bounds e).toUniformPacketBounds) src

/-- Joint estimates of the old members along a pushed family restrict to the restricted members along the family.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,407–429,1089–1105`. -/
def sectionOwnEstimates (J : OwnEstimates W (pushControlledTests A) L) :
    OwnEstimates (sectionListRequest W reqs) A (fun e => sectionFrameAtom (L e)) where
  evaluation e := sectionEvaluations (itemsFamily A (W.items e) (reqs e)) (J.evaluation e)
  bounds e := memberBounds reqs J e
  threshold := J.threshold
  threshold_expressions := J.threshold_expressions
  bounds_ready e i u h := J.bounds_ready e i u h
  bounds_rates e := J.bounds_rates e
  joinWeight := J.joinWeight
  joinWeight_nonnegative := J.joinWeight_nonnegative
  join_room e src j hj := J.join_room e (memberSource reqs J src) j
    ((joinIndex_oldSource (W := W.member e) (A := itemsFamily A (W.items e) (reqs e)) (E := J.evaluation e)
      (U := (J.bounds e).toUniformPacketBounds) src).symm.trans hj)
  own_losses e := sectionOwnLosses (W := W) (A := A) (S := W.items e) (sr := reqs e) (B := J.bounds e) (J.own_losses e)
  cross_losses ε hε := by
    obtain ⟨c, H, hc, hfar, hcross⟩ := J.cross_losses ε hε
    exact ⟨c, H, hc, hfar, fun e e' src =>
      sectionCrossLoss (Q := W.controls) (S := W.items e) (S' := W.items e') (sr := reqs e) (sr' := reqs e') (A := A) (J.bounds e) (J.bounds e') src
        (hcross e e' (memberSource reqs J src))⟩
  safe_columns i a hstart hready := by
    obtain ⟨u, hu, hsafe⟩ := J.safe_columns i a hstart hready
    exact ⟨u, hu, fun e => sectionSafeColumn (W := W.member e) (reqs := reqs e) (T := (itemsFamily A (W.items e) (reqs e)).test i) (hsafe e)⟩
  cutoff_sources e src := (joinIndex_oldSource (W := W.member e) (A := itemsFamily A (W.items e) (reqs e))
    (E := J.evaluation e) (U := (J.bounds e).toUniformPacketBounds) src).trans (J.cutoff_sources e (memberSource reqs J src))
  cutoff_control e := by
    obtain ⟨κ, c, hκ, hc, cutoff⟩ := J.cutoff_control e
    exact ⟨κ, c, hκ, hc, fun i sign j z V below ready scales entering =>
      sectionLossFactors (S := W.items e) (sr := reqs e) (A := A) (cutoff i sign j z V below ready scales entering)⟩

theorem sectionOwnEstimates_evaluation (J : OwnEstimates W (pushControlledTests A) L) (e : Fin v) (i : ι) :
    (sectionOwnEstimates reqs J).evaluation e i =
      sectionEvaluation (W := W.member e) (T := (itemsFamily A (W.items e) (reqs e)).test i) (J.evaluation e i) := rfl

/-- The reply of an answered request restricts: the seeds are pushed, the truncations pulled back, the good inputs
are read on the section, and the growth constant of a restricted request is that of its thickening.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–134,407–429,1077–1105`. -/
theorem sectionListReply (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
    (seed : ∀ e i, PacketFlagEvaluation (sectionCore (L e).core) ((itemsFamily A (W.items e) (reqs e)).test i))
    (G : Fin v → PacketRequest m (n + 1) k (0 : Space (n + 1)) → ℝ)
    (shape : ∀ e P P', P.SameGrowthShape P' → G e P = G e P')
    (Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space ((n + 1) + k)))
    (h : ListReply W (pushControlledTests A) L cuts
      (fun e i => pushFlagEvaluation (W := W.member e) (T := (itemsFamily A (W.items e) (reqs e)).test i) (seed e i)) G Good) :
    ListReply (sectionListRequest W reqs) A (fun e => sectionFrameAtom (L e)) (fun e => sectionCuts (cuts e)) seed
      (fun e Q' => G e (thickenPacketRequest Q')) (fun lift o => sectionInputMap ⁻¹' Good lift o) := by
  obtain ⟨J, lifts, cutoffs, truncations, backgroundTruncations, growth, far, common, ready, columns⟩ := h
  refine ⟨sectionOwnEstimates reqs J, fun e i => lifts e i, ?_, ?_, ?_, ?_, far, common, ready, ?_⟩
  · intro e i c word z hz hz'
    exact (visibleCutoff_evaluation_jet ((seed e i).cutoff c) hz' word).symm
  · intro e t ht
    exact congrArg pullbackPrefixTruncation (truncations e t ht)
  · intro e l sign j t ht matchAt
    exact congrArg pullbackPrefixTruncation (backgroundTruncations e l sign j t ht matchAt)
  · intro e Q' hQ'
    have hG := growth e (growthRequest Q' (W.member e)) (growthRequest_refines hQ')
    rw [shape e _ _ (growthRequest_shape Q' (W.member e))] at hG
    exact sectionLabelGrowth (Q := W.member e) (qr := reqs e) (A := itemsFamily A (W.items e) (reqs e)) (E := J.evaluation e) (Q' := Q')
      (W := W.member e) hG
  · intro e i u start target good
    have read : ∀ v, packetRealSourcePath (sectionPacketTest (A.test i)) v =
        sectionInputMap (packetRealSourcePath (A.test i) v) := fun v =>
      packetRealSourcePath_section (W := W.controls) (reqs := (pullbackPacketRequest W.controls).ordinaryDomainRequirements)
        (T := A.test i) v
    refine sectionSafeColumn (W := W.member e) (reqs := reqs e) (T := (itemsFamily A (W.items e) (reqs e)).test i)
      (columns e i u start target ⟨?_, fun j hj active v hv window => ?_⟩)
    · change packetRealSourcePath (sectionPacketTest (A.test i)) u ∈ Good (seed e i).lift none
      rw [read u]
      exact good.column
    · change packetRealSourcePath (sectionPacketTest (A.test i)) v ∈ Good (seed e i).lift (some j)
      rw [read v]
      exact good.window j hj active v hv window

end Own

#print axioms sectionOwnEstimates
#print axioms sectionListReply

end Hilbert16.CleanRoom.SectionLaw
