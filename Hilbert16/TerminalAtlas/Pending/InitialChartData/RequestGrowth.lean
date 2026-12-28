import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.PacketCalculus.CoveredSourceDomain
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartCap
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.JetGrowth
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlannedResponse
/-! # One growth constant throughout later finite requests -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- The bound reads only the finite derivative set, so requests with the same
growth shape have exactly the same bound. -/
theorem requestGrowthBound_sameShape (E : FlagChartExtension C)
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    requestGrowthBound E L = requestGrowthBound E L' := by
  have choose_eq : ∀ {p q : ℝ → Prop}, p = q →
      ∀ (hp : ∃ x, p x) (hq : ∃ x, q x), hp.choose = hq.choose := by
    intro p q hpq hp hq
    cases hpq
    rfl
  apply congrArg jetGrowthConstant
  unfold requestJetBound
  apply choose_eq
  rw [h.2.2.2]

/-- Use one comparison threshold for the scale and the actual sample
domains. Both estimates apply at the point of the smaller request.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158,288–304. -/
theorem labelGrowth_of_jet_bounds {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (Ev : ∀ i, PacketEvaluation core (A.test i)) (L : PacketRequest m n k b) {M : ℝ}
    (covered : PacketFamilyCoverage A Ev)
    (raw : ∀ i sign (j : Fin m) (α : Space j.val), ∀ word ∈ L.derivatives, ∀ z,
      z ∈ ((A.test i).geometry.room sign j).belowSide →
      (A.test i).CoverAt (Ev i).domain (Ev i).backgroundRawDomain z →
      (A.test i).MainDemandAt L sign ⟨j.castSucc, α⟩ z →
        ‖((Ev i).raw sign ⟨j.castSucc, α⟩).jet word z‖ ≤ 1)
    (background : ∀ i sign (j : Fin m) (α : Space j.val) l,
      RequestedBackgroundLabel L sign j α l → ∀ word ∈ L.derivatives, ∀ z,
      z ∈ ((A.test i).geometry.room sign j).belowSide →
      (A.test i).CoverAt (Ev i).domain (Ev i).backgroundRawDomain z →
      (A.test i).BackgroundDemandAt L l sign ⟨j.castSucc, α⟩ z →
        ‖((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z‖ ≤ M) :
    PacketLabelGrowth A Ev L (jetGrowthConstant M) := by
  obtain ⟨D, expressions, sample⟩ := covered
  obtain ⟨K, G, comparisons, large⟩ := eventually_scale_large A
  let H : RateThreshold m := ⟨D.comparisons ++ G.comparisons⟩
  have access (i : ι) (z : ℂ) (time : (A.test i).InWindow H z.re) :=
    sample i z ⟨time.1, fun e he => time.2 e (List.mem_append_left _ he)⟩
  have scale (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((A.test i).geometry.room sign j).belowSide)
      (time : (A.test i).InWindow H z.re) :=
    (large K H le_rfl (fun _ he => List.mem_append_right _ he)).1 i sign j z hz time.2
  have pos := (jetGrowthConstant_positive M).le
  have loss (i : ι) (j : Fin m) :=
    mul_nonneg pos ((A.test i).path.enteringExceptional_nonnegative j)
  refine ⟨H, fun e he => (List.mem_append.mp he).elim (expressions e) (comparisons e),
    ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i sign j α w hw z hz
    obtain ⟨⟨band, time⟩, use⟩ := hz
    rw [logPlusNorm_eq_zero_of_norm_le_one (raw i sign j α w hw z band (access i z time) use)]
    exact add_nonneg (mul_nonneg pos (zero_le_one.trans (scale i sign j z band time))) (loss i j)
  · intro i sign j α w hw z hz use
    have band := BandRoom.fringe_subset_belowSide _ hz.1
    rw [logPlusNorm_eq_zero_of_norm_le_one (raw i sign j α w hw z band (access i z hz.2) use)]
    exact mul_nonneg pos (zero_le_one.trans (scale i sign j z band hz.2))
  · intro i sign j α l hl w hw z band time use
    have bound := background i sign j α l hl w hw z band (access i z time) use
    exact (logPlusNorm_le_jetGrowthConstant bound).trans
      ((le_mul_of_one_le_right pos (scale i sign j z band time)).trans
        (le_add_of_nonneg_right (loss i j)))
  · intro i sign j α l hl w hw z fringe time use
    have band := BandRoom.fringe_subset_belowSide _ fringe
    have bound := background i sign j α l hl w hw z band (access i z time) use
    exact (logPlusNorm_le_jetGrowthConstant bound).trans
      (le_mul_of_one_le_right pos (scale i sign j z band time))

/-- The finite derivative request fixes the growth constant. Its actual
family supplies the common coverage comparisons for both the main and
background occurrences.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158,288–304. -/
theorem fittedRequestGrowth (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (Ev : ∀ i, PacketEvaluation (initialChartCore C hm E V hV hVsub) (A.test i))
    (L : PacketRequest m n k b)
    (hL : L.Refines (initialChartFittedPlan C E hm hV hVsub R).working)
    (covered : PacketFamilyCoverage A Ev) :
    PacketLabelGrowth A Ev L (requestGrowthBound E L) := by
  refine labelGrowth_of_jet_bounds Ev L (M := requestJetBound E L) covered ?_ ?_
  · intro i sign j α w _ z _ sample use
    exact actualRawJet_bound (Ev i) sign _ w (sample.1 sign _
      (RequestBoundsRestriction.mainDemandAt_refines hL (fun _ _ _ _ h => h) use))
  · intro i sign j α l _ w hw z hz sample use
    have point := RequestBoundsRestriction.backgroundDemandAt_refines
      (T := A.test i) hL (fun _ _ _ _ h => h) use
    apply actualBackgroundRawJet_bound (Ev i) L l sign _ w hw (sample.background point)
    have ordinary : complexOrdinaryPart ((A.test i).input z) = (A.test i).ordinary.value z := by
      funext a
      simp only [complexOrdinaryPart, PacketTest.input, Fin.append_left]
    rw [ordinary]
    exact initialChartCap_subset E (initialChartFittedPlan_cap C E hm hV hVsub R
      ((A.test i).room_ordinary_range hz.1).2)

/-- All independent anchor families have the same request-level growth
constant, including anchor evaluations supplied by another construction. -/
theorem initialChartUniformAnchorLabelGrowth (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) :
    UniformAnchorLabelGrowth (initialChartCore C hm E V hV hVsub)
      (initialChartFittedPlan C E hm hV hVsub) (requestGrowthBound E) := by
  intro R T I L hL
  exact fittedRequestGrowth C hm E hV hVsub R I.family I.evaluation L
    (hL.refines.trans (initialChartFittedPlan C E hm hV hVsub R).refines) I.coverage

/-- The planned response retains the growth bound of each original smaller
request throughout all later growth extensions. -/
theorem fittedResponse_growth (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i))
    (L : PacketRequest m n k b) (hL : L.GrowthExtension R) :
    PacketLabelGrowth (fittedResponse C hm E hV hVsub R A seed).family
      (fittedResponse C hm E hV hVsub R A seed).evaluation L (requestGrowthBound E L) :=
  fittedRequestGrowth C hm E hV hVsub R _ _ L
    (hL.refines.trans (initialChartFittedPlan C E hm hV hVsub R).refines)
    (PacketFamilyCoverage.of_bounds (fittedResponse C hm E hV hVsub R A seed).bounds.toUniformPacketBounds)

end Hilbert16.TerminalAtlas.InitialChartData
