import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryChartResponseFamily
import Hilbert16.ChartRoomContinuation.AuxiliaryChartTestFamily
import Hilbert16.ChartRoomContinuation.BandOccurrenceGrowth
import Hilbert16.ChartRoomContinuation.BandOccurrenceResponse
import Hilbert16.ChartRoomContinuation.RetainedChartResponse
import Hilbert16.ChartRoomContinuation.SamplePreservingRootTailFamily
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Pending.EvalCongr
/-! # Exact growth from the retained and auxiliary chart responses -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open scoped Topology

private theorem scale_eq_of_heq {m k : ℕ} {F : FlagSignature m k} {p q : FreePath F}
    {D : BandDetermination p} {D' : BandDetermination q} (path : q = p)
    (det : HEq D' D) (j : Fin m) (z : ℂ) : D'.scale j z = D.scale j z := by
  subst q
  rw [eq_of_heq det]

private theorem response_growth_at_occurrence
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R R' L : PacketRequest m n k b}
    {t : PacketTest F n b R} (E : PacketEvaluation C t) {ι : Type}
    {A : ControlledPacketTests F b R' ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (O : FlagPacketResponse A seed) (i : ι) {H : RateThreshold m} {K : ℝ}
    (growth : PacketLabelGrowthAt O.family O.evaluation L H K)
    {sign : Bool} {j : Fin m} {z : ℂ} (occurrence : BandOccurrencesAt t (O.family.test i) sign j z)
    (oldDemands : L.GrowthDemandRefines R) (newDemands : L.GrowthDemandRefines R')
    (covered : t.CoverAt E.domain E.backgroundRawDomain z)
    (path : (A.test i).path = t.path) (input : t.input z = (A.test i).input z)
    (lift : E.lift sign j = (seed i).lift sign j)
    (det : HEq ((A.test i).geometry.determination sign j) (t.geometry.determination sign j))
    (ready : O.threshold.Ready t.path z.re) (estimated : H.Ready t.path z.re)
    (α : Space j.val) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ L.derivatives) :
    let label : PacketLabel m := ⟨j.castSucc, α⟩
    let x := ((t.geometry.determination sign j).scale j z).re
    let bounds (value : ℂ) :=
      logPlusNorm value ≤ K * x + K * t.path.enteringExceptional j ∧
        (z ∈ t.ownerRegion sign j .fringe → logPlusNorm value ≤ K * x)
    (t.MainDemandAt L sign label z → bounds ((E.raw sign label).jet word z)) ∧
      ∀ l, RequestedBackgroundLabel L sign j α l → t.BackgroundDemandAt L l sign label z →
        bounds ((E.backgroundRaw l sign label).jet word z) := by
  have inside := occurrence.band.1
  have seedInside := O.domain_subset i sign j inside
  have newCovered := O.seed_coverage i z
    ⟨(A.test i).cut_le_re_of_mem_room seedInside, path.symm ▸ ready⟩
  have win : (O.family.test i).InWindow H z.re := by
    refine ⟨(O.family.test i).cut_le_re_of_mem_room inside, ?_⟩
    intro e he
    rw [← rateExpression_eval_eq_of_referenceLog (O.same_inputs i).2.1
      (O.same_inputs i).2.2.2.2.1 e.1, path]
    exact estimated e he
  have cost : (O.family.test i).path.enteringExceptional j = t.path.enteringExceptional j := by
    rw [← path]
    unfold FreePath.enteringExceptional FreePath.exceptional
    rw [← (O.same_inputs i).2.2.2.1]
  have scale : (((O.family.test i).geometry.determination sign j).scale j z).re =
      ((t.geometry.determination sign j).scale j z).re :=
    congrArg Complex.re ((congrArg Complex.exp (O.family_logarithm i sign j z inside)).trans
      (scale_eq_of_heq path det j z))
  exact occurrence.transfer_growth growth oldDemands newDemands covered newCovered
    (input.trans ((O.same_inputs i).input_eq z)) (lift.trans (O.lifts i sign j).symm)
    scale cost win α word hw

private theorem supported_eventually_ready
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (B : ControlledPacketTests F b R ι) (i : ι) (H : RateThreshold m)
    (supported : ∀ e ∈ H.comparisons, ∃ t ∈ B.threshold.comparisons, e.1 = t.1) :
    ∀ᶠ u in atTop, H.Ready (B.test i).path u := by
  apply RateThreshold.eventually_ready
  intro e he
  obtain ⟨t, ht, eq⟩ := supported e he
  rw [eq]
  exact B.comparisons_diverge i t ht

variable {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)} {ι : Type} {W Q : PacketRequest m n k b}
  {P : ChartFramePacket A word E V} {B : ControlledPacketTests F b W ι}
  {Ev : ∀ i, PacketEvaluation P.core (B.test i)} {i : ι} {θ : ℝ} {columns : ι → ℝ}

def RetainedChartResponse.contourFloor (S : RetainedChartResponse P Q B i) : ℝ :=
  max (S.tests.test ()).geometry.commonStart (S.response.family.test ()).geometry.commonStart

theorem RetainedChartResponse.contours_late (S : RetainedChartResponse P Q B i)
    (sign : Bool) (j : Fin m) (u : ℝ) (late : S.contourFloor < u) :
    ((S.response.family.test ()).geometry.room sign j).good u = ((B.test i).geometry.room sign j).good u ∧
    ((S.response.family.test ()).geometry.room sign j).side u = ((B.test i).geometry.room sign j).side u := by
  let G := (S.tests.test ()).geometry
  let H := (S.response.family.test ()).geometry
  have seedStart : G.commonStart < u := (le_max_left _ _).trans_lt late
  have outStart : H.commonStart < u := (le_max_right _ _).trans_lt late
  have side := (S.response.contours () sign j u
    ((H.common_start sign j).symm ▸ outStart) ((G.common_start sign j).symm ▸ seedStart)).2
  have good := (P.planned_keeps Q Unit S.tests S.covers S.admission (fun _ => S.seed.flag)).2 () sign j u
    ((H.common_start sign j).symm ▸ outStart) ((G.common_start sign j).symm ▸ seedStart)
  exact ⟨good.trans (congrFun (S.contours sign j).1 u), side.trans (congrFun (S.contours sign j).2 u)⟩

/-- Root tails towards the retained input responses keep every room at the
sample points. Source: `03-separation.tex:91–118,141–147` and
`04-calculus.tex:46–77,795–817`. -/
theorem exists_samplePreservingBranchTails
    (responses : ∀ i, RetainedChartResponse P Q B i) (columns : ι → ℝ)
    (chart : ∀ i, ChartTestRooms E (B.test i)) (coverage : PacketFamilyCoverage B Ev) :
    Nonempty (SamplePreservingRootTailFamilyAt E B Ev
      (fun i sign => (((responses i).response.family.test ()).geometry.room sign P.core.firstBand).belowSide)
      columns) :=
  exists_samplePreservingRootTailFamily_towards
    (fun i => ((responses i).response.family.test ()).geometry) columns
    (fun i => (responses i).contourFloor) (fun _ => le_max_right _ _)
    (fun i sign u hu _ => ((responses i).contours_late sign P.core.firstBand u hu).2) chart coverage

/-- Both responses use the datum's growth constant for a public request.
A single supported clock places the selected member past the coverage and
growth thresholds of both responses and the start of its retained tail.
Source: `03-separation.tex:91–147` and `04-calculus.tex:46–77,95–109,288–304`. -/
theorem labelGrowth_on_samplePreservingBranchTail
    (responses : ∀ i, RetainedChartResponse P Q B i)
    (U : AuxiliaryChartResponseFamily P Q B i θ)
    (tail : SamplePreservingRootTailFamilyAt E B Ev
      (fun i sign => (((responses i).response.family.test ()).geometry.room sign P.core.firstBand).belowSide)
      columns)
    (X : ChartPathContext E (B.test i).path (B.test i).ordinary.value)
    (oldDet : ∀ sign j, (B.test i).geometry.determination sign j =
      chartDetermination E (B.test i).path (B.test i).ordinary.value X.region X.region_open X.analytic)
    (theta : θ ≤ 1 / 2) (small : ∀ j, θ ≤ (B.test i).geometry.epsilon j / 4)
    (half : ∀ j, (B.test i).geometry.epsilon j ≤ 1 / 2)
    (lifts : (Ev i).lift = fun _ j => flagBandLift (B.test i).path j)
    (L : PacketRequest m n k b) (working : W.Refines Q) (demand : L.Refines W) :
    PacketLabelGrowth (tail.family.reindex (fun _ : Unit => i)) (fun _ => tail.evaluation i) L
      (P.data.uniform_forward_anchors.growthBound L) := by
  let S := responses i
  let t := tail.family.test i
  let K := P.data.uniform_forward_anchors.growthBound L
  let publicDemand := demand.trans working
  obtain ⟨floor, owners⟩ := U.exists_band_occurrences_towards
    (fun i => (responses i).response.family.test ()) tail S.contourFloor (le_max_right _ _)
    (fun sign j u h _ => S.contours_late sign j u h) X oldDet theta small half
  obtain ⟨D, dShape, cover⟩ := tail.coverage
  obtain ⟨G, gShape, growth⟩ := S.growth L publicDemand
  obtain ⟨G', gShape', growth'⟩ := U.growth L publicDemand
  have dReady := supported_eventually_ready B i D (fun e he => by
    obtain ⟨v, hv, eq⟩ := dShape e he
    exact ⟨v, tail.threshold ▸ hv, eq⟩)
  have sReady := supported_eventually_ready B i S.response.threshold (fun e he => by
    obtain ⟨v, hv, eq⟩ := S.response.threshold_expressions e he
    exact ⟨v, S.threshold ▸ hv, eq⟩)
  have uReady := supported_eventually_ready B i U.response.threshold (fun e he => by
    obtain ⟨v, hv, eq⟩ := U.response.threshold_expressions e he
    exact ⟨v, U.threshold ▸ hv, eq⟩)
  have gReady := supported_eventually_ready B i G (fun e he => by
    obtain ⟨v, hv, eq⟩ := gShape e he
    obtain ⟨r, hr, eq'⟩ := S.response.family_threshold_expressions v hv
    exact ⟨r, S.threshold ▸ hr, eq.trans eq'⟩)
  have gReady' := supported_eventually_ready B i G' (fun e he => by
    obtain ⟨v, hv, eq⟩ := gShape' e he
    obtain ⟨r, hr, eq'⟩ := U.response.family_threshold_expressions v hv
    exact ⟨r, U.threshold ▸ hr, eq.trans eq'⟩)
  obtain ⟨past, ready⟩ := eventually_atTop.mp (dReady.and (sReady.and (uReady.and (gReady.and gReady'))))
  let late := max floor past + 1
  let clock : RateExpression m × ℝ := (.logarithm t.path.smallestNode, Real.exp late)
  let H : RateThreshold m := ⟨[clock]⟩
  have supported : ∀ e ∈ H.comparisons, ∃ r ∈ tail.family.threshold.comparisons, e.1 = r.1 := by
    intro e he
    have same : e = clock := List.mem_singleton.mp he
    subst e
    obtain ⟨r, hr, repr⟩ := tail.family.logarithm_comparisons t.path.smallestNode
    exact ⟨r, hr, repr.symm⟩
  have input : t.input = (B.test i).input := by
    unfold PacketTest.input
    rw [tail.path i, tail.ordinary i]
  have targetDemands : L.GrowthDemandRefines (P.data.plan Q).working :=
    (publicDemand.trans (P.data.plan Q).refines).growthDemand
  have auxDemands : L.GrowthDemandRefines (P.data.plan U.request).working := by
    have plan := (P.data.plan U.request).refines.growthDemand
    refine ⟨?_, ?_, ?_⟩
    · exact (show L.labels ⊆ U.request.labels from U.shape.1.symm ▸ publicDemand.1).trans plan.1
    · intro use hu
      exact plan.2.1 use (by rw [U.shape.2.1]; exact publicDemand.2.2.2.1 use hu)
    · exact (show L.derivatives ⊆ U.request.derivatives from
        U.shape.2.2.2.symm ▸ publicDemand.2.2.1).trans plan.2.2
  have atPoint (sign : Bool) (j : Fin m) (α : Space j.val)
      (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ L.derivatives)
      (z : ℂ) (win : t.InWindow H z.re) (band : z ∈ t.ownerRegion sign j .band) :
      let label : PacketLabel m := ⟨j.castSucc, α⟩
      let x := ((t.geometry.determination sign j).scale j z).re
      let bounds (value : ℂ) :=
        logPlusNorm value ≤ K * x + K * t.path.enteringExceptional j ∧
          (z ∈ t.ownerRegion sign j .fringe → logPlusNorm value ≤ K * x)
      (t.MainDemandAt L sign label z → bounds (((tail.evaluation i).raw sign label).jet word z)) ∧
        ∀ l, RequestedBackgroundLabel L sign j α l → t.BackgroundDemandAt L l sign label z →
          bounds (((tail.evaluation i).backgroundRaw l sign label).jet word z) := by
    have started := t.path_backstep.trans_lt (t.cut_lt_re_of_mem_room band.1)
    have h := win.2 clock (List.mem_singleton_self _)
    change Real.exp late ≤ t.path.referenceLog t.path.smallestNode z.re at h
    rw [t.path.smallest_log z.re started] at h
    have time := Real.exp_le_exp.mp h
    have ownerTime : floor < z.re := by dsimp [late] at time; linarith [le_max_left floor past]
    have readyTime : past ≤ z.re := by dsimp [late] at time; linarith [le_max_right floor past]
    obtain ⟨hd, hs, hu, hg, hg'⟩ := ready z.re readyTime
    have oldCovered := cover i z ⟨win.1, (tail.path i).symm ▸ hd⟩
    have oldLift : (tail.evaluation i).lift = fun _ j => flagBandLift (B.test i).path j :=
      (tail.lift i).trans lifts
    rcases owners sign j z ownerTime band with old | ⟨e, auxiliary⟩
    · exact response_growth_at_occurrence (tail.evaluation i) S.response () growth old
        demand.growthDemand targetDemands oldCovered (S.path.trans (tail.path i).symm)
        (congrFun (input.trans S.input.symm) z)
        (congrFun (congrFun (oldLift.trans S.lift.symm) sign) j)
        ((S.determination sign j).trans (tail.determination i sign j).symm)
        ((tail.path i).symm ▸ hs) ((tail.path i).symm ▸ hg) α word hw
    · exact response_growth_at_occurrence (tail.evaluation i) U.response e growth' auxiliary
        demand.growthDemand auxDemands oldCovered ((U.path e).trans (tail.path i).symm)
        (congrFun (input.trans (U.input e).symm) z)
        (congrFun (congrFun (oldLift.trans (U.lifts e).symm) sign) j)
        ((U.determination e sign j).trans (tail.determination i sign j).symm)
        ((tail.path i).symm ▸ hu) ((tail.path i).symm ▸ hg') α word hw
  refine ⟨H, supported, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro _ sign j α word hw z hz
    exact ((atPoint sign j α word hw z hz.1.2 hz.1.1).1 hz.2).1
  · intro _ sign j α word hw z hz paid
    exact ((atPoint sign j α word hw z hz.2 (BandRoom.fringe_subset_belowSide _ hz.1)).1 paid).2 hz.1
  · intro _ sign j α l requested word hw z band win paid
    exact ((atPoint sign j α word hw z win band).2 l requested paid).1
  · intro _ sign j α l requested word hw z fringe win paid
    exact ((atPoint sign j α word hw z win (BandRoom.fringe_subset_belowSide _ fringe)).2 l requested paid).2 fringe

#print axioms response_growth_at_occurrence
#print axioms exists_samplePreservingBranchTails
#print axioms labelGrowth_on_samplePreservingBranchTail

end Hilbert16.FramePolynomial.ChartRoomAssembly
