import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.RawPackets.ChartCohortResponses
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OneRateLayers
open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C}

/-- Chart rooms of `E` whose rooms lie in the ordinary preimage of `E'.domain` are chart rooms of
`E'`: the two extensions have the same backgrounds there. -/
private theorem chartTestRooms_restrict
    {J : FlagRawJet A word array E} (S : J.ChartShrink E')
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (hroom : ∀ sign j, (T.geometry.room sign j).domain ⊆ chartPreimage T E'.domain)
    (h : ChartTestRooms E T) : ChartTestRooms E' T := by
  refine ⟨fun sign j z hz l => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  rw [h.1 sign j z hz l]
  exact (congrFun (S.inside.2.2 _ (hroom sign j hz).2) l).symm

/-- A chart re-evaluation of the old core, along a test whose rooms lie in the ordinary preimage of
`E'.domain`, is a chart re-evaluation of the restricted core after both evaluations are moved. -/
private theorem chartReevaluation_toNew
    {J : FlagRawJet A word array E} (S : J.ChartShrink E') (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed eval : PacketEvaluation (J.toCore hm) T}
    (hE : ChartReevaluation J hm T seed eval)
    (hroom : ∀ sign j, (T.geometry.room sign j).domain ⊆ chartPreimage T E'.domain) :
    ChartReevaluation S.jet hm T (S.toNew hm seed hroom) (S.toNew hm eval hroom) := by
  have hpre : chartPreimage T E'.domain ⊆ chartPreimage T E.domain :=
    fun _ hz => ⟨hz.1, S.inside.2.1 hz.2⟩
  refine
    { lift := hE.lift
      domain := hE.domain
      raw_jet := hE.raw_jet
      background_jet := ?_
      backgroundRaw_domain := ?_
      backgroundRaw_jet := ?_
      cutoff_domain := ?_
      cutoff_jet := ?_
      cutoff_overlap := hE.cutoff_overlap }
  · intro sign j l word z hz
    change (eval.background sign j l).jet word z =
      complexIndependentJet word (fun x => E'.background (complexOrdinaryPart x) l) (T.input z)
    rw [hE.background_jet sign j l word z (hpre hz)]
    have hfun : (fun x => E.background (complexOrdinaryPart x) l) =
        (flagBackgroundRaw E l ⟨j.castSucc, 0⟩).value none := by
      funext x
      exact (FlagRawJet.flagBackgroundRaw_zero l j.castSucc none x).symm
    have hfun' : (fun x => E'.background (complexOrdinaryPart x) l) =
        (flagBackgroundRaw E' l ⟨j.castSucc, 0⟩).value none := by
      funext x
      exact (FlagRawJet.flagBackgroundRaw_zero l j.castSucc none x).symm
    rw [hfun, hfun']
    exact (S.background_jet_eq l ⟨j.castSucc, 0⟩ none none word
      (FlagRawJet.ChartShrink.mem_of_chartPreimage hz)).symm
  · intro l sign α z hz
    exact ⟨hE.backgroundRaw_domain l sign α (hpre hz), hz⟩
  · intro l sign α word z hz
    change (eval.backgroundRaw l sign α).jet word z =
      complexIndependentJet word ((flagBackgroundRaw E' l α).value none) (T.input z)
    rw [hE.backgroundRaw_jet l sign α word z (hpre hz)]
    exact (S.background_jet_eq l α none none word
      (FlagRawJet.ChartShrink.mem_of_chartPreimage hz)).symm
  · intro c z hz
    exact hE.cutoff_domain c (hpre hz)
  · intro c r word z hz
    change (eval.cutoff c).jet word z =
      complexIndependentJet word ((S.jet.cutoff c).value r) (T.input z)
    exact hE.cutoff_jet c r word z (hpre hz)

/-- A common-threshold response recipe restricts with its actual raw jet and
plan, preserving the supplied member coverage and readiness.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`. -/
-- Plan at E'.fitChartRequest R and call the supplied stronger response after flagToOld.
-- Keep its family; use domain_subset and same_inputs to locate its rooms in E'.domain.
-- Move its evaluation and bounds by toNew; transport rooms by the background equality.
-- Move the initial evaluation by toNew and copy all nine re-evaluation clauses on E'.domain.
theorem ChartDispersal.cohortPlannedResponses_restrict
    (X : ChartDispersal A word array E) (S : X.toFlagRawJet.ChartShrink E')
    (hsource : ChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound) :
    ChartCohortPlannedResponses S.jet X.nodes_pos (X.restrictPlan S) X.growthBound := by
  intro β member R ι T hT hrooms seed H hH hcover hmembercov
  have hm := X.nodes_pos
  have hroom : ∀ i sign j, ((T.test i).geometry.room sign j).domain ⊆
      chartPreimage (T.test i) E'.domain := fun i => S.room_subset_of_flag hm (seed i)
  obtain ⟨resp, window, htr, hbg, hgr, hroomsE, ⟨seed₀, hre⟩, hmembercov, hready, hkeep⟩ :=
    hsource β member (E'.fitChartRequest R) ι T hT
      (fun i => FlagRawJet.ChartShrink.chartTestRooms_old S.inside (hroom i) (hrooms i))
      (fun i => S.flagToOld hm (seed i)) H hH hcover hmembercov
  have hroom' : ∀ i sign j, ((resp.family.test i).geometry.room sign j).domain ⊆
      chartPreimage (resp.family.test i) E'.domain := by
    intro i sign j z hz
    have h1 := hroom i sign j (resp.domain_subset i sign j hz)
    refine ⟨((resp.family.test i).room_ordinary_range hz).1, ?_⟩
    have hv := (resp.same_inputs i).2.2.2.2.2
    change (resp.family.test i).ordinary.value z ∈ E'.domain
    rw [← hv]
    exact h1.2
  exact ⟨{ family := resp.family
           evaluation := fun i => S.toNew hm (resp.evaluation i) (hroom' i)
           bounds := S.toDifferentiatedBounds hm hroom' resp.bounds
           same_inputs := resp.same_inputs
           domain_subset := resp.domain_subset
           side_weight := resp.side_weight
           side_power := resp.side_power
           epsilon := resp.epsilon
           contours := resp.contours
           side_defining := resp.side_defining
           cutoff_overlap := resp.cutoff_overlap
           seed_coverage := fun i z hw =>
             ⟨(resp.seed_coverage i z hw).1, fun v hv l hb ho hz =>
               ⟨(resp.seed_coverage i z hw).2 v hv l hb ho hz,
                 hroom' i _ _ ((resp.family.test i).ownerRegion_subset_domain _ _ _ hz)⟩⟩
           threshold := resp.threshold
           threshold_expressions := resp.threshold_expressions
           retained_threshold_expressions := resp.retained_threshold_expressions
           family_threshold_expressions := resp.family_threshold_expressions
           family_ready := resp.family_ready
           family_logarithm := resp.family_logarithm
           full_forward_ray := resp.full_forward_ray
           lifts := resp.lifts }, window, htr, hbg,
    fun L hL => S.labelGrowth_toNew hm hroom' (hgr L
      ⟨packetRequest_refines_trans hL.refines (E'.refines_fitChartRequest R), hL.retainedJoins,
        hL.derivatives, hL.maximumJoinEpsilon, hL.normalizations, hL.jetOrder,
        hL.taylorOrder, hL.backstep, hL.angularBufferPowers, hL.safeIntervalLength,
        hL.collarWindowConstant⟩),
    fun i => chartTestRooms_restrict S (hroom' i) (hroomsE i),
    ⟨fun i => S.toNew hm (seed₀ i) (hroom' i),
      fun i => chartReevaluation_toNew S hm (hre i) (hroom' i)⟩, hmembercov, hready, hkeep⟩

end Hilbert16.OneRateLayers
