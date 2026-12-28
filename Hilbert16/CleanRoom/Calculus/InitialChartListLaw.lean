import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListLaw
import Hilbert16.CleanRoom.Calculus.PlannedRequests
import Hilbert16.CleanRoom.Calculus.RootWideFrame
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.BackgroundJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.DifferentiatedBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.JetGrowth
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanContinuation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanFits
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Planning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
/-! # The constant scalar of a chart has the law of a list

On every chart, with any number of scales, the constant scalar with its constant atlas has the estimates of
the law on every controlled family of its fitted requests, evaluated on the family itself. All columns are
good. The bounds have no sources, so no loss is asked.
Source: `03-separation.tex:91–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–134,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData Hilbert16.OneRateLayers

section Chart

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
  {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)

section Family

variable (R : PacketRequest m n k b) {ι : Type}
  (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
  (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i))

/-- The constant atlas has no source terms. -/
private theorem noSource (src : PacketSourceIndex
    (fittedDifferentiatedBounds C hm E hV hVsub R A seed).toUniformPacketBounds) : False := by
  have count := (fittedDifferentiatedBounds C hm E hV hVsub R A seed).source_count src.member src.sign src.band
    src.atom src.requested src.word src.word_requested src.direction
  have empty : (fittedDifferentiatedBounds C hm E hV hVsub R A seed).sourceCount = 0 := rfl
  rw [empty] at count
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le src.index.isLt count)

/-- Every column of the constant atlas is safe. -/
private theorem everyColumn (i : ι) (u : ℝ) :
    SafeColumn (canonicalEvaluation (A.test i) (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i))
      (fittedDifferentiatedBounds C hm E hV hVsub R A seed).threshold
      (fittedDifferentiatedBounds C hm E hV hVsub R A seed).constant u := by
  have bound := (exists_fitted_background_jet_bound C hm E hV hVsub R).choose_spec
  have large := (logarithmic_scale_large A).choose_spec.2.2 (logarithmic_scale_large A).choose (fun _ h => h)
  exact canonical_safe_column (A.test i) (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i)
    (zero_le_one.trans bound.1) bound.2 (logarithmic_scale_large A).choose u (large.1 i) (large.2 i)

end Family

/-- The joint estimates of repeated constant scalars on one family. -/
private def constantEstimates (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι) {s : ℕ}
    (seed : Fin s → ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i)) :
    FrameEstimates A s (fun _ => FrameAtom.context (initialChartCore C hm E V hV hVsub))
      (fun e i => canonicalEvaluation (A.test i) (initialChartFittedPlan_chart C E hm hV hVsub R) (seed e i))
      (fun _ _ _ _ => True) where
  evaluation e i := canonicalEvaluation (A.test i) (initialChartFittedPlan_chart C E hm hV hVsub R) (seed e i)
  same_lifts _ _ _ _ := rfl
  good_evaluation _ _ := trivial
  growthBound _ := requestGrowthBound E
  growth e L fits := fittedRequestGrowth C hm E hV hVsub R A _ L fits
    (PacketFamilyCoverage.of_bounds (fittedDifferentiatedBounds C hm E hV hVsub R A (seed e)).toUniformPacketBounds)
  bounds e := fittedDifferentiatedBounds C hm E hV hVsub R A (seed e)
  commonThreshold := (logarithmic_scale_large A).choose
  common_threshold_expressions := (logarithmic_scale_large A).choose_spec.1
  common_comparisons_diverge i e he := by
    obtain ⟨t, ht, same⟩ := (logarithmic_scale_large A).choose_spec.1 e he
    rw [same]
    exact A.comparisons_diverge i t ht
  bounds_ready _ _ _ h := h
  crossJoinWeight _ _ := 0
  crossJoinWeight_nonnegative _ _ := le_rfl
  cross_loss _ e' ε _ := by
    refine ⟨0, ⟨[]⟩, fun _ h => (List.not_mem_nil h).elim, fun K H hK _ => ⟨hK, fun _ _ src => ?_⟩⟩
    exact (noSource C hm E hV hVsub R A (seed e') src).elim
  cross_join_room _ e' src := (noSource C hm E hV hVsub R A (seed e') src).elim
  common_join_room := ⟨0, le_rfl, fun _ _ => le_rfl,
    fun e' src => (noSource C hm E hV hVsub R A (seed e') src).elim⟩
  common_safe_columns i a _ _ := ⟨a, ⟨le_rfl, le_add_of_nonneg_right
    (initialChartFittedPlan C E hm hV hVsub R).working.safeIntervalLength_positive.le⟩,
    fun e => everyColumn C hm E hV hVsub R A (seed e) i a⟩

/-- On every column the constant scalar has no exceptional growth. -/
private theorem constantColumns (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i)) (i : ι) (z : ℂ)
    (late : (A.test i).workingAnchor - (initialChartFittedPlan C E hm hV hVsub R).working.backstep ≤ z.re)
    (ready : (fittedDifferentiatedBounds C hm E hV hVsub R A seed).threshold.Ready (A.test i).path z.re) :
    ColumnGrowth (initialChartFittedPlan C E hm hV hVsub R).working
      (canonicalEvaluation (A.test i) (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i))
      (fittedDifferentiatedBounds C hm E hV hVsub R A seed).constant z :=
  let safe := everyColumn C hm E hV hVsub R A seed i z.re
  ⟨fun sign j α word hw below demand _ => safe.growth sign j α word hw z below rfl ⟨late, ready⟩ demand,
    fun sign j α l hl word hw below demand _ =>
      safe.background_growth sign j α l hl word hw z below rfl ⟨late, ready⟩ demand⟩

/-- On every family of a fitted plan the repetitions of the constant scalar are estimated together. -/
private theorem constantServedOn (R : PacketRequest m n k b) {t : ℕ} (ι : Type)
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (seed : Fin (t + 1) → ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i)) :
    ∃ far : RateThreshold m, CommonFar A far ∧
      ServedOn A (fun _ : Fin (t + 1) => FrameAtom.context (initialChartCore C hm E V hV hVsub))
        (fun _ => RequestCuts.ofPlan (initialChartFittedPlan C E hm hV hVsub R)) seed far
        (fun _ => requestGrowthBound E) fun _ => univ := by
  let J := constantEstimates C hm E hV hVsub R A seed
  refine ⟨(logarithmic_scale_large A).choose, fun e he => Or.inl ((logarithmic_scale_large A).choose_spec.2.1 e he),
    _, J, fun _ _ => rfl, fun _ _ c => c.elim, fun i z target => target.2.2, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, ?_, J.growth, ?_⟩
  · intro ε _
    exact ⟨0, ⟨[]⟩, le_rfl, fun _ h => (List.not_mem_nil h).elim,
      fun _ e' src => (noSource C hm E hV hVsub R A (seed e') src).elim⟩
  · exact ⟨(fittedDifferentiatedBounds C hm E hV hVsub R A (seed 0)).constant, fun e i z target _ =>
      constantColumns C hm E hV hVsub R A (seed e) i z target.1 target.2.2⟩

/-- The constant scalar of any chart has served requests for all its repeated lists, over every served chart of
its frame. The fitted plans keep every room inside a fitted room, and a room which fits a request fits its plan. -/
theorem initialChart_servedLaw (Z : ServedChart (initialChartCore C hm E V hV hVsub)) (s : ℕ) :
    ServedLaw Z (fun _ : Fin s => FrameAtom.context (initialChartCore C hm E V hV hVsub)) :=
  plannedRequests_servedLaw Z s (requestGrowthBound E) (initialChartFittedPlan C E hm hV hVsub)
    (fun _ _ => requestGrowthBound_sameShape E) (fittedPlan_joins C hm E hV hVsub)
    (fun _ _ extension => fittedPlan_later C hm E hV hVsub extension)
    (fun R₀ R' _ inside _ => initialChartFittedPlan_keeps C E hm hV hVsub R₀ R' inside)
    (fun _ R' _ _ fit => fittedPlan_fits C hm E hV hVsub _ R' fit)
    (initialChartFittedPlan_ordinary C E hm hV hVsub)
    fun R _ ι A _ _ seed _ _ => constantServedOn C hm E hV hVsub R ι A seed

/-- The germs of the constant scalar need no jets. -/
theorem initialChart_coherent : Coherent (initialChartCore C hm E V hV hVsub) :=
  ⟨0, initialChartCore_coherence C hm E hV hVsub⟩

/-- The constant scalar of a chart with a wide frame has the law of a list as soon as it has its uniform
datum. -/
theorem initialChart_listLaw (wide : WideFrame (initialChartCore C hm E V hV hVsub))
    (uniform : UniformDatumLaw (initialChartCore C hm E V hV hVsub)) :
    ListLaw (initialChartCore C hm E V hV hVsub)
      (fun _ : Fin 1 => FrameAtom.context (initialChartCore C hm E V hV hVsub)) := by
  obtain ⟨Z⟩ := wideFrame_iff_servedChart.mp wide
  exact ⟨single uniform, fun _ => initialChart_coherent C hm E hV hVsub, Z, initialChart_servedLaw C hm E hV hVsub Z 1⟩

end Chart

#print axioms initialChart_servedLaw
#print axioms initialChart_listLaw

end Hilbert16.CleanRoom.JointGrowth
