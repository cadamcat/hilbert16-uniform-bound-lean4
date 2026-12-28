import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.BackgroundJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ExactTransitions
import Hilbert16.TerminalAtlas.Pending.InitialChartData.JetGrowth
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SourceDefects
/-! # Uniform bounds on the fitted constant chart atlas -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- On the fixed fitted room, all main and ordinary background jets satisfy
the uniform packet bounds. Every actual source decomposition is empty.
See 04-calculus.tex:46–77,95–109. -/
def fittedUniformBounds (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i)) :
    UniformPacketBounds A (fun i => canonicalEvaluation (A.test i)
      (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i)) := by
  let P := initialChartFittedPlan C E hm hV hVsub R
  let hchart := initialChartFittedPlan_chart C E hm hV hVsub R
  let Ev := fun i => canonicalEvaluation (A.test i) hchart (seed i)
  let M := (exists_fitted_background_jet_bound C hm E hV hVsub R).choose
  have hM1 := (exists_fitted_background_jet_bound C hm E hV hVsub R).choose_spec.1
  have hM := (exists_fitted_background_jet_bound C hm E hV hVsub R).choose_spec.2
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  let K := jetGrowthConstant M
  have hK : 0 < K := jetGrowthConstant_positive M
  let H := (logarithmic_scale_large A).choose
  have hH := (logarithmic_scale_large A).choose_spec.1
  have hlarge := (logarithmic_scale_large A).choose_spec.2.2 H (fun _ h => h)
  have hbelow := hlarge.1
  have henter := hlarge.2
  let safe := fun i u => canonical_safe_column (A.test i) hchart (seed i) hM0 hM H u
    (hbelow i) (henter i)
  have hbackground : ∀ i sign j l w, w ∈ P.working.derivatives → ∀ z,
      z ∈ ((A.test i).geometry.room sign j).domain →
      ‖((Ev i).background sign j l).jet w z‖ ≤ M := by
    intro i sign j l w hw z hz
    rw [canonicalEvaluation_background]
    apply hM l w hw
    have hord : complexOrdinaryPart ((A.test i).input z) = (A.test i).ordinary.value z := by
      ext j
      simp [complexOrdinaryPart, PacketTest.input]
    rw [hord]
    exact ((A.test i).room_ordinary_range hz).2
  refine
    { constant := K
      constant_positive := hK
      threshold := H
      threshold_expressions := hH
      coverage := fun i _ _ => ⟨fun _ _ _ => mem_univ _, fun v _ l _ _ hz =>
        canonicalEvaluation_backgroundRaw_domain (A.test i) hchart (seed i)
          l v.sign v.label v.sign v.owner ((A.test i).ownerRegion_subset_domain _ _ _ hz)⟩
      comparisons_diverge := ?_
      raw_growth := ?_
      side_growth := ?_
      background_raw_growth := ?_
      background_raw_side := ?_
      background_jets := ?_
      safe_columns := ?_
      transition := fun t ht => fittedMainTransition C hm E hV hVsub R A seed t ht H K hK.le
      joinPrecision := 1
      joinPrecision_positive := zero_lt_one
      fringePrecision := 1
      fringePrecision_positive := zero_lt_one
      background_join := ?_
      background_fringe := ?_
      sourceCount := 0
      sourcePrecision := 1
      sourcePrecision_positive := zero_lt_one
      sources := fun i sign j a ha word hw direction =>
        canonicalSourceDecomposition (A.test i) hchart (seed i) sign j a ha word direction H
      source_count := by intros; exact le_rfl
      source_precision := by intro i sign j a ha word hw direction q; exact Fin.elim0 q
      source_prefactor := by intro i sign j a ha word hw direction q; exact Fin.elim0 q
      source_cost_lower := by intro i sign j a ha word hw direction q; exact Fin.elim0 q }
  · intro i e he
    obtain ⟨t, ht, hte⟩ := hH e he
    rw [hte]
    exact A.comparisons_diverge i t ht
  · intro i sign j α word hw z hz
    exact ((safe i z.re).growth sign j α word hw z hz.1.1 rfl hz.1.2 hz.2).trans
      (le_add_of_nonneg_right (mul_nonneg hK.le ((A.test i).path.enteringExceptional_nonnegative j)))
  · intro i sign j α word hw z hz hd
    exact (safe i z.re).growth sign j α word hw z
      (BandRoom.fringe_subset_belowSide _ hz.1) rfl hz.2 hd
  · intro i sign j α l hl word hw z hz hr hd
    exact ((safe i z.re).background_growth sign j α l hl word hw z hz rfl hr hd).trans
      (le_add_of_nonneg_right (mul_nonneg hK.le ((A.test i).path.enteringExceptional_nonnegative j)))
  · intro i sign j α l hl word hw z hz hr hd
    exact (safe i z.re).background_growth sign j α l hl word hw z
      (BandRoom.fringe_subset_belowSide _ hz) rfl hr hd
  · exact ⟨M, fun i sign j l word hw z hz _ => hbackground i sign j l word hw z hz.1⟩
  · intro i a ha hr
    exact ⟨a, ⟨le_rfl, le_add_of_nonneg_right P.working.safeIntervalLength_positive.le⟩, safe i a⟩
  · intro i sign j hj l z hz hr
    change ‖((canonicalEvaluation _ _ _).background _ _ _).jet [] z -
      ((canonicalEvaluation _ _ _).background _ _ _).jet [] z‖ ≤ _
    rw [canonicalEvaluation_background, canonicalEvaluation_background, sub_self, norm_zero]
    exact mul_nonneg hK.le (Real.exp_pos _).le
  · intro i sign j hj l z hz hr
    change ‖((canonicalEvaluation _ _ _).background _ _ _).jet [] z -
      ((canonicalEvaluation _ _ _).background _ _ _).jet [] z‖ ≤ _
    rw [canonicalEvaluation_background, canonicalEvaluation_background, sub_self, norm_zero]
    exact mul_nonneg hK.le (Real.exp_pos _).le

/-- The fitted initial response uses only numerical comparisons of band logarithms. -/
theorem fittedUniformBounds_threshold_logarithmic (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i)) :
    ∀ e ∈ (fittedUniformBounds C hm E hV hVsub R A seed).threshold.comparisons,
      ∃ j, e.1 = .logarithm j :=
  (logarithmic_scale_large A).choose_spec.2.1

end Hilbert16.TerminalAtlas.InitialChartData
