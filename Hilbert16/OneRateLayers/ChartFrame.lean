import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.AtlasRegime
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict
import Hilbert16.OneRateLayers.Pending.ConstantCoeffExponent
import Hilbert16.OneRateLayers.Pending.FlagBackgroundGerm
import Hilbert16.OneRateLayers.Pending.FlagLogAnalytic
import Hilbert16.OneRateLayers.Pending.FlagLogDomainOpen
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
/-!
# Chart dispersals in chart frames

The chart part of a flag atlas is the chart frame of `Hilbert16.Blueprint`:
its logarithms and background packets are the frame definitions, with the
regularity of every chart extension. A chart dispersal is therefore a packet
in the chart frame of its extension and free domain, and, by restriction, in
every chart frame inside its own.

Source: `02-flags.tex:25–49`; `04-calculus.tex:90–158`; `11-counting.tex:838–871`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- Every chart extension has the regularity of its chart frame. -/
theorem flagChartRegular (E : FlagChartExtension C) : FlagChartRegular E where
  log_open := isOpen_flagLogDomain E
  log_analytic := analyticOnNhd_flagLogarithms E
  preimage_open := isOpen_complexOrdinaryPreimage E.domain_open
  background_analytic := fun l => analyticOnNhd_comp_complexOrdinaryPart (E.background_analytic l)
  background_germ := flagBackground_germ E
  constant_coefficient := constantHom_coeff_exponent

/-- The chart logarithm is the frame logarithm. -/
theorem flagLogarithm_eq_frame (E : FlagChartExtension C) (hE : FlagChartRegular E) (i : Fin m) :
    flagLogarithm E i = flagFrameLogarithm E hE i := rfl

/-- The chart background packet is the frame background packet. -/
theorem flagBackgroundAtlas_eq_frame (E : FlagChartExtension C) (hE : FlagChartRegular E)
    (l : Fin m) : flagBackgroundAtlas E l = flagFrameBackgroundAtlas E hE l := rfl

namespace ChartDispersal

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- A chart dispersal is a packet in the chart frame of its extension and free
domain, with its array. -/
theorem exists_chartFramePacket (X : ChartDispersal A word array E) :
    ∃ Q : ChartFramePacket A word E X.freeDomain, Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) := by
  let Y := X.toFlagRawJet.toAtlas X.nodes_pos
  obtain ⟨W⟩ := Y.nonempty_regime
  obtain ⟨D, hD, hstates, hkeeps⟩ := X.exists_packetData_of_regime W
  exact ⟨{ core := X.core
           data := D
           cutoff_values := X.cutoff_values
           cutoff_tags := X.cutoff_tags
           chart_domain := Y.chart_domain
           scale_identity := Y.scale_identity
           background_identity := Y.background_identity
           reference_covered := Y.reference_covered
           actual_jet := Y.actual_jet
           regular := flagChartRegular E
           comparisons := by rw [hD]; exact X.plan_comparisons
           states := by
             intro h
             obtain ⟨hbg, hrooms, R₀, hR₀⟩ := hstates h
             exact ⟨hbg, hrooms, R₀, by simpa only [hD] using hR₀⟩
           logarithm_frame := rfl
           backgroundAtlas_frame := rfl
           realLift_frame := rfl
           ordinaryDomain_frame := rfl
           freeDomain_frame := rfl
           coverageBox := X.coverageBox
           coverageBox_open := X.coverageBox_open
           coverageBox_germ := X.coverageBox_germ
           plan_coverageBox := by
             rw [hD]
             exact X.plan_coverageBox
           family_coverage := by
             rw [hD]
             exact X.family_coverage
           coverage := by
             rw [hD]
             exact X.coverage
           coverage_chart := X.coverage_chart
           plan_keeps := by
             rw [hD]
             exact X.plan_keeps
           plan_fits := by
             rw [hD]
             exact X.plan_fits
           plan_items := by
             rw [hD]
             exact X.plan_items
           plan_held := by
             rw [hD]
             exact X.plan_held
           plan_joinControls := by
             rw [hD]
             intro R
             have hl := X.plan_later R R ⟨PacketRequest.refines_refl R, fun _ _ => le_rfl,
               fun _ hp => hp, le_rfl, le_rfl, fun _ hr hn => absurd hr hn, fun _ ht _ => ht⟩
             exact ⟨X.plan_joins R, fun j hj => le_antisymm ((X.plan R).refines.2.2.2.2.2.1 j)
               (hl.2.1 j hj), hl.2.2.2.2.2.1⟩
           planned_keeps := hkeeps
           growthBound := X.growthBound
           growthBound_sameShape := X.growthBound_sameShape
           chart_bounds := by
             rw [hD]
             exact X.chart_bounds
           growthJetOrder := X.growthJetOrder
           growthJetOrder_le_plan := by
             rw [hD]
             exact X.plan_growthJetOrder
           growthSideWeight := X.growthSideWeight
           growthSideWeight_le_plan := by
             rw [hD]
             exact X.plan_growthSideWeight
           columnStructure := by
             rw [hD]
             exact X.columnStructure
           growth := fun R ι Tf Ev L hq hw _ hrooms hbg hL =>
             X.growth R ι Tf Ev L hq hw hrooms hbg hL }, X.tree_array, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A chart dispersal realizes its array in every chart frame inside its own. -/
theorem chartFramed (X : ChartDispersal A word array E) : ChartFramed A word array := by
  refine ⟨E, X.freeDomain, X.freeDomain_open, X.reference_free, fun E' hE' V hVopen hV hVref => ?_⟩
  obtain ⟨Y, hY⟩ := X.exists_restrict hE' hVopen hV hVref
  exact hY ▸ Y.exists_chartFramePacket

end ChartDispersal

end Hilbert16.OneRateLayers
