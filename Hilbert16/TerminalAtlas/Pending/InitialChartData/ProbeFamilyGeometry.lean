import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.PathStart
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeGeometrySpec
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbePaths
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeTestGeometry
/-! # A common geometric tail of the exponential probe tests -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

open private AimedContours.dominanceWeight probeCeiling probeOrdinary StandardKind
  exists_standardThreshold ordinaryRoom_bounded probeCenter probeJet_bounds
  probeMemberRate probeMemberRate_le probeMemberRate_le_tau probeMemberRate_mul_backstep_le
  probeMemberRate_pos probeRate probeRate_compact probe_tail_ready
  rateExpression_eval_eq_of_referenceLog standardKind_diverges tendsto_probeExp_real
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

/-- Select a single tail with all original chart rooms, paths and contexts. -/
theorem exists_probeGeometricTail
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (hX₀_glob : X₀.GlobalRules)
    (P : ℕ → FreePath F) (hP : ProbeChartPaths R T σ₀ X₀ P)
    (Sup : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀)) (hSup : Sup.path = P)
    {J : ℕ} (hJ : 1 ≤ J) (V : ControlledPathVariations X₀ J) (_hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    (hVd : ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (probeOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q))
    (U : UniformPathEstimates V (R.jetOrder + R.taylorOrder))
    (UC : UniformContourConstruction U R.minimumSideWeight 2
      (probeCeiling R))
    (hUC : ∀ q h, (UC.construction q h).geometry.commonStart =
        (V.path q).anchor - seedBackstep R / 2 ∧
      (UC.construction q h).geometry.sideWeight =
        max R.minimumSideWeight (AimedContours.dominanceWeight F))
    : ∃ (q₀ : ℕ) (L : ℝ) (Tf : ℕ → PacketTest F n b R),
      UC.first ≤ q₀ ∧
      (∀ i, L ≤ (V.path (i + q₀)).anchor) ∧
      (∀ i,
        let q := i + q₀
        let t := Tf i
        ProbeGeometrySpec R T σ₀ X₀ UC q t ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - R.backstep)
        (hsa' : (V.path q).anchor - R.backstep < (V.path q).anchor),
        t.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - R.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E t.path t.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open
            Cx.analytic) := by
  classical
  have hB0 : 0 < seedBackstep R := seedBackstep_pos R
  have hB2 : seedBackstep R / 2 = R.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := R.backstep_nonnegative
  obtain ⟨Serr, hSerr⟩ := eventually_atTop.1
    ((tendsto_order.1 UC.error.tends_zero).2 (1 / 4) (by norm_num))
  set L := max (max Serr (Real.log 4)) (Real.log (UC.constant + 1)) +
    seedBackstep R / 2 + 1 with hL_def
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf V).eventually_ge_atTop L)
  set q₀ := max UC.first q₂
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun _ => by omega
  have hlate : ∀ i, L ≤ (V.path (i + q₀)).anchor := by
    intro i
    simpa [Hilbert16.FlagPaths.anchorOf] using hq₂ (i + q₀) (by omega)
  have hmem : ∀ i, ∃ tst : PacketTest F n b R,
      ProbeGeometrySpec R T σ₀ X₀ UC (i + q₀) tst ∧
      (∀ sign j z, z ∈ (tst.geometry.room sign j).domain → ChartLogRegion tst.path j z) ∧
      (∃ (hs' : (V.path (i + q₀)).start ≤
            (V.path (i + q₀)).anchor - R.backstep)
        (hsa' : (V.path (i + q₀)).anchor - R.backstep <
            (V.path (i + q₀)).anchor),
        tst.path = FreePath.withStart (V.path (i + q₀))
          ((V.path (i + q₀)).anchor - R.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E tst.path tst.ordinary.value,
        Cx.region = Sup.region (i + q₀) ∧
        ∀ sign j, tst.geometry.determination sign j =
          chartDetermination E tst.path tst.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
    intro i
    have hL' := hlate i
    have hmx1 := le_max_left (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
    have hmx2 := le_max_right (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
    have hmx3 := le_max_left Serr (Real.log 4)
    have hmx4 := le_max_right Serr (Real.log 4)
    have hC0 := UC.constant_positive
    refine exists_probeTest_geometry R T σ₀ hA' X₀ hX₀_glob P hP Sup hSup V _hVw hVp hVf
      hVd U UC hUC (i + q₀) (hfirst i) ?_ ?_ ?_
    · intro u hu
      exact hSerr u (by linarith)
    · calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    · calc UC.constant < UC.constant + 1 := by linarith
        _ = Real.exp (Real.log (UC.constant + 1)) := (Real.exp_log (by linarith)).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  choose tst htst using hmem
  exact ⟨q₀, L, tst, le_max_left _ _, hlate, htst⟩

end Hilbert16.TerminalAtlas.InitialChartData
