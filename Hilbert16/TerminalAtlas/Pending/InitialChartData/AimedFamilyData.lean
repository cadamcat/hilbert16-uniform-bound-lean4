import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.PathEstimates
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.PathStart
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedControlledGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedOrderData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedPaths
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedTestGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedVariations
import Hilbert16.TerminalAtlas.Pending.InitialChartData.FamilyCommonStarts
/-! # Actual aimed families with every-order common chart starts -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

open private exists_aimedPaths aimedCeiling aimedCeiling_pos aimedOrdinary
  AimedContours.dominanceWeight AimedContours.exists_uniformContours_seed
  StandardKind
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- Reanchored paths, their actual controlled tests and the retained chart
geometry through a strict subsequence of prescribed future targets. -/
structure AimedFamilyData (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) where
  flag : FlagSequence F
  saturated : Saturated flag
  targetIndex : ℕ → ℕ
  targetIndex_strict : StrictMono targetIndex
  paths : ExplicitFlagPaths flag (seedBackstep R)
  global_rules : paths.GlobalRules
  paths_domain : ∀ q, (paths.path q).domain = {z : ℂ | (paths.path q).start < z.re}
  hits : ∀ q l, (paths.path q).freeLog (((paths.path q).anchor + (q : ℝ) : ℝ) : ℂ) l =
    ((Real.log (T.flag.scale (targetIndex q) (F.freeNode l)) : ℝ) : ℂ)
  supply : ChartVariationSupply E paths (aimedOrdinary T targetIndex paths)
  order : ℕ
  variation : ControlledPathVariations paths order
  width : variation.width = supply.width
  same_path : variation.path = supply.path
  first : variation.first = supply.first
  determination : ∀ q sign j, variation.determination q sign j =
    chartDetermination E (variation.path q) (aimedOrdinary T targetIndex paths q)
      (supply.region q) (supply.region_open q) (supply.analytic q)
  estimates : UniformPathEstimates variation (R.jetOrder + R.taylorOrder)
  contours : UniformContourConstruction estimates R.minimumSideWeight 2 (aimedCeiling R)
  indexStart : ℕ
  first_before : contours.first ≤ indexStart
  late : ∀ i, 2 * seedRate R ≤ (variation.path (i + indexStart)).anchor
  family : ControlledPacketTests F b R ℕ
  threshold_kind : ∀ e ∈ family.threshold.comparisons, StandardKind e.1
  forward : family.UniformForwardThresholds
  geometry : ∀ i, AimedGeometrySpec R T targetIndex paths contours (i + indexStart) (family.test i)
  log_region : ∀ i sign j z, z ∈ ((family.test i).geometry.room sign j).domain →
    ChartLogRegion (family.test i).path j z
  clipped : ∀ i, ∃ (hs : (variation.path (i + indexStart)).start ≤
        (variation.path (i + indexStart)).anchor - R.backstep)
      (hsa : (variation.path (i + indexStart)).anchor - R.backstep <
        (variation.path (i + indexStart)).anchor),
      (family.test i).path = FreePath.withStart (variation.path (i + indexStart))
        ((variation.path (i + indexStart)).anchor - R.backstep) hs hsa
  context : ∀ i, ∃ Cx : ChartPathContext E (family.test i).path (family.test i).ordinary.value,
    Cx.region = supply.region (i + indexStart) ∧ ∀ sign j,
      (family.test i).geometry.determination sign j = chartDetermination E (family.test i).path
        (family.test i).ordinary.value Cx.region Cx.region_open Cx.analytic
  starts : ChartFamilyStarts E family.test

/-- The native aimed family uses the same fixed power-two outer barrier
after passage to the controlled tail.
Source: 02-flags.tex:602 to 619; 03-separation.tex:1335 to 1392. -/
theorem aimedFamilyData_sidePower_exists (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R)
    (hchart : R.ordinary.larger ⊆ E.domain)
    (hroom : ∀ t : Space n, complexify t ∈ R.ordinary.larger → t ∈ Metric.ball b E.radius) :
    ∃ D : AimedFamilyData R T, ∀ q, (D.family.test q).geometry.sidePower = 2 := by
  classical
  have hB0 := seedBackstep_pos R
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hglobal, hdomain, hhit⟩ :=
    exists_aimedPaths T.flag T.flag_saturated hm (seedBackstep R) hB0
  obtain ⟨P, hP⟩ := exists_aimedChartPaths R T hchart hroom σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_aimedPaths R T hchart σ₀ hA' X₀ hdomain P hP
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀
    (R.jetOrder + R.taylorOrder)
  obtain ⟨W, hWw, hWp, hWf, hWd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU W
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    R.minimumSideWeight 2 R.minimumSideWeight_positive ⟨le_rfl, by norm_num⟩
    (aimedCeiling R) (aimedCeiling_pos R) hA' (by omega)
  obtain ⟨qBase, TfBase, hBaseFirst, hBaseKind, hBaseForward, hBaseGeometry⟩ :=
    exists_aimedControlledFamily_geometry_sidePower R T σ₀ hA' X₀ hglobal P hP Sup hSup
      (by omega) W hWw hWp hWf hWd U UC hUC
  obtain ⟨shift, hshift⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf W).eventually_ge_atTop (2 * seedRate R))
  let q₀ := shift + qBase
  let Tf := TfBase.reindex (fun i : ℕ => i + shift)
  have hfirst : UC.first ≤ q₀ := by dsimp [q₀]; omega
  have hlate : ∀ i, 2 * seedRate R ≤ (W.path (i + q₀)).anchor := by
    intro i
    simpa [Hilbert16.FlagPaths.anchorOf] using hshift (i + q₀) (by dsimp [q₀]; omega)
  have hgeo : ∀ i,
      AimedGeometrySpec R T σ₀ X₀ UC (i + q₀) (Tf.test i) ∧
      (∀ sign j z, z ∈ ((Tf.test i).geometry.room sign j).domain →
        ChartLogRegion (Tf.test i).path j z) ∧
      (∃ (hs : (W.path (i + q₀)).start ≤ (W.path (i + q₀)).anchor - R.backstep)
        (hsa : (W.path (i + q₀)).anchor - R.backstep < (W.path (i + q₀)).anchor),
        (Tf.test i).path = FreePath.withStart (W.path (i + q₀))
          ((W.path (i + q₀)).anchor - R.backstep) hs hsa) ∧
      ∃ Cx : ChartPathContext E (Tf.test i).path (Tf.test i).ordinary.value,
        Cx.region = Sup.region (i + q₀) ∧ ∀ sign j,
          (Tf.test i).geometry.determination sign j = chartDetermination E (Tf.test i).path
            (Tf.test i).ordinary.value Cx.region Cx.region_open Cx.analytic := by
    intro i
    simpa only [Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc]
      using (hBaseGeometry (i + shift)).2
  have hstarts : ChartFamilyStarts E Tf.test :=
    chartFamilyStarts_of_orderData Sup.width_large fun N =>
      aimedOrderData_exists R T σ₀ hA' X₀ Sup W hWw hWp hWf UC q₀ hfirst Tf
        (fun i => (hgeo i).1) (fun i => (hgeo i).2.2.1) (fun i => (hgeo i).2.2.2) N
  refine ⟨{
    flag := A'
    saturated := hA'
    targetIndex := σ₀
    targetIndex_strict := hσ₀
    paths := X₀
    global_rules := hglobal
    paths_domain := hdomain
    hits := hhit
    supply := Sup
    order := J
    variation := W
    width := hWw
    same_path := hWp
    first := hWf
    determination := hWd
    estimates := U
    contours := UC
    indexStart := q₀
    first_before := hfirst
    late := hlate
    family := Tf
    threshold_kind := hBaseKind
    forward := by
      intro H hH bk hbk
      obtain ⟨q, hq⟩ := hBaseForward H hH bk hbk
      exact ⟨q, fun i hi => hq (i + shift) (by omega)⟩
    geometry := fun i => (hgeo i).1
    log_region := fun i => (hgeo i).2.1
    clipped := fun i => (hgeo i).2.2.1
    context := fun i => (hgeo i).2.2.2
    starts := hstarts }, ?_⟩
  intro q
  exact (hBaseGeometry (q + shift)).1

/-- Every target sequence in an admitted ordinary chart room has a genuine
aimed family, with the exact source paths and regions retained at every order.
Source: 02-flags.tex:602 to 619. -/
theorem aimedFamilyData_exists (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R)
    (hchart : R.ordinary.larger ⊆ E.domain)
    (hroom : ∀ t : Space n, complexify t ∈ R.ordinary.larger → t ∈ Metric.ball b E.radius) :
    Nonempty (AimedFamilyData R T) := by
  obtain ⟨D, _⟩ := aimedFamilyData_sidePower_exists R T hchart hroom
  exact ⟨D⟩

end Hilbert16.TerminalAtlas.InitialChartData
