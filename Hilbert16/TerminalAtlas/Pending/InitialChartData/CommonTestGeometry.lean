import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Regime
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonGeometryData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonOrdinaryContinuation
/-! # Chart rooms and determinations on the common shifted tests -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.FlagContours
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {Tag : Type} {core : PacketCore Tag F n b}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R}
  {Av : PacketAvailability core plan} {R W : PacketRequest m n k b}
  {S : SelectedHistoryFamily Av 2 R}

/-- The common shifted tests retain the chart rooms, logarithm region and
actual chart context, with full ordinary strips and the old room widths. -/
theorem commonContinuationTest_properties (D : CommonContinuationGeometry E S W)
    (O : CommonContinuationOrdinary D)
    (hval : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ W.ordinary.larger)
    (hrooms0 : ∀ q, ChartTestRooms E (S.family.test q)) :
    let t' := commonContinuationTest D O hval
    (∀ x, ChartTestRooms E (t' x)) ∧
    (∀ x sign j z, z ∈ ((t' x).geometry.room sign j).domain →
      ChartLogRegion (t' x).path j z) ∧
    (∀ x, ∃ Cx : ChartPathContext E (t' x).path (t' x).ordinary.value,
      ∀ sign j, (t' x).geometry.determination sign j =
        chartDetermination E (t' x).path (t' x).ordinary.value Cx.region
          Cx.region_open Cx.analytic) ∧
    (∀ x z, (t' x).geometry.commonStart < z.re →
      |z.im| < (t' x).ordinary.halfWidth → z ∈ (t' x).ordinary.domain) ∧
    (∀ x sign j z, z ∈ ((t' x).geometry.room sign j).domain →
      |z.im| < (t' x).ordinary.halfWidth) := by
  let t' := commonContinuationTest D O hval
  have hold := commonGeometry_oldStart S
  have hslack := commonGeometry_slack D
  let O' := O.ordinary
  have hO'd := O.domain_eq
  have hO'v := O.value_eq
  have hO's := O.start_eq
  have hO'h := O.width_eq
  have hlow : ∀ x sign (j : Fin m), j.val = 0 → ∀ u, (D.geometry x).commonStart < u →
      -(1 / (t' x).path.rate j u) ≤ ((D.geometry x).room sign j).lower u := by
    intro x sign j hj u hu
    rcases hrooms0 x.2 with ⟨-, -, -, hlow0⟩
    have hold' : ((S.family.test x.2).geometry.room sign j).start < u := by
      rw [(S.family.test x.2).geometry.common_start sign j]
      have := hold x.2
      have := hslack x
      rw [D.geometry_start x] at hu
      linarith
    exact (hlow0 sign j hj u hold').trans (D.geometry_cut x sign j u hu).2.2
  have hrooms : ∀ x, ChartTestRooms E (t' x) := by
    intro x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z _ l
      rw [D.geometry_determination x sign j, hO'v x]
      rfl
    · intro sign j u hu
      rw [(D.geometry x).common_start sign j] at hu
      have h := D.geometry_cut x sign j u hu
      change ((D.geometry x).room sign j).upper u ≤
          ((D.geometry x).room sign j).side u + 2 * ((D.geometry x).room sign j).sideWidth u ∧
        ((D.geometry x).room sign j).sideWidth u ≤
          2 / ((D.geometry x).constant * (S.family.test x.2).path.rate j u *
            (1 + (S.family.test x.2).path.referenceLog j u) ^ (D.geometry x).bufferPower)
      rw [D.geometry_constant x, D.geometry_buffer x]
      exact ⟨h.1, h.2.1⟩
    · rw [D.geometry_sidePower x, D.geometry_buffer x]
      have h4 := (S.family.test x.2).geometry.sidePower_upper
      have h8 : (8 : ℝ) ≤ (D.bufferPower : ℝ) := by exact_mod_cast D.buffer_large
      linarith
    · intro sign j hj u hu
      rw [(D.geometry x).common_start sign j] at hu
      exact hlow x sign j hj u hu
  have hlog : ∀ x sign j z, z ∈ ((t' x).geometry.room sign j).domain →
      ChartLogRegion (t' x).path j z := by
    intro x sign j z hz
    refine chartRooms_logRegion_of (D.geometry x) (D.geometry_determination x) (hlow x)
      (D.geometry x).commonStart ?_ sign j z hz ?_
    · intro u hu
      refine ⟨⟨?_, fun i => ?_⟩, hu⟩
      · rw [D.geometry_error x]
        have hfu := D.far x u (by rw [D.geometry_start x] at hu; linarith)
        exact lt_of_le_of_lt (D.geometryError_small u (by linarith)) (by norm_num)
      · have hR := D.regime x u (by rw [D.geometry_start x] at hu; linarith)
        have h1 := hR.rate_lower i
        have h2 := hR.f_ge i
        linarith
    · have h := hz.1
      rwa [(D.geometry x).common_start sign j] at h
  have hcx : ∀ x, ∃ Cx : ChartPathContext E (t' x).path (t' x).ordinary.value,
      ∀ sign j, (t' x).geometry.determination sign j =
        chartDetermination E (t' x).path (t' x).ordinary.value Cx.region
          Cx.region_open Cx.analytic := by
    intro x
    obtain ⟨Cx', hregion⟩ := ChartPathContext.congr (hO'v x).symm (D.controls x.2).context
    refine ⟨Cx', fun sign j => ?_⟩
    rw [D.geometry_determination x sign j]
    exact chartDetermination_congr E _ (hO'v x).symm hregion.symm _ _ _ _
  have hstrip : ∀ x (z : ℂ), (t' x).geometry.commonStart < z.re →
      |z.im| < (t' x).ordinary.halfWidth → z ∈ (t' x).ordinary.domain := by
    intro x z hz hw
    rw [hO'h x] at hw
    rw [hO'd x]
    refine ⟨S.family.ordinary_forward_strip x.2 z ?_ ?_ hw, ?_⟩
    · rw [D.geometry_start x] at hz
      linarith [hold x.2, hslack x, hz]
    · change (D.geometry x).commonStart < z.re at hz
      rw [D.geometry_start x] at hz
      linarith [hslack x, hz]
    · change (D.geometry x).commonStart < z.re at hz
      show (D.geometry x).commonStart - 1 < z.re
      linarith
  have hwidth : ∀ x sign j z, z ∈ ((t' x).geometry.room sign j).domain →
      |z.im| < (t' x).ordinary.halfWidth := by
    intro x sign j z hz
    rw [hO'h x]
    exact S.family.ordinary_room_width x.2 sign j z (D.geometry_rooms x sign j z hz).1
  exact ⟨hrooms, hlog, hcx, hstrip, hwidth⟩

end Hilbert16.TerminalAtlas.InitialChartData
