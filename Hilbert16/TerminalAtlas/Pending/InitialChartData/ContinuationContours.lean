import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Pending.BandCompatibleConst
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.OneRateLayers.PathSupply.RetainedContours
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RetainedConstants
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RetainedGeometry
/-! # Continuation of selected tests on the same chart path -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- Later contour estimates keep the original good contours at retained
joins and leave room for a chart cut and the subsequent ordinary tail. -/
theorem continuationContours {R W : PacketRequest m n k b}
    (hm : 0 < m) (t : PacketTest F n b R)
    (Cx : ChartPathContext E t.path t.ordinary.value)
    (heps : ∀ j, t.geometry.epsilon j ≤ 1 / 2)
    (hdet : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic)
    (hlater : LaterRequestExtension R W) :
    ∃ (S₁ : ℝ) (H : PathEstimates t.path
        (fun _ _ => chartDetermination E t.path t.ordinary.value
          Cx.region Cx.region_open Cx.analytic)
        (W.jetOrder + W.taylorOrder) Cx.width S₁) (G : AngularGeometry t.path),
      t.geometry.commonStart ≤ G.commonStart ∧ t.geometry.constant ≤ G.constant ∧
      (∀ sign j, G.determination sign j =
        chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic) ∧
      W.jetOrder + W.taylorOrder ≤ G.jetOrder ∧
      W.minimumSideWeight ≤ G.sideWeight ∧ G.sidePower + 2 ≤ (G.bufferPower : ℝ) ∧
      (∀ j, G.epsilon j ≤ W.maximumJoinEpsilon j ∧ G.epsilon j ≤ 1 / 2) ∧
      (∀ j ∈ R.retainedJoins, G.epsilon j = t.geometry.epsilon j) ∧
      (∀ sign j, j ∈ R.retainedJoins → ∀ u, G.commonStart < u →
        (G.room sign j).good u = (t.geometry.room sign j).good u) ∧
      (∀ sign j, (G.room sign j).domain ⊆ angularRange t.path j Cx.width S₁) ∧
      (∀ sign j u, G.commonStart < u →
        (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u ∧
        (G.room sign j).sideWidth u ≤
          2 / (G.constant * t.path.rate j u * (1 + t.path.referenceLog j u) ^ G.bufferPower)) ∧
      (∀ sign j, j.val = 0 → ∀ u, G.commonStart < u →
        -(1 / t.path.rate j u) ≤ (G.room sign j).lower u) := by
  classical
  obtain ⟨S₁, hS₁, ⟨H⟩⟩ := Cx.estimates (W.jetOrder + W.taylorOrder) t.geometry.commonStart
  let joins := R.retainedJoins
  let ceil : Fin m → ℝ := fun j =>
    if j ∈ joins then t.geometry.epsilon j else min (W.maximumJoinEpsilon j) (1 / 2)
  have hceil_pos : ∀ j, 0 < ceil j := by
    intro j
    by_cases hj : j ∈ joins
    · simp only [ceil, if_pos hj]; exact t.geometry.epsilon_positive j
    · simp only [ceil, if_neg hj]
      exact lt_min (W.maximumJoinEpsilon_positive j) (by norm_num)
  have hceil_le : ∀ j, ceil j ≤ W.maximumJoinEpsilon j ∧ ceil j ≤ 1 / 2 := by
    intro j
    by_cases hj : j ∈ joins
    · simp only [ceil, if_pos hj]
      exact ⟨(t.join_epsilon_guard j).trans (hlater.2.1 j hj), heps j⟩
    · simp only [ceil, if_neg hj]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have hdetD : ∀ sign j, t.geometry.determination sign j = (fun _ _ => chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic) sign j := hdet
  obtain ⟨WC, hWC⟩ := flag_retained_contours_of_compatible H Cx.width_large t.geometry hdetD
    W.minimumSideWeight 2 W.minimumSideWeight_positive ⟨le_rfl, by norm_num⟩ ceil hceil_pos
    joins (fun j hj => if_pos hj) (fun j _ => heps j) ⟨S₁, bandCompatible_of_const H⟩
  let Gwide := Retained.enlargeConstant WC.geometry
    (max WC.geometry.constant t.geometry.constant) (le_max_left _ _)
  obtain ⟨G₁, hG₁s, hG₁d, hG₁w, hG₁p, hG₁e, hG₁c, hG₁err, hG₁j, hG₁pl, hG₁b, hG₁r, hG₁cut,
    hG₁low⟩ := AngularGeometry.exists_chartCut Gwide
  have hG₁det : ∀ sign j, G₁.determination sign j = (chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic) := fun sign j => by
    rw [hG₁d]
    exact WC.determination sign j
  have hS1 : S₁ ≤ WC.geometry.commonStart := by
    have h := WC.starts true ⟨0, hm⟩
    rw [WC.geometry.common_start] at h
    exact h
  have holdStart : t.geometry.commonStart ≤ G₁.commonStart := by
    calc
      t.geometry.commonStart ≤ S₁ := hS₁
      _ ≤ WC.geometry.commonStart := hS1
      _ = Gwide.commonStart := rfl
      _ = G₁.commonStart := hG₁s.symm
  refine ⟨S₁, H, G₁, holdStart, ?_, hG₁det, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hG₁c]
    exact le_max_right _ _
  · rw [hG₁j]
    exact WC.order
  · rw [hG₁w]
    exact WC.side_weight
  · have hp : G₁.sidePower = 2 := hG₁p.trans WC.side_power
    have hb : G₁.bufferPower = max Gwide.bufferPower 6 := hG₁b
    rw [hp, hb]
    have h4 : 4 ≤ max Gwide.bufferPower 6 := (by omega)
    exact_mod_cast h4
  · intro j
    rw [hG₁e]
    exact ⟨(WC.epsilon_bound j).trans (hceil_le j).1,
      (WC.epsilon_bound j).trans (hceil_le j).2⟩
  · intro j hj
    rw [hG₁e]
    exact (hWC j hj).1
  · intro sign j hj u hu
    rw [(hG₁r sign j).1]
    apply (hWC j hj).2 sign u
    rw [WC.geometry.common_start]
    change Gwide.commonStart < u
    rw [← hG₁s]
    exact hu
  · intro sign j z hz
    exact WC.broad_range sign j ((hG₁r sign j).2 hz)
  · intro sign j u hu
    exact hG₁cut sign j u hu
  · intro sign j hj u hu
    exact hG₁low sign j hj u hu

end Hilbert16.TerminalAtlas.InitialChartData
