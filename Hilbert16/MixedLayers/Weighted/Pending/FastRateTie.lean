import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.OneRateLayers.ChartRestriction
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ## The differentiated row identity -/

/-- Three dependent nodes whose coefficient rows tie: the rate of the first is the sum of the rates
of the other two plus the derivative of the background combination. Source: `08-mixed.tex:118–127`. -/
private theorem rate_eq_rate_add_deriv_background {P : FreePath F} {i o kr : Fin m}
    (hi : i ∉ Set.range F.freeNode) (ho : o ∉ Set.range F.freeNode)
    (hk : kr ∉ Set.range F.freeNode) (htie : F.coefficient i = F.coefficient o + F.coefficient kr)
    {u : ℝ} (hu : P.start < u) :
    P.rate i u = P.rate o u + P.rate kr u +
      deriv (fun v => P.referenceBackground v i - P.referenceBackground v o -
        P.referenceBackground v kr) u := by
  have hsum : ∀ v : ℝ, P.start < v →
      (∑ l, F.coefficient i l * Real.exp (P.referenceLog l v)) =
        (∑ l, F.coefficient o l * Real.exp (P.referenceLog l v)) +
          ∑ l, F.coefficient kr l * Real.exp (P.referenceLog l v) := by
    intro v _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : F.coefficient i l = F.coefficient o l + F.coefficient kr l := by
      have := congrFun htie l
      simpa only [Pi.add_apply] using this
    rw [hl, add_mul]
  have hfun : P.referenceLog i =ᶠ[nhds u] fun v =>
      P.referenceLog o v + P.referenceLog kr v +
        (P.referenceBackground v i - P.referenceBackground v o - P.referenceBackground v kr) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [P.dependent_agreement i v hv hi, P.dependent_agreement o v hv ho,
      P.dependent_agreement kr v hv hk, hsum v hv]
    ring
  have hdo : DifferentiableAt ℝ (P.referenceLog o) u :=
    (P.referenceLog_smooth o).differentiable (by simp) u
  have hdk : DifferentiableAt ℝ (P.referenceLog kr) u :=
    (P.referenceLog_smooth kr).differentiable (by simp) u
  have hbi : DifferentiableAt ℝ (fun v => P.referenceBackground v i) u :=
    (contDiff_pi.mp P.referenceBackground_smooth i).differentiable (by simp) u
  have hbo : DifferentiableAt ℝ (fun v => P.referenceBackground v o) u :=
    (contDiff_pi.mp P.referenceBackground_smooth o).differentiable (by simp) u
  have hbk : DifferentiableAt ℝ (fun v => P.referenceBackground v kr) u :=
    (contDiff_pi.mp P.referenceBackground_smooth kr).differentiable (by simp) u
  have hβ : HasDerivAt (fun v => P.referenceBackground v i - P.referenceBackground v o -
      P.referenceBackground v kr)
      (deriv (fun v => P.referenceBackground v i) u - deriv (fun v => P.referenceBackground v o) u -
        deriv (fun v => P.referenceBackground v kr) u) u :=
    (hbi.hasDerivAt.sub hbo.hasDerivAt).sub hbk.hasDerivAt
  have hR : HasDerivAt (fun v => P.referenceLog o v + P.referenceLog kr v +
      (P.referenceBackground v i - P.referenceBackground v o - P.referenceBackground v kr))
      (P.rate o u + P.rate kr u +
        (deriv (fun v => P.referenceBackground v i) u - deriv (fun v => P.referenceBackground v o) u -
          deriv (fun v => P.referenceBackground v kr) u)) u :=
    (hdo.hasDerivAt.add hdk.hasDerivAt).add hβ
  simp only [FreePath.rate] at hR ⊢
  rw [hfun.deriv_eq, hR.deriv, ← hβ.deriv]

/-- A three-term difference from three one-sided bounds. -/
private theorem abs_sub_sub_le {a b c K : ℝ} (ha : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K) :
    |a - b - c| ≤ 3 * K := by
  have hK : 0 ≤ K := (abs_nonneg a).trans ha
  have h1 : |a - b| ≤ 2 * K := by
    have h := abs_sub a b
    have ha' := abs_nonneg a
    have hb' := abs_nonneg b
    linarith
  have h2 : |a - b - c| ≤ |a - b| + |c| := abs_sub _ _
  have hc' := abs_nonneg c
  linarith

/-- The rate tie of the three row-tied nodes from a common first-jet bound of the real backgrounds of
the paths. The row tie of the reference logarithms is exact, so its derivative is the derivative of
the background combination; the common control that the estimates of a packet test provide is a
bound of this first jet. Source: `08-mixed.tex:118–127,652–655`. -/
private theorem rate_tie_of_background_deriv {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (j : Fin m) (W : PacketRequest m n k b) (M : ℝ) (pw : ℕ) (εm : VanishingModulus) {Kb : ℝ}
    (hKb : ∀ (T : PacketTest F n b W),
      ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
      ∀ u : ℝ, T.geometry.commonStart < u → ∀ l : Fin m,
        |deriv (fun v => T.path.referenceBackground v l) u| ≤ Kb) :
    ∃ (Kr : ℝ) (H : RateThreshold m), (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            T.path.rate (g.leadingNode 1) z.re ≤
              T.path.rate (g.leadingNode (otherMixedClock 1)) z.re +
                T.path.rate g.ratioNode z.re + Kr := by
  refine ⟨3 * |Kb|, ⟨[]⟩, ?_, ?_⟩
  · intro e he
    simp only [List.not_mem_nil] at he
  · intro T hT sign z hz _
    have hcs : T.geometry.commonStart < z.re := by
      rw [← T.geometry.common_start sign j]
      exact hz.1
    have hu : T.path.start < z.re := lt_of_le_of_lt T.geometry.path_start hcs
    have hid := rate_eq_rate_add_deriv_background (P := T.path) (g.leading_dependent 1)
      (g.leading_dependent _) g.ratio_dependent g.log_row_tie hu
    have hb1 := hKb T hT z.re hcs (g.leadingNode 1)
    have hb0 := hKb T hT z.re hcs (g.leadingNode (otherMixedClock 1))
    have hbk := hKb T hT z.re hcs g.ratioNode
    have hd1 : DifferentiableAt ℝ (fun v => T.path.referenceBackground v (g.leadingNode 1)) z.re :=
      (contDiff_pi.mp T.path.referenceBackground_smooth _).differentiable (by simp) z.re
    have hd0 : DifferentiableAt ℝ
        (fun v => T.path.referenceBackground v (g.leadingNode (otherMixedClock 1))) z.re :=
      (contDiff_pi.mp T.path.referenceBackground_smooth _).differentiable (by simp) z.re
    have hdk : DifferentiableAt ℝ (fun v => T.path.referenceBackground v g.ratioNode) z.re :=
      (contDiff_pi.mp T.path.referenceBackground_smooth _).differentiable (by simp) z.re
    have hdβ : HasDerivAt (fun v => T.path.referenceBackground v (g.leadingNode 1) -
        T.path.referenceBackground v (g.leadingNode (otherMixedClock 1)) -
        T.path.referenceBackground v g.ratioNode)
        (deriv (fun v => T.path.referenceBackground v (g.leadingNode 1)) z.re -
          deriv (fun v => T.path.referenceBackground v (g.leadingNode (otherMixedClock 1))) z.re -
          deriv (fun v => T.path.referenceBackground v g.ratioNode) z.re) z.re :=
      (hd1.hasDerivAt.sub hd0.hasDerivAt).sub hdk.hasDerivAt
    have hβ : |deriv (fun v => T.path.referenceBackground v (g.leadingNode 1) -
        T.path.referenceBackground v (g.leadingNode (otherMixedClock 1)) -
        T.path.referenceBackground v g.ratioNode) z.re| ≤ 3 * Kb := by
      rw [hdβ.deriv]
      exact abs_sub_sub_le hb1 hb0 hbk
    have hup := (abs_le.mp hβ).2
    have hKb0 : 3 * Kb ≤ 3 * |Kb| := mul_le_mul_of_nonneg_left (le_abs_self Kb) (by norm_num)
    linarith

/-- The angular speed of the dominant clock's leading node is at most the sum of those of the other leading node and the
ratio node, up to a fixed constant, at the evaluated room points of controlled tests beyond common thresholds.
Source: `08-mixed.tex:118–127,652–655`. -/
theorem fastPreChart_rate_tie {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (j : Fin m)
    (W : PacketRequest m n k b) (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ (Kr : ℝ) (H : RateThreshold m), (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            T.path.rate (g.leadingNode 1) z.re ≤
              T.path.rate (g.leadingNode (otherMixedClock 1)) z.re + T.path.rate g.ratioNode z.re + Kr :=
  rate_tie_of_background_deriv g Φ κ j W M pw εm fun _ hT u hu l => hT.2.2.2.2.1 l u hu

end Hilbert16.MixedLayers
