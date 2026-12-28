import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPrefixLate
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
/-!
# Holomorphic late prefix representatives
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- Casting a representative along an equality of lifted functions keeps its value. -/
private theorem layerPrefixLate_cast_value {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} (h : g₁ = g₂) (r : g₁.Representative) :
    g₁.value r = g₂.value (h ▸ r) := by
  cases h
  rfl

/-- Casting a representative along an equality of lifted functions keeps its domain. -/
private theorem layerPrefixLate_cast_domain {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} (h : g₁ = g₂) (r : g₁.Representative) :
    g₁.domain r = g₂.domain (h ▸ r) := by
  cases h
  rfl

/-- Late prefix representatives are holomorphic on their whole prefix domain.
Source: `07-regular.tex:459–509,528–557`.
At each domain point, apply `layerPrefixLate_ball` with `W` at least one and
larger than every later scale norm, and `s` the sum of the later real-part
absolute values. Its positive-radius ball gives analyticity at that point.
Unfold the late branch of `layerPrefixRaw` and use proof irrelevance. -/
theorem layerPrefixRaw_late_analytic_on_domain (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D)
    (word : List (Fin a)) {j : Fin m} {α : Space j.val} (sign : Bool)
    (hlate : layerInverseIndex A < j.val) :
    ∀ r : (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).Representative,
      AnalyticOnNhd ℂ
        (LiftedFunction.value (layerPrefixRaw X C hC A word (layerChartExtension A)
          (layerChartData A) (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩) r)
        (LiftedFunction.domain (layerPrefixRaw X C hC A word (layerChartExtension A)
          (layerChartData A) (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩) r) := by
  intro r
  have hlead : (layerLeadNode A).val < j.val := (layerInverseIndex_bounds A).1.trans hlate
  have hprefix : AnalyticOnNhd ℂ
      (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)
      (layerPrefixDomain X C word (layerChartData A) j.val) := by
    obtain ⟨C₀, ε₀, _, c, hC₀, hε₀, _, _, hball⟩ :=
      layerPrefixLate_ball X C word A j α hlead hlate
    intro x₀ hx₀
    let later : Finset (Fin m) := Finset.univ.filter fun l => j ≤ l
    let W : ℝ :=
      max (1 : ℝ) (Finset.sum later fun l => ‖flagScales (layerChartExtension A) x₀ l‖)
    let s : ℝ := Finset.sum later fun l => |(flagScales (layerChartExtension A) x₀ l).re|
    have hW : (1 : ℝ) ≤ W := le_max_left _ _
    have hs : (0 : ℝ) ≤ s := Finset.sum_nonneg fun l _ =>
      abs_nonneg (flagScales (layerChartExtension A) x₀ l).re
    have hmem : ∀ l : Fin m, j ≤ l → l ∈ later := fun l hl =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
    have hnorm : ∀ l : Fin m, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W := by
      intro l hl
      exact (Finset.single_le_sum (fun i _ => norm_nonneg (flagScales (layerChartExtension A) x₀ i))
        (hmem l hl)).trans (le_max_right _ _)
    have hre : ∀ l : Fin m, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| ≤ s := by
      intro l hl
      exact Finset.single_le_sum
        (fun i _ => abs_nonneg (flagScales (layerChartExtension A) x₀ i).re) (hmem l hl)
    have hradius : 0 < ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1) := by
      refine div_pos (mul_pos hε₀ (Real.exp_pos _)) (pow_pos (mul_pos ?_ ?_) _)
      · exact lt_of_lt_of_le one_pos hC₀
      · exact lt_of_lt_of_le one_pos hW
    exact (hball W s hW hs x₀ hx₀ hnorm hre).1 x₀ (Metric.mem_ball_self hradius)
  have hnot : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (layerLeadNode A).val :=
    not_le.mpr hlead
  have hfun := (layerPrefixRaw.eq_1 X C hC A word (layerChartExtension A) (layerChartData A)
      (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).trans (dite_eq_right hnot)
  have hval : (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).value r =
      layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α := by
    refine (layerPrefixLate_cast_value hfun r).trans ?_
    exact congrArg (fun hj => layerPrefixValue X C word (layerChartData A) j.val hj α)
      (proof_irrel (Nat.lt_succ_iff.mp (j.castSucc).isLt) j.isLt.le)
  have hdom : (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).domain r =
      layerPrefixDomain X C word (layerChartData A) j.val :=
    (layerPrefixLate_cast_domain hfun r).trans rfl
  rw [hval, hdom]
  exact hprefix

end Hilbert16.OneRateLayers
