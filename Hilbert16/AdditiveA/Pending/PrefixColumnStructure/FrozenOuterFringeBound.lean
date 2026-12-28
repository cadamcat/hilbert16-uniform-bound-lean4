import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OptimalGevreySum
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Uniform bounds for frozen outer fringe polynomials -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Write `G₀ := (X.fringe_gevrey word sign n' π).choose`.
Membership of `π` gives `propOuter ≤ 1 / (8 * max 1 G₀)` by
`Finset.fold_min_le` applied to the image in `propOuter`.
`Nat.floor_le` bounds the order by `(3/4) * propOuter * binAnchor p`.
Together with `‖z‖ ≤ 4 / binAnchor p` and positivity of the anchor,
this gives `G₀ * binOrderOuter * ‖z‖ ≤ 3/8 ≤ 1/2`.
Apply `norm_optimalGevreySum_le` and the defining Gevrey bound of `X` (read under the
ratio cap `hrat`).
Source: `06-additive.tex:1209–1300,1436–1450`;
`07-regular.tex:459–477`. -/
theorem norm_frozenOuterFringeSum_le (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
    (p : ℤ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (z : ℂ)
    (hq : q ∈ additiveInnerRoom X.threshold X.angle sign)
    (hqR : ‖q‖ < binAnchor p) (hζ : ζ ∈ Metric.ball 0 X.radius)
    (hw : w ∈ X.room) (hrat : ‖ζ 0‖ ^ X.denominator * binAnchor p < 64 * ‖q‖)
    (hz : ‖z‖ ≤ 4 / binAnchor p) :
    ‖∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
        X.fringe word sign n' π r (binAnchor p) q ζ w * z ^ r‖ ≤
      2 * (X.fringe_gevrey word sign n' π).choose := by
  have hspec := (X.fringe_gevrey word sign n' π).choose_spec
  set G₀ := (X.fringe_gevrey word sign n' π).choose with hG₀
  have hG₀pos : 0 < G₀ := hspec.1
  have hG₀bound := hspec.2
  have hA : 0 < binAnchor p := binAnchor_pos p
  -- the proportion is at most `1 / (8 * max 1 G₀)`, from the image of the prefactor `π`
  have hprop_le : propOuter X G word sign n' ≤ 1 / (8 * max 1 G₀) := by
    unfold propOuter
    dsimp only
    refine (min_le_left _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans ?_)))
    have hmem : 1 / (8 * max 1 G₀) ∈ (X.prefactors word sign n').image
        (fun π => 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose)) :=
      Finset.mem_image_of_mem _ hπ
    exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)
  have hprop_nonneg : 0 ≤ propOuter X G word sign n' := (propOuter_pos X G word sign n').le
  -- the order is at most `(3/4) * propOuter * binAnchor p`
  have hJ_le : (binOrderOuter X G word sign n' p : ℝ) ≤
      (3 / 4) * propOuter X G word sign n' * binAnchor p := by
    unfold binOrderOuter
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hprop_nonneg) hA.le)
  have hAz : binAnchor p * ‖z‖ ≤ 4 := by
    calc binAnchor p * ‖z‖ ≤ binAnchor p * (4 / binAnchor p) :=
          mul_le_mul_of_nonneg_left hz hA.le
      _ = 4 := by field_simp [hA.ne']
  have hMpos : 0 < max 1 G₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM : G₀ ≤ max 1 G₀ := le_max_right _ _
  -- `G₀ * propOuter ≤ G₀ / (8 * max 1 G₀) ≤ 1/8`
  have hGP : G₀ * propOuter X G word sign n' ≤ 1 / 8 := by
    calc G₀ * propOuter X G word sign n' ≤ G₀ * (1 / (8 * max 1 G₀)) :=
          mul_le_mul_of_nonneg_left hprop_le hG₀pos.le
      _ ≤ 1 / 8 := by
          rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) hMpos)]
          linarith
  have hsmall : G₀ * (binOrderOuter X G word sign n' p : ℝ) * ‖z‖ ≤ 1 / 2 := by
    calc G₀ * (binOrderOuter X G word sign n' p : ℝ) * ‖z‖
        ≤ G₀ * ((3 / 4) * propOuter X G word sign n' * binAnchor p) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le hG₀pos.le) (norm_nonneg z)
      _ = (3 / 4) * (G₀ * propOuter X G word sign n') * (binAnchor p * ‖z‖) := by ring
      _ ≤ (3 / 4) * (1 / 8) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hGP (by norm_num)) hAz
            (mul_nonneg hA.le (norm_nonneg z)) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  exact norm_optimalGevreySum_le hG₀pos.le z hsmall
    (fun r => X.fringe word sign n' π r (binAnchor p) q ζ w)
    (fun r _ => hG₀bound r (binAnchor p) q ζ w hq hqR hζ hw hrat)

end Hilbert16.AdditiveA
