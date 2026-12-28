import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.CapSector
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.CapThreshold
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.CapVerticalConversion
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCap
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.TowerCompare
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxCapAux
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
/-!
# Vertical control at capped free nodes

On the band segments the entire cap `Y (1 - e^(-X/Y))` has controlled jets:
when `|X|` is small against `|Y|` it is `X φ(X/Y)` with `φ` entire; otherwise
the cap value is comparable to the cap, the child's rate is negligible against
the node's rate, and the ratio `X/Y` stays in a sector around the positive
axis, where `e^(-X/Y)` is bounded. Source: 02-flags.tex:521–533.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- The pointwise comparison in the comparable regime. -/
theorem cap_im_small {x y η g fi Λi Λc fc W w C : ℝ} {P : ℕ} (_hx : 0 < x) (hy : 0 < y)
    (hηlow : y * Real.exp (-(1 / 2)) ≤ η) (hηup : η ≤ y * Real.exp (1 / 2))
    (hc1 : x / 2 < η) (hc2 : η < 2 * x) (hg : min x y / 2 ≤ g) (hfi : g ≤ fi)
    (hΛi : fi / 2 ≤ Λi) (hw : |w| ≤ W / Λi) (hW : 0 < W) (hΛc : Λc ≤ C * fc * plog P fc)
    (hthr : 32 * W * (C * fc * plog P fc) ≤ y) (_hΛc0 : 0 ≤ Λc) : |w| * Λc ≤ 1 / 2 := by
  have he1 : Real.exp (1 / 2) ≤ 2 := exp_half_le_two
  have he2 : 1 / 2 ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg]; rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  have hy4 : y < 4 * x := by nlinarith
  have hx4 : x < 4 * y := by nlinarith
  have hmin : y / 4 ≤ min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hΛ : y / 16 ≤ Λi := by linarith
  have hΛpos : 0 < Λi := by linarith
  have h1 : |w| * Λi ≤ W := by rwa [le_div_iff₀ hΛpos] at hw
  have h2 : |w| * (y / 16) ≤ W := le_trans (mul_le_mul_of_nonneg_left hΛ (abs_nonneg w)) h1
  set D := C * fc * plog P fc
  have h3 : |w| * Λc ≤ |w| * D := mul_le_mul_of_nonneg_left hΛc (abs_nonneg w)
  have h5 : |w| * (32 * W * D) ≤ |w| * y := mul_le_mul_of_nonneg_left hthr (abs_nonneg w)
  have h6 : |w| * y ≤ 16 * W := by linarith
  have h7 : W * (32 * (|w| * D)) ≤ W * 16 := by nlinarith
  have h8 : 32 * (|w| * D) ≤ 16 := le_of_mul_le_mul_left h7 hW
  linarith

/-- Vertical jets of a cap `(1/X + 1/Y)⁻¹` under non-cancellation. -/
theorem cap_vjets {U : Set ℝ} (hU : IsOpen U) {Xv Yv : ℝ → ℂ} {x y L : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hL : 0 ≤ L) (hXs : VSm (fun w => (Xv w)⁻¹) U) (hYs : VSm (fun w => (Yv w)⁻¹) U)
    (hX0 : ∀ w ∈ U, Xv w ≠ 0) (hY0 : ∀ w ∈ U, Yv w ≠ 0)
    (hXn : ∀ w ∈ U, ‖Xv w‖ = x)
    (hYlow : ∀ w ∈ U, y * Real.exp (-(1 / 2)) ≤ ‖Yv w‖) (hYup : ∀ w ∈ U, ‖Yv w‖ ≤ y * Real.exp (1 / 2))
    (hNC : ∀ w ∈ U, 1 / 3 * (‖Xv w‖⁻¹ + ‖Yv w‖⁻¹) ≤ ‖(Xv w)⁻¹ + (Yv w)⁻¹‖)
    (hXd : ∀ w ∈ U, ∀ t, 1 ≤ t → t ≤ S → ‖iteratedDeriv t (fun w => (Xv w)⁻¹) w‖ ≤ ‖(Xv w)⁻¹‖)
    (hYd : ∀ w ∈ U, ∀ t, 1 ≤ t → t ≤ S →
      ‖iteratedDeriv t (fun w => (Yv w)⁻¹) w‖ ≤ ‖(Yv w)⁻¹‖ * L) :
    VJ S (6 * min x y * ((S.factorial : ℝ) * 4 ^ S * (1 + (3 + 6 * min 1 (x / y) * L)) ^ S))
      (fun w => ((Xv w)⁻¹ + (Yv w)⁻¹)⁻¹) U := by
  have he1 : Real.exp (1 / 2) ≤ 2 := exp_half_le_two
  have he0 := Real.exp_pos (1 / 2)
  set H : ℝ → ℂ := fun w => (Xv w)⁻¹ + (Yv w)⁻¹
  have hHs : VSm H U := hXs.add hYs
  have hYpos : ∀ w ∈ U, 0 < ‖Yv w‖ := fun w hw => norm_pos_iff.2 (hY0 w hw)
  have hHpos : ∀ w ∈ U, 1 / 3 * (x⁻¹ + ‖Yv w‖⁻¹) ≤ ‖H w‖ := fun w hw => by
    have := hNC w hw; rwa [hXn w hw] at this
  have hHne : ∀ w ∈ U, H w ≠ 0 := by
    intro w hw h0
    have := hHpos w hw
    rw [h0, norm_zero] at this
    have : 0 < 1 / 3 * (x⁻¹ + ‖Yv w‖⁻¹) := by have := hYpos w hw; positivity
    linarith
  have hmin1 : 0 ≤ min 1 (x / y) := le_min zero_le_one (by positivity)
  have hM0 : 0 ≤ 3 + 6 * min 1 (x / y) * L := by positivity
  apply VJ.inv hU hHs hHne hM0
  · intro w hw t h1 h2
    have hYw := hYpos w hw
    rw [show H = (fun w => (Xv w)⁻¹) + (fun w => (Yv w)⁻¹) from rfl,
      iteratedDeriv_add (hXs.contDiffAt hU hw t) (hYs.contDiffAt hU hw t)]
    have hb := hHpos w hw
    have hXinv : ‖(Xv w)⁻¹‖ = x⁻¹ := by rw [norm_inv, hXn w hw]
    have hYinv : ‖(Yv w)⁻¹‖ = ‖Yv w‖⁻¹ := norm_inv _
    -- `‖1/Y‖ ≤ 6 min(1, x/y) ‖H‖`
    have hY1 : ‖Yv w‖⁻¹ ≤ 3 * ‖H w‖ := by
      have : 0 ≤ x⁻¹ := by positivity
      linarith
    have hY2 : ‖Yv w‖⁻¹ ≤ 6 * (x / y) * ‖H w‖ := by
      have hx1 : x⁻¹ ≤ 3 * ‖H w‖ := by
        have : 0 ≤ ‖Yv w‖⁻¹ := by positivity
        linarith
      have hratio : ‖Yv w‖⁻¹ ≤ 2 * (x / y) * x⁻¹ := by
        rw [show 2 * (x / y) * x⁻¹ = 2 / y by field_simp]
        rw [inv_le_comm₀ hYw (by positivity)]
        have := hYlow w hw
        have he2 : 1 / 2 ≤ Real.exp (-(1 / 2)) := by
          rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
        rw [inv_div]
        nlinarith
      have : 0 ≤ 2 * (x / y) := by positivity
      nlinarith
    have hYm : ‖Yv w‖⁻¹ ≤ 6 * min 1 (x / y) * ‖H w‖ := by
      rcases le_total 1 (x / y) with h | h
      · rw [min_eq_left h]; nlinarith [norm_nonneg (H w)]
      · rw [min_eq_right h]; exact hY2
    calc ‖iteratedDeriv t (fun w => (Xv w)⁻¹) w + iteratedDeriv t (fun w => (Yv w)⁻¹) w‖
        ≤ ‖(Xv w)⁻¹‖ + ‖(Yv w)⁻¹‖ * L :=
          (norm_add_le _ _).trans (add_le_add (hXd w hw t h1 h2) (hYd w hw t h1 h2))
      _ ≤ 3 * ‖H w‖ + 6 * min 1 (x / y) * ‖H w‖ * L := by
          rw [hXinv, hYinv]
          have : x⁻¹ ≤ 3 * ‖H w‖ := by
            have : 0 ≤ ‖Yv w‖⁻¹ := by positivity
            linarith
          have := mul_le_mul_of_nonneg_right hYm hL
          linarith
      _ = (3 + 6 * min 1 (x / y) * L) * ‖H w‖ := by ring
  · intro w hw
    have hb := hHpos w hw
    have hYw := hYpos w hw
    have hpos : 0 < 1 / 3 * (x⁻¹ + ‖Yv w‖⁻¹) := by positivity
    have h1 : ‖H w‖⁻¹ ≤ (1 / 3 * (x⁻¹ + ‖Yv w‖⁻¹))⁻¹ := inv_anti₀ hpos hb
    refine h1.trans ?_
    rw [inv_le_comm₀ hpos (by positivity)]
    have hYup' : ‖Yv w‖ ≤ 2 * y := le_trans (hYup w hw) (by nlinarith)
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      have : (6 * x)⁻¹ ≤ 1 / 3 * x⁻¹ := by
        rw [mul_inv]; nlinarith [inv_pos.2 hx]
      have : 0 ≤ ‖Yv w‖⁻¹ := by positivity
      linarith
    · rw [min_eq_right h]
      have h2 : (2 * y)⁻¹ ≤ ‖Yv w‖⁻¹ := inv_anti₀ hYw hYup'
      have : (6 * y)⁻¹ = 1 / 3 * (2 * y)⁻¹ := by field_simp; ring
      have : 0 ≤ x⁻¹ := by positivity
      nlinarith

/-- The threshold making the child's rate negligible against the cap value. -/
theorem eventually_cap_threshold (W C : ℝ) (P : ℕ) :
    ∃ T₀ : ℝ, ∀ f, T₀ ≤ f → 32 * W * (C * f * plog P f) ≤ Real.exp (3 / 4 * f) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (eventually_poly_le_exp (32 * |W| * |C| * 2 ^ (P + 1)) (P + 1))
  refine ⟨max (4 / 3 * t₀) 1, fun f hf => ?_⟩
  have hf1 : 1 ≤ f := (le_max_right _ _).trans hf
  have ht : t₀ ≤ 3 / 4 * f := by have := le_max_left (4 / 3 * t₀) 1; linarith
  have h := ht₀ (3 / 4 * f) ht
  have h1 := mul_plog_le hf1 P
  have h2 : (1 + f) ^ (P + 1) ≤ 2 ^ (P + 1) * (1 + 3 / 4 * f) ^ (P + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hpl := plog_nonneg hf1 P
  have e1 : 32 * W * (C * f * plog P f) ≤ 32 * |W| * |C| * (f * plog P f) := by
    have : 32 * W * (C * f * plog P f) = 32 * (W * C) * (f * plog P f) := by ring
    rw [this]
    have : W * C ≤ |W| * |C| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ f) hpl]
  have e2 : 32 * |W| * |C| * (f * plog P f) ≤ 32 * |W| * |C| * (2 ^ (P + 1) * (1 + 3 / 4 * f) ^ (P + 1)) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  linarith

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
