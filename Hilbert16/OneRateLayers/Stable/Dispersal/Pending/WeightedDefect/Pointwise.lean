import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.Bidisk
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Pointwise independent defect bounds -/

noncomputable section

namespace Hilbert16.OneRateLayers.StableWeightedDefect

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- A common choice of bidisk constants controls all requested independent orders. -/
theorem pointwise (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (j : Fin m) (α : Space j.val)
    (hl : (stableLeadNode A).val < j.val) (hσ : j.val ≤ stableInverseIndex A) :
    ∃ c_at : ℝ × ℝ × ℝ × ℝ × ℝ,
      1 ≤ c_at.1 ∧ 0 < c_at.2.1 ∧ 0 ≤ c_at.2.2.1 ∧ 1 ≤ c_at.2.2.2.1 ∧ 0 < c_at.2.2.2.2 ∧
      ∀ {C₀ ε₀ c M_pref γ : ℝ} (nmax : ℕ) {W s : ℝ} {x₀ : ComplexSpace (n + k)},
        c_at.1 ≤ C₀ → 0 < ε₀ → ε₀ ≤ 1 → ε₀ ≤ c_at.2.1 →
        c_at.2.2.1 ≤ c → c_at.2.2.2.1 ≤ M_pref → 0 < γ → γ ≤ c_at.2.2.2.2 →
        1 ≤ W → 0 ≤ s →
        x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val →
        (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s) →
        1 ≤ ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ →
        (∀ t, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
          ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W) →
        ∀ word' : List (ComplexDerivativeSlot (n + k)), word'.length ≤ nmax →
        ∀ l : Fin (n + k),
          ‖inputDefect l (complexIndependentJet word'
              (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)) x₀‖ ≤
            (2 * M_pref * (8 * ((nmax : ℝ) + 1)) ^ nmax * (C₀ ^ (m + 1) / ε₀) ^ (nmax + 1)) *
              (Real.exp (c * s) ^ (nmax + 2) * (W ^ (m + 1)) ^ (nmax + 1)) *
              ((1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖) ^ (nmax + 2) *
                Real.exp (-(γ * ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖))) := by
  obtain ⟨C₀_l, ε₀_l, c_l, M_l, γ_l, hC₀_l, hε₀_l, hc_l, hM_l1, hγ_l0, hB⟩ :=
    bidisk X C word A j α hl hσ one_pos
  refine ⟨(C₀_l, ε₀_l, c_l, M_l, γ_l), hC₀_l, hε₀_l, hc_l, hM_l1, hγ_l0, ?_⟩
  intro C₀ ε₀ c M_pref γ nmax W s x₀ hC₀ hε₀0 hε₀1 hε₀ hc hM_pref hγ0 hγ
    hW hs hx₀ hscaleNorm hscaleRe hZ₀1 hlate word' hword' l
  have hM_pref1 : 1 ≤ M_pref := hM_l1.trans hM_pref
  have hM_pref0 : 0 ≤ M_pref := by linarith
  set Z₀ := ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖
  have hZ₀0 : 0 ≤ Z₀ := by linarith
  obtain ⟨hAnal_l, hDiag_l, hFderiv_l⟩ :=
    hB W s hW hs x₀ hx₀ hscaleNorm hscaleRe hZ₀1 hlate
  let den_l : ℝ := (C₀_l * W) ^ (m + 1) * (1 + Z₀)
  let den : ℝ := (C₀ * W) ^ (m + 1) * (1 + Z₀)
  let rz_l : ℝ := ε₀_l * Real.exp (-(c_l * s)) / den_l
  let rz : ℝ := ε₀ * Real.exp (-(c * s)) / den
  have hC₀W_l : 1 ≤ C₀_l * W := by nlinarith
  have hC₀W_le : C₀_l * W ≤ C₀ * W := mul_le_mul_of_nonneg_right hC₀ (by linarith)
  have hpow_l1 : 1 ≤ (C₀_l * W) ^ (m + 1) := one_le_pow₀ hC₀W_l
  have hden_l1 : 1 ≤ den_l := by dsimp [den_l]; nlinarith
  have hden_le : den_l ≤ den :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hC₀W_le (m + 1)) (by linarith)
  have hden1 : 1 ≤ den := hden_l1.trans hden_le
  have hrz_pos : 0 < rz := by dsimp [rz]; positivity
  have hrz_l_pos : 0 < rz_l := by dsimp [rz_l]; positivity
  have hrz_le_l : rz ≤ rz_l := by
    refine div_le_div₀ (by positivity) ?_ (by linarith : 0 < den_l) ?_
    · exact mul_le_mul hε₀ (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hε₀_l.le
    · exact hden_le
  have hrz_le1 : rz ≤ 1 := by
    apply (div_le_one (by linarith : 0 < den)).mpr
    have hcle : 0 ≤ c := hc_l.trans hc
    have hexp : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hprod : ε₀ * Real.exp (-(c * s)) ≤ ε₀ := by nlinarith
    exact hprod.trans (hε₀1.trans hden1)
  have hAnal : AnalyticOnNhd ℂ (stablePolarizedPrefix X C word A j.val j.isLt.le α)
      (Metric.ball (x₀, star x₀) (rz / 2)) :=
    hAnal_l.mono (Metric.ball_subset_ball (by linarith))
  have hDiag : ∀ x ∈ Metric.ball x₀ (rz / 2),
      stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x =
        stablePolarizedPrefix X C word A j.val j.isLt.le α (x, star x) :=
    fun x hx => hDiag_l x (Metric.ball_subset_ball (by linarith) hx)
  let ε_bd : ℝ := M_pref * Real.exp (c * s) * ((1 + Z₀) / rz) * Real.exp (-(γ * Z₀))
  have hFderiv : ∀ pt ∈ Metric.ball (x₀, star x₀) (rz / 2), ∀ e : ComplexSpace (n + k), ‖e‖ ≤ 1 →
      ‖fderiv ℂ (stablePolarizedPrefix X C word A j.val j.isLt.le α) pt (0, e)‖ ≤ ε_bd := by
    intro pt hpt e he
    refine (hFderiv_l pt (Metric.ball_subset_ball (by linarith) hpt) e he).trans ?_
    dsimp [ε_bd]
    apply mul_le_mul
    · apply mul_le_mul
      · exact mul_le_mul hM_pref (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hs))
          (Real.exp_pos _).le (by linarith)
      · exact div_le_div_of_nonneg_left (by linarith) hrz_pos hrz_le_l
      · positivity
      · positivity
    · exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hγ hZ₀0])
    · positivity
    · positivity
  let δ : ℝ := rz / (4 * ((nmax : ℝ) + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hR : ((word'.length : ℝ) + 1) * δ < rz / 2 := by
    have hlen : (word'.length : ℝ) + 1 ≤ (nmax : ℝ) + 1 := by
      have : (word'.length : ℝ) ≤ (nmax : ℝ) := Nat.cast_le.mpr hword'
      linarith
    have hmul : ((word'.length : ℝ) + 1) * δ ≤ ((nmax : ℝ) + 1) * δ :=
      mul_le_mul_of_nonneg_right hlen hδ_pos.le
    have hquarter : ((nmax : ℝ) + 1) * δ = rz / 4 := by
      dsimp [δ]
      have hne : (nmax : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have hjet := (analyticKernel% inputDefect_jet_bound_polarized) hAnal hDiag hFderiv word' l hδ_pos hR
  have h2δ_eq : 2 / δ = 8 * ((nmax : ℝ) + 1) / rz := by
    dsimp [δ]
    rw [div_div_eq_mul_div]
    ring
  have h2δ_ge1 : 1 ≤ 2 / δ := by
    rw [h2δ_eq, le_div_iff₀ hrz_pos]
    have hnmax0 : (0 : ℝ) ≤ nmax := Nat.cast_nonneg nmax
    linarith
  have hpow_le : (2 / δ) ^ word'.length ≤ (2 / δ) ^ nmax :=
    pow_le_pow_right₀ h2δ_ge1 hword'
  have hε_nonneg : 0 ≤ 2 * ε_bd := by
    dsimp [ε_bd]
    positivity
  have hjet' : ‖inputDefect l (complexIndependentJet word'
        (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)) x₀‖ ≤
      2 * ε_bd * (2 / δ) ^ nmax :=
    hjet.trans (mul_le_mul_of_nonneg_left hpow_le hε_nonneg)
  let inv_rz : ℝ := (C₀ ^ (m + 1) / ε₀) * W ^ (m + 1) * (1 + Z₀) * Real.exp (c * s)
  have h_div_rz : ∀ x : ℝ, x / rz = x * inv_rz := by
    intro x
    dsimp [rz, den, inv_rz]
    rw [div_div_eq_mul_div, mul_pow]
    rw [Real.exp_neg]
    field_simp [hε₀0.ne', Real.exp_ne_zero]
    <;> ring
  have h2δ_inv : 2 / δ =
      (8 * ((nmax : ℝ) + 1)) * (C₀ ^ (m + 1) / ε₀) * W ^ (m + 1) * (1 + Z₀) * Real.exp (c * s) := by
    rw [h2δ_eq, h_div_rz]
    dsimp [inv_rz]
    ring
  have h2δ_pow : (2 / δ) ^ nmax =
      (8 * ((nmax : ℝ) + 1)) ^ nmax * (C₀ ^ (m + 1) / ε₀) ^ nmax *
        (W ^ (m + 1)) ^ nmax * (1 + Z₀) ^ nmax * Real.exp (c * s) ^ nmax := by
    rw [h2δ_inv, mul_pow, mul_pow, mul_pow, mul_pow]
  refine hjet'.trans (le_of_eq ?_)
  dsimp [ε_bd]
  rw [h_div_rz (1 + Z₀), h2δ_pow]
  dsimp [inv_rz]
  simp only [pow_succ]
  ring

end Hilbert16.OneRateLayers.StableWeightedDefect
