import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LayerExtractDomain
import Hilbert16.OneRateLayers.Pending.LayerJetGevreyWide
import Hilbert16.OneRateLayers.Pending.LayerRawValue
import Hilbert16.OneRateLayers.Pending.PolarizedJetBound
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.Pending.ProportionPos
import Hilbert16.OneRateLayers.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Separation.JoinEnvelope
/-!
# Pointwise independent defect bounds on the weighted prefix rooms
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem le_foldr_max {α : Type*} (l : List α) (f : α → ℝ) (a : ℝ) {x : α}
    (hx : x ∈ l) : f x ≤ l.foldr (fun y acc => max (f y) acc) a := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih hx).trans (le_max_right _ _)

private theorem foldr_min_le {α : Type*} (l : List α) (f : α → ℝ) (a : ℝ) {x : α}
    (hx : x ∈ l) : l.foldr (fun y acc => min (f y) acc) a ≤ f x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hx)

private theorem le_foldr_max_base {α : Type*} (l : List α) (f : α → ℝ) (a : ℝ) :
    a ≤ l.foldr (fun y acc => max (f y) acc) a := by
  induction l with
  | nil => exact le_rfl
  | cons y ys ih =>
      rw [List.foldr_cons]
      exact ih.trans (le_max_right _ _)

private theorem foldr_min_base_le {α : Type*} (l : List α) (f : α → ℝ) (a : ℝ) :
    l.foldr (fun y acc => min (f y) acc) a ≤ a := by
  induction l with
  | nil => exact le_rfl
  | cons y ys ih =>
      rw [List.foldr_cons]
      exact (min_le_right _ _).trans ih

private theorem foldr_max_nonneg {α : Type*} (l : List α) (f : α → ℝ) {a : ℝ}
    (ha : 0 ≤ a) : 0 ≤ l.foldr (fun y acc => max (f y) acc) a :=
  ha.trans (le_foldr_max_base l f a)

private theorem foldr_min_pos {α : Type*} (l : List α) (f : α → ℝ) {a : ℝ}
    (ha : 0 < a) (hf : ∀ x ∈ l, 0 < f x) :
    0 < l.foldr (fun y acc => min (f y) acc) a := by
  induction l with
  | nil => exact ha
  | cons y ys ih =>
      rw [List.foldr_cons]
      exact lt_min (hf y (by simp)) (ih (fun x hx => hf x (by simp [hx])))

private theorem one_add_le_factorial_mul_scale (p : ℕ) {L s : ℝ} (hL : 0 ≤ L)
    (hret : Real.exp L / (1 + L) ^ p ≤ s) :
    1 + L ≤ ((p + 1).factorial : ℝ) * Real.exp 1 * s := by
  have h1L : 0 < 1 + L := by linarith
  have hpow0 : 0 < (1 + L) ^ p := pow_pos h1L p
  have hfac0 : 0 < ((p + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (p + 1))
  have hexp := Real.pow_div_factorial_le_exp (x := 1 + L) (by linarith) (p + 1)
  rw [div_le_iff₀ hfac0, pow_succ, Real.exp_add] at hexp
  have hret' : Real.exp L ≤ s * (1 + L) ^ p := (div_le_iff₀ hpow0).mp hret
  have hstep : (1 + L) ^ p * (1 + L) ≤ Real.exp 1 * (s * (1 + L) ^ p) * ((p + 1).factorial : ℝ) := by
    calc (1 + L) ^ p * (1 + L)
        ≤ (Real.exp 1 * Real.exp L) * ((p + 1).factorial : ℝ) := hexp
      _ ≤ (Real.exp 1 * (s * (1 + L) ^ p)) * ((p + 1).factorial : ℝ) := by
          gcongr
      _ = Real.exp 1 * (s * (1 + L) ^ p) * ((p + 1).factorial : ℝ) := by ring
  have hmul : (1 + L) * (1 + L) ^ p ≤ (((p + 1).factorial : ℝ) * Real.exp 1 * s) * (1 + L) ^ p := by
    linarith [hstep]
  exact le_of_mul_le_mul_right hmul hpow0

private theorem poly_mul_exp_neg_le (N : ℕ) {a Z₀ : ℝ} (ha : 0 < a) (hZ₀ : 0 ≤ Z₀) :
    (1 + Z₀) ^ N * Real.exp (-(a * Z₀)) ≤ (N.factorial : ℝ) * Real.exp a / a ^ N := by
  have h1Z : 0 ≤ a * (1 + Z₀) := by positivity
  have hfac0 : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have haN : 0 < a ^ N := pow_pos ha N
  have hexp := Real.pow_div_factorial_le_exp (x := a * (1 + Z₀)) h1Z N
  rw [div_le_iff₀ hfac0, mul_pow, show a * (1 + Z₀) = a + a * Z₀ by ring, Real.exp_add] at hexp
  rw [le_div_iff₀ haN]
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(a * Z₀))).le
  have hexp_cancel : Real.exp a * Real.exp (a * Z₀) * (N.factorial : ℝ) * Real.exp (-(a * Z₀)) =
      (N.factorial : ℝ) * Real.exp a := by
    calc Real.exp a * Real.exp (a * Z₀) * (N.factorial : ℝ) * Real.exp (-(a * Z₀))
        = (N.factorial : ℝ) * Real.exp a * (Real.exp (a * Z₀) * Real.exp (-(a * Z₀))) := by ring
      _ = (N.factorial : ℝ) * Real.exp a * 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = (N.factorial : ℝ) * Real.exp a := mul_one _
  calc (1 + Z₀) ^ N * Real.exp (-(a * Z₀)) * a ^ N
      = a ^ N * (1 + Z₀) ^ N * Real.exp (-(a * Z₀)) := by ring
    _ ≤ Real.exp a * Real.exp (a * Z₀) * (N.factorial : ℝ) * Real.exp (-(a * Z₀)) := hmul
    _ = (N.factorial : ℝ) * Real.exp a := hexp_cancel

private theorem exp_scale_poly_absorb (m nmax : ℕ) {c K_buf c₀ δ W s Z₀ : ℝ}
    (hc : 0 ≤ c) (hKbuf : 1 ≤ K_buf) (hc₀ : 0 < c₀) (hW1 : 1 ≤ W) (hs0 : 0 ≤ s) (hZ₀0 : 0 ≤ Z₀)
    (hW : W ≤ Real.exp (K_buf * s)) (hsδ : s ≤ δ * Z₀)
    (hδ : δ ≤ c₀ / (2 * (c + ((nmax + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * K_buf + 1))) :
    Real.exp (c * s) * (W ^ (m + 1)) ^ (nmax + 1) ≤ Real.exp ((c₀ / 2) * Z₀) := by
  let C_s : ℝ := c + ((nmax + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * K_buf + 1
  have hCs0 : 0 < C_s := by dsimp [C_s]; positivity
  have hW0 : 0 ≤ W := by linarith
  have hWm : W ^ (m + 1) ≤ (Real.exp (K_buf * s)) ^ (m + 1) :=
    pow_le_pow_left₀ hW0 hW (m + 1)
  have hWmn : (W ^ (m + 1)) ^ (nmax + 1) ≤ ((Real.exp (K_buf * s)) ^ (m + 1)) ^ (nmax + 1) :=
    pow_le_pow_left₀ (pow_nonneg hW0 _) hWm (nmax + 1)
  have hexp_pow : ((Real.exp (K_buf * s)) ^ (m + 1)) ^ (nmax + 1) =
      Real.exp (((nmax + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * K_buf * s) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    ring
  have h1 : Real.exp (c * s) * (W ^ (m + 1)) ^ (nmax + 1) ≤ Real.exp (C_s * s) := by
    calc Real.exp (c * s) * (W ^ (m + 1)) ^ (nmax + 1)
        ≤ Real.exp (c * s) * ((Real.exp (K_buf * s)) ^ (m + 1)) ^ (nmax + 1) :=
          mul_le_mul_of_nonneg_left hWmn (Real.exp_pos _).le
      _ = Real.exp (c * s) * Real.exp (((nmax + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * K_buf * s) := by
          rw [hexp_pow]
      _ = Real.exp (c * s + ((nmax + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * K_buf * s) := by
          rw [← Real.exp_add]
      _ ≤ Real.exp (C_s * s) := by
          apply Real.exp_le_exp.mpr
          dsimp [C_s]
          linarith
  have h2 : C_s * s ≤ (c₀ / 2) * Z₀ := by
    have hδ' : C_s * δ ≤ c₀ / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hδ hCs0.le
      have heq : C_s * (c₀ / (2 * C_s)) = c₀ / 2 := by
        field_simp [hCs0.ne']
      linarith
    calc C_s * s ≤ C_s * (δ * Z₀) := mul_le_mul_of_nonneg_left hsδ hCs0.le
      _ = (C_s * δ) * Z₀ := by ring
      _ ≤ (c₀ / 2) * Z₀ := mul_le_mul_of_nonneg_right hδ' hZ₀0
  exact h1.trans (Real.exp_le_exp.mpr h2)

private theorem combine_defect_decay (N : ℕ) {K_const c₀ Z₀ E_s : ℝ}
    (hK : 0 ≤ K_const) (hc₀ : 0 < c₀) (hZ₀ : 0 ≤ Z₀)
    (hEs : E_s ≤ Real.exp ((c₀ / 2) * Z₀)) :
    K_const * E_s * ((1 + Z₀) ^ N * Real.exp (-(2 * c₀ * Z₀))) ≤
      (K_const * ((N.factorial : ℝ) * Real.exp (c₀ / 2) / (c₀ / 2) ^ N)) *
        Real.exp (-(c₀ * Z₀)) := by
  have hpoly_nonneg : 0 ≤ (1 + Z₀) ^ N * Real.exp (-(2 * c₀ * Z₀)) := by positivity
  have hstep1 : K_const * E_s * ((1 + Z₀) ^ N * Real.exp (-(2 * c₀ * Z₀))) ≤
      K_const * Real.exp ((c₀ / 2) * Z₀) * ((1 + Z₀) ^ N * Real.exp (-(2 * c₀ * Z₀))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEs hK) hpoly_nonneg
  have hexp_split : Real.exp ((c₀ / 2) * Z₀) * Real.exp (-(2 * c₀ * Z₀)) =
      Real.exp (-((c₀ / 2) * Z₀)) * Real.exp (-(c₀ * Z₀)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hrew : K_const * Real.exp ((c₀ / 2) * Z₀) * ((1 + Z₀) ^ N * Real.exp (-(2 * c₀ * Z₀))) =
      K_const * ((1 + Z₀) ^ N * Real.exp (-((c₀ / 2) * Z₀))) * Real.exp (-(c₀ * Z₀)) := by
    calc K_const * Real.exp ((c₀ / 2) * Z₀) * ((1 + Z₀) ^ N * Real.exp (-(2 * c₀ * Z₀)))
        = K_const * (1 + Z₀) ^ N * (Real.exp ((c₀ / 2) * Z₀) * Real.exp (-(2 * c₀ * Z₀))) := by ring
      _ = K_const * (1 + Z₀) ^ N * (Real.exp (-((c₀ / 2) * Z₀)) * Real.exp (-(c₀ * Z₀))) := by
          rw [hexp_split]
      _ = K_const * ((1 + Z₀) ^ N * Real.exp (-((c₀ / 2) * Z₀))) * Real.exp (-(c₀ * Z₀)) := by ring
  have hpoly := poly_mul_exp_neg_le N (a := c₀ / 2) (by positivity) hZ₀
  have hstep2 : K_const * ((1 + Z₀) ^ N * Real.exp (-((c₀ / 2) * Z₀))) * Real.exp (-(c₀ * Z₀)) ≤
      (K_const * ((N.factorial : ℝ) * Real.exp (c₀ / 2) / (c₀ / 2) ^ N)) *
        Real.exp (-(c₀ * Z₀)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hK) (Real.exp_pos _).le
  linarith

private theorem bidisk_defect_at_label
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D)
    (hbidisk : ∀ (j : Fin m) (α : Space j.val)
      (_hl : (layerLeadNode A).val < j.val) (_hσ : j.val ≤ layerInverseIndex A) {η : ℝ}, 0 < η →
      ∃ C₀ ε₀ M c Ct₀ Sθ cθ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ 0 ≤ Ct₀ ∧ 0 < cθ ∧
        ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
        ∀ x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val,
          (∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W) →
          (∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| ≤ s) →
          η ≤ ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ →
          (∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
            ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W) →
            AnalyticOnNhd ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α)
              (Metric.ball (x₀, star x₀) (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)))) ∧
            (∀ x ∈ Metric.ball x₀ (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖))),
              layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α x =
                layerPolarizedPrefix X C word A j.val j.isLt.le α (x, star x)) ∧
            (∀ p ∈ Metric.ball (x₀, star x₀) (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖))),
              ‖layerPolarizedPrefix X C word A j.val j.isLt.le α p‖ ≤ M * Real.exp (c * s)) ∧
            ∀ pt ∈ Metric.ball (x₀, star x₀)
                (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)) / 2),
              ∀ e : ComplexSpace (n + k), ‖e‖ ≤ 1 →
                ‖fderiv ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α) pt (0, e)‖ ≤
                  500 * (Ct₀ * Real.exp (c * (s + 1))) * Sθ *
                    (3 * layerProportion X C word (layerCharge A α) * layerLeadCoeff A *
                        ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ /
                      (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)))) *
                    Real.exp (-(cθ * (layerProportion X C word (layerCharge A α) * layerLeadCoeff A *
                      ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ / 2))))
    (hpol : ∀ {d : ℕ} {f : ComplexSpace d → ℂ}
      {G : ComplexSpace d × ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R ε : ℝ},
      AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R) →
      (∀ x ∈ Metric.ball x₀ R, f x = G (x, star x)) →
      (∀ p ∈ Metric.ball (x₀, star x₀) R, ∀ e : ComplexSpace d, ‖e‖ ≤ 1 →
        ‖fderiv ℂ G p (0, e)‖ ≤ ε) →
      ∀ (word' : List (ComplexDerivativeSlot d)) (l : Fin d) {δ : ℝ}, 0 < δ →
      ((word'.length : ℝ) + 1) * δ < R →
      ‖inputDefect l (complexIndependentJet word' f) x₀‖ ≤ 2 * ε * (2 / δ) ^ word'.length)
    (j : Fin m) (α : Space j.val)
    (hl : (layerLeadNode A).val < j.val) (hσ : j.val ≤ layerInverseIndex A) :
    ∃ c_at : ℝ × ℝ × ℝ × ℝ × ℝ,
      1 ≤ c_at.1 ∧ 0 < c_at.2.1 ∧ 0 ≤ c_at.2.2.1 ∧ 1 ≤ c_at.2.2.2.1 ∧ 0 < c_at.2.2.2.2 ∧
      ∀ {C₀ ε₀ c M_pref γ : ℝ} (nmax : ℕ) {W s : ℝ} {x₀ : ComplexSpace (n + k)},
        c_at.1 ≤ C₀ → 0 < ε₀ → ε₀ ≤ 1 → ε₀ ≤ c_at.2.1 →
        c_at.2.2.1 ≤ c → c_at.2.2.2.1 ≤ M_pref → 0 < γ → γ ≤ c_at.2.2.2.2 →
        1 ≤ W → 0 ≤ s →
        x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val →
        (∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| ≤ s) →
        1 ≤ ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ →
        (∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
          ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W) →
        ∀ word' : List (ComplexDerivativeSlot (n + k)), word'.length ≤ nmax →
        ∀ l : Fin (n + k),
          ‖inputDefect l (complexIndependentJet word'
              (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)) x₀‖ ≤
            (2 * M_pref * (8 * ((nmax : ℝ) + 1)) ^ nmax * (C₀ ^ (m + 1) / ε₀) ^ (nmax + 1)) *
              (Real.exp (c * s) * (W ^ (m + 1)) ^ (nmax + 1)) *
              ((1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖) ^ (nmax + 2) *
                Real.exp (-(γ * ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖))) := by
  obtain ⟨C₀_l, ε₀_l, M_l, c_l, Ct₀_l, Sθ_l, cθ_l,
    hC₀_l, hε₀_l, _hM_l, hc_l, hCt₀_l, hcθ_l, hB⟩ := hbidisk j α hl hσ one_pos
  set p_α := layerProportion X C word (layerCharge A α)
  set A₀ := layerLeadCoeff A
  have hp_α : 0 < p_α := (layerProportion_pos X C word (layerCharge A α)).1
  have hA₀ : 0 < A₀ := layerLeadCoeff_pos A
  let M_l' : ℝ := max 1 (500 * (Ct₀_l * Real.exp c_l) * max Sθ_l 0 * (3 * p_α * A₀))
  let γ_l : ℝ := cθ_l * (p_α * A₀ / 2)
  have hM_l'1 : 1 ≤ M_l' := le_max_left _ _
  have hγ_l0 : 0 < γ_l := by dsimp [γ_l]; positivity
  refine ⟨(C₀_l, ε₀_l, c_l, M_l', γ_l), hC₀_l, hε₀_l, hc_l, hM_l'1, hγ_l0, ?_⟩
  intro C₀ ε₀ c M_pref γ nmax W s x₀ hC₀ hε₀0 hε₀1 hε₀ hc hM_pref hγ0 hγ
    hW hs hx₀ hscaleNorm hscaleRe hZ₀1 hlate word' hword' l
  have hM_pref1 : 1 ≤ M_pref := hM_l'1.trans hM_pref
  have hM_pref0 : 0 ≤ M_pref := by linarith
  set Z₀ := ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖
  have hZ₀0 : 0 ≤ Z₀ := by linarith
  obtain ⟨hAnal_l, hDiag_l, _, hFderiv_l⟩ :=
    hB W s hW hs x₀ hx₀ hscaleNorm hscaleRe hZ₀1 hlate
  let den_l : ℝ := (C₀_l * W) ^ (m + 1) * (1 + Z₀)
  let den : ℝ := (C₀ * W) ^ (m + 1) * (1 + Z₀)
  let rz_l : ℝ := ε₀_l / den_l
  let rz : ℝ := ε₀ / den
  have hC₀W_l : 1 ≤ C₀_l * W := by nlinarith
  have hC₀W_le : C₀_l * W ≤ C₀ * W := mul_le_mul_of_nonneg_right hC₀ (by linarith)
  have hpow_l1 : 1 ≤ (C₀_l * W) ^ (m + 1) := one_le_pow₀ hC₀W_l
  have hden_l1 : 1 ≤ den_l := by dsimp [den_l]; nlinarith
  have hden_le : den_l ≤ den :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hC₀W_le (m + 1)) (by linarith)
  have hden1 : 1 ≤ den := hden_l1.trans hden_le
  have hrz_pos : 0 < rz := div_pos hε₀0 (by linarith)
  have hrz_l_pos : 0 < rz_l := div_pos hε₀_l (by linarith)
  have hrz_le_l : rz ≤ rz_l :=
    (div_le_div_of_nonneg_left hε₀0.le (by linarith) hden_le).trans
      (div_le_div_of_nonneg_right hε₀ (by linarith))
  have hrz_le1 : rz ≤ 1 := (div_le_one (by linarith)).mpr (hε₀1.trans hden1)
  have hAnal : AnalyticOnNhd ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α)
      (Metric.ball (x₀, star x₀) (rz / 2)) :=
    hAnal_l.mono (Metric.ball_subset_ball (by linarith))
  have hDiag : ∀ x ∈ Metric.ball x₀ (rz / 2),
      layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α x =
        layerPolarizedPrefix X C word A j.val j.isLt.le α (x, star x) :=
    fun x hx => hDiag_l x (Metric.ball_subset_ball (by linarith) hx)
  let ε_bd : ℝ := M_pref * Real.exp (c * s) * ((1 + Z₀) / rz) * Real.exp (-(γ * Z₀))
  have hFderiv : ∀ pt ∈ Metric.ball (x₀, star x₀) (rz / 2), ∀ e : ComplexSpace (n + k), ‖e‖ ≤ 1 →
      ‖fderiv ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α) pt (0, e)‖ ≤ ε_bd := by
    intro pt hpt e he
    have hpt_l : pt ∈ Metric.ball (x₀, star x₀) (rz_l / 2) :=
      Metric.ball_subset_ball (by linarith) hpt
    have hraw := hFderiv_l pt hpt_l e he
    have hSθ : Sθ_l ≤ max Sθ_l 0 := le_max_left _ _
    have hexp_cs : Real.exp (c_l * (s + 1)) ≤ Real.exp c_l * Real.exp (c * s) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hdiv_rz : Z₀ / rz_l ≤ (1 + Z₀) / rz :=
      (div_le_div_of_nonneg_right (by linarith) hrz_l_pos.le).trans
        (div_le_div_of_nonneg_left (by linarith) hrz_pos hrz_le_l)
    have hexp_γ : Real.exp (-(cθ_l * (p_α * A₀ * Z₀ / 2))) ≤ Real.exp (-(γ * Z₀)) := by
      apply Real.exp_le_exp.mpr
      have hγZ : γ * Z₀ ≤ γ_l * Z₀ := mul_le_mul_of_nonneg_right hγ hZ₀0
      have hγ_eq : cθ_l * (p_α * A₀ * Z₀ / 2) = γ_l * Z₀ := by dsimp [γ_l]; ring
      linarith
    have hpref_le : 500 * (Ct₀_l * Real.exp c_l) * max Sθ_l 0 * (3 * p_α * A₀) ≤ M_pref :=
      (le_max_right 1 _).trans hM_pref
    have h1 : 500 * (Ct₀_l * Real.exp (c_l * (s + 1))) * Sθ_l ≤
        500 * (Ct₀_l * (Real.exp c_l * Real.exp (c * s))) * max Sθ_l 0 := by
      have h1a : 500 * (Ct₀_l * Real.exp (c_l * (s + 1))) * Sθ_l ≤
          500 * (Ct₀_l * Real.exp (c_l * (s + 1))) * max Sθ_l 0 :=
        mul_le_mul_of_nonneg_left hSθ (by positivity)
      have h1b : 500 * (Ct₀_l * Real.exp (c_l * (s + 1))) * max Sθ_l 0 ≤
          500 * (Ct₀_l * (Real.exp c_l * Real.exp (c * s))) * max Sθ_l 0 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_cs hCt₀_l) (by positivity))
          (le_max_right _ _)
      exact h1a.trans h1b
    have h2 : 3 * p_α * A₀ * Z₀ / rz_l ≤ (3 * p_α * A₀) * ((1 + Z₀) / rz) := by
      rw [show 3 * p_α * A₀ * Z₀ / rz_l = (3 * p_α * A₀) * (Z₀ / rz_l) by ring]
      exact mul_le_mul_of_nonneg_left hdiv_rz (by positivity)
    have h3 : (500 * (Ct₀_l * (Real.exp c_l * Real.exp (c * s))) * max Sθ_l 0) *
          ((3 * p_α * A₀) * ((1 + Z₀) / rz)) ≤
        M_pref * Real.exp (c * s) * ((1 + Z₀) / rz) := by
      calc (500 * (Ct₀_l * (Real.exp c_l * Real.exp (c * s))) * max Sθ_l 0) *
            ((3 * p_α * A₀) * ((1 + Z₀) / rz))
          = (500 * (Ct₀_l * Real.exp c_l) * max Sθ_l 0 * (3 * p_α * A₀)) *
              (Real.exp (c * s) * ((1 + Z₀) / rz)) := by ring
        _ ≤ M_pref * (Real.exp (c * s) * ((1 + Z₀) / rz)) :=
            mul_le_mul_of_nonneg_right hpref_le (by positivity)
        _ = M_pref * Real.exp (c * s) * ((1 + Z₀) / rz) := by ring
    refine hraw.trans ?_
    have h12 : (500 * (Ct₀_l * Real.exp (c_l * (s + 1))) * Sθ_l) * (3 * p_α * A₀ * Z₀ / rz_l) ≤
        M_pref * Real.exp (c * s) * ((1 + Z₀) / rz) := by
      refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans h3
    exact mul_le_mul h12 hexp_γ (by positivity) (by positivity)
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
  have hjet := hpol hAnal hDiag hFderiv word' l hδ_pos hR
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
        (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)) x₀‖ ≤
      2 * ε_bd * (2 / δ) ^ nmax :=
    hjet.trans (mul_le_mul_of_nonneg_left hpow_le hε_nonneg)
  let inv_rz : ℝ := (C₀ ^ (m + 1) / ε₀) * W ^ (m + 1) * (1 + Z₀)
  have h_div_rz : ∀ x : ℝ, x / rz = x * inv_rz := by
    intro x
    dsimp [rz, den, inv_rz]
    rw [div_div_eq_mul_div, mul_pow]
    ring
  have h2δ_inv : 2 / δ =
      (8 * ((nmax : ℝ) + 1)) * (C₀ ^ (m + 1) / ε₀) * W ^ (m + 1) * (1 + Z₀) := by
    rw [h2δ_eq, h_div_rz]
    dsimp [inv_rz]
    ring
  have h2δ_pow : (2 / δ) ^ nmax =
      (8 * ((nmax : ℝ) + 1)) ^ nmax * (C₀ ^ (m + 1) / ε₀) ^ nmax *
        (W ^ (m + 1)) ^ nmax * (1 + Z₀) ^ nmax := by
    rw [h2δ_inv, mul_pow, mul_pow, mul_pow]
  refine hjet'.trans (le_of_eq ?_)
  dsimp [ε_bd]
  rw [h_div_rz (1 + Z₀), h2δ_pow]
  dsimp [inv_rz]
  simp only [pow_succ]
  ring

private theorem exists_room_domain_threshold
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i)) :
    ∃ H_dom_all : RateThreshold m,
      (∀ e ∈ H_dom_all.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
        z ∈ ((T.test i).geometry.room sign j).domain →
        H_dom_all.Ready (T.test i).path z.re →
        let T' := T.test i
        let x₀ := T'.input z
        let L := T'.path.referenceLog j z.re
        let s := ((T'.geometry.determination sign j).scale j z).re
        let W := Real.exp (L + 1)
        let K_buf := ((T.bufferBound + 1).factorial : ℝ) * Real.exp 1
        1 ≤ W ∧ 0 ≤ s ∧ 1 ≤ K_buf * s ∧ W ≤ Real.exp (K_buf * s) ∧
          x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val ∧
          (∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W) ∧
          (∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| ≤ s) ∧
          (∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
            ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W) := by
  classical
  let Rq := (layerRequestPlan X C hC A word R').working
  have hball : Metric.ball (complexify b) (2 * layerChartRadius A) ⊆
      (layerBaseChartData A).ordinaryDomain :=
    (Metric.ball_subset_ball (by linarith [layerChartRadius_pos A])).trans (ball_layerChartRadius A)
  obtain ⟨K₀_clk, hK₀_clk⟩ := LayerChartData.exists_restrict_clock_bound (layerBaseChartData A)
    (layerChartRadius_pos A) hball
  obtain ⟨K₁_fac, hK₁_fac⟩ := exists_layerFactor_restrict_bound (layerBaseChartData A)
    (layerChartRadius_pos A) hball
  have hroom : ∀ (Tt : PacketTest F n b Rq) sign (j : Fin m) z,
      z ∈ (Tt.geometry.room sign j).domain →
        Tt.ordinary.value z ∈ layerPlanRoom X C hC A word
          (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest.working :=
    fun Tt sign j z hz => fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
      (germ_mem_layerPlanRoom X C hC A word _) ((Tt.room_ordinary_range hz).2)
  have hop : ∀ (Tt : PacketTest F n b Rq) z,
      complexOrdinaryPart (Tt.input z) = Tt.ordinary.value z := fun Tt z => by
    funext q
    simp [complexOrdinaryPart, PacketTest.input]
  have hK₀' : ∀ w ∈ (layerChartData A).ordinaryDomain,
      ‖(layerChartData A).clock.value w‖ ≤ max K₀_clk 0 :=
    fun w hw => (hK₀_clk w hw).trans (le_max_left _ _)
  let δ_pres : ℝ := 1 / (4 * (1 + ∑ l, |layerRatioCoeff A l| + max K₀_clk 0))
  have hsum_ratio_nonneg : 0 ≤ ∑ l : Fin m, |layerRatioCoeff A l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hδ_pres_pos : 0 < δ_pres := by
    dsimp [δ_pres]
    have : 0 ≤ max K₀_clk 0 := le_max_right _ _
    positivity
  have hδ_pres_le1 : δ_pres ≤ 1 := by
    dsimp [δ_pres]
    rw [div_le_one (by have : 0 ≤ max K₀_clk 0 := le_max_right _ _; linarith)]
    have : 0 ≤ max K₀_clk 0 := le_max_right _ _
    linarith
  let p_max : ℕ := max T.bufferBound T.polylogBound
  obtain ⟨H_pres, hH_pres_chart, hH_pres⟩ := presentation_argument_small
    (layerPresentation X C word (layerChartData A) 0 0) Rq K₁_fac
    (fun Tt sign j z hz t => hK₁_fac _ (hroom Tt sign j z hz).1.1 t)
    (fun t h => ((le_layerPresentationSideWeight A t h).trans
      (le_add_of_nonneg_left (layerPlanSideWeight_nonneg A))).trans
        (layerRequestPlan_sideWeight X C hC A word R'))
    T.commonBound p_max T.geometry_error hδ_pres_pos
  have h_dom_ex : ∀ j : Fin m,
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ {R'' : PacketRequest m n k b} (Ev : FlagChartExtension D) (Tt : PacketTest F n b R''),
          ChartTestRooms Ev Tt → 1 ≤ Tt.geometry.sideWeight →
          (∀ u, Tt.geometry.commonStart < u → Tt.geometry.error.value u ≤ T.geometry_error.value u) →
          ∀ sign (j' : Fin m) z, j' ≤ j → z ∈ (Tt.geometry.room sign j').domain →
            H.Ready Tt.path z.re → ∀ l, j < l →
              1 * (flagScales Ev (Tt.input z) l).re ≤ (flagScales Ev (Tt.input z) j).re :=
    fun j => chart_ratio_dominance (C := D) j 1 zero_le_one T.geometry_error
  choose H_dom hH_dom_chart hH_dom using h_dom_ex
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u ≥ U, T.geometry_error.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds one_pos))
  let H_chart : RateThreshold m :=
    ⟨H_pres.comparisons ++ (List.finRange m).flatMap (fun j => (H_dom j).comparisons)⟩
  have hH_chart : ∀ e ∈ H_chart.comparisons, ChartComparison e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH_pres_chart e he
    · obtain ⟨j, -, hej⟩ := List.mem_flatMap.mp he
      exact hH_dom_chart j e hej
  let H_dom_all : RateThreshold m :=
    raiseComparisonThreshold H_chart T.threshold (max 1 (Real.exp U))
  refine ⟨H_dom_all, PrefixLeadModulus.raised_expressions T H_chart hH_chart (max 1 (Real.exp U)), ?_⟩
  intro i sign j z hzRoom hready
  let T' := T.test i
  let x₀ := T'.input z
  let L := T'.path.referenceLog j z.re
  let s := ((T'.geometry.determination sign j).scale j z).re
  let W := Real.exp (L + 1)
  let K_buf := ((T.bufferBound + 1).factorial : ℝ) * Real.exp 1
  have hready_chart : H_chart.Ready T'.path z.re :=
    raiseComparisonThreshold_ready_base hready
  have hready_pres : H_pres.Ready T'.path z.re :=
    fun e he => hready_chart e (List.mem_append_left _ he)
  have hready_dom : (H_dom j).Ready T'.path z.re :=
    fun e he => hready_chart e (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, he⟩))
  have hL1 : 1 < L := T'.geometry.reference_positive sign j j z.re hzRoom.1
  have hL0 : 0 ≤ L := by linarith
  have hW1 : 1 ≤ W := Real.one_le_exp (by linarith)
  have hret_j : Real.exp L / (1 + L) ^ T'.geometry.bufferPower ≤ s :=
    T'.geometry.retained_buffer sign j j z le_rfl hzRoom
  have hpow_buf : (1 + L) ^ T'.geometry.bufferPower ≤ (1 + L) ^ T.bufferBound :=
    pow_le_pow_right₀ (by linarith) (T.buffer_bound i)
  have hret_bound : Real.exp L / (1 + L) ^ T.bufferBound ≤ s :=
    (div_le_div_of_nonneg_left (Real.exp_pos L).le (pow_pos (by linarith) _) hpow_buf).trans hret_j
  have hs0 : 0 ≤ s :=
    (div_pos (Real.exp_pos L) (pow_pos (by linarith) _)).le.trans hret_bound
  have h1L_le : 1 + L ≤ K_buf * s :=
    one_add_le_factorial_mul_scale T.bufferBound hL0 hret_bound
  have h1_le_Kbuf_s : 1 ≤ K_buf * s := by linarith
  have hW_le_exp : W ≤ Real.exp (K_buf * s) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsmall_arg : ∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
      ‖(layerPresentation X C word (layerChartData A) 0 0).argument t x₀‖ ≤ δ_pres :=
    fun t ht => hH_pres (T.test i).errorFromStart (hrooms i) (T.geometry_bound i)
      ((T.buffer_bound i).trans (le_max_left _ _))
      ((T.polylog_bound i).trans (le_max_right _ _))
      (T.errorFromStart_error_le i) sign j z hzRoom hready_pres t ht
  have hx₀_box : complexOrdinaryPart x₀ ∈ layerBoxRoom B (layerChartData A) := by
    rw [hop]
    exact (hroom T' sign j z hzRoom).1
  have hx₀_extract : x₀ ∈ (layerPresentation X C word (layerChartData A) 0 0).extractDomain j.val :=
    layerPresentation_mem_extractDomain X C word (layerChartData A) j.val (K₀ := max K₀_clk 0)
      hx₀_box (by rw [hop]; exact hK₀' _ (hroom T' sign j z hzRoom).1.1) hsmall_arg
  have hmargin : 0 ≤ layerBoxMargin B A := le_max_left 0 _
  have hx₀_dom : x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val :=
    ⟨hx₀_extract, layerBoundedBox_mono (by linarith) (by linarith) (by linarith) hx₀_box.2⟩
  have hlate : ∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
      ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W := by
    intro t ht
    have hpt : ((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t =
        (layerPresentation X C word (layerChartData A) 0 0).argument t x₀ := by
      simp only [FlagPresentation.pointAt]
      rw [if_neg ht]
    rw [hpt]
    exact (hsmall_arg t ht).trans (hδ_pres_le1.trans hW1)
  have hbg : ∀ l, (T'.geometry.determination sign j).background z l =
      (layerChartExtension A).background (T'.ordinary.value z) l :=
    (hrooms i).1 sign j z hzRoom
  have hscaleEq : ∀ l, flagScales (layerChartExtension A) x₀ l =
      (T'.geometry.determination sign j).scale l z :=
    fun l => flagScales_input_eq_scale (layerChartExtension A) T' hzRoom hbg l
  have hpath : T'.path.start < z.re := path_start_lt_of_band_mem T'.geometry hzRoom
  have herr1 : T'.geometry.error.value z.re ≤ 1 := by
    have hlast := PrefixLeadModulus.raised_ready_log T H_chart hready T'.path.smallestNode
    rw [T'.path.smallest_log z.re hpath] at hlast
    have hEU : Real.exp U ≤ Real.exp z.re := (le_max_right 1 _).trans hlast
    exact (T.geometry_error_bound i z.re ((T.test i).cut_le_re_of_mem_room hzRoom)).trans
      (hU z.re (Real.exp_le_exp.mp hEU))
  have hscaleNorm : ∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W := by
    intro l hjl
    rw [hscaleEq l, BandDetermination.scale, Complex.norm_exp]
    have hLl : T'.path.referenceLog l z.re ≤ L := by
      rcases eq_or_lt_of_le hjl with rfl | hlt
      · exact le_rfl
      · have hgap := PrefixLeadModulus.raised_ready_gap T H_chart hready j l hlt
        have h1 : 1 ≤ T'.path.referenceLog j z.re - T'.path.referenceLog l z.re :=
          (le_max_left 1 _).trans hgap
        linarith
    have hang := T'.geometry.angular_real sign j l z hjl hzRoom
    have h1 : ((T'.geometry.determination sign j).logarithm l z).re ≤
        T'.path.referenceLog l z.re + T'.geometry.error.value z.re := by
      linarith [(abs_le.mp hang).2]
    exact Real.exp_le_exp.mpr (by linarith)
  have hscaleRe : ∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| ≤ s := by
    intro l hjl
    have hret_l := T'.geometry.retained_buffer sign j l z hjl hzRoom
    have hpos_l : 0 < (flagScales (layerChartExtension A) x₀ l).re := by
      rw [hscaleEq l]
      refine lt_of_lt_of_le ?_ hret_l
      have href := T'.geometry.reference_positive sign j l z.re hzRoom.1
      exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    rw [abs_of_pos hpos_l]
    rcases eq_or_lt_of_le hjl with rfl | hlt
    · rw [hscaleEq j]
    · have hsw1 : 1 ≤ T'.geometry.sideWeight := by
        linarith [T'.geometry.sideWeight_large]
      have hdom := hH_dom j (layerChartExtension A) T' (hrooms i) hsw1
        (fun u hu => T.geometry_error_bound i u (by
          rw [← (T.test i).geometry_backstep]; exact hu.le))
        sign j z le_rfl hzRoom hready_dom l hlt
      rw [one_mul, hscaleEq j] at hdom
      exact hdom
  exact ⟨hW1, hs0, h1_le_Kbuf_s, hW_le_exp, hx₀_dom, hscaleNorm, hscaleRe, hlate⟩

/-- Pointwise form of the independent anti-holomorphic defects of the weighted prefix function of a layer jet at the
test inputs: they are bounded by a constant times an exponential of minus a multiple of the modulus of the leading
scale, uniformly over the family, with every requested independent derivative.
Source: `07-regular.tex:511–526`. -/
theorem layer_independentDefect_input_bound_of_bidisk
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (hbidisk : ∀ (j : Fin m) (α : Space j.val)
      (_hl : (layerLeadNode A).val < j.val) (_hσ : j.val ≤ layerInverseIndex A) {η : ℝ}, 0 < η →
      ∃ C₀ ε₀ M c Ct₀ Sθ cθ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ 0 ≤ Ct₀ ∧ 0 < cθ ∧
        ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
        ∀ x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val,
          (∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W) →
          (∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| ≤ s) →
          η ≤ ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ →
          (∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
            ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W) →
            AnalyticOnNhd ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α)
              (Metric.ball (x₀, star x₀) (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)))) ∧
            (∀ x ∈ Metric.ball x₀ (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖))),
              layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α x =
                layerPolarizedPrefix X C word A j.val j.isLt.le α (x, star x)) ∧
            (∀ p ∈ Metric.ball (x₀, star x₀) (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖))),
              ‖layerPolarizedPrefix X C word A j.val j.isLt.le α p‖ ≤ M * Real.exp (c * s)) ∧
            ∀ pt ∈ Metric.ball (x₀, star x₀)
                (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)) / 2),
              ∀ e : ComplexSpace (n + k), ‖e‖ ≤ 1 →
                ‖fderiv ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α) pt (0, e)‖ ≤
                  500 * (Ct₀ * Real.exp (c * (s + 1))) * Sθ *
                    (3 * layerProportion X C word (layerCharge A α) * layerLeadCoeff A *
                        ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ /
                      (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)))) *
                    Real.exp (-(cθ * (layerProportion X C word (layerCharge A α) * layerLeadCoeff A *
                      ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ / 2))))
    (hpol : ∀ {d : ℕ} {f : ComplexSpace d → ℂ}
      {G : ComplexSpace d × ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R ε : ℝ},
      AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R) →
      (∀ x ∈ Metric.ball x₀ R, f x = G (x, star x)) →
      (∀ p ∈ Metric.ball (x₀, star x₀) R, ∀ e : ComplexSpace d, ‖e‖ ≤ 1 →
        ‖fderiv ℂ G p (0, e)‖ ≤ ε) →
      ∀ (word' : List (ComplexDerivativeSlot d)) (l : Fin d) {δ : ℝ}, 0 < δ →
      ((word'.length : ℝ) + 1) * δ < R →
      ‖inputDefect l (complexIndependentJet word' f) x₀‖ ≤ 2 * ε * (2 / δ) ^ word'.length) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ l : Fin (n + k),
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ‖inputDefect l (complexIndependentJet word'
              (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)) ((T.test i).input z)‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖)) := by
  classical
  let constsAt : (j : Fin m) → (α : Space j.val) →
      (hl : (layerLeadNode A).val < j.val) → (hσ : j.val ≤ layerInverseIndex A) →
      ℝ × ℝ × ℝ × ℝ × ℝ :=
    fun j α hl hσ => (bidisk_defect_at_label X C word A hbidisk hpol j α hl hσ).choose
  have hconstsAt := fun (j : Fin m) (α : Space j.val)
      (hl : (layerLeadNode A).val < j.val) (hσ : j.val ≤ layerInverseIndex A) =>
    (bidisk_defect_at_label X C word A hbidisk hpol j α hl hσ).choose_spec
  let consts : Bool × PacketLabel m → ℝ × ℝ × ℝ × ℝ × ℝ := fun lbl =>
    if h : lbl.2.1.val < m then
      if hl : (layerLeadNode A).val < (⟨lbl.2.1.val, h⟩ : Fin m).val then
        if hσ : (⟨lbl.2.1.val, h⟩ : Fin m).val ≤ layerInverseIndex A then
          constsAt ⟨lbl.2.1.val, h⟩ lbl.2.2 hl hσ
        else (1, 1, 0, 1, 1)
      else (1, 1, 0, 1, 1)
    else (1, 1, 0, 1, 1)
  let Rq : PacketRequest m n k b := (layerRequestPlan X C hC A word R').working
  have hconsts_facts : ∀ lbl ∈ (requestedMainLabels Rq).toList,
      1 ≤ (consts lbl).1 ∧ 0 < (consts lbl).2.1 ∧
        0 ≤ (consts lbl).2.2.1 ∧ 1 ≤ (consts lbl).2.2.2.1 ∧ 0 < (consts lbl).2.2.2.2 := by
    intro lbl _
    dsimp only [consts]
    split_ifs with h hl hσ
    · have := hconstsAt ⟨lbl.2.1.val, h⟩ lbl.2.2 hl hσ
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
    all_goals exact ⟨le_rfl, one_pos, le_rfl, le_rfl, one_pos⟩
  let C₀ : ℝ := (requestedMainLabels Rq).toList.foldr (fun lbl acc => max (consts lbl).1 acc) 1
  let ε₀ : ℝ := (requestedMainLabels Rq).toList.foldr (fun lbl acc => min (consts lbl).2.1 acc) 1
  let c : ℝ := (requestedMainLabels Rq).toList.foldr (fun lbl acc => max (consts lbl).2.2.1 acc) 0
  let M_pref : ℝ := (requestedMainLabels Rq).toList.foldr (fun lbl acc => max (consts lbl).2.2.2.1 acc) 1
  let γ : ℝ := (requestedMainLabels Rq).toList.foldr (fun lbl acc => min (consts lbl).2.2.2.2 acc) 1
  have hC₀1 : 1 ≤ C₀ := le_foldr_max_base (requestedMainLabels Rq).toList (fun lbl => (consts lbl).1) 1
  have hε₀pos : 0 < ε₀ := foldr_min_pos _ _ one_pos (fun lbl hlbl => (hconsts_facts lbl hlbl).2.1)
  have hε₀1 : ε₀ ≤ 1 := foldr_min_base_le (requestedMainLabels Rq).toList (fun lbl => (consts lbl).2.1) 1
  have hc0 : 0 ≤ c := foldr_max_nonneg (requestedMainLabels Rq).toList (fun lbl => (consts lbl).2.2.1) le_rfl
  have hM_pref1 : 1 ≤ M_pref := le_foldr_max_base (requestedMainLabels Rq).toList (fun lbl => (consts lbl).2.2.2.1) 1
  have hγpos : 0 < γ := foldr_min_pos _ _ one_pos (fun lbl hlbl => (hconsts_facts lbl hlbl).2.2.2.2)
  have hC₀ge : ∀ lbl ∈ (requestedMainLabels Rq).toList, (consts lbl).1 ≤ C₀ :=
    fun lbl hlbl => le_foldr_max _ (fun lbl => (consts lbl).1) 1 hlbl
  have hε₀le : ∀ lbl ∈ (requestedMainLabels Rq).toList, ε₀ ≤ (consts lbl).2.1 :=
    fun lbl hlbl => foldr_min_le _ (fun lbl => (consts lbl).2.1) 1 hlbl
  have hcge : ∀ lbl ∈ (requestedMainLabels Rq).toList, (consts lbl).2.2.1 ≤ c :=
    fun lbl hlbl => le_foldr_max _ (fun lbl => (consts lbl).2.2.1) 0 hlbl
  have hM_prefge : ∀ lbl ∈ (requestedMainLabels Rq).toList, (consts lbl).2.2.2.1 ≤ M_pref :=
    fun lbl hlbl => le_foldr_max _ (fun lbl => (consts lbl).2.2.2.1) 1 hlbl
  have hγle : ∀ lbl ∈ (requestedMainLabels Rq).toList, γ ≤ (consts lbl).2.2.2.2 :=
    fun lbl hlbl => foldr_min_le _ (fun lbl => (consts lbl).2.2.2.2) 1 hlbl
  let c₀ : ℝ := γ / 2
  have hc₀pos : 0 < c₀ := half_pos hγpos
  refine ⟨c₀, hc₀pos, ?_⟩
  let nmax : ℕ := Rq.derivatives.sup List.length
  let K_buf : ℝ := ((T.bufferBound + 1).factorial : ℝ) * Real.exp 1
  have hKbuf1 : 1 ≤ K_buf := by
    dsimp [K_buf]
    have hfac1 : (1 : ℝ) ≤ ((T.bufferBound + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (T.bufferBound + 1)
    have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  let C_s : ℝ := c + ((nmax + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * K_buf + 1
  have hCs_pos : 0 < C_s := by dsimp [C_s]; positivity
  let δ : ℝ := min (1 / K_buf) (c₀ / (2 * C_s))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨_K_lead, H_lead, hH_lead, hsmall_lead⟩ :=
    layer_prefix_lead_modulus_small X C hC A word R' T hrooms δ hδ_pos
  obtain ⟨H_dom_all, hH_dom_all, hdom_all⟩ :=
    exists_room_domain_threshold X C hC A word R' T hrooms
  let H₀ : RateThreshold m := ⟨H_lead.comparisons ++ H_dom_all.comparisons⟩
  have hH₀ : ∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH_lead e he
    · exact hH_dom_all e he
  let K_const : ℝ := 2 * M_pref * (8 * ((nmax : ℝ) + 1)) ^ nmax * (C₀ ^ (m + 1) / ε₀) ^ (nmax + 1)
  have hK_const_nonneg : 0 ≤ K_const := by dsimp [K_const]; positivity
  let K₀ : ℝ := K_const * (((nmax + 2).factorial : ℝ) * Real.exp (c₀ / 2) / (c₀ / 2) ^ (nmax + 2))
  refine ⟨K₀, H₀, hH₀, fun K H hK hH => ?_⟩
  intro i sign j α hlab hprefix hσ word' hword' l z hzRoom hready
  have hlead : (layerLeadNode A).val < j.val := hprefix.2.2
  have hready_lead : H_lead.Ready (T.test i).path z.re :=
    fun e he => hready e (hH e (List.mem_append_left _ he))
  have hready_dom : H_dom_all.Ready (T.test i).path z.re :=
    fun e he => hready e (hH e (List.mem_append_right _ he))
  obtain ⟨hW1, hs0, h1_le_Kbuf_s, hW_le_exp, hx₀_dom, hscaleNorm, hscaleRe, hlate⟩ :=
    hdom_all i sign j z hzRoom hready_dom
  set T' := T.test i
  set x₀ := T'.input z
  set L := T'.path.referenceLog j z.re
  set s := ((T'.geometry.determination sign j).scale j z).re
  set W := Real.exp (L + 1)
  set Z₀ := ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖
  have hZ₀0 : 0 ≤ Z₀ := norm_nonneg _
  have hs_le_δZ₀ : s ≤ δ * Z₀ :=
    hsmall_lead _K_lead H_lead le_rfl (fun _ h => h) i sign j z hlead hσ hzRoom hready_lead
  have hZ₀1 : 1 ≤ Z₀ := by
    have hδK : K_buf * δ ≤ 1 := by
      have h1 : δ ≤ 1 / K_buf := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ K_buf)
      have h3 : K_buf * (1 / K_buf) = 1 := mul_one_div_cancel (by linarith)
      linarith
    calc (1 : ℝ) ≤ K_buf * s := h1_le_Kbuf_s
      _ ≤ K_buf * (δ * Z₀) := mul_le_mul_of_nonneg_left hs_le_δZ₀ (by linarith)
      _ = (K_buf * δ) * Z₀ := by ring
      _ ≤ 1 * Z₀ := mul_le_mul_of_nonneg_right hδK hZ₀0
      _ = Z₀ := one_mul _
  have hlbl_mem : (sign, ⟨j.castSucc, α⟩) ∈ (requestedMainLabels Rq).toList :=
    Finset.mem_toList.mpr (mem_requestedMainLabels.mpr hlab)
  have hconsts_eq : consts (sign, ⟨j.castSucc, α⟩) = constsAt j α hlead hσ := by
    dsimp only [consts]
    have hjlt : (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m := j.isLt
    rw [dif_pos hjlt]
    change (if hl : (layerLeadNode A).val < j.val then
        if hσ' : j.val ≤ layerInverseIndex A then constsAt j α hl hσ' else (1, 1, 0, 1, 1)
      else (1, 1, 0, 1, 1)) = constsAt j α hlead hσ
    rw [dif_pos hlead, dif_pos hσ]
  have hC₀_at : (constsAt j α hlead hσ).1 ≤ C₀ := by
    rw [← hconsts_eq]; exact hC₀ge _ hlbl_mem
  have hε₀_at : ε₀ ≤ (constsAt j α hlead hσ).2.1 := by
    rw [← hconsts_eq]; exact hε₀le _ hlbl_mem
  have hc_at : (constsAt j α hlead hσ).2.2.1 ≤ c := by
    rw [← hconsts_eq]; exact hcge _ hlbl_mem
  have hM_at : (constsAt j α hlead hσ).2.2.2.1 ≤ M_pref := by
    rw [← hconsts_eq]; exact hM_prefge _ hlbl_mem
  have hγ_at : γ ≤ (constsAt j α hlead hσ).2.2.2.2 := by
    rw [← hconsts_eq]; exact hγle _ hlbl_mem
  have hword_len : word'.length ≤ nmax :=
    Finset.le_sup (f := List.length) hword'
  have hpointwise := (hconstsAt j α hlead hσ).2.2.2.2.2 nmax
    hC₀_at hε₀pos hε₀1 hε₀_at hc_at hM_at hγpos hγ_at
    hW1 hs0 hx₀_dom hscaleNorm hscaleRe hZ₀1 hlate word' hword_len l
  have hEs : Real.exp (c * s) * (W ^ (m + 1)) ^ (nmax + 1) ≤ Real.exp ((c₀ / 2) * Z₀) :=
    exp_scale_poly_absorb m nmax hc0 hKbuf1 hc₀pos hW1 hs0 hZ₀0 hW_le_exp hs_le_δZ₀
      (min_le_right _ _)
  have hγ_eq : γ * Z₀ = 2 * c₀ * Z₀ := by dsimp [c₀]; ring
  rw [hγ_eq] at hpointwise
  have hcomb := combine_defect_decay (nmax + 2) hK_const_nonneg hc₀pos hZ₀0 hEs
  refine (hpointwise.trans hcomb).trans ?_
  exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

end Hilbert16.OneRateLayers
