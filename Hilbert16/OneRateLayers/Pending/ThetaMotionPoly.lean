import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Polynomial motion of the clock correction
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

private lemma flagFirstIndex_eq_zero_of_lt {ν : Space m} {l : Fin m}
    (h : l.val < flagFirstIndex ν) : ν l = 0 := by
  classical
  by_contra hne
  unfold flagFirstIndex at h
  split_ifs at h with hh
  · exact Nat.find_min hh h ⟨l.isLt, hne⟩
  · exact hh ⟨l.val, l.isLt, hne⟩

private lemma flagShiftFrom_zero_eq {ν : Space m} (j : ℕ)
    (hzero : ∀ l : Fin m, l.val < j → ν l = 0) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = flagShiftFrom E j ν x := by
  classical
  unfold flagShiftFrom
  congr 1
  rw [neg_inj]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hj : j ≤ l.val
  · simp [hj]
  · have hz : ν l = 0 := hzero l (by omega)
    simp [hj, hz]

private lemma flagShiftFrom_exp_motion {ν : Space m} (j : ℕ) (x₀ x : ComplexSpace (n + k)) :
    flagShiftFrom E j ν x = flagShiftFrom E j ν x₀ *
      Complex.exp (-(∑ l : Fin m,
        if j ≤ l.val then (ν l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0)) := by
  classical
  unfold flagShiftFrom
  have hsplit : (∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) =
      (∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x₀ l else 0) +
      (∑ l : Fin m, if j ≤ l.val then
        (ν l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hj : j ≤ l.val
    · simp only [hj, ite_true]; ring
    · simp only [hj, ite_false]; ring
  rw [hsplit, neg_add, Complex.exp_add]

private lemma lateSum_norm_le {ν : Space m} (j : ℕ) {ε N : ℝ} {x₀ x : ComplexSpace (n + k)}
    (hε : 0 ≤ ε)
    (hscale : ∀ l : Fin m, j ≤ l.val → ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε)
    (hN : ∑ l : Fin m, |ν l| ≤ N) :
    ‖∑ l : Fin m, if j ≤ l.val then
      (ν l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0‖ ≤ N * ε := by
  classical
  calc ‖∑ l : Fin m, if j ≤ l.val then
        (ν l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0‖
      ≤ ∑ l : Fin m, ‖if j ≤ l.val then
        (ν l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ l : Fin m, |ν l| * ε := by
        apply Finset.sum_le_sum
        intro l _
        by_cases hj : j ≤ l.val
        · rw [ite_eq_left hj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hscale l hj) (abs_nonneg _)
        · rw [ite_eq_right hj, norm_zero]
          exact mul_nonneg (abs_nonneg _) hε
    _ = (∑ l : Fin m, |ν l|) * ε := by rw [Finset.sum_mul]
    _ ≤ N * ε := mul_le_mul_of_nonneg_right hN hε

private lemma layerFactor_exp_motion {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (t : Fin (m + 3)) {ε : ℝ} (x₀ x : ComplexSpace (n + k))
    (hbg : ∀ l, ‖E.background (complexOrdinaryPart x) l -
      E.background (complexOrdinaryPart x₀) l‖ ≤ ε)
    (hclk : ‖Y.clock.value (complexOrdinaryPart x) -
      Y.clock.value (complexOrdinaryPart x₀)‖ ≤ ε) (hε : 0 ≤ ε) :
    ∃ h : ℂ, ‖h‖ ≤ 2 * ε ∧
      layerFactor Y t (complexOrdinaryPart x) =
        layerFactor Y t (complexOrdinaryPart x₀) * Complex.exp h := by
  classical
  unfold layerFactor
  split_ifs with h0 h1 h2 h3 h4
  · refine ⟨-(Y.clock.value (complexOrdinaryPart x) -
      Y.clock.value (complexOrdinaryPart x₀)), ?_, ?_⟩
    · rw [norm_neg]; linarith
    · rw [← Complex.exp_add]; congr 1; ring
  · refine ⟨(E.background (complexOrdinaryPart x) (layerLeadNode A) -
        Y.clock.value (complexOrdinaryPart x)) -
      (E.background (complexOrdinaryPart x₀) (layerLeadNode A) -
        Y.clock.value (complexOrdinaryPart x₀)), ?_, ?_⟩
    · have hEq : (E.background (complexOrdinaryPart x) (layerLeadNode A) -
            Y.clock.value (complexOrdinaryPart x)) -
          (E.background (complexOrdinaryPart x₀) (layerLeadNode A) -
            Y.clock.value (complexOrdinaryPart x₀)) =
          (E.background (complexOrdinaryPart x) (layerLeadNode A) -
            E.background (complexOrdinaryPart x₀) (layerLeadNode A)) -
          (Y.clock.value (complexOrdinaryPart x) -
            Y.clock.value (complexOrdinaryPart x₀)) := by ring
      rw [hEq]
      calc ‖_ - _‖ ≤ ‖E.background (complexOrdinaryPart x) (layerLeadNode A) -
              E.background (complexOrdinaryPart x₀) (layerLeadNode A)‖ +
            ‖Y.clock.value (complexOrdinaryPart x) -
              Y.clock.value (complexOrdinaryPart x₀)‖ := norm_sub_le _ _
        _ ≤ 2 * ε := by linarith [hbg (layerLeadNode A), hclk]
    · rw [← Complex.exp_add]; congr 1; ring
  · refine ⟨-(E.background (complexOrdinaryPart x) (layerLeadNode A) -
      E.background (complexOrdinaryPart x₀) (layerLeadNode A)), ?_, ?_⟩
    · rw [norm_neg]; linarith [hbg (layerLeadNode A)]
    · have hexp : Complex.exp (-E.background (complexOrdinaryPart x) (layerLeadNode A)) =
          Complex.exp (-E.background (complexOrdinaryPart x₀) (layerLeadNode A)) *
            Complex.exp (-(E.background (complexOrdinaryPart x) (layerLeadNode A) -
              E.background (complexOrdinaryPart x₀) (layerLeadNode A))) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
  · refine ⟨(E.background (complexOrdinaryPart x) (layerRatioNode t h3) -
        E.background (complexOrdinaryPart x) (layerLeadNode A)) -
      (E.background (complexOrdinaryPart x₀) (layerRatioNode t h3) -
        E.background (complexOrdinaryPart x₀) (layerLeadNode A)), ?_, ?_⟩
    · have hEq : (E.background (complexOrdinaryPart x) (layerRatioNode t h3) -
            E.background (complexOrdinaryPart x) (layerLeadNode A)) -
          (E.background (complexOrdinaryPart x₀) (layerRatioNode t h3) -
            E.background (complexOrdinaryPart x₀) (layerLeadNode A)) =
          (E.background (complexOrdinaryPart x) (layerRatioNode t h3) -
            E.background (complexOrdinaryPart x₀) (layerRatioNode t h3)) -
          (E.background (complexOrdinaryPart x) (layerLeadNode A) -
            E.background (complexOrdinaryPart x₀) (layerLeadNode A)) := by ring
      rw [hEq]
      calc ‖_ - _‖ ≤ ‖E.background (complexOrdinaryPart x) (layerRatioNode t h3) -
              E.background (complexOrdinaryPart x₀) (layerRatioNode t h3)‖ +
            ‖E.background (complexOrdinaryPart x) (layerLeadNode A) -
              E.background (complexOrdinaryPart x₀) (layerLeadNode A)‖ := norm_sub_le _ _
        _ ≤ 2 * ε := by linarith [hbg (layerRatioNode t h3), hbg (layerLeadNode A)]
    · rw [← Complex.exp_add]; congr 1; ring
  · refine ⟨-(Y.clock.value (complexOrdinaryPart x) -
      Y.clock.value (complexOrdinaryPart x₀)), ?_, ?_⟩
    · rw [norm_neg]; linarith
    · rw [← Complex.exp_add]; congr 1; ring
  · exfalso; omega

/- Proof sketch. (The clock term of `Θ` in `layerTheta` is `o · y₂`, 07-regular.tex:436–445.) `Θ(y) = ∑_l (c_l/A₀) y_{3+l} + (o/A₀) y₂` (`layerTheta`). At the evaluation point of band `j` the early
slots are zero and every late slot `t` is the actual argument `exp (-∑_l ν_{t,l} Z_l) · factor_t(ord)` with
`ν_t` vanishing before `j` (`FlagPresentation.argument_eq_shifted`: its first index is `≥ j`), so it depends only on the
scales from node `j` on and the ordinary part: `arg_t x = arg_t x₀ · exp w_t`, `‖w_t‖ ≤ (∑_l |ν_{t,l}|) ε + ‖Δ log factor_t‖`;
the factors are `exp` of linear combinations of backgrounds and the clock remainder (`layerFactor`: `e^{-o}`,
`e^{B_i - o}`, `e^{-B_i}/A₀`, `e^{B_l - B_i}`), so `‖Δ log factor_t‖ ≤ 3 ε`. Hence `‖Δ arg_t‖ ≤ 2 Cν ε ‖arg_t x₀‖ ≤
2 Cν ε W` for `Cν ε ≤ 1`, `Cν := 3 + max_t ∑_l |ν_{t,l}|`. The coefficient `o / A₀` of `y₂` moves by `ε / A₀` with
`‖o‖ ≤ K₀ + 1`, `‖y₂‖ ≤ W`. Sum: `‖ΔΘ‖ ≤ κ₁ ε (1 + W)` with `κ₁ := (∑_l |c_l / A₀| + (K₀ + 2)/A₀) · 2 Cν + 1/A₀`. -/
/-- Before the first index of the inverse leading clock, the clock correction `Θ` at the evaluation point of band
`j` moves by at most `κ₁ ε (1 + W)` on points where the scales from node `j` on, the backgrounds and the clock
remainder move by `ε ≤ 1/κ₁`, the late small arguments at the centre being bounded by `W`.
Source: `07-regular.tex:436–447,528–557`. -/
theorem layerTheta_pointAt_motion_poly (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (j : ℕ)
    (K₀ : ℝ) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ (W ε : ℝ) (x₀ x : ComplexSpace (n + k)), 0 ≤ ε → 0 ≤ W → ε * κ₁ ≤ 1 →
      (∀ t, ¬ (layerPresentation X C word Y 0 0).Early j t →
        ‖((layerPresentation X C word Y 0 0).pointAt j x₀).1 t‖ ≤ W) →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε) →
      (∀ l, ‖E.background (complexOrdinaryPart x) l - E.background (complexOrdinaryPart x₀) l‖ ≤ ε) →
      ‖Y.clock.value (complexOrdinaryPart x₀)‖ ≤ K₀ →
      ‖Y.clock.value (complexOrdinaryPart x) - Y.clock.value (complexOrdinaryPart x₀)‖ ≤ ε →
      ‖layerTheta Y ((layerPresentation X C word Y 0 0).pointAt j x) -
        layerTheta Y ((layerPresentation X C word Y 0 0).pointAt j x₀)‖ ≤ κ₁ * ε * (1 + W) := by
  classical
  let P : FlagPresentation E := layerPresentation X C word Y 0 0
  let Nν : ℝ := ∑ t : Fin (m + 3), ∑ l : Fin m, |layerExponent A t l|
  let Cν : ℝ := Nν + 3
  let Sρ : ℝ := ∑ l : Fin m, |layerRatioCoeff A l|
  let κ₁ : ℝ := max 1 (Cν * (4 + 2 * Sρ + 2 * K₀))
  refine ⟨κ₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro W ε x₀ x hε hW hκε hlate hscale hbg hclk0 hclk
  have hK0 : 0 ≤ K₀ := le_trans (norm_nonneg _) hclk0
  have hCν_ge1 : (1 : ℝ) ≤ Cν := by
    have hN : 0 ≤ Nν := Finset.sum_nonneg fun t _ =>
      Finset.sum_nonneg fun l _ => abs_nonneg _
    show (1 : ℝ) ≤ Nν + 3
    linarith
  have hSρ : 0 ≤ Sρ := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hκ_ge_Cν : Cν ≤ κ₁ := by
    have hBC : Cν ≤ Cν * (4 + 2 * Sρ + 2 * K₀) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Cν) hSρ,
        mul_nonneg (by linarith : (0 : ℝ) ≤ Cν) hK0]
    exact le_trans hBC (le_max_right _ _)
  have hCoef_le : 2 * Cν * Sρ + (3 + 2 * Cν * K₀) ≤ κ₁ := by
    have hBC : 2 * Cν * Sρ + (3 + 2 * Cν * K₀) ≤ Cν * (4 + 2 * Sρ + 2 * K₀) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Cν) hSρ,
        mul_nonneg (by linarith : (0 : ℝ) ≤ Cν) hK0]
    exact le_trans hBC (le_max_right _ _)
  have hCνε : Cν * ε ≤ 1 := by
    calc Cν * ε ≤ κ₁ * ε := mul_le_mul_of_nonneg_right hκ_ge_Cν hε
      _ = ε * κ₁ := by ring
      _ ≤ 1 := hκε
  have hNν : ∀ t : Fin (m + 3), ∑ l : Fin m, |layerExponent A t l| ≤ Nν := by
    intro t
    exact Finset.single_le_sum
      (f := fun t : Fin (m + 3) => ∑ l : Fin m, |layerExponent A t l|)
      (fun t _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ t)
  let yx : (Fin (m + 3) → ℂ) × ComplexSpace n := P.pointAt j x
  let y0 : (Fin (m + 3) → ℂ) × ComplexSpace n := P.pointAt j x₀
  have hslot : ∀ t : Fin (m + 3), ‖yx.1 t - y0.1 t‖ ≤ 2 * Cν * ε * W := by
    intro t
    by_cases hE : P.Early j t
    · have hx0 : yx.1 t = 0 := by
        dsimp only [yx]
        simp only [FlagPresentation.pointAt, hE, ite_true]
      have h00 : y0.1 t = 0 := by
        dsimp only [y0]
        simp only [FlagPresentation.pointAt, hE, ite_true]
      rw [hx0, h00, sub_self, norm_zero]
      positivity
    · have hxe : yx.1 t = P.argument t x := by
        dsimp only [yx]
        simp only [FlagPresentation.pointAt, hE, ite_false]
      have h0e : y0.1 t = P.argument t x₀ := by
        dsimp only [y0]
        simp only [FlagPresentation.pointAt, hE, ite_false]
      rw [hxe, h0e]
      have hfj : j ≤ flagFirstIndex (layerExponent A t) := by
        have h := not_lt.mp hE
        rwa [show P.exponent t = layerExponent A t from rfl] at h
      have hzero : ∀ l : Fin m, l.val < j → layerExponent A t l = 0 :=
        fun l hl => flagFirstIndex_eq_zero_of_lt (lt_of_lt_of_le hl hfj)
      have hfsx := flagShiftFrom_zero_eq (E := E) j hzero x
      have hfs0 := flagShiftFrom_zero_eq (E := E) j hzero x₀
      obtain ⟨hfac, hfac_norm, hfac_id⟩ :=
        layerFactor_exp_motion (A := A) Y t x₀ x hbg hclk hε
      have hSbound := lateSum_norm_le (E := E) (ν := layerExponent A t) (N := Nν)
        j hε hscale (hNν t)
      have hw : ‖-(∑ l : Fin m, if j ≤ l.val then
          (layerExponent A t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0) +
          hfac‖ ≤ Cν * ε := by
        calc ‖-(∑ l : Fin m, if j ≤ l.val then
              (layerExponent A t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0) + hfac‖
            ≤ ‖-(∑ l : Fin m, if j ≤ l.val then
                (layerExponent A t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0)‖ +
              ‖hfac‖ := norm_add_le _ _
          _ ≤ Nν * ε + 2 * ε := by
              rw [norm_neg]
              exact add_le_add hSbound hfac_norm
          _ = (Nν + 2) * ε := by ring
          _ ≤ Cν * ε := by
              apply mul_le_mul_of_nonneg_right _ hε
              show Nν + 2 ≤ Nν + 3
              linarith
      have hw1 : ‖-(∑ l : Fin m, if j ≤ l.val then
          (layerExponent A t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0) +
          hfac‖ ≤ 1 := le_trans hw hCνε
      have hW2 : ‖P.argument t x₀‖ ≤ W := by
        have h := hlate t hE
        rwa [h0e] at h
      have hid : P.argument t x = P.argument t x₀ * Complex.exp (-(∑ l : Fin m,
          if j ≤ l.val then
            (layerExponent A t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0) +
          hfac) := by
        rw [show P.argument t x = flagShiftFrom E 0 (layerExponent A t) x *
            layerFactor Y t (complexOrdinaryPart x) from rfl,
          show P.argument t x₀ = flagShiftFrom E 0 (layerExponent A t) x₀ *
            layerFactor Y t (complexOrdinaryPart x₀) from rfl,
          hfsx, hfs0, flagShiftFrom_exp_motion (E := E) (ν := layerExponent A t) j x₀ x,
          hfac_id, Complex.exp_add]
        ring
      calc ‖P.argument t x - P.argument t x₀‖
          = ‖P.argument t x₀ * (Complex.exp (-(∑ l : Fin m, if j ≤ l.val then
              (layerExponent A t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0) +
                hfac) - 1)‖ := by
            rw [hid]; congr 1; ring
        _ = ‖P.argument t x₀‖ * ‖Complex.exp (-(∑ l : Fin m, if j ≤ l.val then
              (layerExponent A t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0) +
                hfac) - 1‖ := norm_mul _ _
        _ ≤ W * (2 * ‖-(∑ l : Fin m, if j ≤ l.val then
              (layerExponent A t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0) +
                hfac‖) := by
            exact mul_le_mul hW2 (Complex.norm_exp_sub_one_le hw1) (norm_nonneg _) hW
        _ ≤ W * (2 * (Cν * ε)) := by
            apply mul_le_mul_of_nonneg_left _ hW
            linarith
        _ = 2 * Cν * ε * W := by ring
  have h2 : ‖yx.1 2‖ ≤ 3 * W := by
    by_cases hE : P.Early j (2 : Fin (m + 3))
    · have hx0 : yx.1 2 = 0 := by
        dsimp only [yx]
        simp only [FlagPresentation.pointAt, hE, ite_true]
      rw [hx0, norm_zero]; linarith
    · have hxe : yx.1 2 = P.argument (2 : Fin (m + 3)) x := by
        dsimp only [yx]
        simp only [FlagPresentation.pointAt, hE, ite_false]
      have h0e : y0.1 2 = P.argument (2 : Fin (m + 3)) x₀ := by
        dsimp only [y0]
        simp only [FlagPresentation.pointAt, hE, ite_false]
      have hdiff := hslot (2 : Fin (m + 3))
      rw [hxe, h0e] at hdiff
      have hW2 : ‖P.argument (2 : Fin (m + 3)) x₀‖ ≤ W := by
        have h := hlate (2 : Fin (m + 3)) hE
        rwa [h0e] at h
      have htri : ‖P.argument (2 : Fin (m + 3)) x‖ ≤
          ‖P.argument (2 : Fin (m + 3)) x₀‖ +
            ‖P.argument (2 : Fin (m + 3)) x - P.argument (2 : Fin (m + 3)) x₀‖ := by
        have h := norm_add_le (P.argument (2 : Fin (m + 3)) x₀)
          (P.argument (2 : Fin (m + 3)) x - P.argument (2 : Fin (m + 3)) x₀)
        rwa [show P.argument (2 : Fin (m + 3)) x₀ +
          (P.argument (2 : Fin (m + 3)) x - P.argument (2 : Fin (m + 3)) x₀) =
          P.argument (2 : Fin (m + 3)) x from by ring] at h
      rw [hxe]
      calc ‖P.argument (2 : Fin (m + 3)) x‖ ≤ _ := htri
        _ ≤ W + 2 * Cν * ε * W := add_le_add hW2 hdiff
        _ ≤ 3 * W := by nlinarith [hCνε, hW, hε]
  -- the clock term of `layerTheta` is `o · y₂` (no division by `A₀`)
  have hh0 : ‖Y.clock.value yx.2 * yx.1 2 - Y.clock.value y0.2 * y0.1 2‖ ≤
      (3 + 2 * Cν * K₀) * ε * W := by
    have hyx2 : yx.2 = complexOrdinaryPart x := rfl
    have hy02 : y0.2 = complexOrdinaryPart x₀ := rfl
    rw [hyx2, hy02]
    have hsplit : Y.clock.value (complexOrdinaryPart x) * yx.1 2 -
        Y.clock.value (complexOrdinaryPart x₀) * y0.1 2 =
        (Y.clock.value (complexOrdinaryPart x) -
          Y.clock.value (complexOrdinaryPart x₀)) * yx.1 2 +
        Y.clock.value (complexOrdinaryPart x₀) * (yx.1 2 - y0.1 2) := by ring
    rw [hsplit]
    have hA : ‖(Y.clock.value (complexOrdinaryPart x) -
        Y.clock.value (complexOrdinaryPart x₀)) * yx.1 2‖ ≤ ε * (3 * W) := by
      rw [norm_mul]
      exact mul_le_mul hclk h2 (norm_nonneg _) hε
    have hB : ‖Y.clock.value (complexOrdinaryPart x₀) * (yx.1 2 - y0.1 2)‖ ≤
        K₀ * (2 * Cν * ε * W) := by
      rw [norm_mul]
      exact mul_le_mul hclk0 (hslot (2 : Fin (m + 3))) (norm_nonneg _) hK0
    calc ‖(Y.clock.value (complexOrdinaryPart x) -
              Y.clock.value (complexOrdinaryPart x₀)) * yx.1 2 +
            Y.clock.value (complexOrdinaryPart x₀) * (yx.1 2 - y0.1 2)‖
        ≤ ‖(Y.clock.value (complexOrdinaryPart x) -
              Y.clock.value (complexOrdinaryPart x₀)) * yx.1 2‖ +
            ‖Y.clock.value (complexOrdinaryPart x₀) * (yx.1 2 - y0.1 2)‖ :=
          norm_add_le _ _
      _ ≤ ε * (3 * W) + K₀ * (2 * Cν * ε * W) := add_le_add hA hB
      _ = (3 + 2 * Cν * K₀) * ε * W := by ring
  have htheta : layerTheta Y yx - layerTheta Y y0 =
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) *
          (yx.1 (layerRatioIndex l) - y0.1 (layerRatioIndex l))) +
        (Y.clock.value yx.2 * yx.1 2 -
          Y.clock.value y0.2 * y0.1 2) := by
    rw [show layerTheta Y yx = (∑ l : Fin m,
        (layerRatioCoeff A l : ℂ) * yx.1 (layerRatioIndex l)) +
          Y.clock.value yx.2 * yx.1 2 from rfl,
      show layerTheta Y y0 = (∑ l : Fin m,
        (layerRatioCoeff A l : ℂ) * y0.1 (layerRatioIndex l)) +
          Y.clock.value y0.2 * y0.1 2 from rfl,
      show ((∑ l : Fin m, (layerRatioCoeff A l : ℂ) * yx.1 (layerRatioIndex l)) +
            Y.clock.value yx.2 * yx.1 2) -
          ((∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y0.1 (layerRatioIndex l)) +
            Y.clock.value y0.2 * y0.1 2) =
          ((∑ l : Fin m, (layerRatioCoeff A l : ℂ) * yx.1 (layerRatioIndex l)) -
            (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y0.1 (layerRatioIndex l))) +
          (Y.clock.value yx.2 * yx.1 2 -
            Y.clock.value y0.2 * y0.1 2) from by ring,
      ← Finset.sum_sub_distrib]
    have : (∑ l : Fin m, ((layerRatioCoeff A l : ℂ) * yx.1 (layerRatioIndex l) -
        (layerRatioCoeff A l : ℂ) * y0.1 (layerRatioIndex l))) =
        ∑ l : Fin m, (layerRatioCoeff A l : ℂ) *
          (yx.1 (layerRatioIndex l) - y0.1 (layerRatioIndex l)) := by
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [this]
  have hbound : ‖layerTheta Y yx - layerTheta Y y0‖ ≤
      Sρ * (2 * Cν * ε * W) + (3 + 2 * Cν * K₀) * ε * W := by
    rw [htheta]
    calc ‖(∑ l : Fin m, (layerRatioCoeff A l : ℂ) *
            (yx.1 (layerRatioIndex l) - y0.1 (layerRatioIndex l))) +
          (Y.clock.value yx.2 * yx.1 2 -
            Y.clock.value y0.2 * y0.1 2)‖
        ≤ ‖∑ l : Fin m, (layerRatioCoeff A l : ℂ) *
            (yx.1 (layerRatioIndex l) - y0.1 (layerRatioIndex l))‖ +
          ‖Y.clock.value yx.2 * yx.1 2 -
            Y.clock.value y0.2 * y0.1 2‖ := norm_add_le _ _
      _ ≤ Sρ * (2 * Cν * ε * W) + (3 + 2 * Cν * K₀) * ε * W := by
          apply add_le_add
          · calc ‖∑ l : Fin m, (layerRatioCoeff A l : ℂ) *
                  (yx.1 (layerRatioIndex l) - y0.1 (layerRatioIndex l))‖
                ≤ ∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ) *
                  (yx.1 (layerRatioIndex l) - y0.1 (layerRatioIndex l))‖ := norm_sum_le _ _
              _ ≤ ∑ l : Fin m, |layerRatioCoeff A l| * (2 * Cν * ε * W) := by
                  apply Finset.sum_le_sum
                  intro l _
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_left (hslot (layerRatioIndex l)) (abs_nonneg _)
              _ = Sρ * (2 * Cν * ε * W) := by
                  rw [← Finset.sum_mul]
          · exact hh0
  have hCoef : Sρ * (2 * Cν * ε * W) + (3 + 2 * Cν * K₀) * ε * W =
      (2 * Cν * Sρ + (3 + 2 * Cν * K₀)) * (ε * W) := by
    ring
  have hκpos : 0 < κ₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc ‖layerTheta Y yx - layerTheta Y y0‖
      ≤ Sρ * (2 * Cν * ε * W) + (3 + 2 * Cν * K₀) * ε * W := hbound
    _ = (2 * Cν * Sρ + (3 + 2 * Cν * K₀)) * (ε * W) := hCoef
    _ ≤ κ₁ * (ε * W) := mul_le_mul_of_nonneg_right hCoef_le (mul_nonneg hε hW)
    _ ≤ κ₁ * (ε * (1 + W)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hε) hκpos.le
    _ = κ₁ * ε * (1 + W) := by ring

end Hilbert16.OneRateLayers
