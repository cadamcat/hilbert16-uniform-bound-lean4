import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Polygon
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.Weighted.Pending.FastFieldEstimates
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonFrozen
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonOKConvex
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonOKOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonSides
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonUnique
import Hilbert16.MixedLayers.Weighted.Pending.FastProfileBound
import Hilbert16.MixedLayers.Weighted.Pending.FastSideSolution
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private lemma ode_zero_of_norm_deriv_le {K : ℝ} (hK : 0 < K) {w w' : ℝ → ℂ}
    (hw0 : w 0 = 0)
    (hderiv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (w' τ) (Icc 0 1) τ)
    (hbound : ∀ τ ∈ Icc (0 : ℝ) 1, ‖w' τ‖ ≤ K * ‖w τ‖) :
    ∀ τ ∈ Icc (0 : ℝ) 1, w τ = 0 := by
  have hcont : ContinuousOn w (Icc 0 1) :=
    fun τ hτ => (hderiv τ hτ).continuousWithinAt
  let φ : ℝ → ℝ := fun τ => Real.exp (-(4 * K * τ)) * ‖w τ‖
  have hφ_cont : ContinuousOn φ (Icc 0 1) := by
    refine ContinuousOn.mul ?_ hcont.norm
    fun_prop
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨τ₀, hτ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hφ_cont
  have hφ_nonneg : ∀ τ, 0 ≤ φ τ := fun τ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hφ0 : φ τ₀ ≤ 0 := by
    let a : ℝ := max 0 (τ₀ - 1 / (4 * K))
    have ha_le : a ≤ τ₀ := max_le hτ₀.1 (sub_le_self τ₀ (by positivity))
    have hsub_len : τ₀ - a ≤ 1 / (4 * K) := by
      have : τ₀ - 1 / (4 * K) ≤ a := le_max_right _ _
      linarith
    have hIcc_sub : Icc a τ₀ ⊆ Icc (0 : ℝ) 1 :=
      fun s hs => ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 hτ₀.2⟩
    have hM : ∀ s ∈ Icc a τ₀, ‖w s‖ ≤ Real.exp (4 * K * τ₀) * φ τ₀ := by
      intro s hs
      have hle : φ s ≤ φ τ₀ := hmax (hIcc_sub hs)
      calc
        ‖w s‖ = Real.exp (4 * K * s) * φ s := by
          dsimp [φ]
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (4 * K * s) * φ τ₀ :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ ≤ Real.exp (4 * K * τ₀) * φ τ₀ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hφ_nonneg τ₀)
          nlinarith [hs.2]
    have hlip : ‖w τ₀ - w a‖ ≤ (K * (Real.exp (4 * K * τ₀) * φ τ₀)) * (τ₀ - a) := by
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => (hderiv s (hIcc_sub hs)).mono hIcc_sub)
        (fun s hs => le_trans (hbound s (hIcc_sub hs))
          (mul_le_mul_of_nonneg_left (hM s hs) hK.le))
        (convex_Icc a τ₀) (left_mem_Icc.mpr ha_le) (right_mem_Icc.mpr ha_le)
      rwa [Real.norm_of_nonneg (sub_nonneg.mpr ha_le)] at h1
    have hlip' : ‖w τ₀ - w a‖ ≤ (1 / 4) * (Real.exp (4 * K * τ₀) * φ τ₀) := by
      have hK_sub : K * (τ₀ - a) ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left hsub_len hK.le
        have hK_ne : K ≠ 0 := hK.ne'
        calc
          K * (τ₀ - a) ≤ K * (1 / (4 * K)) := this
          _ = 1 / 4 := by field_simp
      calc
        ‖w τ₀ - w a‖ ≤ (K * (τ₀ - a)) * (Real.exp (4 * K * τ₀) * φ τ₀) := by
          linarith [hlip]
        _ ≤ (1 / 4) * (Real.exp (4 * K * τ₀) * φ τ₀) :=
          mul_le_mul_of_nonneg_right hK_sub (mul_nonneg (Real.exp_pos _).le (hφ_nonneg τ₀))
    have hwa : ‖w a‖ ≤ (1 / 2) * (Real.exp (4 * K * τ₀) * φ τ₀) := by
      rcases le_total (τ₀ - 1 / (4 * K)) 0 with hle0 | hgt0
      · have ha0 : a = 0 := max_eq_left hle0
        rw [ha0, hw0, norm_zero]
        positivity
      · have ha_eq : a = τ₀ - 1 / (4 * K) := max_eq_right hgt0
        have hle : φ a ≤ φ τ₀ := hmax (hIcc_sub (left_mem_Icc.mpr ha_le))
        have hexp_a : Real.exp (4 * K * a) = Real.exp (-1) * Real.exp (4 * K * τ₀) := by
          rw [← Real.exp_add]
          congr 1
          rw [ha_eq]
          have hK_ne : K ≠ 0 := hK.ne'
          field_simp
          ring
        have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg]
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by
            linarith [Real.add_one_le_exp (1 : ℝ)]
          exact inv_le_of_inv_le₀ (by positivity) (by norm_num; exact h2)
        calc
          ‖w a‖ = Real.exp (4 * K * a) * φ a := by
            dsimp [φ]
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp (4 * K * a) * φ τ₀ :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
          _ = Real.exp (-1) * (Real.exp (4 * K * τ₀) * φ τ₀) := by
            rw [hexp_a, mul_assoc]
          _ ≤ (1 / 2) * (Real.exp (4 * K * τ₀) * φ τ₀) :=
            mul_le_mul_of_nonneg_right hexp_neg1 (mul_nonneg (Real.exp_pos _).le (hφ_nonneg τ₀))
    have hwτ₀ : ‖w τ₀‖ ≤ (3 / 4) * (Real.exp (4 * K * τ₀) * φ τ₀) := by
      calc
        ‖w τ₀‖ ≤ ‖w a‖ + ‖w τ₀ - w a‖ := norm_le_insert' (w τ₀) (w a)
        _ ≤ (1 / 2) * (Real.exp (4 * K * τ₀) * φ τ₀) +
            (1 / 4) * (Real.exp (4 * K * τ₀) * φ τ₀) := add_le_add hwa hlip'
        _ = (3 / 4) * (Real.exp (4 * K * τ₀) * φ τ₀) := by ring
    have hφ_bound : φ τ₀ ≤ (3 / 4) * φ τ₀ := by
      calc
        φ τ₀ = Real.exp (-(4 * K * τ₀)) * ‖w τ₀‖ := rfl
        _ ≤ Real.exp (-(4 * K * τ₀)) * ((3 / 4) * (Real.exp (4 * K * τ₀) * φ τ₀)) :=
          mul_le_mul_of_nonneg_left hwτ₀ (Real.exp_pos _).le
        _ = (3 / 4) * (Real.exp (-(4 * K * τ₀)) * Real.exp (4 * K * τ₀) * φ τ₀) := by ring
        _ = (3 / 4) * φ τ₀ := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  intro τ hτ
  have hle : φ τ ≤ 0 := le_trans (hmax hτ) hφ0
  have h0 : φ τ = 0 := le_antisymm hle (hφ_nonneg τ)
  have hexp_ne : Real.exp (-(4 * K * τ)) ≠ 0 := (Real.exp_pos _).ne'
  exact norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hexp_ne)

private def IsSideSol (S : MixedSpec) (L W : ℂ) (x : MixedCoefficientPoint S) (ta tb : ℂ)
    (z : ℝ → ℂ) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, ‖z τ‖ < S.stateRadius / 2 ∧
    HasDerivWithinAt z ((tb - ta) *
      mixedFastFieldC S L W (ta + (τ : ℂ) * (tb - ta)) (z τ) x) (Icc 0 1) τ

private lemma side_solution_unique {S : MixedSpec} (h : S.damped = true) {L W : ℂ}
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S) {ta tb : ℂ}
    (hft : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ (L * (ta + (τ : ℂ) * (tb - ta))).re ∧
      0 ≤ (L * (1 - (ta + (τ : ℂ) * (tb - ta)))).re)
    {z₁ z₂ : ℝ → ℂ} (hz₁ : IsSideSol S L W x ta tb z₁) (hz₂ : IsSideSol S L W x ta tb z₂)
    (hz0 : z₁ 0 = z₂ 0) :
    ∀ τ ∈ Icc (0 : ℝ) 1, z₁ τ = z₂ τ := by
  rcases hx with ⟨hx1, hx2, _, hx4⟩
  let r : ℝ := 2 * mixedFastPassageAmplitude (mixedRoomData S)
  have hr : 0 < r := mul_pos zero_lt_two (mixedFastPassageAmplitude_pos S)
  have hrp : r ≤ S.profileRadius / 2 := by
    have := mixedFastPassageAmplitude_le S
    dsimp [r]
    linarith
  let Cg : ℝ := 4 * S.field.bound * r / (S.profileRadius * S.stateRadius)
  have hCg_nonneg : 0 ≤ Cg := by
    have := S.field.bound_positive
    have := S.profileRadius_positive
    have := S.stateRadius_positive
    positivity
  let K : ℝ := ‖tb - ta‖ * (‖W‖ + ‖L‖ * Cg) + 1
  have hK : 0 < K := by positivity
  let w : ℝ → ℂ := fun τ => z₁ τ - z₂ τ
  let w' : ℝ → ℂ := fun τ =>
    (tb - ta) * mixedFastFieldC S L W (ta + (τ : ℂ) * (tb - ta)) (z₁ τ) x -
      (tb - ta) * mixedFastFieldC S L W (ta + (τ : ℂ) * (tb - ta)) (z₂ τ) x
  have hw0 : w 0 = 0 := sub_eq_zero.mpr hz0
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (w' τ) (Icc 0 1) τ :=
    fun τ hτ => (hz₁ τ hτ).2.sub (hz₂ τ hτ).2
  have hbound : ∀ τ ∈ Icc (0 : ℝ) 1, ‖w' τ‖ ≤ K * ‖w τ‖ := by
    intro τ hτ
    let t : ℂ := ta + (τ : ℂ) * (tb - ta)
    obtain ⟨ht1, ht2⟩ := hft τ hτ
    have hprof := mixedComplexProfiles_norm_le h L W t ht1
    have hprof' := mixedComplexProfiles_norm_le h L W (1 - t) ht2
    have hexp1 : Real.exp (-(S.fastLower * (L * t).re)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [S.fastLower_positive, ht1])
    have hexp2 : Real.exp (-(S.fastLower * (L * (1 - t)).re)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [S.fastLower_positive, ht2])
    have hE : ‖mixedComplexProfiles S.left L W t x.1‖ ≤ r := by
      calc
        ‖mixedComplexProfiles S.left L W t x.1‖ ≤
            ‖x.1‖ * Real.exp (-(S.fastLower * (L * t).re)) := hprof.1 x.1
        _ ≤ ‖x.1‖ * 1 := mul_le_mul_of_nonneg_left hexp1 (norm_nonneg _)
        _ ≤ r := by linarith [hx1.le]
    have hH : ‖mixedComplexProfiles S.right L W (1 - t) x.2.1‖ ≤ r := by
      calc
        ‖mixedComplexProfiles S.right L W (1 - t) x.2.1‖ ≤
            ‖x.2.1‖ * Real.exp (-(S.fastLower * (L * (1 - t)).re)) := hprof'.2 x.2.1
        _ ≤ ‖x.2.1‖ * 1 := mul_le_mul_of_nonneg_left hexp2 (norm_nonneg _)
        _ ≤ r := by linarith [hx2.le]
    have hlip := (mixedFastField_estimates h hr hrp _ _ hE hH x.2.2.2 hx4
      (z₁ τ) (z₂ τ) (hz₁ τ hτ).1 (hz₂ τ hτ).1).2
    let Δg : ℂ :=
      S.field.value (Fin.append (Fin.append (Fin.append
        (mixedComplexProfiles S.left L W t x.1)
        (mixedComplexProfiles S.right L W (1 - t) x.2.1))
        (fun _ : Fin 1 => z₁ τ)) x.2.2.2) -
      S.field.value (Fin.append (Fin.append (Fin.append
        (mixedComplexProfiles S.left L W t x.1)
        (mixedComplexProfiles S.right L W (1 - t) x.2.1))
        (fun _ : Fin 1 => z₂ τ)) x.2.2.2)
    have hΔg : ‖Δg‖ ≤ Cg * ‖w τ‖ := hlip
    have hw'_eq : w' τ = (tb - ta) * (-W * w τ + L * Δg) := by
      dsimp [w', w, t, Δg, mixedFastFieldC]
      ring
    rw [hw'_eq, norm_mul]
    have hinner : ‖-W * w τ + L * Δg‖ ≤ (‖W‖ + ‖L‖ * Cg) * ‖w τ‖ := by
      calc
        ‖-W * w τ + L * Δg‖ ≤ ‖-W * w τ‖ + ‖L * Δg‖ := norm_add_le _ _
        _ = ‖W‖ * ‖w τ‖ + ‖L‖ * ‖Δg‖ := by rw [norm_mul, norm_neg, norm_mul]
        _ ≤ ‖W‖ * ‖w τ‖ + ‖L‖ * (Cg * ‖w τ‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔg (norm_nonneg _))
        _ = (‖W‖ + ‖L‖ * Cg) * ‖w τ‖ := by ring
    calc
      ‖tb - ta‖ * ‖-W * w τ + L * Δg‖ ≤
          ‖tb - ta‖ * ((‖W‖ + ‖L‖ * Cg) * ‖w τ‖) :=
        mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
      _ ≤ K * ‖w τ‖ := by
        dsimp [K]
        nlinarith [norm_nonneg (w τ)]
  intro τ hτ
  exact sub_eq_zero.mp (ode_zero_of_norm_deriv_le hK hw0 hderiv hbound τ hτ)

private lemma isSideSol_norm_le {S : MixedSpec} (h : S.damped = true) {L W : ℂ}
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S) (hL0 : L ≠ 0)
    {ta tb : ℂ} (hside : MixedFastSideOK S L W ta tb)
    {z : ℝ → ℂ} (hz : IsSideSol S L W x ta tb z) (hz0 : ‖z 0‖ ≤ 3 * S.stateRadius / 8) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ‖z τ‖ ≤ ‖z 0‖ + S.stateRadius / 64 := by
  obtain ⟨u, -, -, hu⟩ := mixedFast_side_solution h (U := (univ : Set ℂ)) isOpen_univ
    (L := fun _ => L) (W := fun _ => W) (ta := fun _ => ta) (tb := fun _ => tb)
    (y₀ := fun _ => z 0) (x := fun _ => x)
    analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const
    analyticOnNhd_const analyticOnNhd_const (fun _ _ => hL0) (fun _ _ => hx)
    (fun _ _ => hz0) (fun _ _ => hside)
  obtain ⟨hu0, hu_sol⟩ := hu 0 (mem_univ 0)
  have hu_side : IsSideSol S L W x ta tb (u 0) := by
    intro τ hτ
    obtain ⟨hnorm, hder⟩ := hu_sol τ hτ
    refine ⟨?_, hder⟩
    have := S.stateRadius_positive
    linarith
  have heq := side_solution_unique h hx hside.2.1 hz hu_side hu0.symm
  intro τ hτ
  rw [heq τ hτ]
  exact (hu_sol τ hτ).1

private lemma side_split_left {S : MixedSpec} {L W : ℂ} {x : MixedCoefficientPoint S}
    {ta tb : ℂ} {z : ℝ → ℂ} (hz : IsSideSol S L W x ta tb z) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSideSol S L W x ta (ta + (s : ℂ) * (tb - ta)) (fun τ => z (s * τ)) := by
  intro τ hτ
  have hsτ : s * τ ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hs.1, hs.2, hτ.1, hτ.2], by nlinarith [hs.1, hs.2, hτ.1, hτ.2]⟩
  obtain ⟨hnorm, hder⟩ := hz (s * τ) hsτ
  refine ⟨hnorm, ?_⟩
  have hφ : HasDerivWithinAt (fun t : ℝ => s * t) s (Icc 0 1) τ := by
    simpa using ((hasDerivAt_id τ).const_mul s).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => s * t) (Icc 0 1) (Icc 0 1) :=
    fun t ht => ⟨by nlinarith [hs.1, hs.2, ht.1, ht.2], by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  have hcomp := hder.scomp τ hφ hmaps
  refine hcomp.congr_deriv ?_
  rw [Complex.real_smul]
  have h1 : ta + (s : ℂ) * (tb - ta) - ta = (s : ℂ) * (tb - ta) := by ring
  have h2 : ta + (τ : ℂ) * (ta + (s : ℂ) * (tb - ta) - ta) =
      ta + ((s * τ : ℝ) : ℂ) * (tb - ta) := by push_cast; ring
  rw [h2, h1, mul_assoc]

private lemma side_split_right {S : MixedSpec} {L W : ℂ} {x : MixedCoefficientPoint S}
    {ta tb : ℂ} {z : ℝ → ℂ} (hz : IsSideSol S L W x ta tb z) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSideSol S L W x (ta + (s : ℂ) * (tb - ta)) tb (fun τ => z (s + (1 - s) * τ)) := by
  intro τ hτ
  have hsτ : s + (1 - s) * τ ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hs.1, hs.2, hτ.1, hτ.2], by nlinarith [hs.1, hs.2, hτ.1, hτ.2]⟩
  obtain ⟨hnorm, hder⟩ := hz (s + (1 - s) * τ) hsτ
  refine ⟨hnorm, ?_⟩
  have hφ : HasDerivWithinAt (fun t : ℝ => s + (1 - s) * t) (1 - s) (Icc 0 1) τ := by
    simpa using (((hasDerivAt_id τ).const_mul (1 - s)).const_add s).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => s + (1 - s) * t) (Icc 0 1) (Icc 0 1) :=
    fun t ht => ⟨by nlinarith [hs.1, hs.2, ht.1, ht.2], by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  have hcomp := hder.scomp τ hφ hmaps
  refine hcomp.congr_deriv ?_
  rw [Complex.real_smul]
  have h1 : tb - (ta + (s : ℂ) * (tb - ta)) = ((1 - s : ℝ) : ℂ) * (tb - ta) := by
    push_cast; ring
  have h2 : ta + (s : ℂ) * (tb - ta) + (τ : ℂ) * (tb - (ta + (s : ℂ) * (tb - ta))) =
      ta + ((s + (1 - s) * τ : ℝ) : ℂ) * (tb - ta) := by push_cast; ring
  rw [h2, h1, mul_assoc]

private lemma short_side_ok {S : MixedSpec} {L W ta tb : ℂ}
    (hW : 0 ≤ (W * (tb - ta)).re)
    (ha1 : 0 ≤ (L * ta).re) (ha2 : 0 ≤ (L * (1 - ta)).re)
    (hb1 : 0 ≤ (L * tb).re) (hb2 : 0 ≤ (L * (1 - tb)).re)
    (hlen : ‖L * (tb - ta)‖ ≤ 32 / S.fastLower) :
    MixedFastSideOK S L W ta tb := by
  have hf : 0 < S.fastLower := S.fastLower_positive
  have hft : ∀ σ ∈ Icc (0 : ℝ) 1, 0 ≤ (L * (ta + (σ : ℂ) * (tb - ta))).re ∧
      0 ≤ (L * (1 - (ta + (σ : ℂ) * (tb - ta)))).re := by
    intro σ hσ
    have h1 : L * (ta + (σ : ℂ) * (tb - ta)) =
        ((1 - σ : ℝ) : ℂ) * (L * ta) + (σ : ℂ) * (L * tb) := by push_cast; ring
    have h2 : L * (1 - (ta + (σ : ℂ) * (tb - ta))) =
        ((1 - σ : ℝ) : ℂ) * (L * (1 - ta)) + (σ : ℂ) * (L * (1 - tb)) := by push_cast; ring
    constructor
    · rw [h1]
      simp only [Complex.add_re, Complex.re_ofReal_mul]
      nlinarith [hσ.1, hσ.2, ha1, hb1]
    · rw [h2]
      simp only [Complex.add_re, Complex.re_ofReal_mul]
      nlinarith [hσ.1, hσ.2, ha2, hb2]
  refine ⟨hW, hft, ?_⟩
  have hcont : Continuous (fun σ : ℝ => ‖L * (tb - ta)‖ *
      (Real.exp (-(S.fastLower * (L * (ta + (σ : ℂ) * (tb - ta))).re)) +
        Real.exp (-(S.fastLower * (L * (1 - (ta + (σ : ℂ) * (tb - ta)))).re)))) := by
    fun_prop
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hcont.intervalIntegrable 0 1)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 64 / S.fastLower) volume 0 1)
    (by
      intro σ hσ
      obtain ⟨hft1, hft2⟩ := hft σ hσ
      have hexp1 : Real.exp (-(S.fastLower * (L * (ta + (σ : ℂ) * (tb - ta))).re)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hexp2 : Real.exp (-(S.fastLower * (L * (1 - (ta + (σ : ℂ) * (tb - ta)))).re)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      calc
        ‖L * (tb - ta)‖ *
            (Real.exp (-(S.fastLower * (L * (ta + (σ : ℂ) * (tb - ta))).re)) +
              Real.exp (-(S.fastLower * (L * (1 - (ta + (σ : ℂ) * (tb - ta)))).re))) ≤
            ‖L * (tb - ta)‖ * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ ≤ (32 / S.fastLower) * 2 := mul_le_mul_of_nonneg_right hlen zero_le_two
        _ = 64 / S.fastLower := by ring)
  simpa [intervalIntegral.integral_const] using hmono

private lemma frequently_eq_zero_of_line {f : ℂ → ℂ} {a v : ℂ} (hv : v ≠ 0)
    {s₀ : ℝ} {I : Set ℝ} (hI : I ∈ 𝓝 s₀)
    (hzero : ∀ s ∈ I, f (a + (s : ℂ) * v) = 0) :
    ∃ᶠ u in 𝓝[≠] (a + (s₀ : ℂ) * v), f u = 0 := by
  let γ : ℝ → ℂ := fun s => a + (s : ℂ) * v
  have hγ_cont : Continuous γ := by fun_prop
  have htend : Tendsto γ (𝓝[≠] s₀) (𝓝[≠] (γ s₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hγ_cont.tendsto s₀).mono_left nhdsWithin_le_nhds) ?_
    refine eventually_nhdsWithin_of_forall fun s hs hEq => ?_
    exact hs (Complex.ofReal_inj.mp (mul_right_cancel₀ hv (add_left_cancel hEq)))
  have hγ_zero : ∀ᶠ s in 𝓝[≠] s₀, f (γ s) = 0 := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [hI] with s hs using hzero s hs
  exact htend.frequently hγ_zero.frequently

private lemma triangle_endpoint_eq {S : MixedSpec} (h : S.damped = true) {L W : ℂ}
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S) (hL0 : L ≠ 0)
    {a b u₀ y_a : ℂ} (hab : a ≠ b) (hy_a : ‖y_a‖ ≤ 5 * S.stateRadius / 16)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hu₀ : u₀ ∈ U) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hs₀U : a + (s₀ : ℂ) * (b - a) ∈ U)
    (hsideU : ∀ u ∈ U, MixedFastSideOK S L W a u ∧ MixedFastSideOK S L W u b)
    {z_ab z_au₀ z_u₀b : ℝ → ℂ}
    (hz_ab0 : z_ab 0 = y_a) (hz_ab : IsSideSol S L W x a b z_ab)
    (hz_au₀0 : z_au₀ 0 = y_a) (hz_au₀ : IsSideSol S L W x a u₀ z_au₀)
    (hz_u₀b0 : z_u₀b 0 = z_au₀ 1) (hz_u₀b : IsSideSol S L W x u₀ b z_u₀b) :
    z_u₀b 1 = z_ab 1 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hy_a_bound : ‖y_a‖ ≤ 3 * S.stateRadius / 8 := by
    have := S.stateRadius_positive
    linarith
  obtain ⟨u₁, hu₁_an, -, hu₁_sol⟩ := mixedFast_side_solution h hU_open
    (L := fun _ => L) (W := fun _ => W) (ta := fun _ => a) (tb := id)
    (y₀ := fun _ => y_a) (x := fun _ => x)
    analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const analyticOnNhd_id
    analyticOnNhd_const analyticOnNhd_const (fun _ _ => hL0) (fun _ _ => hx)
    (fun _ _ => hy_a_bound) (fun u hu => (hsideU u hu).1)
  have hu₁_end_bound : ∀ u ∈ U, ‖u₁ u 1‖ ≤ 3 * S.stateRadius / 8 := by
    intro u hu
    have hnorm := ((hu₁_sol u hu).2 1 h1).1
    have := S.stateRadius_positive
    linarith
  obtain ⟨u₂, hu₂_an, -, hu₂_sol⟩ := mixedFast_side_solution h hU_open
    (L := fun _ => L) (W := fun _ => W) (ta := id) (tb := fun _ => b)
    (y₀ := fun u => u₁ u 1) (x := fun _ => x)
    analyticOnNhd_const analyticOnNhd_const analyticOnNhd_id analyticOnNhd_const
    (hu₁_an 1 h1) analyticOnNhd_const (fun _ _ => hL0) (fun _ _ => hx)
    hu₁_end_bound (fun u hu => (hsideU u hu).2)
  have hu₁_side : ∀ u ∈ U, IsSideSol S L W x a u (u₁ u) := by
    intro u hu τ hτ
    obtain ⟨hnorm, hder⟩ := (hu₁_sol u hu).2 τ hτ
    refine ⟨?_, hder⟩
    have := S.stateRadius_positive
    linarith
  have hu₂_side : ∀ u ∈ U, IsSideSol S L W x u b (u₂ u) := by
    intro u hu τ hτ
    obtain ⟨hnorm, hder⟩ := (hu₂_sol u hu).2 τ hτ
    refine ⟨?_, hder⟩
    have h1u := hu₁_end_bound u hu
    have := S.stateRadius_positive
    linarith
  have heq_au₀ : z_au₀ 1 = u₁ u₀ 1 :=
    side_solution_unique h hx (hsideU u₀ hu₀).1.2.1 hz_au₀ (hu₁_side u₀ hu₀)
      (hz_au₀0.trans (hu₁_sol u₀ hu₀).1.symm) 1 h1
  have heq_u₀b : z_u₀b 1 = u₂ u₀ 1 :=
    side_solution_unique h hx (hsideU u₀ hu₀).2.2.1 hz_u₀b (hu₂_side u₀ hu₀)
      (by rw [hz_u₀b0, heq_au₀, (hu₂_sol u₀ hu₀).1]) 1 h1
  let γ : ℝ → ℂ := fun s => a + (s : ℂ) * (b - a)
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_eq : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U → u₂ (γ s) 1 = z_ab 1 := by
    intro s hs hγU
    have hsp_l := side_split_left hz_ab hs
    have hsp_r := side_split_right hz_ab hs
    have heq1 : u₁ (γ s) 1 = z_ab s := by
      have h0eq : u₁ (γ s) 0 = (fun τ => z_ab (s * τ)) 0 := by
        simp [(hu₁_sol (γ s) hγU).1, hz_ab0]
      have hsol := side_solution_unique h hx (hsideU (γ s) hγU).1.2.1
        (hu₁_side (γ s) hγU) hsp_l h0eq 1 h1
      simpa using hsol
    have h0eq2 : u₂ (γ s) 0 = (fun τ => z_ab (s + (1 - s) * τ)) 0 := by
      simp [(hu₂_sol (γ s) hγU).1, heq1]
    have hsol2 := side_solution_unique h hx (hsideU (γ s) hγU).2.2.1
      (hu₂_side (γ s) hγU) hsp_r h0eq2 1 h1
    simpa using hsol2
  let f : ℂ → ℂ := fun u => u₂ u 1 - z_ab 1
  have hf_an : AnalyticOnNhd ℂ f U := (hu₂_an 1 h1).sub analyticOnNhd_const
  have hfreq : ∃ᶠ u in 𝓝[≠] (γ s₀), f u = 0 := by
    refine frequently_eq_zero_of_line (sub_ne_zero.mpr hab.symm)
      (Filter.inter_mem (isOpen_Ioo.mem_nhds hs₀) (hγ_cont.tendsto s₀ (hU_open.mem_nhds hs₀U))) ?_
    rintro s ⟨hsIoo, hsU⟩
    exact sub_eq_zero.mpr (hγ_eq s (Ioo_subset_Icc_self hsIoo) hsU)
  have hzero : EqOn f 0 U :=
    hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conv.isPreconnected hs₀U hfreq
  rw [heq_u₀b]
  exact sub_eq_zero.mp (hzero hu₀)

private lemma input_state_norm_lt {S : MixedSpec} (h : S.damped = true)
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S) :
    ‖x.2.2.1‖ < S.stateRadius / 4 := by
  have h1 := hx.2.2.1
  rw [S.damped_center h, Complex.ofReal_zero, sub_zero] at h1
  exact h1

private lemma endpoint_const_fst {S : MixedSpec} (h : S.damped = true) {L W : ℂ}
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S)
    {e : ℂ × ℂ → ℂ}
    (he_an : AnalyticOnNhd ℂ e {q : ℂ × ℂ | MixedFastPolygonOK S L W q})
    (he_ex : ∀ q, MixedFastPolygonOK S L W q →
      ∃ z, MixedFastPolygonSolution S L W x q z ∧ z 2 1 = e q)
    {σ : ℂ × ℂ} (hσ : MixedFastPolygonOK S L W σ)
    {u₁ : ℂ} (hu₁ : MixedFastPolygonOK S L W (u₁, σ.2)) :
    e (u₁, σ.2) = e σ := by
  rcases hσ with ⟨hLlarge, hD1, hD2, hDm, hTilt1, hTilt2, hLong1, hLong2, hSum⟩
  have hσ_ok : MixedFastPolygonOK S L W σ :=
    ⟨hLlarge, hD1, hD2, hDm, hTilt1, hTilt2, hLong1, hLong2, hSum⟩
  have hf_pos : 0 < S.fastLower := S.fastLower_positive
  have ha : 0 < σ.1.re := by have := abs_nonneg σ.1.im; linarith
  have hb : 0 < σ.2.re := by have := abs_nonneg σ.2.im; linarith
  have hL_norm_pos : 0 < ‖L‖ := by linarith
  have hL0 : L ≠ 0 := norm_pos_iff.mp hL_norm_pos
  let t₁ : ℂ := σ.1 / L
  let t₂ : ℂ := 1 - σ.2 / L
  have hLt₁ : L * t₁ = σ.1 := mul_div_cancel₀ σ.1 hL0
  have hLt₁' : L * (1 - t₁) = L - σ.1 := by rw [mul_sub, mul_one, hLt₁]
  have ht₁_re1 : 0 < (L * t₁).re := by rw [hLt₁]; exact ha
  have ht₁_re2 : 0 < (L * (1 - t₁)).re := by
    rw [hLt₁', Complex.sub_re]; linarith
  have ht₁_W : 0 < (W * t₁).re := by
    have h1 : W * t₁ = W / L * σ.1 := by dsimp [t₁]; ring
    rw [h1]; exact hD1
  have ht₁₂_W : 0 < (W * (t₂ - t₁)).re := by
    have hdiff : W * (t₂ - t₁) = W - W / L * (σ.1 + σ.2) := by
      dsimp [t₁, t₂]; field_simp [hL0]; ring
    rw [hdiff]; exact hDm
  have ht₁₂_ne : t₂ - t₁ ≠ 0 := by intro h0; simp [h0] at ht₁₂_W
  let V₁ : Set ℂ := {v₁ : ℂ | MixedFastPolygonOK S L W (v₁, σ.2)}
  have hV₁_open : IsOpen V₁ :=
    (isOpen_mixedFastPolygonOK S).preimage (f := fun v₁ : ℂ => ((L, W), (v₁, σ.2))) (by fun_prop)
  have hV₁_conv : Convex ℝ V₁ := by
    intro a ha' b hb' α β hα hβ hαβ
    have hconv := convex_mixedFastPolygonOK S L W ha' hb' hα hβ hαβ
    have h2 : α • σ.2 + β • σ.2 = σ.2 := by rw [← add_smul, hαβ, one_smul]
    have heq : α • (a, σ.2) + β • (b, σ.2) = (α • a + β • b, σ.2) := Prod.ext rfl h2
    change MixedFastPolygonOK S L W (α • a + β • b, σ.2)
    rw [← heq]
    exact hconv
  let Ω₁ : Set ℂ :=
    {u : ℂ | L * u ∈ V₁ ∧ 0 < (L * u).re ∧ 0 < (L * (1 - u)).re ∧ 0 < (W * u).re}
  have hΩ₁_open : IsOpen Ω₁ := by
    refine (hV₁_open.preimage (f := fun u : ℂ => L * u) (by fun_prop)).inter ?_
    refine (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) (g := fun u : ℂ => (L * u).re)
      continuous_const (by fun_prop)).inter ?_
    exact (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) (g := fun u : ℂ => (L * (1 - u)).re)
      continuous_const (by fun_prop)).inter
      (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) (g := fun u : ℂ => (W * u).re)
        continuous_const (by fun_prop))
  have ht₁_Ω₁ : t₁ ∈ Ω₁ := by
    refine ⟨?_, ht₁_re1, ht₁_re2, ht₁_W⟩
    dsimp [V₁]
    rwa [hLt₁, Prod.mk.eta]
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hΩ₁_open t₁ ht₁_Ω₁
  let r : ℝ := min r₀ (16 / (S.fastLower * ‖L‖))
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hr_sub : Metric.ball t₁ r ⊆ Ω₁ :=
    Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hr₀_sub
  have hr_len : ∀ u ∈ Metric.ball t₁ r, ∀ v ∈ Metric.ball t₁ r,
      ‖L * (v - u)‖ ≤ 32 / S.fastLower := by
    intro u hu v hv
    have hdu : dist u t₁ < r := Metric.mem_ball.mp hu
    have hdv : dist v t₁ < r := Metric.mem_ball.mp hv
    have hvu : ‖v - u‖ ≤ 2 * r := by
      rw [← dist_eq_norm]
      calc
        dist v u ≤ dist v t₁ + dist t₁ u := dist_triangle v t₁ u
        _ = dist v t₁ + dist u t₁ := by rw [dist_comm t₁ u]
        _ ≤ r + r := add_le_add hdv.le hdu.le
        _ = 2 * r := by ring
    have hr_le : r ≤ 16 / (S.fastLower * ‖L‖) := min_le_right _ _
    calc
      ‖L * (v - u)‖ = ‖L‖ * ‖v - u‖ := norm_mul L (v - u)
      _ ≤ ‖L‖ * (2 * r) := mul_le_mul_of_nonneg_left hvu (norm_nonneg L)
      _ ≤ ‖L‖ * (2 * (16 / (S.fastLower * ‖L‖))) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg L)
      _ = 32 / S.fastLower := by
        have hL_ne : ‖L‖ ≠ 0 := hL_norm_pos.ne'
        have hf_ne : S.fastLower ≠ 0 := hf_pos.ne'
        field_simp
        ring
  have hdiff_pos : 0 < ‖t₂ - t₁‖ := norm_pos_iff.mpr ht₁₂_ne
  let ε₀ : ℝ := min (1 / 2) ((r / 2) / ‖t₂ - t₁‖)
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hray : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      MixedFastPolygonOK S L W (L * (t₁ + (ε : ℂ) * (t₂ - t₁)), σ.2) ∧
        e (L * (t₁ + (ε : ℂ) * (t₂ - t₁)), σ.2) = e σ := by
    intro ε hε
    let d : ℂ := t₁ + (ε : ℂ) * (t₂ - t₁)
    have hd_dist : dist d t₁ < r / 2 := by
      rw [dist_eq_norm]
      have h1 : d - t₁ = (ε : ℂ) * (t₂ - t₁) := by dsimp [d]; ring
      rw [h1, norm_mul, Complex.norm_of_nonneg hε.1.le]
      have hε_lt : ε < (r / 2) / ‖t₂ - t₁‖ := lt_of_lt_of_le hε.2 (min_le_right _ _)
      exact (lt_div_iff₀ hdiff_pos).mp hε_lt
    have hd_ball : d ∈ Metric.ball t₁ r := Metric.mem_ball.mpr (by linarith)
    obtain ⟨hd_V₁, hd_re1, hd_re2, hd_W⟩ := hr_sub hd_ball
    refine ⟨hd_V₁, ?_⟩
    have hd_ne : d ≠ 0 := by intro h0; simp [h0] at hd_W
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    let U : Set ℂ := Metric.ball t₁ r ∩ {u : ℂ | 0 < (W * (d - u)).re}
    have hU_open : IsOpen U :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
    have hU_conv : Convex ℝ U := by
      refine (convex_ball t₁ r).inter ?_
      intro u hu v hv a b ha' hb' hab
      change 0 < (W * (d - u)).re at hu
      change 0 < (W * (d - v)).re at hv
      change 0 < (W * (d - (a • u + b • v))).re
      have h1 : W * (d - (a • u + b • v)) = a • (W * (d - u)) + b • (W * (d - v)) := by
        rw [Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
        have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        calc
          W * (d - ((a : ℂ) * u + (b : ℂ) * v)) =
              W * (((a : ℂ) + (b : ℂ)) * d - ((a : ℂ) * u + (b : ℂ) * v)) := by
            rw [habC, one_mul]
          _ = (a : ℂ) * (W * (d - u)) + (b : ℂ) * (W * (d - v)) := by ring
      rw [h1, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
      rcases eq_or_lt_of_le ha' with rfl | ha_pos
      · nlinarith [hab, hv]
      · linarith [mul_pos ha_pos hu, mul_nonneg hb' hv.le]
    have ht₁_U : t₁ ∈ U := by
      refine ⟨Metric.mem_ball_self hr, ?_⟩
      change 0 < (W * (d - t₁)).re
      have h1 : W * (d - t₁) = (ε : ℂ) * (W * (t₂ - t₁)) := by dsimp [d]; ring
      rw [h1, Complex.re_ofReal_mul]
      exact mul_pos hε.1 ht₁₂_W
    let δs : ℝ := min (1 / 2) ((r / 4) / ‖d‖)
    have hδs_pos : 0 < δs := lt_min (by norm_num) (by positivity)
    let s₀ : ℝ := 1 - δs
    have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [min_le_left (1 / 2) ((r / 4) / ‖d‖)], by linarith⟩
    have hs₀U : 0 + (s₀ : ℂ) * (d - 0) ∈ U := by
      refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
      · have h1 : dist (0 + (s₀ : ℂ) * (d - 0)) d < r / 2 := by
          rw [dist_eq_norm]
          have hsub : 0 + (s₀ : ℂ) * (d - 0) - d = -((δs : ℂ) * d) := by
            dsimp [s₀]; push_cast; ring
          rw [hsub, norm_neg, norm_mul, Complex.norm_of_nonneg hδs_pos.le]
          have hδs_le : δs ≤ (r / 4) / ‖d‖ := min_le_right _ _
          have hmul : δs * ‖d‖ ≤ r / 4 := (le_div_iff₀ hd_pos).mp hδs_le
          linarith
        linarith [dist_triangle (0 + (s₀ : ℂ) * (d - 0)) d t₁]
      · change 0 < (W * (d - (0 + (s₀ : ℂ) * (d - 0)))).re
        have h1 : W * (d - (0 + (s₀ : ℂ) * (d - 0))) = (δs : ℂ) * (W * d) := by
          dsimp [s₀]; push_cast; ring
        rw [h1, Complex.re_ofReal_mul]
        exact mul_pos hδs_pos hd_W
    have hsideU : ∀ u ∈ U, MixedFastSideOK S L W 0 u ∧ MixedFastSideOK S L W u d := by
      intro u ⟨hu_ball, hu_W⟩
      obtain ⟨hu_V₁, hu_re1, hu_re2, -⟩ := hr_sub hu_ball
      refine ⟨?_, ?_⟩
      · have h0 := mixedFastPolygonOK_sides hu_V₁ 0
        have hdiv : L * u / L = u := mul_div_cancel_left₀ u hL0
        simpa [mixedFastPolygonVertex, hdiv] using h0
      · exact short_side_ok (le_of_lt hu_W) hu_re1.le hu_re2.le hd_re1.le hd_re2.le
          (hr_len u hu_ball d hd_ball)
    obtain ⟨z, hz, hz_end⟩ := he_ex σ hσ_ok
    obtain ⟨z_d, hz_d, hz_d_end⟩ := he_ex (L * d, σ.2) hd_V₁
    have hε_Icc : ε ∈ Icc (0 : ℝ) 1 :=
      ⟨hε.1.le, le_trans hε.2.le (le_trans (min_le_left _ _) (by norm_num))⟩
    have hz0 : IsSideSol S L W x 0 t₁ (z 0) := hz.2.2.2 0
    have hz1 : IsSideSol S L W x t₁ t₂ (z 1) := hz.2.2.2 1
    have hz2 : IsSideSol S L W x t₂ 1 (z 2) := hz.2.2.2 2
    have hdiv_d : L * d / L = d := mul_div_cancel_left₀ d hL0
    have hzd0 : IsSideSol S L W x 0 d (z_d 0) := by
      simpa [IsSideSol, mixedFastPolygonVertex, hdiv_d] using hz_d.2.2.2 0
    have hzd1 : IsSideSol S L W x d t₂ (z_d 1) := by
      simpa [IsSideSol, mixedFastPolygonVertex, hdiv_d] using hz_d.2.2.2 1
    have hzd2 : IsSideSol S L W x t₂ 1 (z_d 2) := hz_d.2.2.2 2
    have hz1_l : IsSideSol S L W x t₁ d (fun τ => z 1 (ε * τ)) := side_split_left hz1 hε_Icc
    have hz1_r : IsSideSol S L W x d t₂ (fun τ => z 1 (ε + (1 - ε) * τ)) :=
      side_split_right hz1 hε_Icc
    have hx_norm : ‖x.2.2.1‖ ≤ 5 * S.stateRadius / 16 := by
      have := input_state_norm_lt h hx
      have := S.stateRadius_positive
      linarith
    have htri : z 1 (ε * 1) = z_d 0 1 :=
      triangle_endpoint_eq h hx hL0 hd_ne.symm hx_norm hU_open hU_conv ht₁_U hs₀ hs₀U hsideU
        hz_d.1 hzd0 hz.1 hz0 (by simp [hz.2.1]) hz1_l
    have h1_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hside1_d : MixedFastSideOK S L W d t₂ := by
      simpa [mixedFastPolygonVertex, hdiv_d] using
        mixedFastPolygonOK_sides hd_V₁ 1
    have heq1 : z 1 1 = z_d 1 1 := by
      have hsol := side_solution_unique h hx hside1_d.2.1 hz1_r hzd1
        (by simpa [hz_d.2.1] using htri) 1 h1_Icc
      simpa using hsol
    have hside2 : MixedFastSideOK S L W t₂ 1 := mixedFastPolygonOK_sides hσ_ok 2
    have heq2 : z 2 1 = z_d 2 1 :=
      side_solution_unique h hx hside2.2.1 hz2 hzd2
        (by rw [hz.2.2.1, hz_d.2.2.1, heq1]) 1 h1_Icc
    rw [← hz_d_end, ← hz_end, heq2]
  let f₁ : ℂ → ℂ := fun v₁ => e (v₁, σ.2) - e σ
  have hf₁_an : AnalyticOnNhd ℂ f₁ V₁ :=
    (he_an.comp₂ analyticOnNhd_id analyticOnNhd_const (fun _ hv => hv)).sub
      analyticOnNhd_const
  let ε₁ : ℝ := ε₀ / 2
  have hε₁ : ε₁ ∈ Ioo (0 : ℝ) ε₀ := ⟨by positivity, half_lt_self hε₀⟩
  have hv₁_ne : L * (t₂ - t₁) ≠ 0 := mul_ne_zero hL0 ht₁₂_ne
  have hfreq : ∃ᶠ v₁ in 𝓝[≠] (L * t₁ + (ε₁ : ℂ) * (L * (t₂ - t₁))), f₁ v₁ = 0 := by
    refine frequently_eq_zero_of_line hv₁_ne (isOpen_Ioo.mem_nhds hε₁) fun ε hε => ?_
    have hmul : L * t₁ + (ε : ℂ) * (L * (t₂ - t₁)) = L * (t₁ + (ε : ℂ) * (t₂ - t₁)) := by ring
    rw [hmul]
    exact sub_eq_zero.mpr (hray ε hε).2
  have hbase_V₁ : L * t₁ + (ε₁ : ℂ) * (L * (t₂ - t₁)) ∈ V₁ := by
    have hmul : L * t₁ + (ε₁ : ℂ) * (L * (t₂ - t₁)) = L * (t₁ + (ε₁ : ℂ) * (t₂ - t₁)) := by ring
    rw [hmul]
    exact (hray ε₁ hε₁).1
  have hzero : EqOn f₁ 0 V₁ :=
    hf₁_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hV₁_conv.isPreconnected hbase_V₁ hfreq
  exact sub_eq_zero.mp (hzero hu₁)

private lemma endpoint_const_snd {S : MixedSpec} (h : S.damped = true) {L W : ℂ}
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S)
    {e : ℂ × ℂ → ℂ}
    (he_an : AnalyticOnNhd ℂ e {q : ℂ × ℂ | MixedFastPolygonOK S L W q})
    (he_ex : ∀ q, MixedFastPolygonOK S L W q →
      ∃ z, MixedFastPolygonSolution S L W x q z ∧ z 2 1 = e q)
    {σ : ℂ × ℂ} (hσ : MixedFastPolygonOK S L W σ)
    {u₂ : ℂ} (hu₂ : MixedFastPolygonOK S L W (σ.1, u₂)) :
    e (σ.1, u₂) = e σ := by
  rcases hσ with ⟨hLlarge, hD1, hD2, hDm, hTilt1, hTilt2, hLong1, hLong2, hSum⟩
  have hσ_ok : MixedFastPolygonOK S L W σ :=
    ⟨hLlarge, hD1, hD2, hDm, hTilt1, hTilt2, hLong1, hLong2, hSum⟩
  have hf_pos : 0 < S.fastLower := S.fastLower_positive
  have ha : 0 < σ.1.re := by have := abs_nonneg σ.1.im; linarith
  have hb : 0 < σ.2.re := by have := abs_nonneg σ.2.im; linarith
  have hL_norm_pos : 0 < ‖L‖ := by linarith
  have hL0 : L ≠ 0 := norm_pos_iff.mp hL_norm_pos
  let t₁ : ℂ := σ.1 / L
  let t₂ : ℂ := 1 - σ.2 / L
  have hLt₂ : L * t₂ = L - σ.2 := by dsimp [t₂]; rw [mul_sub, mul_one, mul_div_cancel₀ σ.2 hL0]
  have hLt₂' : L * (1 - t₂) = σ.2 := by
    have h1 : 1 - t₂ = σ.2 / L := by dsimp [t₂]; ring
    rw [h1, mul_div_cancel₀ σ.2 hL0]
  have ht₂_re1 : 0 < (L * t₂).re := by
    rw [hLt₂, Complex.sub_re]; linarith
  have ht₂_re2 : 0 < (L * (1 - t₂)).re := by rw [hLt₂']; exact hb
  have ht₂_W : 0 < (W * (1 - t₂)).re := by
    have h1 : W * (1 - t₂) = W / L * σ.2 := by dsimp [t₂]; ring
    rw [h1]; exact hD2
  have ht₁₂_W : 0 < (W * (t₂ - t₁)).re := by
    have hdiff : W * (t₂ - t₁) = W - W / L * (σ.1 + σ.2) := by
      dsimp [t₁, t₂]; field_simp [hL0]; ring
    rw [hdiff]; exact hDm
  have ht₁₂_ne : t₂ - t₁ ≠ 0 := by intro h0; simp [h0] at ht₁₂_W
  let V₂ : Set ℂ := {v₂ : ℂ | MixedFastPolygonOK S L W (σ.1, v₂)}
  have hV₂_open : IsOpen V₂ :=
    (isOpen_mixedFastPolygonOK S).preimage (f := fun v₂ : ℂ => ((L, W), (σ.1, v₂))) (by fun_prop)
  have hV₂_conv : Convex ℝ V₂ := by
    intro a ha' b hb' α β hα hβ hαβ
    have hconv := convex_mixedFastPolygonOK S L W ha' hb' hα hβ hαβ
    have h1 : α • σ.1 + β • σ.1 = σ.1 := by rw [← add_smul, hαβ, one_smul]
    have heq : α • (σ.1, a) + β • (σ.1, b) = (σ.1, α • a + β • b) := Prod.ext h1 rfl
    change MixedFastPolygonOK S L W (σ.1, α • a + β • b)
    rw [← heq]
    exact hconv
  let Ω₂ : Set ℂ :=
    {u : ℂ | L * (1 - u) ∈ V₂ ∧ 0 < (L * u).re ∧ 0 < (L * (1 - u)).re ∧ 0 < (W * (1 - u)).re}
  have hΩ₂_open : IsOpen Ω₂ := by
    refine (hV₂_open.preimage (f := fun u : ℂ => L * (1 - u)) (by fun_prop)).inter ?_
    refine (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) (g := fun u : ℂ => (L * u).re)
      continuous_const (by fun_prop)).inter ?_
    exact (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) (g := fun u : ℂ => (L * (1 - u)).re)
      continuous_const (by fun_prop)).inter
      (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) (g := fun u : ℂ => (W * (1 - u)).re)
        continuous_const (by fun_prop))
  have ht₂_Ω₂ : t₂ ∈ Ω₂ := by
    refine ⟨?_, ht₂_re1, ht₂_re2, ht₂_W⟩
    dsimp [V₂]
    rwa [hLt₂', Prod.mk.eta]
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hΩ₂_open t₂ ht₂_Ω₂
  let r : ℝ := min r₀ (16 / (S.fastLower * ‖L‖))
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hr_sub : Metric.ball t₂ r ⊆ Ω₂ :=
    Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hr₀_sub
  have hr_len : ∀ u ∈ Metric.ball t₂ r, ∀ v ∈ Metric.ball t₂ r,
      ‖L * (v - u)‖ ≤ 32 / S.fastLower := by
    intro u hu v hv
    have hdu : dist u t₂ < r := Metric.mem_ball.mp hu
    have hdv : dist v t₂ < r := Metric.mem_ball.mp hv
    have hvu : ‖v - u‖ ≤ 2 * r := by
      rw [← dist_eq_norm]
      calc
        dist v u ≤ dist v t₂ + dist t₂ u := dist_triangle v t₂ u
        _ = dist v t₂ + dist u t₂ := by rw [dist_comm t₂ u]
        _ ≤ r + r := add_le_add hdv.le hdu.le
        _ = 2 * r := by ring
    have hr_le : r ≤ 16 / (S.fastLower * ‖L‖) := min_le_right _ _
    calc
      ‖L * (v - u)‖ = ‖L‖ * ‖v - u‖ := norm_mul L (v - u)
      _ ≤ ‖L‖ * (2 * r) := mul_le_mul_of_nonneg_left hvu (norm_nonneg L)
      _ ≤ ‖L‖ * (2 * (16 / (S.fastLower * ‖L‖))) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg L)
      _ = 32 / S.fastLower := by
        have hL_ne : ‖L‖ ≠ 0 := hL_norm_pos.ne'
        have hf_ne : S.fastLower ≠ 0 := hf_pos.ne'
        field_simp
        ring
  have hdiff_pos : 0 < ‖t₂ - t₁‖ := norm_pos_iff.mpr ht₁₂_ne
  let ε₀ : ℝ := min (1 / 2) ((r / 2) / ‖t₂ - t₁‖)
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hray : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      MixedFastPolygonOK S L W (σ.1, L * (1 - t₂) + (ε : ℂ) * (L * (t₂ - t₁))) ∧
        e (σ.1, L * (1 - t₂) + (ε : ℂ) * (L * (t₂ - t₁))) = e σ := by
    intro ε hε
    let s : ℝ := 1 - ε
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := by
      have hε_le : ε ≤ 1 / 2 := le_trans hε.2.le (min_le_left _ _)
      exact ⟨by linarith, by linarith [hε.1]⟩
    let d : ℂ := t₁ + (s : ℂ) * (t₂ - t₁)
    have hd_eq : L * (1 - d) = L * (1 - t₂) + (ε : ℂ) * (L * (t₂ - t₁)) := by
      dsimp [d, s]; push_cast; ring
    rw [← hd_eq]
    have hd_dist : dist d t₂ < r / 2 := by
      rw [dist_eq_norm]
      have h1 : d - t₂ = -((ε : ℂ) * (t₂ - t₁)) := by dsimp [d, s]; push_cast; ring
      rw [h1, norm_neg, norm_mul, Complex.norm_of_nonneg hε.1.le]
      have hε_lt : ε < (r / 2) / ‖t₂ - t₁‖ := lt_of_lt_of_le hε.2 (min_le_right _ _)
      exact (lt_div_iff₀ hdiff_pos).mp hε_lt
    have hd_ball : d ∈ Metric.ball t₂ r := Metric.mem_ball.mpr (by linarith)
    obtain ⟨hd_V₂, hd_re1, hd_re2, hd_W⟩ := hr_sub hd_ball
    refine ⟨hd_V₂, ?_⟩
    have hd_ne1 : d ≠ 1 := by intro h1; simp [h1] at hd_W
    have hd1_pos : 0 < ‖1 - d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hd_ne1.symm)
    let U : Set ℂ := Metric.ball t₂ r ∩ {u : ℂ | 0 < (W * (u - d)).re}
    have hU_open : IsOpen U :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
    have hU_conv : Convex ℝ U := by
      refine (convex_ball t₂ r).inter ?_
      intro u hu v hv a b ha' hb' hab
      change 0 < (W * (u - d)).re at hu
      change 0 < (W * (v - d)).re at hv
      change 0 < (W * (a • u + b • v - d)).re
      have h1 : W * (a • u + b • v - d) = a • (W * (u - d)) + b • (W * (v - d)) := by
        rw [Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
        have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        calc
          W * ((a : ℂ) * u + (b : ℂ) * v - d) =
              W * ((a : ℂ) * u + (b : ℂ) * v - ((a : ℂ) + (b : ℂ)) * d) := by
            rw [habC, one_mul]
          _ = (a : ℂ) * (W * (u - d)) + (b : ℂ) * (W * (v - d)) := by ring
      rw [h1, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
      rcases eq_or_lt_of_le ha' with rfl | ha_pos
      · nlinarith [hab, hv]
      · linarith [mul_pos ha_pos hu, mul_nonneg hb' hv.le]
    have ht₂_U : t₂ ∈ U := by
      refine ⟨Metric.mem_ball_self hr, ?_⟩
      change 0 < (W * (t₂ - d)).re
      have h1 : W * (t₂ - d) = (ε : ℂ) * (W * (t₂ - t₁)) := by
        dsimp [d, s]; push_cast; ring
      rw [h1, Complex.re_ofReal_mul]
      exact mul_pos hε.1 ht₁₂_W
    let s₀ : ℝ := min (1 / 2) ((r / 4) / ‖1 - d‖)
    have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (by positivity)
    have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨hs₀_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
    have hs₀U : d + (s₀ : ℂ) * (1 - d) ∈ U := by
      refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
      · have h1 : dist (d + (s₀ : ℂ) * (1 - d)) d < r / 2 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hs₀_pos.le]
          have hs₀_le : s₀ ≤ (r / 4) / ‖1 - d‖ := min_le_right _ _
          have hmul : s₀ * ‖1 - d‖ ≤ r / 4 := (le_div_iff₀ hd1_pos).mp hs₀_le
          linarith
        linarith [dist_triangle (d + (s₀ : ℂ) * (1 - d)) d t₂]
      · change 0 < (W * (d + (s₀ : ℂ) * (1 - d) - d)).re
        have h1 : W * (d + (s₀ : ℂ) * (1 - d) - d) = (s₀ : ℂ) * (W * (1 - d)) := by ring
        rw [h1, Complex.re_ofReal_mul]
        exact mul_pos hs₀_pos hd_W
    have hsideU : ∀ u ∈ U, MixedFastSideOK S L W d u ∧ MixedFastSideOK S L W u 1 := by
      intro u ⟨hu_ball, hu_W⟩
      obtain ⟨hu_V₂, hu_re1, hu_re2, -⟩ := hr_sub hu_ball
      refine ⟨?_, ?_⟩
      · exact short_side_ok (le_of_lt hu_W) hd_re1.le hd_re2.le hu_re1.le hu_re2.le
          (hr_len d hd_ball u hu_ball)
      · have h2 := mixedFastPolygonOK_sides hu_V₂ 2
        have hdiv : 1 - L * (1 - u) / L = u := by
          rw [mul_div_cancel_left₀ (1 - u) hL0]; ring
        simpa [mixedFastPolygonVertex, hdiv] using h2
    obtain ⟨z, hz, hz_end⟩ := he_ex σ hσ_ok
    obtain ⟨z_d, hz_d, hz_d_end⟩ := he_ex (σ.1, L * (1 - d)) hd_V₂
    have hz0 : IsSideSol S L W x 0 t₁ (z 0) := hz.2.2.2 0
    have hz1 : IsSideSol S L W x t₁ t₂ (z 1) := hz.2.2.2 1
    have hz2 : IsSideSol S L W x t₂ 1 (z 2) := hz.2.2.2 2
    have hdiv_d : 1 - L * (1 - d) / L = d := by
      rw [mul_div_cancel_left₀ (1 - d) hL0]; ring
    have hzd0 : IsSideSol S L W x 0 t₁ (z_d 0) := hz_d.2.2.2 0
    have hzd1 : IsSideSol S L W x t₁ d (z_d 1) := by
      simpa [IsSideSol, mixedFastPolygonVertex, hdiv_d] using hz_d.2.2.2 1
    have hzd2 : IsSideSol S L W x d 1 (z_d 2) := by
      simpa [IsSideSol, mixedFastPolygonVertex, hdiv_d] using hz_d.2.2.2 2
    have hz1_l : IsSideSol S L W x t₁ d (fun τ => z 1 (s * τ)) := side_split_left hz1 hs_Icc
    have hz1_r : IsSideSol S L W x d t₂ (fun τ => z 1 (s + (1 - s) * τ)) :=
      side_split_right hz1 hs_Icc
    have h1_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hside0_d : MixedFastSideOK S L W 0 t₁ := mixedFastPolygonOK_sides hd_V₂ 0
    have hside1_d : MixedFastSideOK S L W t₁ d := by
      simpa [mixedFastPolygonVertex, hdiv_d] using
        mixedFastPolygonOK_sides hd_V₂ 1
    have heq0 : z 0 1 = z_d 0 1 :=
      side_solution_unique h hx hside0_d.2.1 hz0 hzd0 (hz.1.trans hz_d.1.symm) 1 h1_Icc
    have heq1 : z 1 (s * 1) = z_d 1 1 :=
      side_solution_unique h hx hside1_d.2.1 hz1_l hzd1
        (by simp [hz.2.1, hz_d.2.1, heq0]) 1 h1_Icc
    have hzd0_norm : ‖z_d 0 1‖ ≤ S.stateRadius / 4 + S.stateRadius / 64 := by
      have hx_in : ‖z_d 0 0‖ ≤ 3 * S.stateRadius / 8 := by
        rw [hz_d.1]
        have := input_state_norm_lt h hx
        have := S.stateRadius_positive
        linarith
      have hbound := isSideSol_norm_le h hx hL0 hside0_d hzd0 hx_in 1 h1_Icc
      rw [hz_d.1] at hbound
      linarith [input_state_norm_lt h hx]
    have hzd1_norm : ‖z_d 1 1‖ ≤ 5 * S.stateRadius / 16 := by
      have hzd1_in : ‖z_d 1 0‖ ≤ 3 * S.stateRadius / 8 := by
        rw [hz_d.2.1]
        have := S.stateRadius_positive
        linarith
      have hbound := isSideSol_norm_le h hx hL0 hside1_d hzd1 hzd1_in 1 h1_Icc
      rw [hz_d.2.1] at hbound
      have := S.stateRadius_positive
      linarith
    have htri : z 2 1 = z_d 2 1 :=
      triangle_endpoint_eq h hx hL0 hd_ne1 hzd1_norm hU_open hU_conv ht₂_U hs₀ hs₀U hsideU
        hz_d.2.2.1 hzd2 (by simpa using heq1) hz1_r (by simp [hz.2.2.1]) hz2
    rw [← hz_d_end, ← hz_end, htri]
  let f₂ : ℂ → ℂ := fun v₂ => e (σ.1, v₂) - e σ
  have hf₂_an : AnalyticOnNhd ℂ f₂ V₂ :=
    (he_an.comp₂ analyticOnNhd_const analyticOnNhd_id (fun _ hv => hv)).sub
      analyticOnNhd_const
  let ε₁ : ℝ := ε₀ / 2
  have hε₁ : ε₁ ∈ Ioo (0 : ℝ) ε₀ := ⟨by positivity, half_lt_self hε₀⟩
  have hv₂_ne : L * (t₂ - t₁) ≠ 0 := mul_ne_zero hL0 ht₁₂_ne
  have hfreq : ∃ᶠ v₂ in 𝓝[≠] (L * (1 - t₂) + (ε₁ : ℂ) * (L * (t₂ - t₁))), f₂ v₂ = 0 := by
    refine frequently_eq_zero_of_line hv₂_ne (isOpen_Ioo.mem_nhds hε₁) fun ε hε => ?_
    exact sub_eq_zero.mpr (hray ε hε).2
  have hbase_V₂ : L * (1 - t₂) + (ε₁ : ℂ) * (L * (t₂ - t₁)) ∈ V₂ := (hray ε₁ hε₁).1
  have hzero : EqOn f₂ 0 V₂ :=
    hf₂_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hV₂_conv.isPreconnected hbase_V₂ hfreq
  exact sub_eq_zero.mp (hzero hu₂)

/-- Admissible polygons with the same clocks and coefficient point have the same endpoint. Source: `08-mixed.tex:297–303`. -/
theorem mixedFast_polygon_endpoint_eq {S : MixedSpec} (h : S.damped = true) {L W : ℂ}
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S) {σ σ' : ℂ × ℂ}
    (hσ : MixedFastPolygonOK S L W σ) (hσ' : MixedFastPolygonOK S L W σ')
    {z z' : Fin 3 → ℝ → ℂ} (hz : MixedFastPolygonSolution S L W x σ z)
    (hz' : MixedFastPolygonSolution S L W x σ' z') : z 2 1 = z' 2 1 := by
  obtain ⟨E, hE_an, hE_ex⟩ := mixedFast_polygon_frozen h
  let e : ℂ × ℂ → ℂ := fun q => E (((L, W), x), q)
  have he_an : AnalyticOnNhd ℂ e {q : ℂ × ℂ | MixedFastPolygonOK S L W q} :=
    hE_an.comp₂ analyticOnNhd_const analyticOnNhd_id fun _ hq => ⟨hq, hx⟩
  have he_ex : ∀ q, MixedFastPolygonOK S L W q →
      ∃ z₀, MixedFastPolygonSolution S L W x q z₀ ∧ z₀ 2 1 = e q :=
    fun q hq => hE_ex (((L, W), x), q) hq hx
  have he_eq : ∀ q, MixedFastPolygonOK S L W q →
      ∀ z₀, MixedFastPolygonSolution S L W x q z₀ → z₀ 2 1 = e q := by
    intro q hq z₀ hz₀
    obtain ⟨z₁, hz₁, hz₁_end⟩ := he_ex q hq
    exact (mixedFast_polygon_solution_unique h hx hq hz₀ hz₁).trans hz₁_end
  have hV_open : IsOpen {q : ℂ × ℂ | MixedFastPolygonOK S L W q} :=
    (isOpen_mixedFastPolygonOK S).preimage (f := fun q : ℂ × ℂ => ((L, W), q)) (by fun_prop)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open σ hσ
  have hball_eq : ∀ q ∈ Metric.ball σ δ, e q = e σ := by
    intro q hq
    have hq_mid : (q.1, σ.2) ∈ Metric.ball σ δ := by
      rw [Metric.mem_ball, Prod.dist_eq] at hq ⊢
      exact max_lt (lt_of_le_of_lt (le_max_left _ _) hq) (by simpa using hδ)
    have hq_ok : MixedFastPolygonOK S L W q := hδ_sub hq
    have hmid_ok : MixedFastPolygonOK S L W (q.1, σ.2) := hδ_sub hq_mid
    have h1 : e q = e (q.1, σ.2) :=
      endpoint_const_snd h hx he_an he_ex hmid_ok (by simpa using hq_ok)
    have h2 : e (q.1, σ.2) = e σ :=
      endpoint_const_fst h hx he_an he_ex hσ hmid_ok
    exact h1.trans h2
  let γ : ℂ → ℂ × ℂ := fun ζ => σ + ζ • (σ' - σ)
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_an : AnalyticOnNhd ℂ γ univ :=
    analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)
  let U_ζ : Set ℂ := {ζ : ℂ | MixedFastPolygonOK S L W (γ ζ)}
  have hU_ζ_conv : Convex ℝ U_ζ := by
    intro a ha b hb α β hα hβ hαβ
    have hconv := convex_mixedFastPolygonOK S L W ha hb hα hβ hαβ
    have habC : (α : ℂ) + (β : ℂ) = 1 := by exact_mod_cast hαβ
    have hlin : γ (α • a + β • b) = α • γ a + β • γ b := by
      ext
      · dsimp [γ]
        calc
          σ.1 + (↑α * a + ↑β * b) * (σ'.1 - σ.1) =
              (↑α + ↑β) * σ.1 + (↑α * a + ↑β * b) * (σ'.1 - σ.1) := by rw [habC, one_mul]
          _ = ↑α * (σ.1 + a * (σ'.1 - σ.1)) + ↑β * (σ.1 + b * (σ'.1 - σ.1)) := by ring
      · dsimp [γ]
        calc
          σ.2 + (↑α * a + ↑β * b) * (σ'.2 - σ.2) =
              (↑α + ↑β) * σ.2 + (↑α * a + ↑β * b) * (σ'.2 - σ.2) := by rw [habC, one_mul]
          _ = ↑α * (σ.2 + a * (σ'.2 - σ.2)) + ↑β * (σ.2 + b * (σ'.2 - σ.2)) := by ring
    change MixedFastPolygonOK S L W (γ (α • a + β • b))
    rw [hlin]
    exact hconv
  have h0_Uζ : (0 : ℂ) ∈ U_ζ := by simpa [U_ζ, γ] using hσ
  have h1_Uζ : (1 : ℂ) ∈ U_ζ := by simpa [U_ζ, γ] using hσ'
  let g : ℂ → ℂ := fun ζ => e (γ ζ) - e σ
  have hg_an : AnalyticOnNhd ℂ g U_ζ :=
    (he_an.comp (hγ_an.mono (subset_univ _)) fun _ hζ => hζ).sub analyticOnNhd_const
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 + ((0 : ℝ) : ℂ) * 1), g ζ = 0 := by
    have hcont_s : Continuous (fun s : ℝ => γ (0 + (s : ℂ) * 1)) := by fun_prop
    have hmem : (fun s : ℝ => γ (0 + (s : ℂ) * 1)) ⁻¹' Metric.ball σ δ ∈ 𝓝 (0 : ℝ) := by
      have hσ_ball : σ ∈ Metric.ball σ δ := Metric.mem_ball_self hδ
      refine hcont_s.tendsto 0 (Metric.isOpen_ball.mem_nhds ?_)
      simpa [γ] using hσ_ball
    refine frequently_eq_zero_of_line one_ne_zero hmem fun s hs => ?_
    exact sub_eq_zero.mpr (hball_eq _ hs)
  have hfreq' : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), g ζ = 0 := by simpa using hfreq
  have hzero : EqOn g 0 U_ζ :=
    hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_ζ_conv.isPreconnected h0_Uζ hfreq'
  have hg1 : e σ' = e σ := by
    have h1 : g 1 = 0 := hzero h1_Uζ
    have hγ1 : γ 1 = σ' := by dsimp [γ]; simp
    simpa [g, hγ1, sub_eq_zero] using h1
  rw [he_eq σ hσ z hz, he_eq σ' hσ' z' hz', hg1]

end Hilbert16.MixedLayers
