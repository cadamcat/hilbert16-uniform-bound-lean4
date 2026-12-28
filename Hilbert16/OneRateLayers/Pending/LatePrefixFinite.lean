import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.LayerValueWide
import Hilbert16.OneRateLayers.Pending.MatchesFinite
/-!
# Late prefix functions are finite sums of extractions
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

private def t₀ : Fin (m + 3) := ⟨0, by omega⟩
private def t₁ : Fin (m + 3) := ⟨1, by omega⟩
private def t₂ : Fin (m + 3) := ⟨2, by omega⟩

private theorem t₀_zero : (t₀ : Fin (m + 3)) = 0 := by ext; rfl
private theorem t₁_one : (t₁ : Fin (m + 3)) = 1 := by ext; rfl
private theorem t₂_two : (t₂ : Fin (m + 3)) = 2 := by ext; rfl

private theorem layerBandWeight_late (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (E : FlagChartExtension D)
    (j κ d : ℕ) (x : ComplexSpace (n + k)) (hσ : layerInverseIndex A < j) :
    layerBandWeight X C word A E j κ d x = 1 := by
  dsimp [layerBandWeight]
  split_ifs with hj
  · exfalso; omega
  · rfl

private theorem layerExponent_two (A : PrimitiveFlagMap (.layer S C) D) :
    layerExponent A t₂ = F.coefficient (layerLeadNode A) := by
  dsimp [layerExponent, t₂]

private theorem layerEarly_two (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d j : ℕ) (hσ : layerInverseIndex A < j) :
    (layerPresentation X C word Y κ d).Early j t₂ := by
  dsimp [FlagPresentation.Early, layerPresentation]
  rw [layerExponent_two]
  exact hσ

private theorem layerPointAt_two (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d j : ℕ) (x : ComplexSpace (n + k)) (hσ : layerInverseIndex A < j) :
    ((layerPresentation X C word Y κ d).pointAt j x).1 t₂ = 0 := by
  dsimp [FlagPresentation.pointAt]
  rw [if_pos (layerEarly_two X C word Y κ d j hσ)]

private def sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem sliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    sliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [sliceDirs]

private theorem sliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (sliceDirs (n := n) (i :: w)) = sliceDirs w := by
  funext r
  change sliceDirs (n := n) (i :: w) r.succ = sliceDirs (n := n) w r
  simp [sliceDirs]

private theorem profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (sliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[𝓝 X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (sliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    change fderiv ℂ (complexProfileJet rest (fun Z => v (Z, c))) X (Pi.single i 1) = _
    rw [hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (sliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (sliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := sliceDirs (n := n) (i :: rest))
    rw [sliceDirs_cons_zero, sliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

private theorem smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  unfold sliceDirs at h
  rw [← h]

private theorem layerTheta_sub {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (Y₁ Y₂ : Fin (m + 3) → ℂ) (w : ComplexSpace n) :
    layerTheta Y (Y₁, w) - layerTheta Y (Y₂, w) =
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * (Y₁ (layerRatioIndex l) - Y₂ (layerRatioIndex l))) +
        (Y.clock.value w) * (Y₁ 2 - Y₂ 2) := by
  dsimp [layerTheta]
  have h1 : (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * Y₁ (layerRatioIndex l)) -
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * Y₂ (layerRatioIndex l)) =
      ∑ l : Fin m, (layerRatioCoeff A l : ℂ) * (Y₁ (layerRatioIndex l) - Y₂ (layerRatioIndex l)) := by
    rw [← Finset.sum_sub_distrib]
    congr 1 with l
    ring
  have h2 : (Y.clock.value w * Y₁ 2) -
      (Y.clock.value w * Y₂ 2) =
      (Y.clock.value w) * (Y₁ 2 - Y₂ 2) := by ring
  linear_combination h1 + h2

private theorem norm_layerTheta_sub_le {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (Y₁ Y₂ : Fin (m + 3) → ℂ) (w : ComplexSpace n) {ρ : ℝ}
    (hdiff : ∀ i, ‖Y₁ i - Y₂ i‖ ≤ ρ) :
    ‖layerTheta Y (Y₁, w) - layerTheta Y (Y₂, w)‖ ≤
      ρ * ((∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
        ‖Y.clock.value w‖) := by
  rw [layerTheta_sub]
  refine (norm_add_le _ _).trans ?_
  have hsum : ‖∑ l : Fin m, (layerRatioCoeff A l : ℂ) * (Y₁ (layerRatioIndex l) - Y₂ (layerRatioIndex l))‖ ≤
      ∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖ * ρ := by
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro l _hl
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hdiff _) (norm_nonneg _)
  have hclock : ‖(Y.clock.value w) * (Y₁ 2 - Y₂ 2)‖ ≤
      ‖Y.clock.value w‖ * ρ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hdiff _) (norm_nonneg _)
  calc ‖∑ l : Fin m, (layerRatioCoeff A l : ℂ) * (Y₁ (layerRatioIndex l) - Y₂ (layerRatioIndex l))‖ +
        ‖(Y.clock.value w) * (Y₁ 2 - Y₂ 2)‖
      ≤ (∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖ * ρ) +
        ‖Y.clock.value w‖ * ρ := add_le_add hsum hclock
    _ = (∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) * ρ +
        ‖Y.clock.value w‖ * ρ := by rw [Finset.sum_mul]
    _ = ρ * ((∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
        ‖Y.clock.value w‖) := by ring

private theorem radii_prod_eq {p : ℕ} (t₂ : Fin p) {t ρ : ℝ} {β : Fin p → ℕ} {d : ℕ}
    (ht : 0 < t) (hβ : β t₂ < d) :
    (t ^ d) * ∏ i : Fin p, ((if i = t₂ then t else ρ)⁻¹ ^ β i) =
      (∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i) * t ^ (d - β t₂) := by
  have hsplit : (∏ i : Fin p, ((if i = t₂ then t else ρ)⁻¹ ^ β i)) =
      (t⁻¹ ^ β t₂) * ∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i := by
    have heq := (Finset.mul_prod_erase Finset.univ
      (fun i => (if i = t₂ then t else ρ)⁻¹ ^ β i) (Finset.mem_univ t₂)).symm
    rw [heq, if_pos rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ t₂ := Finset.ne_of_mem_erase hi
    rw [if_neg hne]
  rw [hsplit]
  have hpowcancel : t ^ d * t⁻¹ ^ β t₂ = t ^ (d - β t₂) := by
    calc
      t ^ d * t⁻¹ ^ β t₂ = t ^ d * (t ^ β t₂)⁻¹ := by rw [← inv_pow]
      _ = t ^ (d - β t₂) := (pow_sub₀ t ht.ne' (Nat.le_of_lt hβ)).symm
  calc t ^ d * ((t⁻¹ ^ β t₂) * ∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i)
      = (t ^ d * t⁻¹ ^ β t₂) * ∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i := by ring
    _ = t ^ (d - β t₂) * ∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i := by rw [hpowcancel]
    _ = (∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i) * t ^ (d - β t₂) := by ring

private theorem norm_one_add_theta_bounds {θ : ℂ} (hθ : ‖θ‖ ≤ 1 / 2) :
    ‖(1 : ℂ) + θ‖ ≤ 2 ∧ ‖((1 : ℂ) + θ)⁻¹‖ ≤ 2 := by
  have h1 : ‖(1 : ℂ) + θ‖ ≤ 2 := by
    calc ‖(1 : ℂ) + θ‖ ≤ ‖(1 : ℂ)‖ + ‖θ‖ := norm_add_le _ _
      _ = 1 + ‖θ‖ := by rw [norm_one]
      _ ≤ 1 + 1 / 2 := by linarith
      _ ≤ 2 := by linarith
  have hlow : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + θ‖ := by
    have hsub : 1 - ‖θ‖ ≤ ‖(1 : ℂ) + θ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-θ)
      rw [norm_neg, sub_neg_eq_add] at this
      rw [norm_one] at this
      exact this
    linarith
  have h2 : ‖((1 : ℂ) + θ)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    have hinv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [← hinv]
    exact (inv_le_inv₀ (by linarith : 0 < ‖(1 : ℂ) + θ‖) hpos).mpr hlow
  exact ⟨h1, h2⟩

private theorem norm_summand_le (c : ℂ) (y0 : ℂ) (a : ℂ) (y1 : ℂ) (theta : ℂ) (y2 : ℂ)
    (κ ℓ d : ℕ) {R₀ R₁ t : ℝ} (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (ht : 0 ≤ t)
    (hy0 : ‖y0‖ ≤ R₀) (hy1 : ‖y1‖ ≤ R₁) (hθ1 : ‖(1 : ℂ) + theta‖ ≤ 2) (hθ2 : ‖((1 : ℂ) + theta)⁻¹‖ ≤ 2)
    (hy2 : ‖y2‖ ≤ t) :
    ‖c * y0 ^ (κ - ℓ) * (a * y1 * (1 + theta)) ^ ℓ * (y2 * (1 + theta)⁻¹) ^ d‖ ≤
      (‖c‖ * R₀ ^ (κ - ℓ) * (‖a‖ * R₁ * 2) ^ ℓ * 2 ^ d) * t ^ d := by
  have heq : ‖c * y0 ^ (κ - ℓ) * (a * y1 * (1 + theta)) ^ ℓ * (y2 * (1 + theta)⁻¹) ^ d‖ =
      ‖c‖ * ‖y0‖ ^ (κ - ℓ) * ‖a * y1 * (1 + theta)‖ ^ ℓ * ‖y2 * (1 + theta)⁻¹‖ ^ d := by
    simp only [norm_mul, norm_pow]
  rw [heq]
  have h0 : ‖y0‖ ^ (κ - ℓ) ≤ R₀ ^ (κ - ℓ) :=
    pow_le_pow_left₀ (norm_nonneg _) hy0 _
  have h1 : ‖a * y1 * (1 + theta)‖ ^ ℓ ≤ (‖a‖ * R₁ * 2) ^ ℓ := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul, norm_mul]
    have h1a : ‖y1‖ * ‖1 + theta‖ ≤ R₁ * 2 :=
      mul_le_mul hy1 hθ1 (norm_nonneg ((1 : ℂ) + theta)) hR₁
    calc ‖a‖ * ‖y1‖ * ‖1 + theta‖ = ‖a‖ * (‖y1‖ * ‖1 + theta‖) := by ring
      _ ≤ ‖a‖ * (R₁ * 2) := mul_le_mul_of_nonneg_left h1a (norm_nonneg a)
      _ = ‖a‖ * R₁ * 2 := by ring
  have h2 : ‖y2 * (1 + theta)⁻¹‖ ^ d ≤ (t * 2) ^ d := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul hy2 hθ2 (norm_nonneg (((1 : ℂ) + theta)⁻¹)) ht
  have h2' : (t * 2) ^ d = 2 ^ d * t ^ d := by
    rw [mul_pow, mul_comm]
  have hA : ‖c‖ * ‖y0‖ ^ (κ - ℓ) ≤ ‖c‖ * R₀ ^ (κ - ℓ) :=
    mul_le_mul_of_nonneg_left h0 (norm_nonneg c)
  have hpos_AB : 0 ≤ ‖c‖ * R₀ ^ (κ - ℓ) := by positivity
  have hAB : ‖c‖ * ‖y0‖ ^ (κ - ℓ) * ‖a * y1 * (1 + theta)‖ ^ ℓ ≤
      ‖c‖ * R₀ ^ (κ - ℓ) * (‖a‖ * R₁ * 2) ^ ℓ :=
    mul_le_mul hA h1 (by positivity) hpos_AB
  have hpos_ABC : 0 ≤ ‖c‖ * R₀ ^ (κ - ℓ) * (‖a‖ * R₁ * 2) ^ ℓ := by positivity
  have hABC : ‖c‖ * ‖y0‖ ^ (κ - ℓ) * ‖a * y1 * (1 + theta)‖ ^ ℓ * ‖y2 * (1 + theta)⁻¹‖ ^ d ≤
      ‖c‖ * R₀ ^ (κ - ℓ) * (‖a‖ * R₁ * 2) ^ ℓ * (2 ^ d * t ^ d) :=
    mul_le_mul hAB (h2.trans_eq h2') (by positivity) hpos_ABC
  calc ‖c‖ * ‖y0‖ ^ (κ - ℓ) * ‖a * y1 * (1 + theta)‖ ^ ℓ * ‖y2 * (1 + theta)⁻¹‖ ^ d
      ≤ ‖c‖ * R₀ ^ (κ - ℓ) * (‖a‖ * R₁ * 2) ^ ℓ * (2 ^ d * t ^ d) := hABC
    _ = (‖c‖ * R₀ ^ (κ - ℓ) * (‖a‖ * R₁ * 2) ^ ℓ * 2 ^ d) * t ^ d := by ring

private theorem smallTaylorCoeff_eq_slice_jet_at {p n : ℕ}
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {y : (Fin p → ℂ) × ComplexSpace n} (hv : AnalyticAt ℂ v y) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  obtain ⟨r, hr, han⟩ := Metric.eventually_nhds_iff.mp hv.eventually_analyticAt
  exact smallTaylorCoeff_eq_slice_jet Metric.isOpen_ball han (Metric.mem_ball_self hr) β

private theorem smallTaylorCoeff_norm_le_radii {p n : ℕ}
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {y0 : (Fin p → ℂ) × ComplexSpace n} (hy0 : AnalyticAt ℂ v y0)
    {r : Fin p → ℝ} (hr : ∀ t, 0 < r t)
    {U : Set (ComplexSpace p)} (hg : AnalyticOnNhd ℂ (fun X => v (X, y0.2)) U)
    {M : ℝ}
    (hUp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ r i) → Y ∈ U)
    (hMp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ r i) → ‖v (Y, y0.2)‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff v y0 β‖ ≤ M * ∏ t, (r t)⁻¹ ^ β t := by
  let g : ComplexSpace p → ℂ := fun X => v (X, y0.2)
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (c := y0.1) (r := r) hg hr hUp hMp β
  rw [smallTaylorCoeff_eq_slice_jet_at hy0 β]
  simpa [g, multiIndexList] using hjet

private theorem real_eq_zero_of_all_small_pow_bounds {a B δ : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hδ : 0 < δ) (hn : 0 < n)
    (hbound : ∀ t : ℝ, 0 < t → t < δ → a ≤ B * t ^ n) : a = 0 := by
  by_contra hne
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  let t := min (min (δ / 2) 1) (a / (2 * (B + 1)))
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hte : t < δ := by
    have hle : t ≤ δ / 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have htA : t ≤ a / (2 * (B + 1)) := min_le_right _ _
  have hpow : t ^ n ≤ t := by
    cases n with
    | zero => omega
    | succ m =>
      rw [pow_succ]
      have hm : t ^ m ≤ 1 := by
        calc
          t ^ m ≤ 1 ^ m := pow_le_pow_left₀ ht.le ht1 m
          _ = 1 := one_pow _
      calc
        t ^ m * t ≤ 1 * t := mul_le_mul_of_nonneg_right hm ht.le
        _ = t := by ring
  have hcoeff : B / (2 * (B + 1)) ≤ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * (B + 1)) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hmul : B * t ≤ a / 2 := by
    calc
      B * t ≤ B * (a / (2 * (B + 1))) := mul_le_mul_of_nonneg_left htA hB
      _ = (B / (2 * (B + 1))) * a := by field_simp
      _ ≤ (1 / 2 : ℝ) * a := mul_le_mul_of_nonneg_right hcoeff ha'.le
      _ = a / 2 := by ring
  have hsmall := hbound t ht hte
  have : a < a := by
    calc
      a ≤ B * t ^ n := hsmall
      _ ≤ B * t := mul_le_mul_of_nonneg_left hpow hB
      _ ≤ a / 2 := hmul
      _ < a := by linarith
  exact (lt_irrefl a) this

private theorem tsum_eq_sum_range {f : ℕ → ℂ} (Dd : ℕ) (hzero : ∀ d > Dd, f d = 0) :
    (∑' d : ℕ, f d) = ∑ d ∈ Finset.range (Dd + 1), f d := by
  apply tsum_eq_sum
  intro d hd
  rw [Finset.mem_range, not_lt] at hd
  apply hzero
  omega

private theorem extract_eq_zero_of_smallTaylorCoeff_zero
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hfin : {β | P.Matches j hj α β}.Finite) (x : ComplexSpace (n + k))
    (hzero : ∀ β ∈ hfin.toFinset, smallTaylorCoeff P.value (P.pointAt j x) β = 0) :
    P.extract j hj α x = 0 := by
  rw [P.extract_eq_sum j hj α hfin x]
  apply Finset.sum_eq_zero
  intro β hβ
  rw [hzero β hβ, zero_mul]

private theorem layerValue_smallTaylorCoeff_late_zero
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (j : ℕ) (_hj : j ≤ m) (_α : Space j) (hσ : layerInverseIndex A < j)
    (κ d : ℕ) (β : Fin (m + 3) → ℕ) (hβ : β t₂ < d)
    (x : ComplexSpace (n + k)) (hx : x ∈ layerWideDomain X C word Y j) :
    smallTaylorCoeff (layerPresentation X C word Y κ d).value
      ((layerPresentation X C word Y κ d).pointAt j x) β = 0 := by
  set y : (Fin (m + 3) → ℂ) × ComplexSpace n := (layerPresentation X C word Y κ d).pointAt j x
  have hy_room : y ∈ layerWideRoom (B := B) Y := hx.2
  have hy_theta : ‖layerTheta Y y‖ < 1 / 2 := hy_room.2.2
  have han : AnalyticOnNhd ℂ (layerPresentation X C word Y κ d).value (layerWideRoom (B := B) Y) :=
    analyticOnNhd_layerValue_wide X C word Y κ d
  have hy0_an : AnalyticAt ℂ (layerPresentation X C word Y κ d).value y := han y hy_room
  have hyt₂ : y.1 t₂ = 0 := layerPointAt_two X C word Y κ d j x hσ
  set C_θ : ℝ := (∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
    ‖Y.clock.value y.2‖ + 1
  have hC_θ_pos : 0 < C_θ := by positivity
  set margin : ℝ := 1 / 2 - ‖layerTheta Y y‖
  have hmargin_pos : 0 < margin := by
    dsimp [margin]
    linarith [hy_theta]
  set ρ : ℝ := margin / (2 * C_θ)
  have hρ_pos : 0 < ρ := by positivity
  set R₀ := ‖y.1 t₀‖ + ρ
  set R₁ := ‖y.1 t₁‖ + ρ
  have hR₀ : 0 ≤ R₀ := by positivity
  have hR₁ : 0 ≤ R₁ := by positivity
  set termBound := fun ℓ : ℕ =>
    ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2)‖ *
    R₀ ^ (κ - ℓ) * (‖(layerLeadCoeff A : ℂ)‖ * R₁ * 2) ^ ℓ * 2 ^ d
  set M₀ : ℝ := ∑ ℓ ∈ Finset.range (κ + 1), termBound ℓ
  have hM₀ : 0 ≤ M₀ := by positivity
  set B_const : ℝ := M₀ * ∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i
  have hB_const : 0 ≤ B_const := by positivity
  have hn : 0 < d - β t₂ := by omega
  set U := {Z : ComplexSpace (m + 3) | (Z, y.2) ∈ layerWideRoom (B := B) Y}
  have hg : AnalyticOnNhd ℂ (fun Z => (layerPresentation X C word Y κ d).value (Z, y.2)) U :=
    fun Z hZ => (han (Z, y.2) hZ).comp₂ analyticAt_id analyticAt_const
  have hbound : ∀ t : ℝ, 0 < t → t < ρ →
      ‖smallTaylorCoeff (layerPresentation X C word Y κ d).value y β‖ ≤ B_const * t ^ (d - β t₂) := by
    intro t ht htr
    have hr : ∀ t_idx : Fin (m + 3), 0 < if t_idx = t₂ then t else ρ := by
      intro t_idx
      split_ifs <;> assumption
    have hpoly : ∀ Y_pt : (Fin (m + 3) → ℂ) × ComplexSpace n, Y_pt.2 = y.2 →
        (∀ t_idx, ‖Y_pt.1 t_idx - y.1 t_idx‖ ≤ if t_idx = t₂ then t else ρ) →
        Y_pt ∈ layerWideRoom (B := B) Y ∧
          ‖(layerPresentation X C word Y κ d).value Y_pt‖ ≤ M₀ * t ^ d := by
      intro Y_pt hY2 hY1
      have hdiff : ∀ i, ‖Y_pt.1 i - y.1 i‖ ≤ ρ := by
        intro i
        have h := hY1 i
        split_ifs at h with hi
        · exact h.trans htr.le
        · exact h
      have htheta_sub := norm_layerTheta_sub_le Y Y_pt.1 y.1 y.2 hdiff
      have heta : (y.1, y.2) = y := Prod.ext rfl rfl
      rw [heta] at htheta_sub
      have htheta_lt : ‖layerTheta Y (Y_pt.1, y.2)‖ < 1 / 2 := by
        have hS : (∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
            ‖Y.clock.value y.2‖ < C_θ := by linarith
        have hmul : ρ * ((∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
            ‖Y.clock.value y.2‖) < margin / 2 := by
          calc ρ * ((∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
              ‖Y.clock.value y.2‖)
            < ρ * C_θ := mul_lt_mul_of_pos_left hS hρ_pos
            _ = margin / 2 := by
              dsimp [ρ]
              field_simp
        have htri : ‖layerTheta Y (Y_pt.1, y.2)‖ ≤
            ‖layerTheta Y y‖ + ‖layerTheta Y (Y_pt.1, y.2) - layerTheta Y y‖ := by
          have := norm_add_le (layerTheta Y y) (layerTheta Y (Y_pt.1, y.2) - layerTheta Y y)
          simpa using this
        calc ‖layerTheta Y (Y_pt.1, y.2)‖
          ≤ ‖layerTheta Y y‖ + ‖layerTheta Y (Y_pt.1, y.2) - layerTheta Y y‖ := htri
          _ ≤ ‖layerTheta Y y‖ + ρ * ((∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
              ‖Y.clock.value y.2‖) := by linarith [htheta_sub]
          _ < ‖layerTheta Y y‖ + margin / 2 := by linarith [hmul]
          _ < ‖layerTheta Y y‖ + margin := by linarith
          _ = 1 / 2 := by dsimp [margin]; ring
      have hY_room : Y_pt ∈ layerWideRoom (B := B) Y :=
        ⟨hY2 ▸ hy_room.1, hY2 ▸ hy_room.2.1,
          by rw [show Y_pt = (Y_pt.1, y.2) from Prod.ext rfl hY2]; exact htheta_lt⟩
      refine ⟨hY_room, ?_⟩
      have htheta_bounds := norm_one_add_theta_bounds htheta_lt.le
      have hy0 : ‖Y_pt.1 0‖ ≤ R₀ := by
        calc ‖Y_pt.1 0‖ = ‖Y_pt.1 t₀‖ := by rw [show (0 : Fin (m + 3)) = t₀ from t₀_zero.symm]
          _ = ‖y.1 t₀ + (Y_pt.1 t₀ - y.1 t₀)‖ := by ring_nf
          _ ≤ ‖y.1 t₀‖ + ‖Y_pt.1 t₀ - y.1 t₀‖ := norm_add_le _ _
          _ ≤ ‖y.1 t₀‖ + ρ := by linarith [hdiff t₀]
      have hy1 : ‖Y_pt.1 1‖ ≤ R₁ := by
        calc ‖Y_pt.1 1‖ = ‖Y_pt.1 t₁‖ := by rw [show (1 : Fin (m + 3)) = t₁ from t₁_one.symm]
          _ = ‖y.1 t₁ + (Y_pt.1 t₁ - y.1 t₁)‖ := by ring_nf
          _ ≤ ‖y.1 t₁‖ + ‖Y_pt.1 t₁ - y.1 t₁‖ := norm_add_le _ _
          _ ≤ ‖y.1 t₁‖ + ρ := by linarith [hdiff t₁]
      have hy2 : ‖Y_pt.1 2‖ ≤ t := by
        have ht₂_diff := hY1 t₂
        rw [if_pos rfl] at ht₂_diff
        calc ‖Y_pt.1 2‖ = ‖Y_pt.1 t₂‖ := by rw [show (2 : Fin (m + 3)) = t₂ from t₂_two.symm]
          _ = ‖Y_pt.1 t₂ - y.1 t₂‖ := by rw [hyt₂, sub_zero]
          _ ≤ t := ht₂_diff
      change ‖layerValue X C word Y κ d Y_pt‖ ≤ M₀ * t ^ d
      rw [show Y_pt = (Y_pt.1, y.2) from Prod.ext rfl hY2]
      dsimp [layerValue]
      refine (norm_sum_le _ _).trans ?_
      have hterms : (∑ ℓ ∈ Finset.range (κ + 1), termBound ℓ * t ^ d) = M₀ * t ^ d := by
        rw [← Finset.sum_mul]
      rw [← hterms]
      apply Finset.sum_le_sum
      intro ℓ hl
      dsimp [termBound]
      apply norm_summand_le
      · exact hR₀
      · exact hR₁
      · exact ht.le
      · exact hy0
      · exact hy1
      · exact htheta_bounds.1
      · exact htheta_bounds.2
      · exact hy2
    have hjet := smallTaylorCoeff_norm_le_radii hy0_an hr hg
      (fun Y_arg hY => (hpoly (Y_arg, y.2) rfl hY).1)
      (fun Y_arg hY => (hpoly (Y_arg, y.2) rfl hY).2) β
    have hprod := radii_prod_eq (ρ := ρ) t₂ ht hβ
    calc ‖smallTaylorCoeff (layerPresentation X C word Y κ d).value y β‖
      ≤ (M₀ * t ^ d) * ∏ t_idx : Fin (m + 3), ((if t_idx = t₂ then t else ρ)⁻¹ ^ β t_idx) := hjet
      _ = M₀ * (t ^ d * ∏ t_idx : Fin (m + 3), ((if t_idx = t₂ then t else ρ)⁻¹ ^ β t_idx)) := by ring
      _ = M₀ * ((∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i) * t ^ (d - β t₂)) := by rw [hprod]
      _ = B_const * t ^ (d - β t₂) := by ring
  have hzero := real_eq_zero_of_all_small_pow_bounds
    (norm_nonneg _) hB_const hρ_pos hn hbound
  exact norm_eq_zero.mp hzero

/- Proof sketch. For `layerInverseIndex A < j` the band weight is `1` (`layerBandWeight`, `if_neg`), so the value is `∑' d, extract_d`. The matching set `M := {β | (layerPresentation X C word Y κ d).Matches j hj α β}` does not depend on `κ, d` (same exponents) and is finite (`FlagPresentation.matches_finite`); let `Dd := M.toFinset.sup (fun β => β 2)`. The argument `h₀` (index 2, exponent `F.coefficient (layerLeadNode A)`, first index `layerInverseIndex A < j`) is early, so `y.1 2 = 0` at `pointAt j x`. Every summand of `layerValue … κ d` has the factor `(y.1 2 * (1 + Θ)⁻¹) ^ d = y.1 2 ^ d * g y` with `g` analytic on the wide room (`analyticOnNhd_layerValue_wide`, `1 + Θ ≠ 0`); for `d > Dd` every matching `β` has `β 2 < d`, and the Taylor coefficient of order `β` of `y.1 2 ^ d * g` at a point with `y.1 2 = 0` vanishes (Leibniz rule for `iteratedFDeriv` along the coordinate directions of `multiIndexList β`: each term differentiates `y.1 2 ^ d` fewer than `d` times in its only variable, which vanishes at `y.1 2 = 0`; or restrict to the polydisc and compare power series). So `extract_d x = 0` for `d > Dd` (`FlagPresentation.extract_eq_sum`, `Finset.sum_eq_zero`), and `tsum_eq_sum` gives the finite sum over `Finset.range (Dd + 1)`. -/
/-- After the first index of the inverse leading clock the prefix function is a finite sum over inverse-clock degrees of the extractions, on the wide extraction domain. Source: `07-regular.tex:478–509`. -/
theorem layerPrefixValue_late_eq_sum (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (hσ : layerInverseIndex A < j) :
    ∃ Dd : ℕ, ∀ x ∈ layerWideDomain X C word Y j,
      layerPrefixValue X C word Y j hj α x =
        ∑ d ∈ Finset.range (Dd + 1), (layerPresentation X C word Y (layerCharge A α) d).extract j hj α x := by
  have hfin : {β | (layerPresentation X C word Y 0 0).Matches j hj α β}.Finite :=
    FlagPresentation.matches_finite _ j hj α
  set Dd := hfin.toFinset.sup (fun β => β t₂)
  refine ⟨Dd, fun x hx => ?_⟩
  set κ := layerCharge A α
  have hweight (d : ℕ) : layerBandWeight X C word A E j κ d x = 1 :=
    layerBandWeight_late X C word A E j κ d x hσ
  have hprefix : layerPrefixValue X C word Y j hj α x =
      ∑' d : ℕ, (layerPresentation X C word Y κ d).extract j hj α x := by
    dsimp [layerPrefixValue]
    congr 1 with d
    rw [hweight d, one_mul]
  rw [hprefix]
  apply tsum_eq_sum_range Dd
  intro d hd
  have hfin_d : {β | (layerPresentation X C word Y κ d).Matches j hj α β}.Finite := hfin
  apply extract_eq_zero_of_smallTaylorCoeff_zero _ j hj α hfin_d x
  intro β hβ
  have hβt₂ : β t₂ ≤ Dd := Finset.le_sup (f := fun β => β t₂) hβ
  have hlt : β t₂ < d := lt_of_le_of_lt hβt₂ hd
  exact layerValue_smallTaylorCoeff_late_zero X C word Y j hj α hσ κ d β hlt x hx

end Hilbert16.OneRateLayers
