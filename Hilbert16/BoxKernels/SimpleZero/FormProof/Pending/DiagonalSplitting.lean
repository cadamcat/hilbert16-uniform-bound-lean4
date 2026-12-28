import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# Uniform linearization step: `exists_diagonal_splitting`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric
open scoped ComplexConjugate

private def diagonalDenominator (Q : Finset ℚ) : ℕ := Q.prod fun q => q.den

private def diagonalIntegerWeight (D : ℕ) (q : ℚ) : ℤ :=
  Int.ofNat (D / q.den) * q.num

private def diagonalTorusWeights {k r : ℕ} (D : ℕ) (rt : Fin r → ℚ) :
    Fin (k + r + 1) → ℤ :=
  Fin.append (Fin.append (fun _ : Fin k => 0)
    (fun j : Fin r => diagonalIntegerWeight D (rt j))) (fun _ : Fin 1 => 0)

private theorem diagonalDenominator_pos (Q : Finset ℚ) : 0 < diagonalDenominator Q := by
  unfold diagonalDenominator
  exact Finset.prod_pos fun q hq => Rat.den_pos q

private theorem diagonalIntegerWeight_cast (D : ℕ) (q : ℚ) (hdiv : q.den ∣ D) :
    (diagonalIntegerWeight D q : ℂ) = (D : ℂ) * (q : ℂ) := by
  unfold diagonalIntegerWeight
  simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
  rw [Rat.cast_def]
  have hden : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
  have hcancel : D / q.den * q.den = D := Nat.div_mul_cancel hdiv
  field_simp [hden]
  have hcancelC : ((D / q.den : ℕ) : ℂ) * (q.den : ℂ) = (D : ℂ) := by
    exact_mod_cast hcancel
  calc
    ((D / q.den : ℕ) : ℂ) * (q.num : ℂ) * (q.den : ℂ) =
        (((D / q.den : ℕ) : ℂ) * (q.den : ℂ)) * (q.num : ℂ) := by ring
    _ = (D : ℂ) * (q.num : ℂ) := by rw [hcancelC]
    _ = (q.num : ℂ) * (D : ℂ) := by ring

private theorem baseBoxC_mono {k r : ℕ} {ω : ComplexSpace k} {ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) :
    baseBoxC (r := r) ω ρ₁ ⊆ baseBoxC ω ρ₂ := by
  intro w hw
  exact ⟨lt_of_lt_of_le hw.1 hρ, lt_of_lt_of_le hw.2 hρ⟩

private theorem argOrdC_norm_le {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    ‖argOrdC w‖ ≤ ‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
  intro i
  exact norm_le_pi_norm w _

private theorem argProfC_norm_le {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    ‖argProfC w‖ ≤ ‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
  intro j
  exact norm_le_pi_norm w _

private theorem argOrdC_continuous {k r : ℕ} :
    Continuous (argOrdC : ComplexSpace (k + r + 1) → ComplexSpace k) := by
  exact continuous_pi fun i => continuous_apply _

private theorem argProfC_continuous {k r : ℕ} :
    Continuous (argProfC : ComplexSpace (k + r + 1) → ComplexSpace r) := by
  exact continuous_pi fun j => continuous_apply _

private theorem baseBoxC_isOpen {k r : ℕ} (ω : ComplexSpace k) (ρ : ℝ) :
    IsOpen (baseBoxC (r := r) ω ρ) := by
  change IsOpen {w : ComplexSpace (k + r + 1) |
    ‖argOrdC w - ω‖ < ρ ∧ ‖argProfC w‖ < ρ}
  exact (isOpen_lt (continuous_norm.comp (argOrdC_continuous.sub continuous_const))
    continuous_const).inter
    (isOpen_lt (continuous_norm.comp argProfC_continuous) continuous_const)

private theorem diagonalTorusWeights_ord {k r : ℕ} (D : ℕ) (rt : Fin r → ℚ)
    (θ : ℝ) (w : ComplexSpace (k + r + 1)) :
    argOrdC (torusAct (diagonalTorusWeights D rt) θ w) = argOrdC w := by
  funext i
  simp [argOrdC, diagonalTorusWeights, torusAct, Fin.append_left, Fin.append_right,
    circleChar_zero_freq]

private theorem diagonalTorusWeights_prof {k r : ℕ} (D : ℕ) (rt : Fin r → ℚ)
    (θ : ℝ) (w : ComplexSpace (k + r + 1)) :
    argProfC (torusAct (diagonalTorusWeights D rt) θ w) =
      torusAct (fun j => diagonalIntegerWeight D (rt j)) θ (argProfC w) := by
  funext j
  simp [argProfC, diagonalTorusWeights, torusAct, Fin.append_left, Fin.append_right]

private theorem diagonalTorusWeights_invariant {k r : ℕ} (D : ℕ) (rt : Fin r → ℚ)
    (ω : ComplexSpace k) (ρ : ℝ) :
    TorusInvariant (diagonalTorusWeights D rt) (baseBoxC (r := r) ω ρ) := by
  intro θ w hw
  rw [baseBoxC]
  constructor
  · rw [diagonalTorusWeights_ord]
    exact hw.1
  · rw [diagonalTorusWeights_prof, norm_torusAct]
    exact hw.2

private theorem baseBoxC_convex {k r : ℕ} (ω : ComplexSpace k) (ρ : ℝ) :
    Convex ℝ (baseBoxC (r := r) ω ρ) := by
  intro x hx y hy a b ha hb hab
  change ‖argOrdC x - ω‖ < ρ ∧ ‖argProfC x‖ < ρ at hx
  change ‖argOrdC y - ω‖ < ρ ∧ ‖argProfC y‖ < ρ at hy
  change ‖argOrdC (a • x + b • y) - ω‖ < ρ ∧
    ‖argProfC (a • x + b • y)‖ < ρ
  have ho : argOrdC (a • x + b • y) - ω =
      a • (argOrdC x - ω) + b • (argOrdC y - ω) := by
    ext i
    simp only [Pi.sub_apply, argOrdC, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    have hsum : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination (ω i) * hsum
  have hp : argProfC (a • x + b • y) =
      a • argProfC x + b • argProfC y := by
    ext j
    simp only [argProfC, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  refine ⟨?_, ?_⟩
  · rw [ho]
    calc
      ‖a • (argOrdC x - ω) + b • (argOrdC y - ω)‖ ≤
          ‖a • (argOrdC x - ω)‖ + ‖b • (argOrdC y - ω)‖ := norm_add_le _ _
      _ = a * ‖argOrdC x - ω‖ + b * ‖argOrdC y - ω‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * max ‖argOrdC x - ω‖ ‖argOrdC y - ω‖ +
          b * max ‖argOrdC x - ω‖ ‖argOrdC y - ω‖ := by
          gcongr <;> simp
      _ = max ‖argOrdC x - ω‖ ‖argOrdC y - ω‖ := by rw [← add_mul, hab, one_mul]
      _ < ρ := max_lt_iff.mpr ⟨hx.1, hy.1⟩
  · rw [hp]
    calc
      ‖a • argProfC x + b • argProfC y‖ ≤
          ‖a • argProfC x‖ + ‖b • argProfC y‖ := norm_add_le _ _
      _ = a * ‖argProfC x‖ + b * ‖argProfC y‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * max ‖argProfC x‖ ‖argProfC y‖ +
          b * max ‖argProfC x‖ ‖argProfC y‖ := by
          gcongr <;> simp
      _ = max ‖argProfC x‖ ‖argProfC y‖ := by rw [← add_mul, hab, one_mul]
      _ < ρ := max_lt_iff.mpr ⟨hx.2, hy.2⟩

private theorem diagonal_fderiv_bound {k r : ℕ} {ω : ComplexSpace k} {ρa Kb : ℝ}
    (hρa : 0 < ρa) {b : ComplexSpace (k + r + 1) → ℂ}
    (hb : AnalyticOnNhd ℂ b (baseBoxC (r := r) ω ρa))
    (hbound : ∀ z ∈ baseBoxC ω ρa, ‖b z‖ ≤ Kb)
    {w : ComplexSpace (k + r + 1)} (hw : w ∈ baseBoxC ω (ρa / 2)) :
    ‖fderiv ℂ b w‖ ≤ 4 * Kb / ρa := by
  have hball : Metric.ball w (ρa / 2) ⊆ baseBoxC (r := r) ω ρa := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm_sub] at hz
    change ‖argOrdC w - ω‖ < ρa / 2 ∧ ‖argProfC w‖ < ρa / 2 at hw
    change ‖argOrdC z - ω‖ < ρa ∧ ‖argProfC z‖ < ρa
    have ho : argOrdC z - ω = (argOrdC w - ω) + argOrdC (z - w) := by
      ext i
      simp [argOrdC]
    have hp : argProfC z = argProfC w + argProfC (z - w) := by
      ext j
      simp [argProfC]
    constructor
    · rw [ho]
      have hproj := argOrdC_norm_le (z - w)
      have hsum := norm_add_le (argOrdC w - ω) (argOrdC (z - w))
      have hzlt : ‖z - w‖ < ρa / 2 := by simpa [norm_sub_rev] using hz
      linarith
    · rw [hp]
      have hproj := argProfC_norm_le (z - w)
      have hsum := norm_add_le (argProfC w) (argProfC (z - w))
      have hzlt : ‖z - w‖ < ρa / 2 := by simpa [norm_sub_rev] using hz
      linarith
  have hcenter : w ∈ baseBoxC (r := r) ω ρa := baseBoxC_mono (by linarith) hw
  have hmaps : MapsTo b (Metric.ball w (ρa / 2)) (Metric.closedBall (b w) (2 * Kb)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm_sub]
    calc
      ‖b z - b w‖ ≤ ‖b z‖ + ‖b w‖ := norm_sub_le _ _
      _ ≤ Kb + Kb := add_le_add (hbound z (hball hz)) (hbound w hcenter)
      _ = 2 * Kb := by ring
  have hd := Complex.norm_fderiv_le_div_of_mapsTo_ball
    (hb.differentiableOn.mono hball) hmaps (half_pos hρa)
  calc
    ‖fderiv ℂ b w‖ ≤ (2 * Kb) / (ρa / 2) := hd
    _ = 4 * Kb / ρa := by field_simp; ring

private theorem diagonal_lipschitz {k r : ℕ} {ω : ComplexSpace k} {ρa Kb : ℝ}
    (hρa : 0 < ρa) {b : ComplexSpace (k + r + 1) → ℂ}
    (hb : AnalyticOnNhd ℂ b (baseBoxC (r := r) ω ρa))
    (hbound : ∀ z ∈ baseBoxC ω ρa, ‖b z‖ ≤ Kb)
    {x y : ComplexSpace (k + r + 1)}
    (hx : x ∈ baseBoxC ω (ρa / 2)) (hy : y ∈ baseBoxC ω (ρa / 2)) :
    ‖b y - b x‖ ≤ (4 * Kb / ρa) * ‖y - x‖ := by
  apply (baseBoxC_convex ω (ρa / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hb z (baseBoxC_mono (by linarith) hz)).differentiableAt)
    (fun z hz => diagonal_fderiv_bound hρa hb hbound hz) hx hy

private theorem argOrdC_mkArgC {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argOrdC (mkArgC ω X z) = ω := by
  funext i
  simp [argOrdC, mkArgC]

private theorem argProfC_mkArgC {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argProfC (mkArgC ω X z) = X := by
  funext j
  simp [argProfC, mkArgC]

private theorem diagonal_mkArgC_profile_dist {k r : ℕ}
    (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    ‖mkArgC ω X z - mkArgC ω 0 z‖ ≤ ‖X‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg X)).2
  intro i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left j => simp [mkArgC]
    | right j => simpa [mkArgC] using norm_le_pi_norm X j
  | right i => fin_cases i <;> simp [mkArgC]

private theorem diagonal_torusEuler_eq_rate {k r : ℕ} (D : ℕ) (rt : Fin r → ℚ)
    (hdiv : ∀ j, (rt j).den ∣ D) (f : ComplexSpace (k + r + 1) → ℂ)
    (w : ComplexSpace (k + r + 1)) :
    torusEuler (diagonalTorusWeights D rt) f w = (D : ℂ) * rateEuler rt f w := by
  unfold torusEuler rateEuler
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
  have hordinary : ∀ i : Fin k,
      diagonalTorusWeights D rt ((Fin.castAdd r i).castSucc) = 0 := by
    intro i
    change Fin.append (Fin.append (fun _ : Fin k => 0)
      (fun j : Fin r => diagonalIntegerWeight D (rt j))) (fun _ : Fin 1 => 0)
      (Fin.castAdd 1 (Fin.castAdd r i)) = 0
    rw [Fin.append_left, Fin.append_left]
  have hprofile : ∀ j : Fin r,
      diagonalTorusWeights D rt ((Fin.natAdd k j).castSucc) =
        diagonalIntegerWeight D (rt j) := by
    intro j
    change Fin.append (Fin.append (fun _ : Fin k => 0)
      (fun l : Fin r => diagonalIntegerWeight D (rt l))) (fun _ : Fin 1 => 0)
      (Fin.castAdd 1 (Fin.natAdd k j)) = diagonalIntegerWeight D (rt j)
    rw [Fin.append_left, Fin.append_right]
  have hstate : diagonalTorusWeights D rt (Fin.last (k + r)) = 0 := by
    have hlast : Fin.last (k + r) = Fin.natAdd (k + r) (0 : Fin 1) := by
      ext
      rfl
    rw [hlast]
    simp [diagonalTorusWeights, Fin.append_right]
  simp only [hordinary, hstate, Int.cast_zero, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, argProfC]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hprofile j, diagonalIntegerWeight_cast D (rt j) (hdiv j)]
  have hidx : (Fin.natAdd k j).castSucc = Fin.castAdd 1 (Fin.natAdd k j) := rfl
  simp_rw [hidx]
  ring

private theorem circleChar_one_sub_local (q : ℤ) (θ : ℝ) :
    circleChar q (1 - θ) = star (circleChar q θ) := by
  have h1 : circleChar q (1 - θ) * circleChar q θ = 1 := by
    rw [← circleChar_add]
    simp
  have h2 : star (circleChar q θ) * circleChar q θ = 1 := by
    change conj (circleChar q θ) * circleChar q θ = 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_circleChar]
    norm_num
  exact mul_right_cancel₀ (circleChar_ne_zero q θ) (h1.trans h2.symm)

private theorem torusAct_one_sub_conj_local {m : ℕ} (W : Fin m → ℤ)
    (θ : ℝ) (w : ComplexSpace m) :
    torusAct W (1 - θ) (conjC w) = conjC (torusAct W θ w) := by
  funext i
  simp [torusAct, conjC, circleChar_one_sub_local]

private theorem projKernel_zero_one_sub_local (θ : ℝ) :
    projKernel 0 (1 - θ) = star (projKernel 0 θ) := by
  simp [projKernel]

private theorem invKernel_one_sub_local (D : ℕ) (θ : ℝ) :
    invKernel D 0 (1 - θ) = star (invKernel D 0 θ) := by
  simp only [invKernel, Int.cast_zero, zero_mul, neg_zero, circleChar_zero_freq]
  have hθ : (((1 - θ : ℝ) : ℂ) - 1 / 2) =
      -(((θ : ℝ) : ℂ) - 1 / 2) := by push_cast; ring
  rw [hθ]
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal] <;> ring

private theorem invKernel_neg_one_sub_local (D : ℕ) (θ : ℝ) :
    invKernel D 0 (1 - θ) = -invKernel D 0 θ := by
  simp only [invKernel, Int.cast_zero, zero_mul, neg_zero, circleChar_zero_freq]
  have hθ : (((1 - θ : ℝ) : ℂ) - 1 / 2) =
      -(((θ : ℝ) : ℂ) - 1 / 2) := by push_cast; ring
  rw [hθ]
  ring

private theorem torusIntegral_conj_local {m : ℕ} {U : Set (ComplexSpace m)}
    {W : Fin m → ℤ} {κ : ℝ → ℂ}
    (hκ : ∀ θ, κ (1 - θ) = star (κ θ))
    (hinv : TorusInvariant W U) {f : ComplexSpace m → ℂ}
    (hf : ∀ y ∈ U, f (conjC y) = star (f y))
    (z : ComplexSpace m) (hz : z ∈ U) :
    torusIntegral W κ f (conjC z) = star (torusIntegral W κ f z) := by
  unfold torusIntegral
  change (∫ θ in (0 : ℝ)..1, κ θ * f (torusAct W θ (conjC z))) =
    conj (∫ θ in (0 : ℝ)..1, κ θ * f (torusAct W θ z))
  rw [← intervalIntegral.intervalIntegral_conj]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ => κ θ * f (torusAct W θ (conjC z))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro θ hθ
  simp only [map_mul]
  rw [hκ, torusAct_one_sub_conj_local, hf _ (hinv θ z hz)]
  simp only [starRingEnd_apply]

private theorem torusIntegral_projKernel_zero_one_local {m : ℕ} (W : Fin m → ℤ)
    (x : ComplexSpace m) :
    torusIntegral W (projKernel 0) (fun _ => (1 : ℂ)) x = 1 := by
  simp [torusIntegral, projKernel, circleChar]

private theorem torusIntegral_const_mul_local {m : ℕ} (W : Fin m → ℤ)
    (κ : ℝ → ℂ) (c : ℂ) (f : ComplexSpace m → ℂ) (x : ComplexSpace m) :
    torusIntegral W κ (fun y => c * f y) x = c * torusIntegral W κ f x := by
  unfold torusIntegral
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext θ
  ring

private theorem torusIntegral_sub_local {m : ℕ} {U : Set (ComplexSpace m)}
    {W : Fin m → ℤ} (hinv : TorusInvariant W U) {κ : ℝ → ℂ} (hκ : Continuous κ)
    {f g : ComplexSpace m → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    {x : ComplexSpace m} (hx : x ∈ U) :
    torusIntegral W κ (fun y => f y - g y) x =
      torusIntegral W κ f x - torusIntegral W κ g x := by
  unfold torusIntegral
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_orbit hinv hκ hf hx 0 1)
    (intervalIntegrable_orbit hinv hκ hg hx 0 1)]
  congr 1
  funext θ
  ring

private theorem torusIntegral_invKernel_const_zero_local {m : ℕ} (W : Fin m → ℤ)
    (D : ℕ) (x : ComplexSpace m) :
    torusIntegral W (invKernel D 0) (fun _ => (1 : ℂ)) x = 0 := by
  have hcenter : (∫ θ in (0 : ℝ)..1, ((θ : ℂ) - 1 / 2)) = 0 := by
    let f : ℝ → ℂ := invKernel 1 0
    have hsub := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hsub
    have hanti : (∫ θ in (0 : ℝ)..1, f (1 - θ)) =
        -(∫ θ in (0 : ℝ)..1, f θ) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro θ hθ
      exact invKernel_neg_one_sub_local 1 θ
    have htwo : (2 : ℂ) * (∫ θ in (0 : ℝ)..1, f θ) = 0 := by
      calc
        (2 : ℂ) * (∫ θ in (0 : ℝ)..1, f θ) =
            (∫ θ in (0 : ℝ)..1, f θ) + (∫ θ in (0 : ℝ)..1, f θ) := by ring
        _ = (∫ θ in (0 : ℝ)..1, f θ) + (∫ θ in (0 : ℝ)..1, f (1 - θ)) :=
          congrArg (fun z : ℂ => (∫ θ in (0 : ℝ)..1, f θ) + z) hsub.symm
        _ = 0 := by rw [hanti]; ring
    have htwo_ne : (2 : ℂ) ≠ 0 := by norm_num
    have hfi : (∫ θ in (0 : ℝ)..1, f θ) = 0 := (mul_eq_zero.mp htwo).resolve_left htwo_ne
    have hf : (∫ θ in (0 : ℝ)..1, f θ) =
        (2 * Real.pi * Complex.I : ℂ) *
          (∫ θ in (0 : ℝ)..1, ((θ : ℂ) - 1 / 2)) := by
      dsimp [f]
      simp only [invKernel, Nat.cast_one, one_mul, Int.cast_zero, zero_mul, neg_zero,
        circleChar_zero_freq, mul_one]
      rw [intervalIntegral.integral_const_mul]
    rw [hfi] at hf
    have hconst : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact (mul_eq_zero.mp hf.symm).resolve_left hconst
  unfold torusIntegral
  simp only [invKernel, Int.cast_zero, zero_mul, neg_zero, circleChar_zero_freq, mul_one]
  rw [intervalIntegral.integral_const_mul, hcenter]
  simp

private def diagonalZeroProfileArg {k r : ℕ} :
    ComplexSpace (k + r + 1) → ComplexSpace (k + r + 1) :=
  fun w => mkArgC (argOrdC w) 0 (w (Fin.last _))

private theorem diagonalZeroProfileArg_continuous {k r : ℕ} :
    Continuous (diagonalZeroProfileArg (k := k) (r := r)) := by
  fun_prop [diagonalZeroProfileArg, mkArgC, argOrdC]

private theorem diagonalZeroProfileArg_mem {k r : ℕ} {ω : ComplexSpace k} {ρ : ℝ}
    (hρ : 0 < ρ) {w : ComplexSpace (k + r + 1)}
    (hw : w ∈ baseBoxC (r := r) ω ρ) :
    diagonalZeroProfileArg w ∈ baseBoxC ω ρ := by
  change ‖argOrdC (diagonalZeroProfileArg w) - ω‖ < ρ ∧
    ‖argProfC (diagonalZeroProfileArg w)‖ < ρ
  unfold diagonalZeroProfileArg
  rw [argOrdC_mkArgC, argProfC_mkArgC]
  exact ⟨hw.1, by simpa using hρ⟩

private theorem diagonalTorusWeights_last {k r : ℕ} (D : ℕ) (rt : Fin r → ℚ)
    (θ : ℝ) (w : ComplexSpace (k + r + 1)) :
    torusAct (diagonalTorusWeights D rt) θ w (Fin.last _) = w (Fin.last _) := by
  have hW : diagonalTorusWeights D rt (Fin.last (k + r)) = 0 := by
    have hlast : Fin.last (k + r) = Fin.natAdd (k + r) (0 : Fin 1) := by
      ext
      rfl
    rw [hlast]
    simp [diagonalTorusWeights, Fin.append_right]
  simp [torusAct, hW, circleChar_zero_freq]

private theorem diagonalZeroProfileArg_orbit {k r : ℕ} (D : ℕ) (rt : Fin r → ℚ)
    (θ : ℝ) (w : ComplexSpace (k + r + 1)) :
    diagonalZeroProfileArg (torusAct (diagonalTorusWeights D rt) θ w) =
      diagonalZeroProfileArg w := by
  unfold diagonalZeroProfileArg
  rw [diagonalTorusWeights_ord, diagonalTorusWeights_last]

private theorem diagonal_b_profile_diff_bound {k r : ℕ} {ω : ComplexSpace k}
    {ρa Kb : ℝ} (hρa : 0 < ρa) (hKb : 0 < Kb)
    {b : ComplexSpace (k + r + 1) → ℂ}
    (hb : AnalyticOnNhd ℂ b (baseBoxC (r := r) ω ρa))
    (hbound : ∀ z ∈ baseBoxC ω ρa, ‖b z‖ ≤ Kb)
    (hread : ∀ y y', argOrdC y = argOrdC y' → argProfC y = argProfC y' → b y = b y')
    {y : ComplexSpace (k + r + 1)} (hy : y ∈ baseBoxC ω (ρa / 2)) :
    ‖b y - b (diagonalZeroProfileArg y)‖ ≤
      (4 * Kb / ρa) * ‖argProfC y‖ := by
  let yc := mkArgC (argOrdC y) (argProfC y) (y (Fin.last _))
  change ‖argOrdC y - ω‖ < ρa / 2 ∧ ‖argProfC y‖ < ρa / 2 at hy
  have hyc : yc ∈ baseBoxC (r := r) ω (ρa / 2) := by
    change ‖argOrdC yc - ω‖ < ρa / 2 ∧ ‖argProfC yc‖ < ρa / 2
    simpa [yc, argOrdC_mkArgC, argProfC_mkArgC] using hy
  have hy0 : diagonalZeroProfileArg y ∈ baseBoxC (r := r) ω (ρa / 2) :=
    diagonalZeroProfileArg_mem (half_pos hρa) hy
  have hby : b y = b yc := by
    apply hread
    · exact (argOrdC_mkArgC (argOrdC y) (argProfC y) (y (Fin.last _))).symm
    · exact (argProfC_mkArgC (argOrdC y) (argProfC y) (y (Fin.last _))).symm
  have hLip := diagonal_lipschitz hρa hb hbound hy0 hyc
  calc
    ‖b y - b (diagonalZeroProfileArg y)‖ =
        ‖b yc - b (diagonalZeroProfileArg y)‖ := by rw [hby]
    _ ≤ (4 * Kb / ρa) * ‖yc - diagonalZeroProfileArg y‖ := hLip
    _ ≤ (4 * Kb / ρa) * ‖argProfC y‖ :=
      mul_le_mul_of_nonneg_left
        (diagonal_mkArgC_profile_dist (argOrdC y) (argProfC y) (y (Fin.last _)))
        (by positivity)

private theorem norm_torusIntegral_orbit_le {m : ℕ} {W : Fin m → ℤ}
    {κ : ℝ → ℂ} {f : ComplexSpace m → ℂ} {x : ComplexSpace m} {Kκ M : ℝ}
    (hκ : ∀ θ ∈ Icc (0 : ℝ) 1, ‖κ θ‖ ≤ Kκ)
    (hf : ∀ θ ∈ Icc (0 : ℝ) 1, ‖f (torusAct W θ x)‖ ≤ M) :
    ‖torusIntegral W κ f x‖ ≤ Kκ * M := by
  unfold torusIntegral
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := Kκ * M) (f := fun θ => κ θ * f (torusAct W θ x)) ?_
  · simpa using h
  intro θ hθ
  rw [uIoc_of_le zero_le_one] at hθ
  rw [norm_mul]
  have hK0 : 0 ≤ Kκ := (norm_nonneg _).trans (hκ 0 ⟨le_rfl, zero_le_one⟩)
  exact mul_le_mul (hκ θ ⟨hθ.1.le, hθ.2⟩) (hf θ ⟨hθ.1.le, hθ.2⟩)
    (norm_nonneg _) hK0

private theorem diagonal_analyticOnNhd_torusIntegral {m : ℕ} {U : Set (ComplexSpace m)}
    {W : Fin m → ℤ} (hU : IsOpen U) (hinv : TorusInvariant W U)
    {κ : ℝ → ℂ} (hκ : Continuous κ) {f : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (torusIntegral W κ f) U :=
  analyticOnNhd_torusIntegral hU hinv hκ hf

private theorem conjC_complexify_local {n : ℕ} (x : Space n) :
    conjC (complexify x) = complexify x := by
  funext i
  simp [conjC, complexify]

/-
Proof sketch:
Let `Dd` be a common denominator of `Q` (product of the denominators), `W : Fin (k+r+1) → ℤ` zero on
the ordinary block and the state and `Dd · rt j` on profile `j`. `baseBoxC (complexify ω₀) ρa` is
`TorusInvariant W` (profiles keep their norms, `norm_torusAct`; other coordinates fixed).
`torusEuler W f = Dd · rateEuler rt f` (definitions). Put `bbar := torusIntegral W (projKernel 0) b` and
`pot := torusIntegral W (invKernel Dd 0) b`. Then `torusEuler_proj` (n = 0) gives
`torusEuler W bbar = 0`, and `torusEuler_inv` (n = 0) gives `torusEuler W pot = Dd (b - bbar)`, so
`rateEuler rt pot = b - bbar`. Analyticity: `analyticOnNhd_torusIntegral` (Holomorphy.lean). Reading: the
action and `b` read `(ω, X)`. Bounds (`norm_torusIntegral_le`): `|bbar| ≤ Kb`; with `ρb ≤ ρa/2` the
Cauchy bound on the profile derivatives of `b` gives `|b(ω, X) - b(ω, 0)| ≤ L ‖X‖`, `L = 4 D Kb/ρa`, so
`|bbar - b(ω, 0)| ≤ L ρb ≤ m'/2` for `ρb ≤ m'/(2L)`, hence `|bbar| ≥ m'/2`; `pot(ω, 0) = 0`
(`∫₀¹ (θ - 1/2) dθ = 0`) and the same Lipschitz argument gives `|pot| ≤ Kh ‖X‖`. Reality on real
points: `conjC (torusAct W θ x) = torusAct W (-θ) (conjC x)` and `b ∘ conjC = star ∘ b`; for real `x`
substitute `θ ↦ 1 - θ` (periodicity, `torusAct_add_one`) in the conjugated integral; `projKernel 0 = 1`
and `invKernel Dd 0 θ = 2πi Dd (θ - 1/2)` changes sign under both conjugation and `θ ↦ 1 - θ`.
-/
/-- Step 2: the diagonal splitting of a coefficient `b(ω, X)`, by the orbit
averages `b̄ = ∫ b(X e^{2πi W θ}) dθ` and `H = ∫ 2πi D (θ - 1/2) b(X e^{2πi W θ}) dθ`
with integer weights `W_j = D r_j` (`torusEuler_proj`, `torusEuler_inv`).
Source: 10-terminal.tex:100–121. -/
theorem exists_diagonal_splitting (D : ℕ) (Q : Finset ℚ) (ρa Kb m' : ℝ) (hρa : 0 < ρa)
    (hKb : 0 < Kb) (hm' : 0 < m') :
    ∃ ρb Kh : ℝ, 0 < ρb ∧ ρb ≤ ρa ∧ 0 < Kh ∧
      ∀ (k r : ℕ), k + r + 1 ≤ D → ∀ (rt : Fin r → ℚ), (∀ j, rt j ≠ 0 ∧ rt j ∈ Q) →
      ∀ (ω₀ : Space k) (b : ComplexSpace (k + r + 1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → b w = b w') →
        AnalyticOnNhd ℂ b (baseBoxC (complexify ω₀) ρa) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa, m' ≤ ‖b w‖ ∧ ‖b w‖ ≤ Kb) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρa →
          (b (complexify x)).im = 0) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa, b (conjC w) = star (b w)) →
        ∃ bbar pot : ComplexSpace (k + r + 1) → ℂ,
          (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → bbar w = bbar w') ∧
          (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w') ∧
          AnalyticOnNhd ℂ bbar (baseBoxC (complexify ω₀) ρb) ∧
          AnalyticOnNhd ℂ pot (baseBoxC (complexify ω₀) ρb) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb, m' / 2 ≤ ‖bbar w‖ ∧ ‖bbar w‖ ≤ Kb) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb, rateEuler rt bbar w = 0) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb, rateEuler rt pot w = b w - bbar w) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb, ‖pot w‖ ≤ Kh * ‖argProfC w‖) ∧
          (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρb →
            (bbar (complexify x)).im = 0 ∧ (pot (complexify x)).im = 0) := by
  classical
  let Dd : ℕ := diagonalDenominator Q
  let L : ℝ := 4 * Kb / ρa
  let ρb : ℝ := min (ρa / 2) (m' * ρa / (8 * Kb))
  let Kh : ℝ := Real.pi * (Dd : ℝ) * L
  have hDdPos : 0 < Dd := by
    dsimp [Dd]
    exact diagonalDenominator_pos Q
  have hLPos : 0 < L := by
    dsimp [L]
    positivity
  have hρbPos : 0 < ρb := by
    dsimp [ρb]
    exact lt_min (half_pos hρa) (by positivity)
  have hρbHalf : ρb ≤ ρa / 2 := by
    dsimp [ρb]
    exact min_le_left _ _
  have hρbLe : ρb ≤ ρa := by linarith
  have hLρb : L * ρb ≤ m' / 2 := by
    calc
      L * ρb ≤ (4 * Kb / ρa) * (m' * ρa / (8 * Kb)) := by
        dsimp [L]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = m' / 2 := by
        field_simp [ne_of_gt hρa, ne_of_gt hKb]
        ring
  have hKhPos : 0 < Kh := by
    dsimp [Kh]
    exact mul_pos (mul_pos Real.pi_pos (by exact_mod_cast hDdPos)) hLPos
  refine ⟨ρb, Kh, hρbPos, hρbLe, hKhPos, ?_⟩
  intro k r hk rt hrt ω₀ b hread hanalytic hbounds hreal hsym
  let ωc : ComplexSpace k := complexify ω₀
  let V : Set (ComplexSpace (k + r + 1)) := baseBoxC ωc ρb
  let W : Fin (k + r + 1) → ℤ := diagonalTorusWeights Dd rt
  let bzero : ComplexSpace (k + r + 1) → ℂ := fun w => b (diagonalZeroProfileArg w)
  let bbar : ComplexSpace (k + r + 1) → ℂ := torusIntegral W (projKernel 0) b
  let pot : ComplexSpace (k + r + 1) → ℂ := torusIntegral W (invKernel Dd 0) b
  have hden : ∀ j : Fin r, (rt j).den ∣ Dd := by
    intro j
    exact Finset.dvd_prod_of_mem (fun q : ℚ => q.den) (hrt j).2
  have hVopen : IsOpen V := by
    simpa [V, ωc] using (baseBoxC_isOpen (r := r) ωc ρb)
  have hVinv : TorusInvariant W V := by
    simpa [V, W, ωc] using diagonalTorusWeights_invariant Dd rt ωc ρb
  have hVsubset : V ⊆ baseBoxC ωc ρa := by
    exact baseBoxC_mono hρbLe
  have hbOnV : AnalyticOnNhd ℂ b V := fun w hw => hanalytic w (hVsubset hw)
  have hbUpper : ∀ w ∈ baseBoxC ωc ρa, ‖b w‖ ≤ Kb := fun w hw => (hbounds w hw).2
  have hbLower : ∀ w ∈ baseBoxC ωc ρa, m' ≤ ‖b w‖ := fun w hw => (hbounds w hw).1
  have hbzeroCont : ContinuousOn bzero V := by
    change ContinuousOn (b ∘ diagonalZeroProfileArg) V
    exact hbOnV.continuousOn.comp
      diagonalZeroProfileArg_continuous.continuousOn
      (fun w hw => diagonalZeroProfileArg_mem hρbPos hw)
  have hbzeroOrbit : ∀ θ w, bzero (torusAct W θ w) = bzero w := by
    intro θ w
    change b (diagonalZeroProfileArg (torusAct (diagonalTorusWeights Dd rt) θ w)) =
      b (diagonalZeroProfileArg w)
    rw [diagonalZeroProfileArg_orbit]
  have hbarRead : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' →
      bbar w = bbar w' := by
    intro w w' ho hp
    unfold bbar torusIntegral
    apply intervalIntegral.integral_congr
    intro θ _
    apply congrArg (fun z : ℂ => projKernel 0 θ * z)
    apply hread
    · rw [diagonalTorusWeights_ord, diagonalTorusWeights_ord]
      exact ho
    · rw [diagonalTorusWeights_prof, diagonalTorusWeights_prof, hp]
  have hpotRead : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' →
      pot w = pot w' := by
    intro w w' ho hp
    unfold pot torusIntegral
    apply intervalIntegral.integral_congr
    intro θ _
    apply congrArg (fun z : ℂ => invKernel Dd 0 θ * z)
    apply hread
    · rw [diagonalTorusWeights_ord, diagonalTorusWeights_ord]
      exact ho
    · rw [diagonalTorusWeights_prof, diagonalTorusWeights_prof, hp]
  have hbarAnalytic : AnalyticOnNhd ℂ bbar V := by
    intro w hw
    change AnalyticAt ℂ (torusIntegral W (projKernel 0) b) w
    exact diagonal_analyticOnNhd_torusIntegral hVopen hVinv
      (continuous_projKernel 0) hbOnV w hw
  have hpotAnalytic : AnalyticOnNhd ℂ pot V := by
    intro w hw
    change AnalyticAt ℂ (torusIntegral W (invKernel Dd 0) b) w
    exact diagonal_analyticOnNhd_torusIntegral hVopen hVinv
      (continuous_invKernel Dd 0) hbOnV w hw
  have hbaseProj : ∀ w ∈ V,
      torusIntegral W (projKernel 0) bzero w = bzero w := by
    intro w hw
    calc
      torusIntegral W (projKernel 0) bzero w =
          torusIntegral W (projKernel 0) (fun _ => bzero w) w := by
        unfold torusIntegral
        apply intervalIntegral.integral_congr
        intro θ _
        change projKernel 0 θ * bzero (torusAct W θ w) = projKernel 0 θ * bzero w
        rw [hbzeroOrbit]
      _ = bzero w * torusIntegral W (projKernel 0) (fun _ => (1 : ℂ)) w := by
          simpa only [mul_one] using
            torusIntegral_const_mul_local W (projKernel 0) (bzero w) (fun _ => (1 : ℂ)) w
      _ = bzero w := by
          rw [torusIntegral_projKernel_zero_one_local]
          ring
  have hbaseInv : ∀ w ∈ V,
      torusIntegral W (invKernel Dd 0) bzero w = 0 := by
    intro w hw
    calc
      torusIntegral W (invKernel Dd 0) bzero w =
          torusIntegral W (invKernel Dd 0) (fun _ => bzero w) w := by
        unfold torusIntegral
        apply intervalIntegral.integral_congr
        intro θ _
        change invKernel Dd 0 θ * bzero (torusAct W θ w) = invKernel Dd 0 θ * bzero w
        rw [hbzeroOrbit]
      _ = bzero w * torusIntegral W (invKernel Dd 0) (fun _ => (1 : ℂ)) w := by
          simpa only [mul_one] using
            torusIntegral_const_mul_local W (invKernel Dd 0) (bzero w) (fun _ => (1 : ℂ)) w
      _ = 0 := by rw [torusIntegral_invKernel_const_zero_local]; simp
  have hbarDiffEq : ∀ w ∈ V,
      torusIntegral W (projKernel 0) (fun y => b y - bzero y) w = bbar w - bzero w := by
    intro w hw
    have hsub := torusIntegral_sub_local hVinv (continuous_projKernel 0)
      hbOnV.continuousOn hbzeroCont hw
    calc
      torusIntegral W (projKernel 0) (fun y => b y - bzero y) w =
          torusIntegral W (projKernel 0) b w - torusIntegral W (projKernel 0) bzero w := hsub
      _ = bbar w - bzero w := by rw [hbaseProj w hw]
  have hpotDiffEq : ∀ w ∈ V,
      torusIntegral W (invKernel Dd 0) (fun y => b y - bzero y) w = pot w := by
    intro w hw
    have hsub := torusIntegral_sub_local hVinv (continuous_invKernel Dd 0)
      hbOnV.continuousOn hbzeroCont hw
    calc
      torusIntegral W (invKernel Dd 0) (fun y => b y - bzero y) w =
          torusIntegral W (invKernel Dd 0) b w - torusIntegral W (invKernel Dd 0) bzero w := hsub
      _ = pot w := by rw [hbaseInv w hw]; simp [pot]
  have hbarUpper : ∀ w ∈ V, ‖bbar w‖ ≤ Kb := by
    intro w hw
    have h := norm_torusIntegral_le (W := W) (U := V) hVinv
      (κ := projKernel 0) (Kκ := 1) (fun θ _ => norm_projKernel_le 0 θ)
      (f := b) (M := Kb) (fun y hy => hbUpper y (hVsubset hy)) hw
    simpa [bbar] using h
  have hbarEuler : ∀ w ∈ V, rateEuler rt bbar w = 0 := by
    intro w hw
    have hProj := torusEuler_proj hVopen hVinv 0 hbOnV hw
    have hFactor := diagonal_torusEuler_eq_rate Dd rt hden bbar w
    have hmul : (Dd : ℂ) * rateEuler rt bbar w = 0 := by
      calc
        (Dd : ℂ) * rateEuler rt bbar w = torusEuler W bbar w := hFactor.symm
        _ = 0 := by simpa [bbar] using hProj
    have hDdNe : (Dd : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hDdPos)
    exact (mul_eq_zero.mp hmul).resolve_left hDdNe
  have hpotEuler : ∀ w ∈ V, rateEuler rt pot w = b w - bbar w := by
    intro w hw
    have hInv := torusEuler_inv hVopen hVinv Dd 0 hbOnV hw
    have hInv' : torusEuler W pot w = (Dd : ℂ) * (b w - bbar w) := by
      simpa [pot, bbar] using hInv
    have hFactor := diagonal_torusEuler_eq_rate Dd rt hden pot w
    have hDdNe : (Dd : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hDdPos)
    have hmul : (Dd : ℂ) * rateEuler rt pot w = (Dd : ℂ) * (b w - bbar w) := by
      calc
        (Dd : ℂ) * rateEuler rt pot w = torusEuler W pot w := hFactor.symm
        _ = (Dd : ℂ) * (b w - bbar w) := hInv'
    exact mul_left_cancel₀ hDdNe hmul
  have hbarSym : ∀ w ∈ V, bbar (conjC w) = star (bbar w) := by
    intro w hw
    change torusIntegral W (projKernel 0) b (conjC w) =
      star (torusIntegral W (projKernel 0) b w)
    exact torusIntegral_conj_local projKernel_zero_one_sub_local hVinv
      (fun y hy => hsym y (hVsubset hy)) w hw
  have hpotSym : ∀ w ∈ V, pot (conjC w) = star (pot w) := by
    intro w hw
    change torusIntegral W (invKernel Dd 0) b (conjC w) =
      star (torusIntegral W (invKernel Dd 0) b w)
    exact torusIntegral_conj_local (invKernel_one_sub_local Dd) hVinv
      (fun y hy => hsym y (hVsubset hy)) w hw
  refine ⟨bbar, pot, hbarRead, hpotRead, hbarAnalytic, hpotAnalytic, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    let w0 := diagonalZeroProfileArg w
    have hw0V : w0 ∈ V := diagonalZeroProfileArg_mem hρbPos hw
    have hbarErr : ‖bbar w - bzero w‖ ≤ L * ‖argProfC w‖ := by
      rw [← hbarDiffEq w hw]
      have h := norm_torusIntegral_orbit_le (W := W) (κ := projKernel 0)
        (f := fun y => b y - bzero y)
        (x := w) (Kκ := 1) (M := L * ‖argProfC w‖)
        (fun θ _ => norm_projKernel_le 0 θ) ?_
      · simpa [L] using h
      intro θ hθ
      have hwθ : torusAct W θ w ∈ V := hVinv θ w hw
      have hwθHalf : torusAct W θ w ∈ baseBoxC (r := r) ωc (ρa / 2) :=
        baseBoxC_mono hρbHalf hwθ
      have hdiff := diagonal_b_profile_diff_bound hρa hKb hanalytic hbUpper hread hwθHalf
      change ‖b (torusAct W θ w) - bzero (torusAct W θ w)‖ ≤
        L * ‖argProfC w‖
      calc
        ‖b (torusAct W θ w) - bzero (torusAct W θ w)‖ ≤
            (4 * Kb / ρa) * ‖argProfC (torusAct W θ w)‖ := hdiff
        _ = L * ‖argProfC w‖ := by
          rw [diagonalTorusWeights_prof, norm_torusAct]
    have hXsmall : L * ‖argProfC w‖ ≤ m' / 2 := by
      calc
        L * ‖argProfC w‖ ≤ L * ρb := mul_le_mul_of_nonneg_left hw.2.le (le_of_lt hLPos)
        _ ≤ m' / 2 := hLρb
    have hw0U : w0 ∈ baseBoxC ωc ρa := hVsubset hw0V
    have hzeroLower : m' ≤ ‖bzero w‖ := by
      change m' ≤ ‖b w0‖
      exact hbLower w0 hw0U
    have htri : ‖bzero w‖ ≤ ‖bbar w‖ + ‖bzero w - bbar w‖ := by
      calc
        ‖bzero w‖ = ‖bbar w + (bzero w - bbar w)‖ := by congr 1; abel
        _ ≤ ‖bbar w‖ + ‖bzero w - bbar w‖ := norm_add_le _ _
    have htri' : ‖bzero w‖ ≤ ‖bbar w‖ + ‖bbar w - bzero w‖ := by
      simpa only [norm_sub_rev] using htri
    constructor
    · linarith [hzeroLower, htri', hbarErr, hXsmall]
    · exact hbarUpper w hw
  · exact hbarEuler
  · exact hpotEuler
  · intro w hw
    have hpotErr : ‖pot w‖ ≤ (Real.pi * (Dd : ℝ)) * (L * ‖argProfC w‖) := by
      rw [← hpotDiffEq w hw]
      have h := norm_torusIntegral_orbit_le (W := W) (κ := invKernel Dd 0)
        (f := fun y => b y - bzero y)
        (x := w) (Kκ := Real.pi * (Dd : ℝ)) (M := L * ‖argProfC w‖)
        (fun θ hθ => norm_invKernel_le Dd 0 hθ) ?_
      · simpa [pot] using h
      intro θ hθ
      have hwθ : torusAct W θ w ∈ V := hVinv θ w hw
      have hwθHalf : torusAct W θ w ∈ baseBoxC (r := r) ωc (ρa / 2) :=
        baseBoxC_mono hρbHalf hwθ
      have hdiff := diagonal_b_profile_diff_bound hρa hKb hanalytic hbUpper hread hwθHalf
      change ‖b (torusAct W θ w) - bzero (torusAct W θ w)‖ ≤
        L * ‖argProfC w‖
      calc
        ‖b (torusAct W θ w) - bzero (torusAct W θ w)‖ ≤
            (4 * Kb / ρa) * ‖argProfC (torusAct W θ w)‖ := hdiff
        _ = L * ‖argProfC w‖ := by
          rw [diagonalTorusWeights_prof, norm_torusAct]
    calc
      ‖pot w‖ ≤ (Real.pi * (Dd : ℝ)) * (L * ‖argProfC w‖) := hpotErr
      _ = Kh * ‖argProfC w‖ := by dsimp [Kh]; ring
  · intro x hx
    have _hbreal := hreal x (hVsubset hx)
    have hfix : conjC (complexify x) = complexify x := conjC_complexify_local x
    have hbarS := hbarSym (complexify x) hx
    have hpotS := hpotSym (complexify x) hx
    have hbarStar : star (bbar (complexify x)) = bbar (complexify x) := by
      calc
        star (bbar (complexify x)) = bbar (conjC (complexify x)) := hbarS.symm
        _ = bbar (complexify x) := by rw [hfix]
    have hpotStar : star (pot (complexify x)) = pot (complexify x) := by
      calc
        star (pot (complexify x)) = pot (conjC (complexify x)) := hpotS.symm
        _ = pot (complexify x) := by rw [hfix]
    have hbarConj : conj (bbar (complexify x)) = bbar (complexify x) := by
      simpa only [starRingEnd_apply] using hbarStar
    have hpotConj : conj (pot (complexify x)) = pot (complexify x) := by
      simpa only [starRingEnd_apply] using hpotStar
    exact ⟨Complex.conj_eq_iff_im.mp hbarConj, Complex.conj_eq_iff_im.mp hpotConj⟩

end Hilbert16.BoxKernels
