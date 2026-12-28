import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerBoxOpen
/-!
# Gevrey bounds of the derived charge coefficients on the enlarged box
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

open Metric

/-!
Radius factor after `n` ambient derivatives. It starts at `2` and decreases, but stays strictly
above `3/2`, so the final box still contains the enlarged library box of scale `3/2`.
-/
private def boxScaleWide (r : ℕ) : ℝ := ((3 : ℝ) * (r : ℝ) + 4) / ((2 : ℝ) * (r : ℝ) + 2)

private theorem boxScaleWide_zero : boxScaleWide 0 = 2 := by
  unfold boxScaleWide
  norm_num

private theorem three_halves_le_boxScaleWide (r : ℕ) : 3 / 2 ≤ boxScaleWide r := by
  unfold boxScaleWide
  have h : (0 : ℝ) < 2 * (r : ℝ) + 2 := by positivity
  rw [le_div_iff₀ h]
  nlinarith

private theorem boxScaleWide_succ_lt (m : ℕ) : boxScaleWide (m + 1) < boxScaleWide m := by
  unfold boxScaleWide
  push_cast
  have h1 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have h2 : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 2 := by positivity
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith

private theorem layerBoundedBox_scale_mono (S : LayerSpec) {σ σ' amplitude inputRadius parameterRadius : ℝ}
    (hσ : σ' ≤ σ) (hA : 0 ≤ amplitude) (hI : 0 ≤ inputRadius) (hP : 0 ≤ parameterRadius) :
    layerBoundedBox S (σ' * amplitude) (σ' * inputRadius) (σ' * parameterRadius) ⊆
      layerBoundedBox S (σ * amplitude) (σ * inputRadius) (σ * parameterRadius) := by
  intro w hw
  exact ⟨lt_of_lt_of_le hw.1 (mul_le_mul_of_nonneg_right hσ hA),
    lt_of_lt_of_le hw.2.1 (mul_le_mul_of_nonneg_right hσ hA),
    lt_of_lt_of_le hw.2.2.1 (mul_le_mul_of_nonneg_right hσ hI),
    lt_of_lt_of_le hw.2.2.2 (mul_le_mul_of_nonneg_right hσ hP)⟩

private theorem norm_layerLeft_sub_le {S : LayerSpec} (y w : LayerBoundedPoint S) :
    ‖y.1 - w.1‖ ≤ ‖y - w‖ := by
  simpa using norm_fst_le (y - w)

private theorem norm_layerRight_sub_le {S : LayerSpec} (y w : LayerBoundedPoint S) :
    ‖y.2.1 - w.2.1‖ ≤ ‖y - w‖ := by
  calc ‖y.2.1 - w.2.1‖ = ‖(y - w).2.1‖ := by simp
    _ ≤ ‖(y - w).2‖ := norm_fst_le _
    _ ≤ ‖y - w‖ := norm_snd_le _

private theorem norm_layerState_sub_le {S : LayerSpec} (y w : LayerBoundedPoint S) :
    ‖y.2.2.1 - w.2.2.1‖ ≤ ‖y - w‖ := by
  calc ‖y.2.2.1 - w.2.2.1‖ = ‖(y - w).2.2.1‖ := by simp
    _ ≤ ‖(y - w).2.2‖ := norm_fst_le _
    _ ≤ ‖(y - w).2‖ := norm_snd_le _
    _ ≤ ‖y - w‖ := norm_snd_le _

private theorem norm_layerParameter_sub_le {S : LayerSpec} (y w : LayerBoundedPoint S) :
    ‖y.2.2.2 - w.2.2.2‖ ≤ ‖y - w‖ := by
  calc ‖y.2.2.2 - w.2.2.2‖ = ‖(y - w).2.2.2‖ := by simp
    _ ≤ ‖(y - w).2.2‖ := norm_snd_le _
    _ ≤ ‖(y - w).2‖ := norm_snd_le _
    _ ≤ ‖y - w‖ := norm_snd_le _

/-- A closed ball of radius the scale gap stays inside the larger open box. -/
private theorem closedBall_subset_layerBoundedBox (S : LayerSpec)
    {σ σ' amplitude inputRadius parameterRadius : ℝ}
    (hσ : σ' < σ) (_hA : 0 < amplitude) (_hI : 0 < inputRadius) (_hP : 0 < parameterRadius)
    {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (σ' * amplitude) (σ' * inputRadius) (σ' * parameterRadius)) :
    closedBall w ((σ - σ') * min amplitude (min inputRadius parameterRadius)) ⊆
      layerBoundedBox S (σ * amplitude) (σ * inputRadius) (σ * parameterRadius) := by
  intro y hy
  have hgap : 0 ≤ σ - σ' := sub_nonneg.mpr hσ.le
  set ρ := min amplitude (min inputRadius parameterRadius)
  set δ := (σ - σ') * ρ
  have hyδ : ‖y - w‖ ≤ δ := by simpa [δ, ρ, mem_closedBall, dist_eq_norm] using hy
  have hδA : δ ≤ (σ - σ') * amplitude := mul_le_mul_of_nonneg_left (min_le_left _ _) hgap
  have hδI : δ ≤ (σ - σ') * inputRadius :=
    mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) hgap
  have hδP : δ ≤ (σ - σ') * parameterRadius :=
    mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _)) hgap
  have hsumA : σ' * amplitude + δ ≤ σ * amplitude := by
    calc σ' * amplitude + δ ≤ σ' * amplitude + (σ - σ') * amplitude := add_le_add_right hδA _
      _ = σ * amplitude := by ring
  have hsumI : σ' * inputRadius + δ ≤ σ * inputRadius := by
    calc σ' * inputRadius + δ ≤ σ' * inputRadius + (σ - σ') * inputRadius := add_le_add_right hδI _
      _ = σ * inputRadius := by ring
  have hsumP : σ' * parameterRadius + δ ≤ σ * parameterRadius := by
    calc σ' * parameterRadius + δ
        ≤ σ' * parameterRadius + (σ - σ') * parameterRadius := add_le_add_right hδP _
      _ = σ * parameterRadius := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hy1 : y.1 = w.1 + (y.1 - w.1) := by rw [add_comm, sub_add_cancel]
    calc ‖y.1‖ = ‖w.1 + (y.1 - w.1)‖ := congrArg norm hy1
      _ ≤ ‖w.1‖ + ‖y.1 - w.1‖ := norm_add_le _ _
      _ < σ' * amplitude + δ :=
        add_lt_add_of_lt_of_le hw.1 ((norm_layerLeft_sub_le y w).trans hyδ)
      _ ≤ σ * amplitude := hsumA
  · have hy2 : y.2.1 = w.2.1 + (y.2.1 - w.2.1) := by rw [add_comm, sub_add_cancel]
    calc ‖y.2.1‖ = ‖w.2.1 + (y.2.1 - w.2.1)‖ := congrArg norm hy2
      _ ≤ ‖w.2.1‖ + ‖y.2.1 - w.2.1‖ := norm_add_le _ _
      _ < σ' * amplitude + δ :=
        add_lt_add_of_lt_of_le hw.2.1 ((norm_layerRight_sub_le y w).trans hyδ)
      _ ≤ σ * amplitude := hsumA
  · have hsplit : y.2.2.1 - (S.base.stateCenter : ℂ) =
        (w.2.2.1 - (S.base.stateCenter : ℂ)) + (y.2.2.1 - w.2.2.1) := by ring
    calc ‖y.2.2.1 - (S.base.stateCenter : ℂ)‖
        ≤ ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖ + ‖y.2.2.1 - w.2.2.1‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ < σ' * inputRadius + δ :=
        add_lt_add_of_lt_of_le hw.2.2.1 ((norm_layerState_sub_le y w).trans hyδ)
      _ ≤ σ * inputRadius := hsumI
  · have hsplit : y.2.2.2 - complexify S.base.parameterCenter =
        (w.2.2.2 - complexify S.base.parameterCenter) + (y.2.2.2 - w.2.2.2) := by ring
    calc ‖y.2.2.2 - complexify S.base.parameterCenter‖
        ≤ ‖w.2.2.2 - complexify S.base.parameterCenter‖ + ‖y.2.2.2 - w.2.2.2‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ < σ' * parameterRadius + δ :=
        add_lt_add_of_lt_of_le hw.2.2.2 ((norm_layerParameter_sub_le y w).trans hyδ)
      _ ≤ σ * parameterRadius := hsumP

private theorem deriv_line_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {y v : E} (hf : DifferentiableAt ℂ f y) :
    deriv (fun ζ : ℂ => f (y + ζ • v)) 0 = fderiv ℂ f y v := by
  let L : ℂ → E := fun ζ => y + ζ • v
  have hL : HasDerivAt L v 0 := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id (0 : ℂ)).smul_const v).add_const y
  have hF : HasFDerivAt f (fderiv ℂ f y) (L 0) := by
    simpa [L] using hf.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := (0 : ℂ)) hF hL.hasFDerivAt
  calc
    deriv (fun ζ : ℂ => f (y + ζ • v)) 0 = deriv (f ∘ L) 0 := rfl
    _ = fderiv ℂ f y v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem norm_fderiv_le_on_closedBall {S : LayerSpec} {f : LayerBoundedPoint S → ℂ}
    {U : Set (LayerBoundedPoint S)} (hf : AnalyticOnNhd ℂ f U) {w : LayerBoundedPoint S}
    {δ M : ℝ} (hδ : 0 < δ) (hball : closedBall w δ ⊆ U)
    (hM : ∀ y ∈ closedBall w δ, ‖f y‖ ≤ M) (v : LayerBoundedPoint S) :
    ‖fderiv ℂ f w v‖ ≤ M * ‖v‖ / δ := by
  by_cases hv : v = 0
  · rw [hv, ContinuousLinearMap.map_zero, norm_zero, norm_zero, mul_zero, zero_div]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let ρ : ℝ := δ / ‖v‖
    have hρ : 0 < ρ := div_pos hδ hvn
    let L : ℂ → LayerBoundedPoint S := fun ζ => w + ζ • v
    let g : ℂ → ℂ := fun ζ => f (L ζ)
    have hmaps : MapsTo L (closedBall (0 : ℂ) ρ) (closedBall w δ) := by
      intro ζ hζ
      have hζn : ‖ζ‖ ≤ ρ := by simp [mem_closedBall, dist_eq_norm] at hζ; exact hζ
      rw [mem_closedBall, dist_eq_norm, show L ζ - w = ζ • v by simp [L], norm_smul]
      exact (mul_le_mul_of_nonneg_right hζn (norm_nonneg _)).trans_eq
        (by simp [ρ]; exact div_mul_cancel₀ δ hvn.ne')
    have hLdiff : Differentiable ℂ L := by
      change Differentiable ℂ (fun ζ : ℂ => w + ζ • v)
      simp_rw [add_comm w]
      exact (differentiable_id.smul_const v).add_const w
    have hmapsU : MapsTo L (closure (ball (0 : ℂ) ρ)) U := by
      intro ζ hζ
      rw [closure_ball _ hρ.ne'] at hζ
      exact hball (hmaps hζ)
    have hcomp : DifferentiableOn ℂ (f ∘ L) (closure (ball (0 : ℂ) ρ)) :=
      hf.differentiableOn.comp (hLdiff.differentiableOn.mono (subset_univ _)) hmapsU
    have hd : DiffContOnCl ℂ g (ball (0 : ℂ) ρ) := by
      change DiffContOnCl ℂ (f ∘ L) (ball (0 : ℂ) ρ)
      exact hcomp.diffContOnCl
    have hsphere : ∀ ζ ∈ sphere (0 : ℂ) ρ, ‖g ζ‖ ≤ M := by
      intro ζ hζ
      exact hM (L ζ) (hmaps (sphere_subset_closedBall hζ))
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd hsphere
    have hwU : w ∈ U := hball (mem_closedBall_self hδ.le)
    have hderiv : deriv g 0 = fderiv ℂ f w v :=
      deriv_line_eq_fderiv ((hf w hwU).differentiableAt)
    calc
      ‖fderiv ℂ f w v‖ = ‖deriv g 0‖ := by rw [hderiv]
      _ ≤ M / ρ := hcauchy
      _ = M * ‖v‖ / δ := by
        simp only [ρ]
        field_simp

private theorem charge_shift_factorial (κ j : ℕ) (hj : j ≠ 0) :
    ((κ : ℝ) + (j : ℝ)) * (((j - 1).factorial : ℝ)) ≤
      ((κ : ℝ) + 1) * (j.factorial : ℝ) := by
  have hfact : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    have hsucc : (j - 1).succ = j := by omega
    rw [← hsucc, Nat.factorial_succ]
    push_cast
    ring
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hmul : (κ : ℝ) + (j : ℝ) ≤ ((κ : ℝ) + 1) * (j : ℝ) := by nlinarith
  have hf0 : 0 ≤ ((j - 1).factorial : ℝ) := by positivity
  calc ((κ : ℝ) + (j : ℝ)) * ((j - 1).factorial : ℝ)
      ≤ (((κ : ℝ) + 1) * (j : ℝ)) * ((j - 1).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hmul hf0
    _ = ((κ : ℝ) + 1) * ((j : ℝ) * ((j - 1).factorial : ℝ)) := by ring
    _ = ((κ : ℝ) + 1) * (j.factorial : ℝ) := by rw [← hfact]

private theorem gevrey_update_le {G C : ℝ} {j : ℕ} (hG : 1 ≤ G) (hC : 0 ≤ C) :
    C * (G ^ (j + 1) * (j.factorial : ℝ)) ≤
      (G * (1 + C)) ^ (j + 1) * (j.factorial : ℝ) := by
  have hbase : (1 : ℝ) ≤ 1 + C := by linarith
  have hpow : 1 + C ≤ (1 + C) ^ (j + 1) := by
    simpa using pow_le_pow_right₀ hbase (Nat.le_add_left 1 j)
  have hG0 : 0 ≤ G ^ (j + 1) := pow_nonneg (by linarith) _
  have hf0 : 0 ≤ (j.factorial : ℝ) := by positivity
  calc C * (G ^ (j + 1) * (j.factorial : ℝ))
      = (C * G ^ (j + 1)) * (j.factorial : ℝ) := by ring
    _ ≤ ((1 + C) * G ^ (j + 1)) * (j.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hf0
        exact mul_le_mul_of_nonneg_right (by linarith : C ≤ 1 + C) hG0
    _ ≤ ((1 + C) ^ (j + 1) * G ^ (j + 1)) * (j.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hf0
        exact mul_le_mul_of_nonneg_right hpow hG0
    _ = (G ^ (j + 1) * (1 + C) ^ (j + 1)) * (j.factorial : ℝ) := by
        rw [mul_comm ((1 + C) ^ (j + 1)) (G ^ (j + 1))]
    _ = (G * (1 + C)) ^ (j + 1) * (j.factorial : ℝ) := by
        rw [← mul_pow]

private def chargeGevrey {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) : ℕ → ℝ
  | 0 => max 1 (X.gevrey 0).choose
  | n + 1 => max (chargeGevrey X n) (X.gevrey (n + 1)).choose

private theorem one_le_chargeGevrey {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) (n : ℕ) : 1 ≤ chargeGevrey X n := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih => exact ih.trans (le_max_left _ _)

private theorem gevrey_choose_le_chargeGevrey {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) (k n : ℕ) (hk : k ≤ n) :
    (X.gevrey k).choose ≤ chargeGevrey X n := by
  induction n generalizing k with
  | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact le_max_right _ _
  | succ n ih =>
      rcases lt_or_eq_of_le hk with hk' | rfl
      · exact (ih k (Nat.lt_succ_iff.mp hk')).trans (le_max_left _ _)
      · exact le_max_right _ _

private theorem layerJetCoefficient_outside {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (word : List (Fin a)) {k l : ℕ} (hkl : k < l) (j : ℕ) :
    layerJetCoefficient C word X.coefficient k l j = 0 := by
  induction word generalizing j with
  | nil =>
      simpa [layerJetCoefficient] using X.outside_degree k l j hkl
  | cons i rest ih =>
      funext w
      simp only [layerJetCoefficient]
      rw [layerChargeDerivative]
      have hcj : layerJetCoefficient C rest X.coefficient k l j w = 0 := congrFun (ih j) w
      have hcj1 : layerJetCoefficient C rest X.coefficient k l (j - 1) w = 0 :=
        congrFun (ih (j - 1)) w
      have hfz : fderiv ℂ (layerJetCoefficient C rest X.coefficient k l j) w
          (layerBoundedDirection (C.layout (Pi.single i 1))) = 0 := by
        have hfun : layerJetCoefficient C rest X.coefficient k l j = fun _ => 0 := by
          funext y
          exact congrFun (ih j) y
        rw [hfun]
        simp
      rw [hcj, hcj1, hfz]
      split_ifs <;> simp

private theorem analyticOnNhd_layerChargeDerivative {S : LayerSpec}
    {c : ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ} {U : Set (LayerBoundedPoint S)}
    (hU : IsOpen U) (hc : ∀ k l j, AnalyticOnNhd ℂ (c k l j) U)
    (v : LayerArguments S.left.count S.right.count S.ordinaryDimension) (k l j : ℕ) :
    AnalyticOnNhd ℂ (layerChargeDerivative v c k l j) U := by
  let dir : LayerBoundedPoint S := layerBoundedDirection v
  have hderiv : AnalyticOnNhd ℂ (fun w => fderiv ℂ (c k l j) w dir) U :=
    (ContinuousLinearMap.apply ℂ ℂ dir).comp_analyticOnNhd ((hc k l j).fderiv_of_isOpen hU)
  change AnalyticOnNhd ℂ (fun w => (v.1 : ℂ) * (-(k : ℂ) * c k l j w +
      (if j = 0 then 0 else ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) w)) +
      fderiv ℂ (c k l j) w dir) U
  refine ((analyticOnNhd_const.mul ?_).add hderiv)
  by_cases hj : j = 0
  · subst hj
    refine AnalyticOnNhd.congr hU (analyticOnNhd_const (v := -(k : ℂ)).mul (hc k l 0)) ?_
    intro w _
    simp
  · simp only [ite_eq_right hj]
    exact (analyticOnNhd_const.mul (hc k l j)).add
      (analyticOnNhd_const.mul (hc k l (j - 1)))

/- Proof sketch. As `exists_layerJetCoefficient_gevrey` (Pending/LayerJetGevrey.lean), whose sketch applies verbatim with the nested boxes of radii `(2 - r/(2(|word|+1)))` times `(B.amplitude, B.inputRadius, B.parameterRadius)` (they stay above `3/2` times the radii), starting from `X.gevrey` on the doubled box. -/
/-- The derived charge coefficients of an ambient word satisfy one Gevrey-1 bound for all charges up to `κ` on the library box enlarged by `3/2`. Source: `07-regular.tex:184–303,429–431`. -/
theorem exists_layerJetCoefficient_gevrey_wide {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (word : List (Fin a)) (κ : ℕ) :
    ∃ G : ℝ, 0 < G ∧ ∀ k ≤ κ, ∀ l j w,
      w ∈ layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
        ‖layerJetCoefficient C word X.coefficient k l j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) := by
  let scaled : ℕ → Set (LayerBoundedPoint S) := fun r =>
    layerBoundedBox S (boxScaleWide r * B.amplitude) (boxScaleWide r * B.inputRadius)
      (boxScaleWide r * B.parameterRadius)
  suffices ∃ G : ℝ, 1 ≤ G ∧
      (∀ k l j, AnalyticOnNhd ℂ (layerJetCoefficient C word X.coefficient k l j)
        (scaled word.length)) ∧
      (∀ k ≤ κ, ∀ l j w, w ∈ scaled word.length →
        ‖layerJetCoefficient C word X.coefficient k l j w‖ ≤
          G ^ (j + 1) * (j.factorial : ℝ)) by
    obtain ⟨G, hG, -, hbound⟩ := this
    refine ⟨G, lt_of_lt_of_le zero_lt_one hG, fun k hk l j w hw => ?_⟩
    have hmono := layerBoundedBox_scale_mono S (three_halves_le_boxScaleWide word.length)
      B.amplitude_positive.le B.input_positive.le B.parameter_positive.le
    exact hbound k hk l j w (hmono hw)
  induction word with
  | nil =>
      refine ⟨chargeGevrey X κ, one_le_chargeGevrey X κ, ?_, ?_⟩
      · intro k l j
        simpa [scaled, layerJetCoefficient, boxScaleWide_zero] using X.analytic k l j
      · intro k hk l j w hw
        have hspec := (X.gevrey k).choose_spec
        have hle := gevrey_choose_le_chargeGevrey X k κ hk
        simp only [scaled, layerJetCoefficient, List.length_nil, boxScaleWide_zero] at hw ⊢
        refine (hspec.2 l j w hw).trans ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hspec.1.le hle (j + 1)) (Nat.cast_nonneg _)
  | cons i rest ih =>
      obtain ⟨G, hG, hAn, hBd⟩ := ih
      set σ : ℝ := boxScaleWide rest.length
      set σ' : ℝ := boxScaleWide (rest.length + 1)
      have hσ : σ' < σ := boxScaleWide_succ_lt rest.length
      have hA := B.amplitude_positive
      have hI := B.input_positive
      have hP := B.parameter_positive
      let v := C.layout (Pi.single i (1 : ℝ))
      let dir : LayerBoundedPoint S := layerBoundedDirection v
      set ρmin : ℝ := min B.amplitude (min B.inputRadius B.parameterRadius)
      set δ : ℝ := (σ - σ') * ρmin
      have hδ : 0 < δ := by
        have hgap : 0 < σ - σ' := sub_pos.mpr hσ
        have hρ : 0 < ρmin := lt_min hA (lt_min hI hP)
        positivity
      let Cstep : ℝ := ‖(v.1 : ℂ)‖ * (2 * (κ : ℝ) + 1) + ‖dir‖ / δ
      let G' : ℝ := G * (1 + Cstep)
      have hCstep : 0 ≤ Cstep := by positivity
      have hG' : 1 ≤ G' := by nlinarith [hG, hCstep]
      have hLargeOpen : IsOpen (scaled rest.length) := isOpen_layerBoundedBox S _ _ _
      have hsub : scaled (rest.length + 1) ⊆ scaled rest.length :=
        layerBoundedBox_scale_mono S (le_of_lt hσ) hA.le hI.le hP.le
      refine ⟨G', hG', ?_, ?_⟩
      · intro k l j
        have hder := (analyticOnNhd_layerChargeDerivative hLargeOpen hAn v k l j).mono hsub
        simpa [scaled, layerJetCoefficient, v] using hder
      · intro k hk l j w hw
        by_cases hl : k < l
        · have hzero : layerJetCoefficient C (i :: rest) X.coefficient k l j w = 0 :=
            congrFun (layerJetCoefficient_outside X C (i :: rest) hl j) w
          rw [hzero, norm_zero]
          positivity
        · have hlk : l ≤ k := Nat.le_of_not_lt hl
          have hlκ : l ≤ κ := hlk.trans hk
          have hwLarge : w ∈ scaled rest.length := hsub hw
          let c := layerJetCoefficient C rest X.coefficient
          let M : ℝ := G ^ (j + 1) * (j.factorial : ℝ)
          have hM0 : 0 ≤ M := by positivity
          let Bval : ℂ := if j = 0 then 0 else
            ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) w
          have hcj : ‖c k l j w‖ ≤ M := hBd k hk l j w hwLarge
          have hAterm : ‖-(k : ℂ) * c k l j w‖ ≤ (κ : ℝ) * M := by
            calc ‖-(k : ℂ) * c k l j w‖ = ‖(k : ℂ)‖ * ‖c k l j w‖ := by
                  rw [norm_mul, norm_neg]
              _ = (k : ℝ) * ‖c k l j w‖ := by rw [norm_natCast]
              _ ≤ (κ : ℝ) * M :=
                mul_le_mul (by exact_mod_cast hk) hcj (norm_nonneg _) (by positivity)
          have hBterm : ‖Bval‖ ≤ ((κ : ℝ) + 1) * M := by
            by_cases hj : j = 0
            · rw [show Bval = 0 by simp [Bval, hj], norm_zero]
              positivity
            · rw [show Bval = ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) w by
                  simp [Bval, hj]]
              have hpred : (j - 1) + 1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)
              have hprev : ‖c k l (j - 1) w‖ ≤ G ^ j * ((j - 1).factorial : ℝ) := by
                simpa [hpred] using hBd k hk l (j - 1) w hwLarge
              have hcoef : ‖((l : ℂ) - ((j - 1 : ℕ) : ℂ))‖ ≤ (κ : ℝ) + (j : ℝ) := by
                calc ‖((l : ℂ) - ((j - 1 : ℕ) : ℂ))‖
                    ≤ ‖(l : ℂ)‖ + ‖((j - 1 : ℕ) : ℂ)‖ := norm_sub_le _ _
                  _ = (l : ℝ) + ((j - 1 : ℕ) : ℝ) := by rw [norm_natCast, norm_natCast]
                  _ ≤ (κ : ℝ) + (j : ℝ) := by
                      have hl' : (l : ℝ) ≤ κ := by exact_mod_cast hlκ
                      have hj' : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
                        exact_mod_cast Nat.sub_le j 1
                      linarith
              calc ‖((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) w‖
                  = ‖((l : ℂ) - ((j - 1 : ℕ) : ℂ))‖ * ‖c k l (j - 1) w‖ := norm_mul _ _
                _ ≤ ((κ : ℝ) + (j : ℝ)) * (G ^ j * ((j - 1).factorial : ℝ)) :=
                    mul_le_mul hcoef hprev (norm_nonneg _) (by positivity)
                _ = ((κ : ℝ) + (j : ℝ)) * ((j - 1).factorial : ℝ) * G ^ j := by ring
                _ ≤ ((κ : ℝ) + 1) * (j.factorial : ℝ) * G ^ j :=
                    mul_le_mul_of_nonneg_right (charge_shift_factorial κ j hj)
                      (pow_nonneg (by linarith) _)
                _ ≤ ((κ : ℝ) + 1) * (j.factorial : ℝ) * G ^ (j + 1) :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (Nat.le_succ j))
                      (by positivity)
                _ = ((κ : ℝ) + 1) * M := by simp [M]; ring
          have hAB : ‖-(k : ℂ) * c k l j w + Bval‖ ≤ (2 * (κ : ℝ) + 1) * M := by
            calc ‖-(k : ℂ) * c k l j w + Bval‖
                ≤ ‖-(k : ℂ) * c k l j w‖ + ‖Bval‖ := norm_add_le _ _
              _ ≤ (κ : ℝ) * M + ((κ : ℝ) + 1) * M := add_le_add hAterm hBterm
              _ = (2 * (κ : ℝ) + 1) * M := by ring
          have hclock : ‖(v.1 : ℂ) * (-(k : ℂ) * c k l j w + Bval)‖ ≤
              ‖(v.1 : ℂ)‖ * (2 * (κ : ℝ) + 1) * M := by
            calc ‖(v.1 : ℂ) * (-(k : ℂ) * c k l j w + Bval)‖
                = ‖(v.1 : ℂ)‖ * ‖-(k : ℂ) * c k l j w + Bval‖ := norm_mul _ _
              _ ≤ ‖(v.1 : ℂ)‖ * ((2 * (κ : ℝ) + 1) * M) :=
                  mul_le_mul_of_nonneg_left hAB (norm_nonneg _)
              _ = ‖(v.1 : ℂ)‖ * (2 * (κ : ℝ) + 1) * M := by ring
          have hball : closedBall w δ ⊆ scaled rest.length := by
            simpa [scaled, σ, σ', δ, ρmin] using
              closedBall_subset_layerBoundedBox S hσ hA hI hP hw
          have hMball : ∀ y ∈ closedBall w δ, ‖c k l j y‖ ≤ M := by
            intro y hy
            exact hBd k hk l j y (hball hy)
          have hder : ‖fderiv ℂ (c k l j) w dir‖ ≤ ‖dir‖ * M / δ := by
            have hfd := norm_fderiv_le_on_closedBall (hAn k l j) hδ hball hMball dir
            calc ‖fderiv ℂ (c k l j) w dir‖ ≤ M * ‖dir‖ / δ := hfd
              _ = ‖dir‖ * M / δ := by ring
          have hsum : ‖(v.1 : ℂ) * (-(k : ℂ) * c k l j w + Bval) +
              fderiv ℂ (c k l j) w dir‖ ≤ Cstep * M := by
            calc ‖(v.1 : ℂ) * (-(k : ℂ) * c k l j w + Bval) + fderiv ℂ (c k l j) w dir‖
                ≤ ‖(v.1 : ℂ) * (-(k : ℂ) * c k l j w + Bval)‖ +
                    ‖fderiv ℂ (c k l j) w dir‖ := norm_add_le _ _
              _ ≤ ‖(v.1 : ℂ)‖ * (2 * (κ : ℝ) + 1) * M + ‖dir‖ * M / δ :=
                  add_le_add hclock hder
              _ = Cstep * M := by simp [Cstep]; ring
          have hval : layerJetCoefficient C (i :: rest) X.coefficient k l j w =
              (v.1 : ℂ) * (-(k : ℂ) * c k l j w + Bval) + fderiv ℂ (c k l j) w dir := by
            simp [layerJetCoefficient, layerChargeDerivative, c, Bval, v, dir]
          rw [hval]
          exact hsum.trans (by simpa [G', M] using gevrey_update_le hG hCstep)

end Hilbert16.OneRateLayers
