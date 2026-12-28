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
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerBoxOpen
/-!
# The charge description of an ambient derivative of the passage
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
section DerivedRemainderAux

open Metric

private def boxScale (r : ℕ) : ℝ := ((r : ℝ) + 2) / ((r : ℝ) + 1)

private theorem boxScale_zero : boxScale 0 = 2 := by
  unfold boxScale
  norm_num

private theorem one_le_boxScale (r : ℕ) : 1 ≤ boxScale r := by
  unfold boxScale
  have h : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [le_div_iff₀ h]
  linarith

private theorem boxScale_succ_lt (m : ℕ) : boxScale (m + 1) < boxScale m := by
  unfold boxScale
  push_cast
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hden : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
  have hnum : (m : ℝ) + 1 + 2 = (m : ℝ) + 3 := by ring
  rw [hden, hnum, div_lt_div_iff₀ h2 h1]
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
    (hσ : σ' < σ) (hA : 0 < amplitude) (hI : 0 < inputRadius) (hP : 0 < parameterRadius)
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
      simpa [L, add_comm] using (differentiable_id.smul_const v).add_const w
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

/- Proof sketch. Induction on `word` with nested boxes: prove for every word of length `r` a bound
`‖layerJetCoefficient C word X.coefficient k l j w‖ ≤ G_r ^ (j + 1) * j!` for `k ≤ κ` on the box with
radii `(2 - r/(|word|+1))` times `(B.amplitude, B.inputRadius, B.parameterRadius)` (start: `X.gevrey k`
for each `k ≤ κ`, take the max of the finitely many constants `G_k` and `1`). Step
(`layerChargeDerivative`): `|v.1 * (-k c(k,l,j))| ≤ |v.1| κ G^(j+1) j!`; the term
`(l - (j-1)) c(k,l,j-1)` has `|l - (j-1)| ≤ κ + j` and `(κ + j) G^j (j-1)! ≤ (κ+1) G^j j!`
(zero when `j = 0`); the derivative `fderiv ℂ (c k l j) w (layerBoundedDirection v)` is bounded by the
Cauchy estimate on a polydisc of radius `δ = min(radii)/(2(|word|+1))` inside the larger box
(`X.analytic` / the induction hypothesis gives analyticity on the larger box): `≤ ‖dir‖ G^(j+1) j! / δ`.
So `G_{r+1} = G_r (1 + |v| (2κ + 1) + ‖dir‖/δ)` works. The final box contains the stated one. -/
/-- The derived charge coefficients of an ambient word satisfy one Gevrey-1 bound for all charges up
to `κ` on the library box. Source: `07-regular.tex:184–303,429–431`. -/
private theorem derivedRemainder_gevrey {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (word : List (Fin a)) (κ : ℕ) :
    ∃ G : ℝ, 0 < G ∧ ∀ k ≤ κ, ∀ l j w,
      w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius →
        ‖layerJetCoefficient C word X.coefficient k l j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) := by
  let scaled : ℕ → Set (LayerBoundedPoint S) := fun r =>
    layerBoundedBox S (boxScale r * B.amplitude) (boxScale r * B.inputRadius)
      (boxScale r * B.parameterRadius)
  suffices ∃ G : ℝ, 1 ≤ G ∧
      (∀ k l j, AnalyticOnNhd ℂ (layerJetCoefficient C word X.coefficient k l j)
        (scaled word.length)) ∧
      (∀ k ≤ κ, ∀ l j w, w ∈ scaled word.length →
        ‖layerJetCoefficient C word X.coefficient k l j w‖ ≤
          G ^ (j + 1) * (j.factorial : ℝ)) by
    obtain ⟨G, hG, -, hbound⟩ := this
    refine ⟨G, lt_of_lt_of_le zero_lt_one hG, fun k hk l j w hw => ?_⟩
    have hw1 : w ∈ layerBoundedBox S (1 * B.amplitude) (1 * B.inputRadius)
        (1 * B.parameterRadius) := by simpa [one_mul] using hw
    exact hbound k hk l j w (layerBoundedBox_scale_mono S (one_le_boxScale word.length)
      B.amplitude_positive.le B.input_positive.le B.parameter_positive.le hw1)
  induction word with
  | nil =>
      refine ⟨chargeGevrey X κ, one_le_chargeGevrey X κ, ?_, ?_⟩
      · intro k l j
        simpa [scaled, layerJetCoefficient, boxScale_zero] using X.analytic k l j
      · intro k hk l j w hw
        have hspec := (X.gevrey k).choose_spec
        have hle := gevrey_choose_le_chargeGevrey X k κ hk
        simp only [scaled, layerJetCoefficient, List.length_nil, boxScale_zero] at hw ⊢
        refine (hspec.2 l j w hw).trans ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hspec.1.le hle (j + 1)) (Nat.cast_nonneg _)
  | cons i rest ih =>
      obtain ⟨G, hG, hAn, hBd⟩ := ih
      set σ : ℝ := boxScale rest.length
      set σ' : ℝ := boxScale (rest.length + 1)
      have hσ : σ' < σ := boxScale_succ_lt rest.length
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


/-! ### Box, sector and analyticity facts used by the induction -/

private theorem layerBoundedBox_shrink_subset (S : LayerSpec) {a₁ a₂ r₁ r₂ p₁ p₂ : ℝ}
    (ha : a₁ ≤ a₂) (hr : r₁ ≤ r₂) (hp : p₁ ≤ p₂) :
    layerBoundedBox S a₁ r₁ p₁ ⊆ layerBoundedBox S a₂ r₂ p₂ := by
  intro w hw
  exact ⟨lt_of_lt_of_le hw.1 ha, lt_of_lt_of_le hw.2.1 ha,
    lt_of_lt_of_le hw.2.2.1 hr, lt_of_lt_of_le hw.2.2.2 hp⟩

/-- The complex jet of an ambient word is holomorphic on the outer sector. -/
private theorem analyticAt_derivedJet {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S) (word : List (Fin a))
    (p : ℂ × LayerBoundedPoint S)
    (hp : p ∈ clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) :
    AnalyticAt ℂ (fun z => layerComplexJet Φ C word z) p := by
  induction word with
  | nil =>
      change AnalyticAt ℂ (Function.uncurry Φ.output) p
      exact Φ.outer_analytic p hp
  | cons j rest ih =>
      have hderiv : AnalyticAt ℂ (fderiv ℂ (fun z => layerComplexJet Φ C rest z)) p := ih.fderiv
      have hOn : AnalyticOnNhd ℂ (fderiv ℂ (fun z => layerComplexJet Φ C rest z))
          ({p} : Set (ℂ × LayerBoundedPoint S)) := by
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact hderiv
      let evalCLM : ((ℂ × LayerBoundedPoint S) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ (layerDirection (C.layout (Pi.single j 1)))
      have hEval := evalCLM.comp_analyticOnNhd hOn
      change AnalyticAt ℂ (fun z => layerComplexJet Φ C (j :: rest) z) p
      have hEvalAt := hEval p (Set.mem_singleton p)
      have hEvalEq : (evalCLM ∘ fderiv ℂ (fun z => layerComplexJet Φ C rest z)) =
          (fun z => (fderiv ℂ (fun z => layerComplexJet Φ C rest z) z)
            (layerDirection (C.layout (Pi.single j 1)))) := by
        funext z
        simp [evalCLM]
      rw [hEvalEq] at hEvalAt
      exact hEvalAt

/-- The truncated charge sum is holomorphic in the clock and the bounded arguments away from the
clock zero, when its coefficients are holomorphic in the bounded arguments. -/
private theorem analyticAt_derivedChargeSum {S : LayerSpec} {U : Set (LayerBoundedPoint S)}
    (c : ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ) (hc : ∀ k l j, AnalyticOnNhd ℂ (c k l j) U)
    (K' J : ℕ) (q : ℂ) (w : LayerBoundedPoint S) (hq : q ≠ 0) (hw : w ∈ U) :
    AnalyticAt ℂ (fun x : ℂ × LayerBoundedPoint S => layerChargeSum c K' J x.1 x.2) (q, w) := by
  unfold layerChargeSum
  refine Finset.analyticAt_fun_sum _ fun k _ => ?_
  apply AnalyticAt.mul
  · exact (((analyticAt_const (v := -(k : ℂ))).mul analyticAt_fst).cexp)
  · refine Finset.analyticAt_fun_sum _ fun l _ => ?_
    apply AnalyticAt.mul
    · exact analyticAt_fst.pow l
    · refine Finset.analyticAt_fun_sum _ fun j _ => ?_
      exact ((hc k l j w hw).comp analyticAt_snd).mul ((analyticAt_fst.inv hq).pow j)

/-- Cauchy estimate for the Fréchet derivative of a holomorphic function on a complex normed space,
along a fixed vector, from a bound on a closed ball. -/
private theorem norm_fderiv_le_of_closedBall_analytic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {w : E} {δ M : ℝ} (hδ : 0 < δ)
    (hf : ∀ y ∈ closedBall w δ, AnalyticAt ℂ f y)
    (hM : ∀ y ∈ closedBall w δ, ‖f y‖ ≤ M) (v : E) :
    ‖fderiv ℂ f w v‖ ≤ M * ‖v‖ / δ := by
  by_cases hv : v = 0
  · rw [hv, ContinuousLinearMap.map_zero, norm_zero, norm_zero, mul_zero, zero_div]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let ρ : ℝ := δ / ‖v‖
    have hρ : 0 < ρ := div_pos hδ hvn
    let L : ℂ → E := fun ζ => w + ζ • v
    let g : ℂ → ℂ := fun ζ => f (L ζ)
    have hmaps : MapsTo L (closedBall (0 : ℂ) ρ) (closedBall w δ) := by
      intro ζ hζ
      have hζn : ‖ζ‖ ≤ ρ := by simp [mem_closedBall, dist_eq_norm] at hζ; exact hζ
      rw [mem_closedBall, dist_eq_norm, show L ζ - w = ζ • v by simp [L], norm_smul]
      exact (mul_le_mul_of_nonneg_right hζn (norm_nonneg _)).trans_eq
        (by simp [ρ]; exact div_mul_cancel₀ δ hvn.ne')
    have hLdiff : Differentiable ℂ L := by
      simpa [L, add_comm] using (differentiable_id.smul_const v).add_const w
    have hmapsU : MapsTo L (closure (ball (0 : ℂ) ρ)) (closedBall w δ) := by
      intro ζ hζ
      rw [closure_ball _ hρ.ne'] at hζ
      exact hmaps hζ
    have hcomp : DifferentiableOn ℂ (f ∘ L) (closure (ball (0 : ℂ) ρ)) := by
      intro ζ hζ
      exact ((hf (L ζ) (hmapsU hζ)).differentiableAt.comp ζ (hLdiff ζ)).differentiableWithinAt
    have hd : DiffContOnCl ℂ g (ball (0 : ℂ) ρ) := by
      change DiffContOnCl ℂ (f ∘ L) (ball (0 : ℂ) ρ)
      exact hcomp.diffContOnCl
    have hsphere : ∀ ζ ∈ sphere (0 : ℂ) ρ, ‖g ζ‖ ≤ M := by
      intro ζ hζ
      exact hM (L ζ) (hmaps (sphere_subset_closedBall hζ))
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd hsphere
    have hwU : w ∈ closedBall w δ := mem_closedBall_self hδ.le
    have hderiv : deriv g 0 = fderiv ℂ f w v :=
      deriv_line_eq_fderiv ((hf w hwU).differentiableAt)
    calc
      ‖fderiv ℂ f w v‖ = ‖deriv g 0‖ := by rw [hderiv]
      _ ≤ M / ρ := hcauchy
      _ = M * ‖v‖ / δ := by
        simp only [ρ]
        field_simp

/-- A clock shift by at most `1/2` keeps a point of a sector inside a sector with a smaller
threshold and a smaller nonnegative slope. -/
private theorem clockSector_shift {T T' s s' : ℝ} {q Δ : ℂ} (hq : q ∈ clockSector T s)
    (hT : T' + 1 ≤ T) (hs : s' + 1 ≤ s) (hs0 : 0 ≤ s') (hsT : s' ≤ T) (hT4 : 4 ≤ T)
    (hΔ : ‖Δ‖ ≤ 1 / 2) : q + Δ ∈ clockSector T' s' := by
  obtain ⟨hqT, hqs⟩ := hq
  have hre : |Δ.re| ≤ 1 / 2 := (Complex.abs_re_le_norm Δ).trans hΔ
  have hreΔ : q.re - 1 / 2 ≤ (q + Δ).re := by
    simp only [Complex.add_re]; linarith [(abs_le.mp hre).1]
  have hxT : T < ‖q‖ := lt_of_lt_of_le hqT (Complex.re_le_norm q)
  set x := ‖q‖ with hxdef
  have hx4 : 4 ≤ x := by linarith
  have hexp1 : Real.exp 1 ≤ 4 := by
    have h1 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h3 : Real.exp (1 / 2) ≤ 2 := by
      nlinarith [Real.exp_pos (1 / 2), Real.exp_pos (-(1 / 2 : ℝ))]
    have h4 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    rw [h4]
    nlinarith [Real.exp_pos (1 / 2)]
  have hL1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) (hexp1.trans hx4)
    rw [Real.log_exp] at h
    exact h
  have hy_pos : 0 < ‖q + Δ‖ := by
    have : (1 : ℝ) ≤ ‖q + Δ‖ := by
      have h1 : ‖q + Δ‖ ≥ ‖q‖ - ‖Δ‖ := by
        have := norm_sub_norm_le q (-Δ); simpa [sub_eq_add_neg] using this
      linarith
    linarith
  have hy_le : ‖q + Δ‖ ≤ x + 1 / 2 := by
    have := norm_add_le q Δ
    linarith
  have hlog_le : Real.log ‖q + Δ‖ ≤ Real.log x + 1 / (2 * x) := by
    have h1 : Real.log ‖q + Δ‖ ≤ Real.log (x + 1 / 2) :=
      Real.log_le_log hy_pos hy_le
    have h2 : Real.log (x + 1 / 2) = Real.log x + Real.log ((x + 1 / 2) / x) := by
      rw [Real.log_div (by linarith) (by linarith)]; ring
    have h3 : Real.log ((x + 1 / 2) / x) ≤ (x + 1 / 2) / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have h4 : (x + 1 / 2) / x - 1 = 1 / (2 * x) := by
      field_simp; ring
    linarith
  have hs'part : s' * (1 / (2 * x)) ≤ 1 / 2 := by
    have h : s' / (2 * x) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc s' * (1 / (2 * x)) = s' / (2 * x) := by ring
      _ ≤ 1 / 2 := h
  have hsl : s' * Real.log ‖q + Δ‖ ≤ s' * Real.log x + 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hlog_le hs0
    nlinarith
  have hsL : (s' + 1) * Real.log x ≤ s * Real.log x :=
    mul_le_mul_of_nonneg_right hs (by linarith)
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re] at *; linarith
  · nlinarith

/-- Two proportions cover every admissible clock/charge pair of a shifted disk: the charge `J`
lies in the window of `2 p / 3` or of `11 p / 10` at the shifted clock `y`. -/
private theorem window_cover {p x y J : ℝ} (hp : 0 < p) (hx : 10 ≤ x)
    (hxy : x - 1 / 2 ≤ y) (hyx : y ≤ x + 1 / 2) (hJ1 : p * x / 2 ≤ J) (hJ2 : J ≤ p * x) :
    (p * (2 / 3)) * y / 2 ≤ J ∧ J ≤ (p * (2 / 3)) * y ∨
      (p * (11 / 10)) * y / 2 ≤ J ∧ J ≤ (p * (11 / 10)) * y := by
  have hy1 : 19 / 20 * x ≤ y := by linarith
  have hy2 : y ≤ 21 / 20 * x := by linarith
  have hpy : 0 ≤ p * y := by nlinarith
  have hlow : p * y / 3 ≤ J := by nlinarith
  have hup : J ≤ 11 / 10 * (p * y) := by nlinarith
  by_cases h : J ≤ (p * (2 / 3)) * y
  · left; constructor <;> nlinarith
  · right; have h' : (p * (2 / 3)) * y < J := lt_of_not_ge h
    constructor <;> nlinarith

/-! ### Derivative of the truncated charge sum along a line -/

/-- Telescoping of the boundary terms of the inverse-clock index. -/
private theorem derivedTelescope (a : ℕ → ℂ) (Q I V L : ℂ) (J' : ℕ) :
    ∑ j ∈ Finset.range (J' + 1), (L * Q * I * V * a j * I ^ j - (j : ℂ) * V * Q * a j * I ^ (j + 1) -
        Q * I ^ j * V * (if j = 0 then 0 else (L - ((j - 1 : ℕ) : ℂ)) * a (j - 1))) =
      V * (L - (J' : ℂ)) * a J' * Q * I ^ (J' + 1) := by
  induction J' with
  | zero => simp; ring
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      push_cast
      ring

/-- Derivative of one term of the truncated charge sum along a line. -/
private theorem hasDerivAt_chargeTerm {S : LayerSpec} (c : LayerBoundedPoint S → ℂ)
    {w : LayerBoundedPoint S} (hc : DifferentiableAt ℂ c w) (dir : LayerBoundedPoint S)
    (q v : ℂ) (hq : q ≠ 0) (k l j : ℕ) :
    HasDerivAt (fun t : ℂ => Complex.exp (-(k : ℂ) * (q + t * v)) *
        ((q + t * v) ^ l * (c (w + t • dir) * (q + t * v)⁻¹ ^ j)))
      ((-(k : ℂ) * v) * Complex.exp (-(k : ℂ) * q) * (q ^ l * (c w * q⁻¹ ^ j)) +
        Complex.exp (-(k : ℂ) * q) * (((l : ℂ) * q ^ l * q⁻¹ * v) * (c w * q⁻¹ ^ j) +
          q ^ l * (fderiv ℂ c w dir * q⁻¹ ^ j) +
          q ^ l * (c w * (-(j : ℂ) * v * q⁻¹ ^ (j + 1))))) 0 := by
  have hL : HasDerivAt (fun t : ℂ => q + t * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v).const_add q
  have hE : HasDerivAt (fun t : ℂ => Complex.exp (-(k : ℂ) * (q + t * v)))
      (Complex.exp (-(k : ℂ) * q) * (-(k : ℂ) * v)) 0 := by
    have h1 := ((hL.const_mul (-(k : ℂ))).cexp)
    simpa using h1
  have hQ : HasDerivAt (fun t : ℂ => (q + t * v) ^ l)
      ((l : ℂ) * q ^ l * q⁻¹ * v) 0 := by
    have h1 := hL.pow l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
    · have hq' : q ^ (l - 1) = q ^ l * q⁻¹ := by
        obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [pow_succ]; field_simp
      convert h1 using 1
      simp only [zero_mul, add_zero]
      rw [hq']; ring
  have hI : HasDerivAt (fun t : ℂ => (q + t * v)⁻¹) (-(v * q⁻¹ ^ 2)) 0 := by
    have h1 := hL.inv (by simpa using hq)
    convert h1 using 1
    simp only [zero_mul, add_zero]
    field_simp
  have hIj : HasDerivAt (fun t : ℂ => (q + t * v)⁻¹ ^ j)
      ((j : ℂ) * q⁻¹ ^ (j - 1) * (-(v * q⁻¹ ^ 2))) 0 := by
    have h1 := hI.pow j
    convert h1 using 1
    simp
  have hW : HasDerivAt (fun t : ℂ => w + t • dir) dir 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const dir).const_add w
  have hc' : HasFDerivAt c (fderiv ℂ c w) (w + (0 : ℂ) • dir) := by
    simpa using hc.hasFDerivAt
  have hCc : HasDerivAt (fun t : ℂ => c (w + t • dir)) (fderiv ℂ c w dir) 0 :=
    hc'.comp_hasDerivAt (0 : ℂ) hW
  have hprod := hE.mul (hQ.mul (hCc.mul hIj))
  refine hprod.congr_deriv ?_
  simp only [Pi.mul_apply, zero_mul, add_zero, zero_add, mul_zero, zero_div, Nat.cast_zero,
    zero_smul, zero_add]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Nat.cast_zero, zero_mul, zero_add, mul_zero, add_zero]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- Derivative of the truncated charge sum along a line: the derivative of the truncation at
`J' + 1` is the truncation of the derived coefficients plus a boundary term at the top index. -/
private theorem layerChargeSum_line_deriv {S : LayerSpec}
    (c : ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ) {w : LayerBoundedPoint S}
    (hc : ∀ k l j, DifferentiableAt ℂ (c k l j) w) (K' J' : ℕ) (q v : ℂ) (hq : q ≠ 0)
    (dir : LayerBoundedPoint S) :
    deriv (fun t : ℂ => layerChargeSum c K' (J' + 1) (q + t * v) (w + t • dir)) 0 =
      layerChargeSum (fun k l j x => v * (-(k : ℂ) * c k l j x +
          if j = 0 then 0 else ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) x) +
          fderiv ℂ (c k l j) x dir) K' (J' + 1) q w +
        v * ∑ k ∈ Finset.range (K' + 1), Complex.exp (-(k : ℂ) * q) *
          ∑ l ∈ Finset.range (k + 1), q ^ l * (((l : ℂ) - (J' : ℂ)) * c k l J' w * q⁻¹ ^ (J' + 1)) := by
  have hfun : (fun t : ℂ => layerChargeSum c K' (J' + 1) (q + t * v) (w + t • dir)) =
      fun t : ℂ => ∑ k ∈ Finset.range (K' + 1), ∑ l ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.range (J' + 1), Complex.exp (-(k : ℂ) * (q + t * v)) *
          ((q + t * v) ^ l * (c k l j (w + t • dir) * (q + t * v)⁻¹ ^ j)) := by
    funext t
    unfold layerChargeSum
    simp only [Finset.mul_sum]
  have hD : HasDerivAt (fun t : ℂ => ∑ k ∈ Finset.range (K' + 1), ∑ l ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.range (J' + 1), Complex.exp (-(k : ℂ) * (q + t * v)) *
          ((q + t * v) ^ l * (c k l j (w + t • dir) * (q + t * v)⁻¹ ^ j)))
      (∑ k ∈ Finset.range (K' + 1), ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (J' + 1),
        ((-(k : ℂ) * v) * Complex.exp (-(k : ℂ) * q) * (q ^ l * (c k l j w * q⁻¹ ^ j)) +
          Complex.exp (-(k : ℂ) * q) * (((l : ℂ) * q ^ l * q⁻¹ * v) * (c k l j w * q⁻¹ ^ j) +
            q ^ l * (fderiv ℂ (c k l j) w dir * q⁻¹ ^ j) +
            q ^ l * (c k l j w * (-(j : ℂ) * v * q⁻¹ ^ (j + 1)))))) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    apply HasDerivAt.fun_sum
    intro l _
    apply HasDerivAt.fun_sum
    intro j _
    exact hasDerivAt_chargeTerm (c k l j) (hc k l j) dir q v hq k l j
  rw [hfun, hD.deriv]
  -- per `(k, l)` identity: the derivative terms equal the derived terms plus the boundary.
  have hkl : ∀ k l : ℕ,
      ∑ j ∈ Finset.range (J' + 1), ((-(k : ℂ) * v) * Complex.exp (-(k : ℂ) * q) *
          (q ^ l * (c k l j w * q⁻¹ ^ j)) +
        Complex.exp (-(k : ℂ) * q) * (((l : ℂ) * q ^ l * q⁻¹ * v) * (c k l j w * q⁻¹ ^ j) +
          q ^ l * (fderiv ℂ (c k l j) w dir * q⁻¹ ^ j) +
          q ^ l * (c k l j w * (-(j : ℂ) * v * q⁻¹ ^ (j + 1))))) =
      Complex.exp (-(k : ℂ) * q) * (q ^ l * ∑ j ∈ Finset.range (J' + 1),
          (v * (-(k : ℂ) * c k l j w + if j = 0 then 0 else
            ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) w) + fderiv ℂ (c k l j) w dir) *
            q⁻¹ ^ j) +
        v * (Complex.exp (-(k : ℂ) * q) * (q ^ l * (((l : ℂ) - (J' : ℂ)) * c k l J' w *
          q⁻¹ ^ (J' + 1)))) := by
    intro k l
    have ht := derivedTelescope (fun j => c k l j w) (q ^ l) q⁻¹ v (l : ℂ) J'
    have hsum : ∑ j ∈ Finset.range (J' + 1), ((-(k : ℂ) * v) * Complex.exp (-(k : ℂ) * q) *
          (q ^ l * (c k l j w * q⁻¹ ^ j)) +
        Complex.exp (-(k : ℂ) * q) * (((l : ℂ) * q ^ l * q⁻¹ * v) * (c k l j w * q⁻¹ ^ j) +
          q ^ l * (fderiv ℂ (c k l j) w dir * q⁻¹ ^ j) +
          q ^ l * (c k l j w * (-(j : ℂ) * v * q⁻¹ ^ (j + 1))))) =
        ∑ j ∈ Finset.range (J' + 1), (Complex.exp (-(k : ℂ) * q) * (q ^ l *
          ((v * (-(k : ℂ) * c k l j w + if j = 0 then 0 else
            ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) w) + fderiv ℂ (c k l j) w dir) *
            q⁻¹ ^ j)) + Complex.exp (-(k : ℂ) * q) *
          (((l : ℂ) * q ^ l * q⁻¹ * v * c k l j w * q⁻¹ ^ j - (j : ℂ) * v * q ^ l * c k l j w *
            q⁻¹ ^ (j + 1) - q ^ l * q⁻¹ ^ j * v * (if j = 0 then 0 else
              ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) w)))) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hsum, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    rw [ht]
    ring
  rw [Finset.mul_sum]
  unfold layerChargeSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_congr rfl (fun l _ => hkl k l)]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-! ### Size of the boundary term -/

/-- One term of the boundary sum: the layer exponential is at most one, the clock powers are
bounded by `(1 + |q|)^K'`, and the inverse-clock index `J' + 1` with the Gevrey bound gives
`(K' + 1) (1/2)^(J' + 1)` once `G p ≤ 1/4` and `J' + 1 ≤ p |q|`. -/
private theorem derivedBoundaryTerm_le {S : LayerSpec} (c : ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ)
    (w : LayerBoundedPoint S) (K' J' k l : ℕ) (G p : ℝ) (hG : 0 ≤ G) (hp : 0 ≤ p)
    (hGp : G * p ≤ 1 / 4) (hk : k ≤ K') (hl : l ≤ k)
    (hbd : ‖c k l J' w‖ ≤ G ^ (J' + 1) * (J'.factorial : ℝ))
    (q : ℂ) (hq : 1 ≤ ‖q‖) (hre : 0 ≤ q.re) (hJ2 : ((J' : ℝ) + 1) ≤ p * ‖q‖) :
    ‖Complex.exp (-(k : ℂ) * q) * (q ^ l * (((l : ℂ) - (J' : ℂ)) * c k l J' w * q⁻¹ ^ (J' + 1)))‖ ≤
      (1 + ‖q‖) ^ K' * ((K' : ℝ) + 1) * (1 / 2) ^ (J' + 1) := by
  have hx0 : 0 < ‖q‖ := by linarith
  have hE : ‖Complex.exp (-(k : ℂ) * q)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hre' : (-(k : ℂ) * q).re = -((k : ℝ) * q.re) := by simp
    rw [hre']
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hre
    linarith
  have hQ : ‖q ^ l‖ ≤ (1 + ‖q‖) ^ K' := by
    rw [norm_pow]
    calc ‖q‖ ^ l ≤ (1 + ‖q‖) ^ l := pow_le_pow_left₀ (norm_nonneg _) (by linarith) l
      _ ≤ (1 + ‖q‖) ^ K' := pow_le_pow_right₀ (by linarith) (hl.trans hk)
  have hLJ : ‖((l : ℂ) - (J' : ℂ))‖ ≤ ((K' : ℝ) + 1) * ((J' : ℝ) + 1) := by
    calc ‖((l : ℂ) - (J' : ℂ))‖ ≤ ‖(l : ℂ)‖ + ‖(J' : ℂ)‖ := norm_sub_le _ _
      _ = (l : ℝ) + (J' : ℝ) := by rw [Complex.norm_natCast, Complex.norm_natCast]
      _ ≤ ((K' : ℝ) + 1) * ((J' : ℝ) + 1) := by
        have hl' : (l : ℝ) ≤ K' := by exact_mod_cast hl.trans hk
        have hJ0 : (0 : ℝ) ≤ J' := Nat.cast_nonneg J'
        have hK0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg K'
        nlinarith
  -- `(J' + 1) (J')! ≤ (J' + 1) ^ (J' + 1)`
  have hfac : ((J' : ℝ) + 1) * (J'.factorial : ℝ) ≤ ((J' : ℝ) + 1) ^ (J' + 1) := by
    have h1 : J'.factorial ≤ J' ^ J' := Nat.factorial_le_pow J'
    have h2 : (J' : ℝ) ^ J' ≤ ((J' : ℝ) + 1) ^ J' :=
      pow_le_pow_left₀ (Nat.cast_nonneg J') (by linarith) J'
    have h3 : (J'.factorial : ℝ) ≤ ((J' : ℝ)) ^ J' := by exact_mod_cast h1
    calc ((J' : ℝ) + 1) * (J'.factorial : ℝ) ≤ ((J' : ℝ) + 1) * ((J' : ℝ) + 1) ^ J' :=
          mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)
      _ = ((J' : ℝ) + 1) ^ (J' + 1) := by ring
  -- the Gevrey factor against `|q|^(-(J'+1))` is at most `(G p)^(J'+1)`
  have hgev : ((J' : ℝ) + 1) * (G ^ (J' + 1) * (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1) ≤
      (1 / 4 : ℝ) ^ (J' + 1) := by
    have hJx : ((J' : ℝ) + 1) / ‖q‖ ≤ p := by
      rw [div_le_iff₀ hx0]; linarith
    have hkey : G ^ (J' + 1) * (((J' : ℝ) + 1) ^ (J' + 1)) * (‖q‖⁻¹) ^ (J' + 1) ≤
        (1 / 4 : ℝ) ^ (J' + 1) := by
      have hEq : G ^ (J' + 1) * (((J' : ℝ) + 1) ^ (J' + 1)) * (‖q‖⁻¹) ^ (J' + 1) =
          (G * (((J' : ℝ) + 1) / ‖q‖)) ^ (J' + 1) := by
        rw [div_eq_mul_inv, mul_pow, mul_pow]
        ring
      rw [hEq]
      apply pow_le_pow_left₀ (by positivity)
      have : G * (((J' : ℝ) + 1) / ‖q‖) ≤ G * p := mul_le_mul_of_nonneg_left hJx hG
      linarith
    have hstep : ((J' : ℝ) + 1) * (G ^ (J' + 1) * (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1) ≤
        G ^ (J' + 1) * (((J' : ℝ) + 1) ^ (J' + 1)) * (‖q‖⁻¹) ^ (J' + 1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have := mul_le_mul_of_nonneg_left hfac (pow_nonneg hG (J' + 1))
      nlinarith
    exact hstep.trans hkey
  have hpow14 : (1 / 4 : ℝ) ^ (J' + 1) ≤ (1 / 2) ^ (J' + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hD : ‖q⁻¹ ^ (J' + 1)‖ = (‖q‖⁻¹) ^ (J' + 1) := by rw [norm_pow, norm_inv]
  calc ‖Complex.exp (-(k : ℂ) * q) * (q ^ l * (((l : ℂ) - (J' : ℂ)) * c k l J' w * q⁻¹ ^ (J' + 1)))‖
      = ‖Complex.exp (-(k : ℂ) * q)‖ * (‖q ^ l‖ * (‖((l : ℂ) - (J' : ℂ))‖ * ‖c k l J' w‖ *
          ‖q⁻¹ ^ (J' + 1)‖)) := by simp only [norm_mul]
    _ ≤ 1 * ((1 + ‖q‖) ^ K' * (((K' : ℝ) + 1) * ((J' : ℝ) + 1) * (G ^ (J' + 1) *
          (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1))) := by
        rw [hD]
        refine mul_le_mul hE ?_ (by positivity) zero_le_one
        refine mul_le_mul hQ ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hLJ hbd (norm_nonneg _) (by positivity))
          (by positivity)
    _ = (1 + ‖q‖) ^ K' * (((K' : ℝ) + 1) * (((J' : ℝ) + 1) * (G ^ (J' + 1) *
          (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1))) := by ring
    _ ≤ (1 + ‖q‖) ^ K' * (((K' : ℝ) + 1) * (1 / 2) ^ (J' + 1)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        exact hgev.trans hpow14
    _ = (1 + ‖q‖) ^ K' * ((K' : ℝ) + 1) * (1 / 2) ^ (J' + 1) := by ring

/-- The boundary sum: at most `(K' + 1)^3 (1 + |q|)^K' (1/2)^(J' + 1)`. -/
private theorem derivedBoundary_le {S : LayerSpec} (c : ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ)
    (w : LayerBoundedPoint S) (K' J' : ℕ) (G p : ℝ) (hG : 0 ≤ G) (hp : 0 ≤ p)
    (hGp : G * p ≤ 1 / 4)
    (hbd : ∀ k ≤ K', ∀ l, ‖c k l J' w‖ ≤ G ^ (J' + 1) * (J'.factorial : ℝ))
    (q : ℂ) (hq : 1 ≤ ‖q‖) (hre : 0 ≤ q.re) (hJ2 : ((J' : ℝ) + 1) ≤ p * ‖q‖) :
    ‖∑ k ∈ Finset.range (K' + 1), Complex.exp (-(k : ℂ) * q) *
        ∑ l ∈ Finset.range (k + 1), q ^ l * (((l : ℂ) - (J' : ℂ)) * c k l J' w * q⁻¹ ^ (J' + 1))‖ ≤
      ((K' : ℝ) + 1) ^ 3 * (1 + ‖q‖) ^ K' * (1 / 2) ^ (J' + 1) := by
  have hterm : ∀ k ∈ Finset.range (K' + 1), ∀ l ∈ Finset.range (k + 1),
      ‖Complex.exp (-(k : ℂ) * q) * (q ^ l * (((l : ℂ) - (J' : ℂ)) * c k l J' w * q⁻¹ ^ (J' + 1)))‖ ≤
        (1 + ‖q‖) ^ K' * ((K' : ℝ) + 1) * (1 / 2) ^ (J' + 1) := by
    intro k hk l hl
    rw [Finset.mem_range] at hk hl
    exact derivedBoundaryTerm_le c w K' J' k l G p hG hp hGp (by omega) (by omega)
      (hbd k (by omega) l) q hq hre hJ2
  have hM0 : 0 ≤ (1 + ‖q‖) ^ K' * ((K' : ℝ) + 1) * (1 / 2) ^ (J' + 1) := by positivity
  calc ‖∑ k ∈ Finset.range (K' + 1), Complex.exp (-(k : ℂ) * q) *
        ∑ l ∈ Finset.range (k + 1), q ^ l * (((l : ℂ) - (J' : ℂ)) * c k l J' w * q⁻¹ ^ (J' + 1))‖
      = ‖∑ k ∈ Finset.range (K' + 1), ∑ l ∈ Finset.range (k + 1),
          Complex.exp (-(k : ℂ) * q) * (q ^ l * (((l : ℂ) - (J' : ℂ)) * c k l J' w *
            q⁻¹ ^ (J' + 1)))‖ := by
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (K' + 1), ‖∑ l ∈ Finset.range (k + 1),
          Complex.exp (-(k : ℂ) * q) * (q ^ l * (((l : ℂ) - (J' : ℂ)) * c k l J' w *
            q⁻¹ ^ (J' + 1)))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (K' + 1), ∑ l ∈ Finset.range (k + 1),
          (1 + ‖q‖) ^ K' * ((K' : ℝ) + 1) * (1 / 2) ^ (J' + 1) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l hl => hterm k hk l hl))
    _ ≤ ((K' : ℝ) + 1) ^ 3 * (1 + ‖q‖) ^ K' * (1 / 2) ^ (J' + 1) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hk : ∀ k ∈ Finset.range (K' + 1),
            ((k + 1 : ℕ) : ℝ) * ((1 + ‖q‖) ^ K' * ((K' : ℝ) + 1) * (1 / 2) ^ (J' + 1)) ≤
              ((K' : ℝ) + 1) * ((1 + ‖q‖) ^ K' * ((K' : ℝ) + 1) * (1 / 2) ^ (J' + 1)) := by
          intro k hk
          rw [Finset.mem_range] at hk
          apply mul_le_mul_of_nonneg_right _ hM0
          have : ((k + 1 : ℕ) : ℝ) ≤ (K' : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 ≤ K' + 1)
          exact this
        calc ∑ k ∈ Finset.range (K' + 1), ((k + 1 : ℕ) : ℝ) *
              ((1 + ‖q‖) ^ K' * ((K' : ℝ) + 1) * (1 / 2) ^ (J' + 1))
            ≤ ∑ k ∈ Finset.range (K' + 1), ((K' : ℝ) + 1) *
              ((1 + ‖q‖) ^ K' * ((K' : ℝ) + 1) * (1 / 2) ^ (J' + 1)) :=
              Finset.sum_le_sum hk
          _ = ((K' : ℝ) + 1) ^ 3 * (1 + ‖q‖) ^ K' * (1 / 2) ^ (J' + 1) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast
              ring

/-- Absorption of a polynomial factor into a half-rate exponential. -/
private theorem poly_mul_exp_le (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      (1 + x) ^ m * Real.exp (-(η * x)) ≤ C * Real.exp (-(η / 2 * x)) := by
  set s : ℝ := η / (2 * ((m : ℝ) + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hsη : s ≤ η / 2 := by
    rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨(m.factorial : ℝ) * (1 / s) ^ m * Real.exp s, by positivity, fun x hx => ?_⟩
  have hsx : 0 ≤ s * (1 + x) := by positivity
  have hfac := Real.pow_div_factorial_le_exp _ hsx m
  -- (1 + x)^m ≤ m! s^(-m) exp (s (1 + x))
  have hpow : (1 + x) ^ m ≤ (m.factorial : ℝ) * (1 / s) ^ m * Real.exp (s * (1 + x)) := by
    have h1 : (s * (1 + x)) ^ m = s ^ m * (1 + x) ^ m := mul_pow _ _ _
    have h2 : (1 + x) ^ m = (s * (1 + x)) ^ m * (1 / s) ^ m := by
      rw [h1, one_div, inv_pow]; field_simp
    rw [h2]
    have hm : (0 : ℝ) ≤ (1 / s) ^ m := by positivity
    calc (s * (1 + x)) ^ m * (1 / s) ^ m
        ≤ ((m.factorial : ℝ) * Real.exp (s * (1 + x))) * (1 / s) ^ m := by
          apply mul_le_mul_of_nonneg_right _ hm
          have hf0 : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
          have := (div_le_iff₀ hf0).mp hfac
          linarith
      _ = (m.factorial : ℝ) * (1 / s) ^ m * Real.exp (s * (1 + x)) := by ring
  have hexp : Real.exp (s * (1 + x)) * Real.exp (-(η * x)) = Real.exp s * Real.exp (-(η / 2 * x)) *
      Real.exp (s * x - η * x + η / 2 * x) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc (1 + x) ^ m * Real.exp (-(η * x))
      ≤ (m.factorial : ℝ) * (1 / s) ^ m * Real.exp (s * (1 + x)) * Real.exp (-(η * x)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (m.factorial : ℝ) * (1 / s) ^ m * (Real.exp (s * (1 + x)) * Real.exp (-(η * x))) := by ring
    _ = (m.factorial : ℝ) * (1 / s) ^ m * (Real.exp s * Real.exp (-(η / 2 * x)) *
          Real.exp (s * x - η * x + η / 2 * x)) := by rw [hexp]
    _ ≤ (m.factorial : ℝ) * (1 / s) ^ m * (Real.exp s * Real.exp (-(η / 2 * x)) * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          exact Real.exp_le_one_iff.mpr (by nlinarith)
    _ = (m.factorial : ℝ) * (1 / s) ^ m * Real.exp s * Real.exp (-(η / 2 * x)) := by ring

/-! ### Small lemmas for the induction on the word -/

/-- The derived charge coefficients are holomorphic on the doubled library box. -/
private theorem layerJetCoefficient_analytic {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    {a : ℕ} {K : ScalarKernel a} (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) :
    ∀ k l j, AnalyticOnNhd ℂ (layerJetCoefficient C word X.coefficient k l j)
      (layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  induction word with
  | nil => intro k l j; exact X.analytic k l j
  | cons i rest ih =>
      intro k l j
      exact analyticOnNhd_layerChargeDerivative (isOpen_layerBoundedBox S _ _ _) ih
        (C.layout (Pi.single i 1)) k l j

/-- Shifting a point of a box by at most half the margin keeps it in the half-shrunk box. -/
private theorem layerBoundedBox_shift {S : LayerSpec} {A I P μ : ℝ} {w w' : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (A - μ) (I - μ) (P - μ)) (hd : ‖w' - w‖ ≤ μ / 2) :
    w' ∈ layerBoundedBox S (A - μ / 2) (I - μ / 2) (P - μ / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hL := norm_layerLeft_sub_le w' w
  have hR := norm_layerRight_sub_le w' w
  have hT := norm_layerState_sub_le w' w
  have hP := norm_layerParameter_sub_le w' w
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : ‖w'.1‖ ≤ ‖w.1‖ + ‖w'.1 - w.1‖ := by
      calc ‖w'.1‖ = ‖w.1 + (w'.1 - w.1)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith
  · have e : ‖w'.2.1‖ ≤ ‖w.2.1‖ + ‖w'.2.1 - w.2.1‖ := by
      calc ‖w'.2.1‖ = ‖w.2.1 + (w'.2.1 - w.2.1)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith
  · have e : ‖w'.2.2.1 - (S.base.stateCenter : ℂ)‖ ≤
        ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖ + ‖w'.2.2.1 - w.2.2.1‖ := by
      calc ‖w'.2.2.1 - (S.base.stateCenter : ℂ)‖
          = ‖(w.2.2.1 - (S.base.stateCenter : ℂ)) + (w'.2.2.1 - w.2.2.1)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith
  · have e : ‖w'.2.2.2 - complexify S.base.parameterCenter‖ ≤
        ‖w.2.2.2 - complexify S.base.parameterCenter‖ + ‖w'.2.2.2 - w.2.2.2‖ := by
      calc ‖w'.2.2.2 - complexify S.base.parameterCenter‖
          = ‖(w.2.2.2 - complexify S.base.parameterCenter) + (w'.2.2.2 - w.2.2.2)‖ := by
            congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith

/-- Moving the clock threshold and slope to smaller values keeps a point of a sector in the
sector, once the modulus is at least one. -/
private theorem clockSector_mono {T T' s s' : ℝ} {q : ℂ} (hq : q ∈ clockSector T s)
    (hT : T' ≤ T) (hs : s' ≤ s) (hL : 0 ≤ Real.log ‖q‖) : q ∈ clockSector T' s' := by
  obtain ⟨h1, h2⟩ := hq
  exact ⟨lt_of_le_of_lt hT h1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs hL) h2⟩

/-- `(1/2)^n ≤ exp (-n/2)`. -/
private theorem half_pow_le_exp (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ Real.exp (-((n : ℝ) / 2)) := by
  have h : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  calc (1 / 2 : ℝ) ^ n ≤ (Real.exp (-(1 / 2))) ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = Real.exp (n * (-(1 / 2))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (-((n : ℝ) / 2)) := by ring_nf

/-- Real part of the clock: `‖exp (-q')‖ ≤ exp (1/2) ‖exp (-q)‖` when `|q' - q| ≤ 1/2`. -/
private theorem norm_exp_neg_shift_le {q q' : ℂ} (h : ‖q' - q‖ ≤ 1 / 2) :
    ‖Complex.exp (-q')‖ ≤ Real.exp (1 / 2) * ‖Complex.exp (-q)‖ := by
  rw [Complex.norm_exp, Complex.norm_exp]
  have hre : |q'.re - q.re| ≤ 1 / 2 := by
    have h0 := Complex.abs_re_le_norm (q' - q)
    rw [Complex.sub_re] at h0
    exact h0.trans h
  have : -q'.re ≤ -q.re + 1 / 2 := by linarith [(abs_le.mp hre).1]
  calc Real.exp (-q'.re) ≤ Real.exp (-q.re + 1 / 2) := Real.exp_le_exp.mpr this
    _ = Real.exp (1 / 2) * Real.exp (-q.re) := by rw [Real.exp_add]; ring

/-- The numeric majorant: a bound with constants `c ≤ c₀`, `(3/2)^e` for the shifted clock and
`exp(δ/2)` for the decay gives the common majorant. -/
private theorem majorant_combine {c c₀ F₁ F₂ X Y : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c₀)
    (hF₁ : 0 ≤ F₁) (hF₂ : 0 ≤ F₂) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    c * (F₁ * X + F₂ * Y) ≤ c₀ * ((F₁ + F₂) * (X + Y)) := by
  have h1 : c * (F₁ * X + F₂ * Y) ≤ c₀ * (F₁ * X + F₂ * Y) :=
    mul_le_mul_of_nonneg_right hcc (by positivity)
  have h2 : F₁ * X + F₂ * Y ≤ (F₁ + F₂) * (X + Y) := by nlinarith
  have h3 : c₀ * (F₁ * X + F₂ * Y) ≤ c₀ * ((F₁ + F₂) * (X + Y)) := by
    apply mul_le_mul_of_nonneg_left h2
    linarith
  linarith

/-- One piece of the majorant: the remainder bound of a shifted point is at most a fixed
combination of `(1 + |q|)^e |q'|...` and the exponential at the decay `dd`. -/
private theorem ball_piece {c' e δ' dd Dm x y E' E0 : ℝ} {m : ℕ} (hx : 10 ≤ x)
    (hy1 : x - 1 / 2 ≤ y) (hy2 : y ≤ x + 1 / 2) (hc : 0 ≤ c') (hce : c' ≤ e)
    (hδ : 0 ≤ δ') (hdd : dd ≤ δ') (hdm : δ' ≤ Dm) (hE0 : 0 ≤ E0)
    (hE : E' ≤ Real.exp (1 / 2) * E0) (hE' : 0 ≤ E') :
    (1 + y) ^ c' * E' ^ m + Real.exp (-(δ' * y)) ≤
      ((3 / 2 : ℝ) ^ e * (Real.exp (1 / 2)) ^ m) * ((1 + x) ^ e * E0 ^ m) +
        Real.exp (Dm / 2) * Real.exp (-(dd * x)) := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ 1 + y := by linarith
  have hle : 1 + y ≤ (3 / 2) * (1 + x) := by linarith
  have h1 : (1 + y) ^ c' ≤ (3 / 2 : ℝ) ^ e * (1 + x) ^ e := by
    calc (1 + y) ^ c' ≤ ((3 / 2 : ℝ) * (1 + x)) ^ c' := Real.rpow_le_rpow hy0 hle hc
      _ = (3 / 2 : ℝ) ^ c' * (1 + x) ^ c' := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ (3 / 2 : ℝ) ^ e * (1 + x) ^ e :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hce)
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hce) (by positivity) (by positivity)
  have h2 : E' ^ m ≤ (Real.exp (1 / 2)) ^ m * E0 ^ m := by
    calc E' ^ m ≤ (Real.exp (1 / 2) * E0) ^ m := pow_le_pow_left₀ hE' hE m
      _ = (Real.exp (1 / 2)) ^ m * E0 ^ m := mul_pow _ _ _
  have hA : (1 + y) ^ c' * E' ^ m ≤ ((3 / 2 : ℝ) ^ e * (Real.exp (1 / 2)) ^ m) *
      ((1 + x) ^ e * E0 ^ m) := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    calc (1 + y) ^ c' * E' ^ m ≤ ((3 / 2 : ℝ) ^ e * (1 + x) ^ e) *
          ((Real.exp (1 / 2)) ^ m * E0 ^ m) := this
      _ = _ := by ring
  have hB : Real.exp (-(δ' * y)) ≤ Real.exp (Dm / 2) * Real.exp (-(dd * x)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hy1 hδ, mul_le_mul_of_nonneg_right hdd hx0]
  linarith

set_option maxHeartbeats 2000000 in
/-- Inductive step: a word with first letter `j` is controlled by the induction hypothesis for
the rest of the word, on the box shrunk by `μ / 2`, through Cauchy's estimate on a closed ball
and the boundary term of the inverse-clock truncation. -/
private theorem derivedRemainder_step {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    {a : ℕ} {K : ScalarKernel a} (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (κ : ℕ) (j : Fin a) (rest : List (Fin a)) (μ : ℝ) (hμ : 0 < μ)
    (p₁ G : ℝ) (hp₁ : 0 < p₁) (hG : 0 < G)
    (hGev : ∀ k ≤ κ, ∀ l j' (w : LayerBoundedPoint S),
      w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius →
        ‖layerJetCoefficient C rest X.coefficient k l j' w‖ ≤ G ^ (j' + 1) * (j'.factorial : ℝ))
    (hIH : ∀ p : ℝ, 0 < p → p ≤ p₁ → ∃ T s δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ q ∈ clockSector T s, ∀ w ∈ layerBoundedBox S (B.amplitude - μ / 2) (B.inputRadius - μ / 2)
        (B.parameterRadius - μ / 2), ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖layerComplexJet Φ C rest (q, w) -
            layerChargeSum (layerJetCoefficient C rest X.coefficient) κ J q w‖ ≤
          c * ((1 + ‖q‖) ^ c * ‖Complex.exp (-q)‖ ^ (κ + 1) + Real.exp (-(δ * ‖q‖))))
    (p : ℝ) (hp : 0 < p) (hpA : p ≤ 10 * p₁ / 11) (hGp : G * p ≤ 1 / 4) :
    ∃ T s δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ q ∈ clockSector T s,
      ∀ w ∈ layerBoundedBox S (B.amplitude - μ) (B.inputRadius - μ) (B.parameterRadius - μ),
      ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖layerComplexJet Φ C (j :: rest) (q, w) -
            layerChargeSum (layerJetCoefficient C (j :: rest) X.coefficient) κ J q w‖ ≤
          c * ((1 + ‖q‖) ^ c * ‖Complex.exp (-q)‖ ^ (κ + 1) + Real.exp (-(δ * ‖q‖))) := by
  -- constants of the two windows of the induction hypothesis
  obtain ⟨Th, sh, δh, ch, hδh, hch, hH⟩ := hIH (11 * p / 10) (by positivity) (by linarith)
  obtain ⟨Tl, sl, δl, cl, hδl, hcl, hL⟩ := hIH (2 * p / 3) (by positivity) (by linarith)
  obtain ⟨Tout, hTout⟩ : ∃ T : ℝ, T = 10 + |Th| + |Tl| + |Φ.sectorThreshold| + |sh| + |sl| :=
    ⟨_, rfl⟩
  obtain ⟨sout, hsout⟩ : ∃ s : ℝ, s = 1 + |sh| + |sl| + |Φ.sectorSlope| := ⟨_, rfl⟩
  have hT10 : 10 ≤ Tout := by
    rw [hTout]; linarith [abs_nonneg Th, abs_nonneg Tl, abs_nonneg Φ.sectorThreshold,
      abs_nonneg sh, abs_nonneg sl]
  have hThT : Th + 1 ≤ Tout := by
    rw [hTout]; linarith [le_abs_self Th, abs_nonneg Tl, abs_nonneg Φ.sectorThreshold,
      abs_nonneg sh, abs_nonneg sl]
  have hTlT : Tl + 1 ≤ Tout := by
    rw [hTout]; linarith [le_abs_self Tl, abs_nonneg Th, abs_nonneg Φ.sectorThreshold,
      abs_nonneg sh, abs_nonneg sl]
  have hΦT : Φ.sectorThreshold ≤ Tout := by
    rw [hTout]; linarith [le_abs_self Φ.sectorThreshold, abs_nonneg Th, abs_nonneg Tl,
      abs_nonneg sh, abs_nonneg sl]
  have hshT : max sh 0 ≤ Tout := by
    have := max_le (le_abs_self sh) (abs_nonneg sh)
    rw [hTout]; linarith [abs_nonneg Th, abs_nonneg Tl, abs_nonneg Φ.sectorThreshold, abs_nonneg sl]
  have hslT : max sl 0 ≤ Tout := by
    have := max_le (le_abs_self sl) (abs_nonneg sl)
    rw [hTout]; linarith [abs_nonneg Th, abs_nonneg Tl, abs_nonneg Φ.sectorThreshold, abs_nonneg sh]
  have hsh1 : max sh 0 + 1 ≤ sout := by
    have := max_le (le_abs_self sh) (abs_nonneg sh)
    rw [hsout]; linarith [abs_nonneg sl, abs_nonneg Φ.sectorSlope]
  have hsl1 : max sl 0 + 1 ≤ sout := by
    have := max_le (le_abs_self sl) (abs_nonneg sl)
    rw [hsout]; linarith [abs_nonneg sh, abs_nonneg Φ.sectorSlope]
  have hΦs : Φ.sectorSlope ≤ sout := by
    rw [hsout]; linarith [le_abs_self Φ.sectorSlope, abs_nonneg sh, abs_nonneg sl]
  -- the constants of the majorant
  obtain ⟨δE, hδE⟩ : ∃ δE : ℝ, δE = min (1 / 2) (μ / 2) := ⟨_, rfl⟩
  have hδE0 : 0 < δE := by rw [hδE]; exact lt_min (by norm_num) (by linarith)
  have hδEle : δE ≤ 1 / 2 := by rw [hδE]; exact min_le_left _ _
  have hδEμ : δE ≤ μ / 2 := by rw [hδE]; exact min_le_right _ _
  obtain ⟨dd, hdd⟩ : ∃ d : ℝ, d = min (min δh δl) (p / 8) := ⟨_, rfl⟩
  have hdd0 : 0 < dd := by rw [hdd]; exact lt_min (lt_min hδh hδl) (by positivity)
  have hddh : dd ≤ δh := by rw [hdd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hddl : dd ≤ δl := by rw [hdd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hddp : dd ≤ p / 8 := by rw [hdd]; exact min_le_right _ _
  obtain ⟨Dm, hDm⟩ : ∃ d : ℝ, d = max δh δl := ⟨_, rfl⟩
  have hδhDm : δh ≤ Dm := by rw [hDm]; exact le_max_left _ _
  have hδlDm : δl ≤ Dm := by rw [hDm]; exact le_max_right _ _
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = max ch cl := ⟨_, rfl⟩
  have hce : ch ≤ e := by rw [he]; exact le_max_left _ _
  have hcle : cl ≤ e := by rw [he]; exact le_max_right _ _
  obtain ⟨F1, hF1⟩ : ∃ F : ℝ, F = (3 / 2 : ℝ) ^ e * (Real.exp (1 / 2)) ^ (κ + 1) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F : ℝ, F = Real.exp (Dm / 2) := ⟨_, rfl⟩
  have hF1_0 : 0 ≤ F1 := by rw [hF1]; positivity
  have hF2_0 : 0 ≤ F2 := by rw [hF2]; positivity
  -- the polynomial absorption of the boundary term
  obtain ⟨Cab, hCab0, hCab⟩ := poly_mul_exp_le κ (η := p / 4) (by positivity)
  -- the vector of the layer direction
  set v := C.layout (Pi.single j (1 : ℝ)) with hv
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (ch + cl) * (F1 + F2) * ‖layerDirection v‖ / δE := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ‖(v.1 : ℂ)‖ * ((κ : ℝ) + 1) ^ 3 * Cab := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  obtain ⟨cout, hcout⟩ : ∃ c : ℝ, c = max (α + β) (max ch cl) := ⟨_, rfl⟩
  have hcout0 : 0 < cout := by rw [hcout]; exact lt_of_lt_of_le hch (le_max_of_le_right (le_max_left _ _))
  have hcoutA : α + β ≤ cout := by rw [hcout]; exact le_max_left _ _
  have hcoutE : e ≤ cout := by rw [hcout, he]; exact le_max_right _ _
  refine ⟨Tout, sout, dd, cout, hdd0, hcout0, fun q hq w hw J hJ1 hJ2 => ?_⟩
  have hA := B.amplitude_positive
  have hI := B.input_positive
  have hPp := B.parameter_positive
  have hqT : Tout < q.re := hq.1
  have hx10 : 10 ≤ ‖q‖ := by linarith [Complex.re_le_norm q]
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hx10; linarith
  have hqΦ : q ∈ clockSector Φ.sectorThreshold Φ.sectorSlope :=
    clockSector_mono hq hΦT hΦs (Real.log_nonneg (by linarith))
  have hqout : q ∈ clockSector Φ.outerThreshold Φ.outerSlope :=
    Φ.sector_margin q hqΦ (Metric.mem_ball_self one_pos)
  have hpx : 0 < p * ‖q‖ := mul_pos hp (by linarith)
  have hJpos : 0 < J := by
    have : (0 : ℝ) < (J : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  push_cast at hJ1 hJ2
  have hwlib : w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius :=
    layerBoundedBox_shrink_subset S (by linarith) (by linarith) (by linarith) hw
  have hwBig : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius) :=
    layerBoundedBox_shrink_subset S (by linarith) (by linarith) (by linarith) hw
  -- the closed ball around `(q, w)` in the product norm
  have hball : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × LayerBoundedPoint S) δE,
      ‖y.1 - q‖ ≤ 1 / 2 ∧ ‖y.2 - w‖ ≤ μ / 2 := by
    intro y hy
    have h1 : ‖y - (q, w)‖ ≤ δE := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hy
    have h2 : ‖(y - (q, w)).1‖ ≤ ‖y - (q, w)‖ := norm_fst_le _
    have h3 : ‖(y - (q, w)).2‖ ≤ ‖y - (q, w)‖ := norm_snd_le _
    simp only [Prod.fst_sub, Prod.snd_sub] at h2 h3
    constructor <;> linarith
  have hwB2 : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × LayerBoundedPoint S) δE,
      y.2 ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) := by
    intro y hy
    have := layerBoundedBox_shift hw (hball y hy).2
    exact layerBoundedBox_shrink_subset S (by linarith) (by linarith) (by linarith) this
  have hwH : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × LayerBoundedPoint S) δE,
      y.2 ∈ layerBoundedBox S (B.amplitude - μ / 2) (B.inputRadius - μ / 2)
        (B.parameterRadius - μ / 2) := fun y hy => layerBoundedBox_shift hw (hball y hy).2
  have hnorm : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × LayerBoundedPoint S) δE,
      ‖q‖ - 1 / 2 ≤ ‖y.1‖ ∧ ‖y.1‖ ≤ ‖q‖ + 1 / 2 := by
    intro y hy
    have h1 := (hball y hy).1
    have h2 := abs_norm_sub_norm_le y.1 q
    have h3 := abs_le.mp (h2.trans h1)
    constructor <;> linarith [h3.1, h3.2]
  -- the two shifted sector memberships
  have hsecH : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × LayerBoundedPoint S) δE,
      y.1 ∈ clockSector Th sh := by
    intro y hy
    have h1 := (hball y hy).1
    have := clockSector_shift hq hThT hsh1 (le_max_right sh 0) hshT
      (by linarith) h1
    have e : q + (y.1 - q) = y.1 := by ring
    rw [e] at this
    exact clockSector_mono this (le_refl Th) (le_max_left sh 0)
      (Real.log_nonneg (by linarith [(hnorm y hy).1]))
  have hsecL : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × LayerBoundedPoint S) δE,
      y.1 ∈ clockSector Tl sl := by
    intro y hy
    have h1 := (hball y hy).1
    have := clockSector_shift hq hTlT hsl1 (le_max_right sl 0) hslT
      (by linarith) h1
    have e : q + (y.1 - q) = y.1 := by ring
    rw [e] at this
    exact clockSector_mono this (le_refl Tl) (le_max_left sl 0)
      (Real.log_nonneg (by linarith [(hnorm y hy).1]))
  -- the pointwise majorant of the remainder on the ball
  have hJr : ((J' : ℝ) + 1) = ((J' + 1 : ℕ) : ℝ) := by push_cast; ring
  have hbound : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × LayerBoundedPoint S) δE,
      ‖layerComplexJet Φ C rest y - layerChargeSum (layerJetCoefficient C rest X.coefficient) κ
          (J' + 1) y.1 y.2‖ ≤
        (ch + cl) * ((F1 + F2) * ((1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) +
          Real.exp (-(dd * ‖q‖)))) := by
    intro y hy
    have hyn := hnorm y hy
    have hE := norm_exp_neg_shift_le (q := q) (q' := y.1) (hball y hy).1
    have hX0 : 0 ≤ (1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) := by positivity
    have hY0 : 0 ≤ Real.exp (-(dd * ‖q‖)) := (Real.exp_pos _).le
    have hwin := window_cover (J := (J' : ℝ) + 1) (y := ‖y.1‖) hp hx10 (by linarith [hyn.1])
      (by linarith [hyn.2]) (by linarith) (by linarith)
    rcases hwin with ⟨hlo1, hlo2⟩ | ⟨hhi1, hhi2⟩
    · have hb := hL y.1 (hsecL y hy) y.2 (hwH y hy) (J' + 1)
        (by push_cast; linarith) (by push_cast; linarith)
      have hp2 := ball_piece (c' := cl) (e := e) (δ' := δl) (dd := dd) (Dm := Dm) (x := ‖q‖)
        (y := ‖y.1‖) (E' := ‖Complex.exp (-y.1)‖) (E0 := ‖Complex.exp (-q)‖) (m := κ + 1)
        (by linarith) (by linarith [hyn.1]) (by linarith [hyn.2]) hcl.le hcle
        hδl.le hddl hδlDm (norm_nonneg _) hE (norm_nonneg _)
      rw [← hF1, ← hF2] at hp2
      have hc := mul_le_mul_of_nonneg_left hp2 hcl.le
      have hmaj := majorant_combine (c := cl) (c₀ := ch + cl) (F₁ := F1) (F₂ := F2)
        (X := (1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1))
        (Y := Real.exp (-(dd * ‖q‖))) hcl.le (by linarith) hF1_0 hF2_0 hX0 hY0
      have hfin : ‖layerComplexJet Φ C rest y - layerChargeSum (layerJetCoefficient C rest X.coefficient)
          κ (J' + 1) y.1 y.2‖ ≤ cl * ((1 + ‖y.1‖) ^ cl * ‖Complex.exp (-y.1)‖ ^ (κ + 1) +
            Real.exp (-(δl * ‖y.1‖))) := hb
      exact hfin.trans (hc.trans hmaj)
    · have hb := hH y.1 (hsecH y hy) y.2 (hwH y hy) (J' + 1)
        (by push_cast; linarith) (by push_cast; linarith)
      have hp2 := ball_piece (c' := ch) (e := e) (δ' := δh) (dd := dd) (Dm := Dm) (x := ‖q‖)
        (y := ‖y.1‖) (E' := ‖Complex.exp (-y.1)‖) (E0 := ‖Complex.exp (-q)‖) (m := κ + 1)
        (by linarith) (by linarith [hyn.1]) (by linarith [hyn.2]) hch.le hce
        hδh.le hddh hδhDm (norm_nonneg _) hE (norm_nonneg _)
      rw [← hF1, ← hF2] at hp2
      have hc := mul_le_mul_of_nonneg_left hp2 hch.le
      have hmaj := majorant_combine (c := ch) (c₀ := ch + cl) (F₁ := F1) (F₂ := F2)
        (X := (1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1))
        (Y := Real.exp (-(dd * ‖q‖))) hch.le (by linarith) hF1_0 hF2_0 hX0 hY0
      have hfin : ‖layerComplexJet Φ C rest y - layerChargeSum (layerJetCoefficient C rest X.coefficient)
          κ (J' + 1) y.1 y.2‖ ≤ ch * ((1 + ‖y.1‖) ^ ch * ‖Complex.exp (-y.1)‖ ^ (κ + 1) +
            Real.exp (-(δh * ‖y.1‖))) := hb
      exact hfin.trans (hc.trans hmaj)
  -- analyticity of the remainder on the ball and the Cauchy estimate along the layer direction
  have hdiffJ : DifferentiableAt ℂ (fun y => layerComplexJet Φ C rest y) (q, w) :=
    (analyticAt_derivedJet C rest (q, w) ⟨hqout, hwBig⟩).differentiableAt
  have hq0' : q ≠ 0 := hq0
  have hdiffS : DifferentiableAt ℂ (fun y : ℂ × LayerBoundedPoint S =>
      layerChargeSum (layerJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w) :=
    (analyticAt_derivedChargeSum (layerJetCoefficient C rest X.coefficient)
      (fun k l j' => layerJetCoefficient_analytic X C rest k l j') κ (J' + 1) q w hq0' hwBig).differentiableAt
  have hfA : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × LayerBoundedPoint S) δE,
      AnalyticAt ℂ (fun y : ℂ × LayerBoundedPoint S => layerComplexJet Φ C rest y -
        layerChargeSum (layerJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) y := by
    intro y hy
    have hyn := hnorm y hy
    have hyq : y.1 ∈ clockSector Φ.outerThreshold Φ.outerSlope :=
      Φ.sector_margin q hqΦ (Metric.mem_ball.mpr (by
        rw [dist_eq_norm]; linarith [(hball y hy).1]))
    have hyne : y.1 ≠ 0 := by
      intro h0; have h1 := hyn.1; rw [h0, norm_zero] at h1; linarith
    exact (analyticAt_derivedJet C rest y ⟨hyq, hwB2 y hy⟩).sub
      (analyticAt_derivedChargeSum (layerJetCoefficient C rest X.coefficient)
        (fun k l j' => layerJetCoefficient_analytic X C rest k l j') κ (J' + 1) y.1 y.2 hyne
        (hwB2 y hy))
  have hcau := norm_fderiv_le_of_closedBall_analytic (w := ((q, w) : ℂ × LayerBoundedPoint S))
    (f := fun y : ℂ × LayerBoundedPoint S => layerComplexJet Φ C rest y -
      layerChargeSum (layerJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2)
    hδE0 hfA hbound (layerDirection v)
  have hfD : fderiv ℂ (fun y : ℂ × LayerBoundedPoint S => layerComplexJet Φ C rest y -
      layerChargeSum (layerJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
      (layerDirection v) = fderiv ℂ (fun y => layerComplexJet Φ C rest y) (q, w) (layerDirection v) -
      fderiv ℂ (fun y : ℂ × LayerBoundedPoint S =>
        layerChargeSum (layerJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
        (layerDirection v) := by
    rw [(hdiffJ.hasFDerivAt.fun_sub hdiffS.hasFDerivAt).fderiv, sub_apply]
  have hcd : ∀ k l j', DifferentiableAt ℂ (layerJetCoefficient C rest X.coefficient k l j') w :=
    fun k l j' => ((layerJetCoefficient_analytic X C rest k l j') w hwBig).differentiableAt
  have hline : fderiv ℂ (fun y : ℂ × LayerBoundedPoint S =>
      layerChargeSum (layerJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
      (layerDirection v) = layerChargeSum (layerJetCoefficient C (j :: rest) X.coefficient) κ
        (J' + 1) q w + (v.1 : ℂ) * ∑ k ∈ Finset.range (κ + 1), Complex.exp (-(k : ℂ) * q) *
          ∑ l ∈ Finset.range (k + 1), q ^ l * (((l : ℂ) - (J' : ℂ)) *
            layerJetCoefficient C rest X.coefficient k l J' w * q⁻¹ ^ (J' + 1)) := by
    have hfun : (fun ζ : ℂ => (fun y : ℂ × LayerBoundedPoint S => layerChargeSum
        (layerJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) ((q, w) + ζ • layerDirection v))
        = fun t : ℂ => layerChargeSum (layerJetCoefficient C rest X.coefficient) κ (J' + 1)
          (q + t * (v.1 : ℂ)) (w + t • layerBoundedDirection v) := by
      funext t; rfl
    rw [← deriv_line_eq_fderiv hdiffS, hfun]
    exact layerChargeSum_line_deriv (layerJetCoefficient C rest X.coefficient) hcd κ J' q
      (v.1 : ℂ) hq0' (layerBoundedDirection v)
  have hjet : layerComplexJet Φ C (j :: rest) (q, w) =
      fderiv ℂ (fun y => layerComplexJet Φ C rest y) (q, w) (layerDirection v) := rfl
  have hWd : layerComplexJet Φ C (j :: rest) (q, w) -
      layerChargeSum (layerJetCoefficient C (j :: rest) X.coefficient) κ (J' + 1) q w =
      fderiv ℂ (fun y : ℂ × LayerBoundedPoint S => layerComplexJet Φ C rest y -
        layerChargeSum (layerJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
        (layerDirection v) + (v.1 : ℂ) * ∑ k ∈ Finset.range (κ + 1), Complex.exp (-(k : ℂ) * q) *
          ∑ l ∈ Finset.range (k + 1), q ^ l * (((l : ℂ) - (J' : ℂ)) *
            layerJetCoefficient C rest X.coefficient k l J' w * q⁻¹ ^ (J' + 1)) := by
    rw [hjet, hfD, hline]; ring
  -- size of the boundary sum
  have hBs := derivedBoundary_le (layerJetCoefficient C rest X.coefficient) w κ J' G p hG.le hp.le
    hGp (fun k hk l => hGev k hk l J' w hwlib) q (by linarith) (by linarith [hqT]) hJ2
  have hhalf : (1 / 2 : ℝ) ^ (J' + 1) ≤ Real.exp (-(p / 4 * ‖q‖)) := by
    refine (half_pow_le_exp (J' + 1)).trans (Real.exp_le_exp.mpr ?_)
    push_cast at hJ1 ⊢
    linarith
  have hCabq := hCab ‖q‖ (norm_nonneg _)
  have hddq : Real.exp (-(p / 4 / 2 * ‖q‖)) ≤ Real.exp (-(dd * ‖q‖)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hddp (norm_nonneg q)
    linarith
  have hBsY : ‖∑ k ∈ Finset.range (κ + 1), Complex.exp (-(k : ℂ) * q) *
          ∑ l ∈ Finset.range (k + 1), q ^ l * (((l : ℂ) - (J' : ℂ)) *
            layerJetCoefficient C rest X.coefficient k l J' w * q⁻¹ ^ (J' + 1))‖ ≤
        ((κ : ℝ) + 1) ^ 3 * (Cab * Real.exp (-(dd * ‖q‖))) := by
    have h1 : (1 + ‖q‖) ^ κ * Real.exp (-(p / 4 * ‖q‖)) ≤ Cab * Real.exp (-(dd * ‖q‖)) :=
      hCabq.trans (mul_le_mul_of_nonneg_left hddq hCab0)
    have h2 : ((κ : ℝ) + 1) ^ 3 * (1 + ‖q‖) ^ κ * (1 / 2) ^ (J' + 1) ≤
        ((κ : ℝ) + 1) ^ 3 * (Cab * Real.exp (-(dd * ‖q‖))) := by
      have h3 : (1 + ‖q‖) ^ κ * (1 / 2) ^ (J' + 1) ≤ Cab * Real.exp (-(dd * ‖q‖)) := by
        have := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ (1 + ‖q‖) ^ κ)
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ((κ : ℝ) + 1) ^ 3)
      nlinarith
    exact hBs.trans h2
  have hBfin : ‖(v.1 : ℂ)‖ * ‖∑ k ∈ Finset.range (κ + 1), Complex.exp (-(k : ℂ) * q) *
          ∑ l ∈ Finset.range (k + 1), q ^ l * (((l : ℂ) - (J' : ℂ)) *
            layerJetCoefficient C rest X.coefficient k l J' w * q⁻¹ ^ (J' + 1))‖ ≤
        β * Real.exp (-(dd * ‖q‖)) := by
    rw [hβ]
    have := mul_le_mul_of_nonneg_left hBsY (norm_nonneg (v.1 : ℂ))
    linarith [this]
  have hcauα : ‖fderiv ℂ (fun y : ℂ × LayerBoundedPoint S => layerComplexJet Φ C rest y -
      layerChargeSum (layerJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
      (layerDirection v)‖ ≤ α * ((1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) +
        Real.exp (-(dd * ‖q‖))) := by
    refine hcau.trans (le_of_eq ?_)
    rw [hα]; ring
  have hXX : (1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) ≤
      (1 + ‖q‖) ^ cout * ‖Complex.exp (-q)‖ ^ (κ + 1) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hcoutE)
      (by positivity)
  have hYpos : 0 ≤ Real.exp (-(dd * ‖q‖)) := (Real.exp_pos _).le
  have hXpos : 0 ≤ (1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) := by positivity
  rw [hWd]
  calc ‖fderiv ℂ (fun y : ℂ × LayerBoundedPoint S => layerComplexJet Φ C rest y -
          layerChargeSum (layerJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
          (layerDirection v) + (v.1 : ℂ) * ∑ k ∈ Finset.range (κ + 1),
            Complex.exp (-(k : ℂ) * q) * ∑ l ∈ Finset.range (k + 1), q ^ l *
              (((l : ℂ) - (J' : ℂ)) * layerJetCoefficient C rest X.coefficient k l J' w *
                q⁻¹ ^ (J' + 1))‖
      ≤ ‖fderiv ℂ (fun y : ℂ × LayerBoundedPoint S => layerComplexJet Φ C rest y -
          layerChargeSum (layerJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
          (layerDirection v)‖ + ‖(v.1 : ℂ) * ∑ k ∈ Finset.range (κ + 1),
            Complex.exp (-(k : ℂ) * q) * ∑ l ∈ Finset.range (k + 1), q ^ l *
              (((l : ℂ) - (J' : ℂ)) * layerJetCoefficient C rest X.coefficient k l J' w *
                q⁻¹ ^ (J' + 1))‖ := norm_add_le _ _
    _ ≤ α * ((1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) + Real.exp (-(dd * ‖q‖))) +
          β * Real.exp (-(dd * ‖q‖)) := by
        refine add_le_add hcauα ?_
        rw [norm_mul]; exact hBfin
    _ ≤ (α + β) * ((1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) + Real.exp (-(dd * ‖q‖))) := by
        nlinarith [mul_nonneg hβ0 hXpos]
    _ ≤ cout * ((1 + ‖q‖) ^ cout * ‖Complex.exp (-q)‖ ^ (κ + 1) + Real.exp (-(dd * ‖q‖))) := by
        apply mul_le_mul hcoutA (by linarith) (by positivity) hcout0.le


/-- The remainder bound for every ambient word, for the library box shrunk by any margin `μ`. -/
private theorem derivedRemainder_word {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    {a : ℕ} {K : ScalarKernel a} (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (κ : ℕ) (word : List (Fin a)) :
    ∀ μ : ℝ, 0 < μ → ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∃ T s δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ q ∈ clockSector T s,
        ∀ w ∈ layerBoundedBox S (B.amplitude - μ) (B.inputRadius - μ) (B.parameterRadius - μ),
        ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
          ‖layerComplexJet Φ C word (q, w) -
              layerChargeSum (layerJetCoefficient C word X.coefficient) κ J q w‖ ≤
            c * ((1 + ‖q‖) ^ c * ‖Complex.exp (-q)‖ ^ (κ + 1) + Real.exp (-(δ * ‖q‖))) := by
  induction word with
  | nil =>
      intro μ hμ
      obtain ⟨p₀, hp₀, hX⟩ := X.remainder κ
      refine ⟨p₀, hp₀, fun p hp hpp => ?_⟩
      obtain ⟨T, s, δ, c, hδ, hc, hcl⟩ := hX p hp hpp
      refine ⟨T, s, δ, c, hδ, hc, fun q hq w hw J h1 h2 => ?_⟩
      have hwB : w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius :=
        layerBoundedBox_shrink_subset S (by linarith [B.amplitude_positive])
          (by linarith [B.input_positive]) (by linarith [B.parameter_positive]) hw
      exact hcl q hq w hwB J h1 h2
  | cons j rest ih =>
      intro μ hμ
      obtain ⟨p₁, hp₁, hP₁⟩ := ih (μ / 2) (by linarith)
      obtain ⟨G, hG, hGev⟩ := derivedRemainder_gevrey X C rest κ
      refine ⟨min (10 * p₁ / 11) (1 / (4 * G)), lt_min (by positivity) (by positivity),
        fun p hp hpp => ?_⟩
      have hpA : p ≤ 10 * p₁ / 11 := le_trans hpp (min_le_left _ _)
      have hpG : p ≤ 1 / (4 * G) := le_trans hpp (min_le_right _ _)
      have hGp : G * p ≤ 1 / 4 := by
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * G)).mp hpG
        nlinarith
      exact derivedRemainder_step X C κ j rest μ hμ p₁ G hp₁ hG hGev hP₁ p hp hpA hGp

end DerivedRemainderAux


variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/- Proof sketch. Induction on `word`. Nil: `X.remainder K` (`layerComplexJet [] = uncurry Φ.output`,
`layerJetCoefficient C [] c = c`; the shrunk box lies in the library box). Step `j :: rest` with direction
`v := layerDirection (C.layout (Pi.single j 1))`: the induction hypothesis on the box shrunk by `μ / 2` with
proportions up to `p₁`; for a centre `(q, w)` with `q` deep in the sector and `w` in the box shrunk by `μ`, the
closed disk of radius `ρ := min 1 (μ / 2) / (1 + ‖v‖)` in the direction `v` stays in the sector (thresholds raised
by `2`, `log ‖·‖` moves by `≤ 1`) and in the `μ/2`-box. For `q'` in that disk and the fixed `J ∈ [p|q|/2, p|q|]`,
`J` lies in the window of one of the two proportions `1.1 p`, `p / 1.5` at `q'` once `|q| ≥ 100`
(`(J : ℝ) / ‖q'‖ ∈ [p/2.2, 1.1 p]`). One-variable Cauchy (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`
on `t ↦ D (center + t v)`, `D := layerComplexJet rest - layerChargeSum (rest-coefficients) K J`) bounds the
directional derivative by the remainder bound on the disk over `ρ`. The directional derivative of
`layerChargeSum c K J` is `layerChargeSum (layerChargeDerivative v c) K J` plus the boundary term
`v.1 ∑_k e^{-kq} ∑_l (l - J + 1) c(k,l,J-1) q^{l-J}` (differentiate `e^{-kq} q^l q^{-j}`; reindex `j ↦ j + 1`);
by the Gevrey bound of the rest-coefficients on the doubled box (`exists_layerJetCoefficient_gevrey`, proved
for every word) it is `≤ C (1+|q|)^K G^J J! |q|^{-J} ≤ C (1+|q|)^K (G p)^J ≤ C' exp (-c |q|)` for `p ≤ p₀ ≤ 1 / (2 G)`
and `J ≥ p|q|/2`. Take `p₀ := min p₁ (1 / (2 G)) / 1.1`, decay the minimum of the two, constants the sum. -/
/-- Every ambient derivative of the passage output has the charge description of the derived coefficients,
on the library box shrunk by any fixed margin, for every proportion up to a fixed one.
Source: `07-regular.tex:425–431`. -/
theorem LayerChargeDescription.derived_remainder (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {μ : ℝ} (hμ : 0 < μ) (K : ℕ) :
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ threshold slope decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q ∈ clockSector threshold slope,
        ∀ w ∈ layerBoundedBox S (B.amplitude - μ) (B.inputRadius - μ) (B.parameterRadius - μ),
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖layerComplexJet Φ C word (q, w) -
              layerChargeSum (layerJetCoefficient C word X.coefficient) K J q w‖ ≤
            constant * ((1 + ‖q‖) ^ constant * ‖Complex.exp (-q)‖ ^ (K + 1) +
              Real.exp (-(decay * ‖q‖))) := by
  exact derivedRemainder_word X C K word μ hμ

end Hilbert16.OneRateLayers
