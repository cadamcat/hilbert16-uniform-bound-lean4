import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.Pending.LayerJetGevreyWide
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Gevrey bounds of the derived charge coefficients on the enlarged box

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

open Metric

/-!
Radius factor after `r` ambient derivatives. It starts at `2` and decreases, but stays strictly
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

private theorem boxScaleWide_succ_lt (m : ℕ) :
    boxScaleWide (m + 1) < boxScaleWide m := by
  unfold boxScaleWide
  push_cast
  have h1 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have h2 : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 2 := by positivity
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith

private theorem stableJetBoundedBox_scale_mono (S : StableSpec)
    {σ σ' inputRadius parameterRadius : ℝ} (hσ : σ' ≤ σ)
    (hI : 0 ≤ inputRadius) (hP : 0 ≤ parameterRadius) :
    stableBoundedBox S (σ' * inputRadius) (σ' * parameterRadius) ⊆
      stableBoundedBox S (σ * inputRadius) (σ * parameterRadius) := by
  intro w hw
  exact ⟨lt_of_lt_of_le hw.1 (mul_le_mul_of_nonneg_right hσ hI),
    lt_of_lt_of_le hw.2 (mul_le_mul_of_nonneg_right hσ hP)⟩

private theorem norm_stableInput_sub_le {S : StableSpec}
    (y w : StableBoundedPoint S) : ‖y.1 - w.1‖ ≤ ‖y - w‖ := by
  simpa using norm_fst_le (y - w)

private theorem norm_stableParameter_sub_le {S : StableSpec}
    (y w : StableBoundedPoint S) : ‖y.2 - w.2‖ ≤ ‖y - w‖ := by
  simpa using norm_snd_le (y - w)

private theorem closedBall_subset_stableJetBoundedBox (S : StableSpec)
    {σ σ' inputRadius parameterRadius : ℝ}
    (hσ : σ' < σ) (_hI : 0 < inputRadius) (_hP : 0 < parameterRadius)
    {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (σ' * inputRadius) (σ' * parameterRadius)) :
    closedBall w ((σ - σ') * min inputRadius parameterRadius) ⊆
      stableBoundedBox S (σ * inputRadius) (σ * parameterRadius) := by
  intro y hy
  have hgap : 0 ≤ σ - σ' := sub_nonneg.mpr hσ.le
  set ρ := min inputRadius parameterRadius
  set δ := (σ - σ') * ρ
  have hyδ : ‖y - w‖ ≤ δ := by
    simpa [δ, ρ, mem_closedBall, dist_eq_norm] using hy
  have hδI : δ ≤ (σ - σ') * inputRadius :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hgap
  have hδP : δ ≤ (σ - σ') * parameterRadius :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hgap
  have hsumI : σ' * inputRadius + δ ≤ σ * inputRadius := by
    calc σ' * inputRadius + δ ≤ σ' * inputRadius + (σ - σ') * inputRadius :=
          add_le_add_right hδI _
      _ = σ * inputRadius := by ring
  have hsumP : σ' * parameterRadius + δ ≤ σ * parameterRadius := by
    calc σ' * parameterRadius + δ ≤ σ' * parameterRadius + (σ - σ') * parameterRadius :=
          add_le_add_right hδP _
      _ = σ * parameterRadius := by ring
  refine ⟨?_, ?_⟩
  · have hy1 : y.1 = w.1 + (y.1 - w.1) := by rw [add_comm, sub_add_cancel]
    calc ‖y.1‖ = ‖w.1 + (y.1 - w.1)‖ := congrArg norm hy1
      _ ≤ ‖w.1‖ + ‖y.1 - w.1‖ := norm_add_le _ _
      _ < σ' * inputRadius + δ :=
        add_lt_add_of_lt_of_le hw.1 ((norm_stableInput_sub_le y w).trans hyδ)
      _ ≤ σ * inputRadius := hsumI
  · have hsplit : y.2 - complexify S.parameterCenter =
        (w.2 - complexify S.parameterCenter) + (y.2 - w.2) := by ring
    calc ‖y.2 - complexify S.parameterCenter‖
        ≤ ‖w.2 - complexify S.parameterCenter‖ + ‖y.2 - w.2‖ := by
          rw [hsplit]
          exact norm_add_le _ _
      _ < σ' * parameterRadius + δ :=
        add_lt_add_of_lt_of_le hw.2 ((norm_stableParameter_sub_le y w).trans hyδ)
      _ ≤ σ * parameterRadius := hsumP

private theorem isOpen_stableJetBoundedBox (S : StableSpec) (inputRadius parameterRadius : ℝ) :
    IsOpen (stableBoundedBox S inputRadius parameterRadius) := by
  have hInput : Continuous fun w : StableBoundedPoint S => w.1 := continuous_fst
  have hParameter : Continuous fun w : StableBoundedPoint S =>
      w.2 - complexify S.parameterCenter := continuous_snd.sub continuous_const
  unfold stableBoundedBox
  exact (isOpen_lt (continuous_norm.comp hInput) continuous_const).inter
    (isOpen_lt (continuous_norm.comp hParameter) continuous_const)

private theorem deriv_line_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {y v : E} (hf : DifferentiableAt ℂ f y) :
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

private theorem norm_fderiv_le_on_closedBall {S : StableSpec}
    {f : StableBoundedPoint S → ℂ} {U : Set (StableBoundedPoint S)}
    (hf : AnalyticOnNhd ℂ f U) {w : StableBoundedPoint S}
    {δ M : ℝ} (hδ : 0 < δ) (hball : closedBall w δ ⊆ U)
    (hM : ∀ y ∈ closedBall w δ, ‖f y‖ ≤ M) (v : StableBoundedPoint S) :
    ‖fderiv ℂ f w v‖ ≤ M * ‖v‖ / δ := by
  by_cases hv : v = 0
  · rw [hv, ContinuousLinearMap.map_zero, norm_zero, norm_zero, mul_zero, zero_div]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let ρ : ℝ := δ / ‖v‖
    have hρ : 0 < ρ := div_pos hδ hvn
    let L : ℂ → StableBoundedPoint S := fun ζ => w + ζ • v
    let g : ℂ → ℂ := fun ζ => f (L ζ)
    have hmaps : MapsTo L (closedBall (0 : ℂ) ρ) (closedBall w δ) := by
      intro ζ hζ
      have hζn : ‖ζ‖ ≤ ρ := by
        simpa [mem_closedBall, dist_eq_norm] using hζ
      rw [mem_closedBall, dist_eq_norm, show L ζ - w = ζ • v by simp [L], norm_smul]
      exact (mul_le_mul_of_nonneg_right hζn (norm_nonneg _)).trans_eq
        (by simp [ρ]; exact div_mul_cancel₀ δ hvn.ne')
    have hLdiff : Differentiable ℂ L :=
      (differentiable_id.smul_const v).const_add w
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

private theorem analyticOnNhd_stableChargeDerivative {S : StableSpec}
    {c : ℕ → ℕ → StableBoundedPoint S → ℂ} {U : Set (StableBoundedPoint S)}
    (hU : IsOpen U) (hc : ∀ k j, AnalyticOnNhd ℂ (c k j) U)
    (v : StableArguments S.ordinaryDimension) (k j : ℕ) :
    AnalyticOnNhd ℂ (stableChargeDerivative v c k j) U := by
  let dir : StableBoundedPoint S := stableBoundedDirection v
  have hderiv : AnalyticOnNhd ℂ (fun w => fderiv ℂ (c k j) w dir) U :=
    (ContinuousLinearMap.apply ℂ ℂ dir).comp_analyticOnNhd ((hc k j).fderiv_of_isOpen hU)
  change AnalyticOnNhd ℂ (fun w => (v.1 : ℂ) * (-(k : ℂ) * c k j w +
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)) +
      fderiv ℂ (c k j) w dir) U
  refine (analyticOnNhd_const.mul ?_).add hderiv
  by_cases hj : j = 0
  · subst hj
    refine AnalyticOnNhd.congr hU
      (analyticOnNhd_const (v := -(k : ℂ)).mul (hc k 0)) ?_
    intro w _
    simp
  · simp only [ite_eq_right hj]
    exact (analyticOnNhd_const.mul (hc k j)).add
      (analyticOnNhd_const.mul (hc k (j - 1)))

private theorem stableJetGevrey_update_le {G C : ℝ} {j : ℕ}
    (hG : 1 ≤ G) (hC : 0 ≤ C) :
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
    _ = (G * (1 + C)) ^ (j + 1) * (j.factorial : ℝ) := by rw [← mul_pow]

private def stableChargeGevrey {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) : ℕ → ℝ
  | 0 => max 1 (X.gevrey 0).choose
  | n + 1 => max (stableChargeGevrey X n) (X.gevrey (n + 1)).choose

private theorem one_le_stableChargeGevrey {S : StableSpec}
    {N : StableFormalNormalization S} {B : StableLibrarySize N}
    {Φ : StableComplexPassage B} (X : StableChargeDescription Φ) (n : ℕ) :
    1 ≤ stableChargeGevrey X n := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih => exact ih.trans (le_max_left _ _)

private theorem stableGevrey_choose_le_chargeGevrey {S : StableSpec}
    {N : StableFormalNormalization S} {B : StableLibrarySize N}
    {Φ : StableComplexPassage B} (X : StableChargeDescription Φ) (k n : ℕ)
    (hk : k ≤ n) : (X.gevrey k).choose ≤ stableChargeGevrey X n := by
  induction n generalizing k with
  | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact le_max_right _ _
  | succ n ih =>
      rcases lt_or_eq_of_le hk with hk' | rfl
      · exact (ih k (Nat.lt_succ_iff.mp hk')).trans (le_max_left _ _)
      · exact le_max_right _ _

/- Proof sketch. As `exists_stableJetCoefficient_gevrey` (Pending/StableJetGevrey.lean), whose sketch applies verbatim with the nested boxes of radii `(2 - r/(2(|word|+1)))` times `(B.amplitude, B.inputRadius, B.parameterRadius)` (they stay above `3/2` times the radii), starting from `X.gevrey` on the doubled box. -/
/-- The derived charge coefficients of an ambient word satisfy one Gevrey-1 bound for all charges up to `κ` on the library box enlarged by `3/2`. Source: `07-regular.tex:184–303,429–431`. -/
theorem exists_stableJetCoefficient_gevrey_wide {S : StableSpec}     {N : StableFormalNormalization S} {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S)
    (word : List (Fin a)) (κ : ℕ) :
    ∃ G : ℝ, 0 < G ∧ ∀ k ≤ κ, ∀ l j w,
      w ∈ stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
        ‖stableTripleJetCoefficient C word X.coefficient k l j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) := by
  let scaled : ℕ → Set (StableBoundedPoint S) := fun r =>
    stableBoundedBox S (boxScaleWide r * B.inputRadius)
      (boxScaleWide r * B.parameterRadius)
  suffices ∃ G : ℝ, 1 ≤ G ∧
      (∀ k j, AnalyticOnNhd ℂ (stableJetCoefficient C word X.coefficient k j)
        (scaled word.length)) ∧
      (∀ k ≤ κ, ∀ j w, w ∈ scaled word.length →
        ‖stableJetCoefficient C word X.coefficient k j w‖ ≤
          G ^ (j + 1) * (j.factorial : ℝ)) by
    obtain ⟨G, hG, -, hbound⟩ := this
    refine ⟨G, lt_of_lt_of_le zero_lt_one hG, ?_⟩
    intro k hk l j w hw
    have hwScaled : w ∈ scaled word.length :=
      stableJetBoundedBox_scale_mono S (three_halves_le_boxScaleWide word.length)
        B.input_positive.le B.parameter_positive.le hw
    by_cases hl : l = 0
    · simpa [stableTripleJetCoefficient, hl] using hbound k hk j w hwScaled
    · simp [stableTripleJetCoefficient, hl]
      positivity
  induction word with
  | nil =>
      refine ⟨stableChargeGevrey X κ, one_le_stableChargeGevrey X κ, ?_, ?_⟩
      · intro k j
        simpa [scaled, stableJetCoefficient, boxScaleWide_zero] using X.analytic k j
      · intro k hk j w hw
        have hspec := (X.gevrey k).choose_spec
        have hle := stableGevrey_choose_le_chargeGevrey X k κ hk
        simp only [scaled, stableJetCoefficient, List.length_nil, boxScaleWide_zero] at hw ⊢
        refine (hspec.2 j w hw).trans ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hspec.1.le hle (j + 1)) (Nat.cast_nonneg _)
  | cons i rest ih =>
      obtain ⟨G, hG, hAn, hBd⟩ := ih
      set σ : ℝ := boxScaleWide rest.length
      set σ' : ℝ := boxScaleWide (rest.length + 1)
      have hσ : σ' < σ := boxScaleWide_succ_lt rest.length
      have hI := B.input_positive
      have hP := B.parameter_positive
      let v := C.layout (Pi.single i (1 : ℝ))
      let dir : StableBoundedPoint S := stableBoundedDirection v
      set ρmin : ℝ := min B.inputRadius B.parameterRadius
      set δ : ℝ := (σ - σ') * ρmin
      have hδ : 0 < δ := by
        have hgap : 0 < σ - σ' := sub_pos.mpr hσ
        have hρ : 0 < ρmin := lt_min hI hP
        positivity
      let Cstep : ℝ := ‖(v.1 : ℂ)‖ * ((κ : ℝ) + 1) + ‖dir‖ / δ
      let G' : ℝ := G * (1 + Cstep)
      have hCstep : 0 ≤ Cstep := by positivity
      have hG' : 1 ≤ G' := by nlinarith [hG, hCstep]
      have hLargeOpen : IsOpen (scaled rest.length) :=
        isOpen_stableJetBoundedBox S _ _
      have hsub : scaled (rest.length + 1) ⊆ scaled rest.length :=
        stableJetBoundedBox_scale_mono S (le_of_lt hσ) hI.le hP.le
      refine ⟨G', hG', ?_, ?_⟩
      · intro k j
        have hder := (analyticOnNhd_stableChargeDerivative hLargeOpen hAn v k j).mono hsub
        simpa [scaled, stableJetCoefficient, v] using hder
      · intro k hk j w hw
        have hwLarge : w ∈ scaled rest.length := hsub hw
        let c := stableJetCoefficient C rest X.coefficient
        let M : ℝ := G ^ (j + 1) * (j.factorial : ℝ)
        have hM0 : 0 ≤ M := by positivity
        let Bval : ℂ := if j = 0 then 0 else
          -((j - 1 : ℕ) : ℂ) * c k (j - 1) w
        have hcj : ‖c k j w‖ ≤ M := hBd k hk j w hwLarge
        have hAterm : ‖-(k : ℂ) * c k j w‖ ≤ (κ : ℝ) * M := by
          calc ‖-(k : ℂ) * c k j w‖ = ‖(k : ℂ)‖ * ‖c k j w‖ := by
                rw [norm_mul, norm_neg]
            _ = (k : ℝ) * ‖c k j w‖ := by rw [norm_natCast]
            _ ≤ (κ : ℝ) * M :=
              mul_le_mul (by exact_mod_cast hk) hcj (norm_nonneg _) (by positivity)
        have hBterm : ‖Bval‖ ≤ M := by
          by_cases hj : j = 0
          · rw [show Bval = 0 by simp [Bval, hj], norm_zero]
            positivity
          · rw [show Bval = -((j - 1 : ℕ) : ℂ) * c k (j - 1) w by
                simp [Bval, hj]]
            have hpred : (j - 1) + 1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)
            have hprev : ‖c k (j - 1) w‖ ≤ G ^ j * ((j - 1).factorial : ℝ) := by
              simpa [hpred] using hBd k hk (j - 1) w hwLarge
            have hcoef : ‖-((j - 1 : ℕ) : ℂ)‖ ≤ (j : ℝ) := by
              rw [norm_neg, norm_natCast]
              exact_mod_cast (Nat.sub_le j 1)
            have hfact : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
              have hsucc : (j - 1).succ = j := by omega
              rw [← hsucc, Nat.factorial_succ]
              push_cast
              ring
            calc ‖-((j - 1 : ℕ) : ℂ) * c k (j - 1) w‖
                = ‖-((j - 1 : ℕ) : ℂ)‖ * ‖c k (j - 1) w‖ := norm_mul _ _
              _ ≤ (j : ℝ) * (G ^ j * ((j - 1).factorial : ℝ)) :=
                mul_le_mul hcoef hprev (norm_nonneg _) (by positivity)
              _ = ((j : ℝ) * ((j - 1).factorial : ℝ)) * G ^ j := by ring
              _ = (j.factorial : ℝ) * G ^ j := by rw [← hfact]
              _ ≤ (j.factorial : ℝ) * G ^ (j + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (Nat.le_succ j))
                  (by positivity)
              _ = M := by simp [M]; ring
        have hAB : ‖-(k : ℂ) * c k j w + Bval‖ ≤ ((κ : ℝ) + 1) * M := by
          calc ‖-(k : ℂ) * c k j w + Bval‖
              ≤ ‖-(k : ℂ) * c k j w‖ + ‖Bval‖ := norm_add_le _ _
            _ ≤ (κ : ℝ) * M + M := add_le_add hAterm hBterm
            _ = ((κ : ℝ) + 1) * M := by ring
        have hclock :
            ‖(v.1 : ℂ) * (-(k : ℂ) * c k j w + Bval)‖ ≤
              ‖(v.1 : ℂ)‖ * ((κ : ℝ) + 1) * M := by
          calc ‖(v.1 : ℂ) * (-(k : ℂ) * c k j w + Bval)‖
              = ‖(v.1 : ℂ)‖ * ‖-(k : ℂ) * c k j w + Bval‖ := norm_mul _ _
            _ ≤ ‖(v.1 : ℂ)‖ * (((κ : ℝ) + 1) * M) :=
              mul_le_mul_of_nonneg_left hAB (norm_nonneg _)
            _ = ‖(v.1 : ℂ)‖ * ((κ : ℝ) + 1) * M := by ring
        have hball : closedBall w δ ⊆ scaled rest.length := by
          simpa [scaled, σ, σ', δ, ρmin] using
            closedBall_subset_stableJetBoundedBox S hσ hI hP hw
        have hMball : ∀ y ∈ closedBall w δ, ‖c k j y‖ ≤ M := by
          intro y hy
          exact hBd k hk j y (hball hy)
        have hder : ‖fderiv ℂ (c k j) w dir‖ ≤ ‖dir‖ * M / δ := by
          have hfd := norm_fderiv_le_on_closedBall (hAn k j) hδ hball hMball dir
          calc ‖fderiv ℂ (c k j) w dir‖ ≤ M * ‖dir‖ / δ := hfd
            _ = ‖dir‖ * M / δ := by ring
        have hsum :
            ‖(v.1 : ℂ) * (-(k : ℂ) * c k j w + Bval) +
              fderiv ℂ (c k j) w dir‖ ≤ Cstep * M := by
          calc ‖(v.1 : ℂ) * (-(k : ℂ) * c k j w + Bval) +
                fderiv ℂ (c k j) w dir‖
              ≤ ‖(v.1 : ℂ) * (-(k : ℂ) * c k j w + Bval)‖ +
                  ‖fderiv ℂ (c k j) w dir‖ := norm_add_le _ _
            _ ≤ ‖(v.1 : ℂ)‖ * ((κ : ℝ) + 1) * M + ‖dir‖ * M / δ :=
              add_le_add hclock hder
            _ = Cstep * M := by simp [Cstep]; ring
        have hval : stableJetCoefficient C (i :: rest) X.coefficient k j w =
            (v.1 : ℂ) * (-(k : ℂ) * c k j w + Bval) +
              fderiv ℂ (c k j) w dir := by
          simp [stableJetCoefficient, stableChargeDerivative, c, Bval, v, dir]
        rw [hval]
        exact hsum.trans (by simpa [G', M] using stableJetGevrey_update_le hG hCstep)

end Hilbert16.OneRateLayers
