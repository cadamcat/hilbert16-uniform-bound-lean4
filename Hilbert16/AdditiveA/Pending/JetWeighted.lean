import Hilbert16.AdditiveA.Pending.JetFromSup
import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Weighted Cauchy estimates for profile jets -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private def weightedDiagCLM {m : ℕ} (c : ComplexSpace m) :
    ComplexSpace m →L[ℂ] ComplexSpace m :=
  ContinuousLinearMap.pi fun i => c i • ContinuousLinearMap.proj i

private theorem weightedDiagCLM_apply {m : ℕ} (c y : ComplexSpace m) (i : Fin m) :
    weightedDiagCLM c y i = c i * y i := by
  simp [weightedDiagCLM]

private theorem weightedDiagCLM_single {m : ℕ} (c : ComplexSpace m) (i : Fin m) :
    weightedDiagCLM c (Pi.single i (1 : ℂ)) = c i • Pi.single i (1 : ℂ) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [weightedDiagCLM]
  · simp [weightedDiagCLM, h]

private def weightedWordScale {m : ℕ} (c : ComplexSpace m) (word : List (Fin m)) : ℂ :=
  (word.map c).prod

private theorem weightedJet_comp_affine {m : ℕ} {U V : Set (ComplexSpace m)}
    (hU : IsOpen U) {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f V)
    (a : ComplexSpace m) (c : ComplexSpace m)
    (hmaps : ∀ y ∈ U, a + weightedDiagCLM c y ∈ V) :
    ∀ (word : List (Fin m)) {z : ComplexSpace m}, z ∈ U →
      complexProfileJet word (fun y => f (a + weightedDiagCLM c y)) z =
        weightedWordScale c word * complexProfileJet word f (a + weightedDiagCLM c z)
  | [], _, _ => by
      simp [weightedWordScale, complexProfileJet]
  | i :: word, z, hz => by
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv]
      have heq : complexProfileJet word (fun y => f (a + weightedDiagCLM c y)) =ᶠ[𝓝 z]
          fun y => weightedWordScale c word *
            complexProfileJet word f (a + weightedDiagCLM c y) := by
        filter_upwards [hU.mem_nhds hz] with y hy
        exact weightedJet_comp_affine hU hf a c hmaps word hy
      rw [heq.fderiv_eq]
      have hd : DifferentiableAt ℂ (complexProfileJet word f)
          (a + weightedDiagCLM c z) :=
        (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf word
          (a + weightedDiagCLM c z) (hmaps z hz)).differentiableAt
      have hcomp : HasFDerivAt
          (fun y => complexProfileJet word f (a + weightedDiagCLM c y))
          ((fderiv ℂ (complexProfileJet word f) (a + weightedDiagCLM c z)).comp
            (weightedDiagCLM c)) z := by
        have hinner : HasFDerivAt (fun y => a + weightedDiagCLM c y)
            (weightedDiagCLM c) z := by
          simpa using (ContinuousLinearMap.hasFDerivAt (weightedDiagCLM c)).const_add a
        exact hd.hasFDerivAt.comp z hinner
      rw [fderiv_const_mul hcomp.differentiableAt, hcomp.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        weightedDiagCLM_single, map_smul, smul_eq_mul,
        weightedWordScale, List.map_cons, List.prod_cons,
        Hilbert16.AdditivePrimitives.coordDeriv]
      ring

/- Proof sketch. Let `δ i = ρ' / Rt ^ wᵢ` on slow slots with positive weight `wᵢ`, `δ i = ρ'` on
the other slow slots and `δ i = η'` on ordinary slots. The closed polydisc
`{y | ∀ i, ‖y i - a i‖ ≤ δ i}` lies in the larger box at anchor `Rt`: on a positive slot
`‖y i‖ Rt ^ wᵢ ≤ ‖a i‖ R ^ wᵢ + ρ' < ρ + ρ'` (`Rt ≤ R`), elsewhere `‖y i‖ ≤ ‖a i‖ + ρ'`, and the
ordinary part moves by at most `η'`. Rescale: `g y = φ (a + fun i => (δ i : ℂ) * y i)` is
analytic near the closed unit ball (sup norm) and bounded by `B` there. By induction on the word
(chain rule for `fderiv` of a composition with an affine map),
`complexProfileJet word g 0 = (word.map fun i => (δ i : ℂ)).prod * complexProfileJet word φ a`.
`Hilbert16.AdditivePrimitives.norm_complexProfileJet_le` with radius `1` gives
`‖complexProfileJet word g 0‖ ≤ B * n ^ n`, `n = word.length`. Finally
`∏ (δ i)⁻¹ = Rt ^ (radialJetWeight word) * ∏ (ρ'⁻¹ or η'⁻¹) ≤ Rt ^ weight * (min ρ' η')⁻¹ ^ n`. -/
/-- Cauchy estimate for profile jets with per-slot radii: from a bound on a
larger box at a smaller anchor `Rt ≤ R`, the jet at a point of the box of
anchor `R` grows only like `Rt` to the radial weight of the word. -/
theorem jet_le_weighted (S : AdditiveASpec) {ρ η ρ' η' R Rt B : ℝ} (hρ' : 0 < ρ') (hη' : 0 < η')
    (hRt : 1 ≤ Rt) (hRR : Rt ≤ R)
    {φ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) → ℂ}
    (hφ : AnalyticOnNhd ℂ φ
      (radialProfileBox S.slow (complexify S.parameterCenter) (ρ + ρ') (η + η') Rt))
    (hB : ∀ y ∈ radialProfileBox S.slow (complexify S.parameterCenter) (ρ + ρ') (η + η') Rt,
      ‖φ y‖ ≤ B)
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρ η R)
    (word : List (Fin (S.slow.count + 1 + S.ordinaryDimension))) :
    ‖complexProfileJet word φ a‖ ≤
      B * ((word.length : ℝ) / min ρ' η') ^ word.length *
        Real.rpow Rt (radialJetWeight S.slow word : ℝ) := by
  let mrg : ℝ := min ρ' η'
  let slotWeight : Fin (S.slow.count + 1 + S.ordinaryDimension) → ℚ :=
    Fin.append (fun i => max (additiveSlowWeight S.slow i) 0)
      (fun _ : Fin S.ordinaryDimension => 0)
  let c : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
    Fin.append
      (fun i => (mrg / Real.rpow Rt (slotWeight (Fin.castAdd S.ordinaryDimension i) : ℝ) : ℂ))
      (fun _ : Fin S.ordinaryDimension => (mrg : ℂ))
  let D := weightedDiagCLM c
  let L : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) →
      ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) := fun y => a + D y
  let profileAt (r : ℝ) (z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :=
    fun i : Fin (S.slow.count + 1) => z (Fin.castAdd S.ordinaryDimension i) *
      (if 0 < additiveSlowWeight S.slow i then
        (Real.rpow r (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)
  let parameters (z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :=
    fun i : Fin S.ordinaryDimension => z (Fin.natAdd (S.slow.count + 1) i)
  let moveProfile (y : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :=
    fun i : Fin (S.slow.count + 1) => (mrg : ℂ) * y (Fin.castAdd S.ordinaryDimension i)
  let moveParameters (y : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :=
    fun i : Fin S.ordinaryDimension => (mrg : ℂ) * y (Fin.natAdd (S.slow.count + 1) i)
  let g : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) → ℂ := fun y => φ (L y)
  let U : Set (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :=
    Metric.ball 0 1
  let K : Set (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :=
    Metric.closedBall 0 1
  have hmrg : 0 < mrg := by
    dsimp [mrg]
    exact lt_min hρ' hη'
  have hRtR : 0 < Rt := by linarith
  have haBox : ‖profileAt R a‖ < ρ ∧
      ‖parameters a - complexify S.parameterCenter‖ < η := by
    simpa [profileAt, parameters, radialProfileBox] using ha
  have hbaseMono : ‖profileAt Rt a‖ ≤ ‖profileAt R a‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    have hfac : ‖(if 0 < additiveSlowWeight S.slow i then
        (Real.rpow Rt (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ ≤
        ‖(if 0 < additiveSlowWeight S.slow i then
        (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ := by
      by_cases hi : 0 < additiveSlowWeight S.slow i
      · have hp : Real.rpow Rt (additiveSlowWeight S.slow i : ℝ) ≤
            Real.rpow R (additiveSlowWeight S.slow i : ℝ) :=
          Real.rpow_le_rpow (by linarith) hRR (by exact_mod_cast hi.le)
        simpa [hi, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hRtR.le _),
          abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R) _)] using hp
      · simp [hi]
    calc
      ‖a (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow Rt (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ =
          ‖a (Fin.castAdd S.ordinaryDimension i)‖ *
            ‖(if 0 < additiveSlowWeight S.slow i then
              (Real.rpow Rt (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ := norm_mul _ _
      _ ≤ ‖a (Fin.castAdd S.ordinaryDimension i)‖ *
            ‖(if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ :=
          mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
      _ = ‖a (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ :=
          (norm_mul _ _).symm
      _ ≤ ‖profileAt R a‖ := norm_le_pi_norm (profileAt R a) i
  have hbaseLt : ‖profileAt Rt a‖ < ρ := hbaseMono.trans_lt haBox.1
  have hslotScale (i : Fin (S.slow.count + 1)) :
      c (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow Rt (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1) = (mrg : ℂ) := by
    by_cases hi : 0 < additiveSlowWeight S.slow i
    · have hw : (slotWeight (Fin.castAdd S.ordinaryDimension i) : ℝ) =
          (additiveSlowWeight S.slow i : ℝ) := by
        simp [slotWeight, Fin.append_left, max_eq_left hi.le]
      have hc : c (Fin.castAdd S.ordinaryDimension i) =
          (mrg / Real.rpow Rt (slotWeight (Fin.castAdd S.ordinaryDimension i) : ℝ) : ℂ) := by
        simp [c, Fin.append_left]
      rw [if_pos hi, hc, hw]
      have hp : 0 < Real.rpow Rt (additiveSlowWeight S.slow i : ℝ) :=
        Real.rpow_pos_of_pos hRtR _
      exact_mod_cast (show mrg / Real.rpow Rt (additiveSlowWeight S.slow i : ℝ) *
        Real.rpow Rt (additiveSlowWeight S.slow i : ℝ) = mrg by
          field_simp [ne_of_gt hp])
    · have hw : (slotWeight (Fin.castAdd S.ordinaryDimension i) : ℝ) = 0 := by
        simp [slotWeight, Fin.append_left, max_eq_right (le_of_not_gt hi)]
      have hc : c (Fin.castAdd S.ordinaryDimension i) =
          (mrg / Real.rpow Rt (slotWeight (Fin.castAdd S.ordinaryDimension i) : ℝ) : ℂ) := by
        simp [c, Fin.append_left]
      rw [if_neg hi, hc, hw]
      simp
  have hmoveProfile (y : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
      (hy : ‖y‖ ≤ 1) : ‖moveProfile y‖ ≤ mrg := by
    apply (pi_norm_le_iff_of_nonneg hmrg.le).2
    intro i
    have hcoord : ‖y (Fin.castAdd S.ordinaryDimension i)‖ ≤ ‖y‖ := by
      simpa using norm_le_pi_norm y (Fin.castAdd S.ordinaryDimension i)
    calc
      ‖(mrg : ℂ) * y (Fin.castAdd S.ordinaryDimension i)‖ =
          mrg * ‖y (Fin.castAdd S.ordinaryDimension i)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmrg]
      _ ≤ mrg * ‖y‖ := mul_le_mul_of_nonneg_left hcoord hmrg.le
      _ ≤ mrg * 1 := mul_le_mul_of_nonneg_left hy hmrg.le
      _ = mrg := by ring
  have hmoveParameters (y : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
      (hy : ‖y‖ ≤ 1) : ‖moveParameters y‖ ≤ mrg := by
    apply (pi_norm_le_iff_of_nonneg hmrg.le).2
    intro i
    have hcoord : ‖y (Fin.natAdd (S.slow.count + 1) i)‖ ≤ ‖y‖ := by
      simpa using norm_le_pi_norm y (Fin.natAdd (S.slow.count + 1) i)
    calc
      ‖(mrg : ℂ) * y (Fin.natAdd (S.slow.count + 1) i)‖ =
          mrg * ‖y (Fin.natAdd (S.slow.count + 1) i)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmrg]
      _ ≤ mrg * ‖y‖ := mul_le_mul_of_nonneg_left hcoord hmrg.le
      _ ≤ mrg * 1 := mul_le_mul_of_nonneg_left hy hmrg.le
      _ = mrg := by ring
  have hprofileAffine (y : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :
      profileAt Rt (L y) = profileAt Rt a + moveProfile y := by
    funext i
    simp only [profileAt, L, D, Pi.add_apply, weightedDiagCLM_apply]
    rw [add_mul]
    have hterm :
        (c (Fin.castAdd S.ordinaryDimension i) * y (Fin.castAdd S.ordinaryDimension i)) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow Rt (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1) =
          (mrg : ℂ) * y (Fin.castAdd S.ordinaryDimension i) := by
      calc
        _ = y (Fin.castAdd S.ordinaryDimension i) *
            (c (Fin.castAdd S.ordinaryDimension i) *
              (if 0 < additiveSlowWeight S.slow i then
                (Real.rpow Rt (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) := by ring
        _ = y (Fin.castAdd S.ordinaryDimension i) * (mrg : ℂ) := by rw [hslotScale]
        _ = _ := by ring
    rw [hterm]
  have hparEq (y : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :
      parameters (L y) - complexify S.parameterCenter =
        (parameters a - complexify S.parameterCenter) + moveParameters y := by
    funext i
    simp [parameters, L, D, weightedDiagCLM,
      moveParameters, c, Fin.append_right]
    ring
  have hmaps : ∀ y ∈ K,
      L y ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        (ρ + ρ') (η + η') Rt := by
    intro y hy
    have hyNorm : ‖y‖ ≤ 1 := by
      simpa [K, Metric.mem_closedBall, dist_eq_norm] using hy
    have hprof : ‖profileAt Rt (L y)‖ < ρ + ρ' := by
      rw [hprofileAffine]
      calc
        ‖profileAt Rt a + moveProfile y‖ ≤ ‖profileAt Rt a‖ + ‖moveProfile y‖ := norm_add_le _ _
        _ < ρ + mrg := add_lt_add_of_lt_of_le hbaseLt (hmoveProfile y hyNorm)
        _ ≤ ρ + ρ' := add_le_add_right (min_le_left ρ' η') ρ
    have hpar : ‖parameters (L y) - complexify S.parameterCenter‖ < η + η' := by
      rw [hparEq]
      calc
        ‖parameters a - complexify S.parameterCenter + moveParameters y‖ ≤
            ‖parameters a - complexify S.parameterCenter‖ + ‖moveParameters y‖ := norm_add_le _ _
        _ < η + mrg := add_lt_add_of_lt_of_le haBox.2 (hmoveParameters y hyNorm)
        _ ≤ η + η' := add_le_add_right (min_le_right ρ' η') η
    simpa [radialProfileBox, profileAt, parameters] using And.intro hprof hpar
  have hmapsOpen : ∀ y ∈ U,
      L y ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        (ρ + ρ') (η + η') Rt := by
    intro y hy
    apply hmaps y
    exact Metric.ball_subset_closedBall hy
  have hgAnal : AnalyticOnNhd ℂ g K := by
    intro y hy
    have hL : AnalyticAt ℂ L y := by
      dsimp [L]
      exact analyticAt_const.add (D.analyticAt y)
    exact AnalyticAt.comp (g := φ) (f := L) (hφ (L y) (hmaps y hy)) hL
  have hgBound : ∀ y ∈ K, ‖g y‖ ≤ B := by
    intro y hy
    exact hB (L y) (hmaps y hy)
  have hjet := Hilbert16.AdditivePrimitives.norm_complexProfileJet_le hgAnal
    (by norm_num : (0 : ℝ) < 1) (Subset.rfl : K ⊆ K) hgBound word
  have hscaleJet := weightedJet_comp_affine (U := U)
    (V := radialProfileBox S.slow (complexify S.parameterCenter) (ρ + ρ') (η + η') Rt)
    Metric.isOpen_ball hφ a c hmapsOpen word (z := 0) (by simp [U, Metric.mem_ball])
  have hscaleJetNorm : ‖complexProfileJet word g 0‖ =
      ‖weightedWordScale c word‖ * ‖complexProfileJet word φ a‖ := by
    calc
      ‖complexProfileJet word g 0‖ =
          ‖weightedWordScale c word *
            complexProfileJet word φ (a + D 0)‖ := by
              simpa [g, L] using congrArg (fun z : ℂ => ‖z‖) hscaleJet
      _ = ‖weightedWordScale c word‖ *
          ‖complexProfileJet word φ (a + D 0)‖ := norm_mul _ _
      _ = ‖weightedWordScale c word‖ * ‖complexProfileJet word φ a‖ := by
          have hD0 : D 0 = 0 := by
            ext i
            simp [D, weightedDiagCLM]
          rw [hD0, add_zero]
  have hslotNorm (i : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
      ‖c i‖ = mrg / Real.rpow Rt (slotWeight i : ℝ) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · by_cases hj : 0 < additiveSlowWeight S.slow j
      · have hw : (slotWeight (Fin.castAdd S.ordinaryDimension j) : ℝ) =
            (additiveSlowWeight S.slow j : ℝ) := by
          simp [slotWeight, Fin.append_left, max_eq_left hj.le]
        have hc : c (Fin.castAdd S.ordinaryDimension j) =
            (mrg / Real.rpow Rt (slotWeight (Fin.castAdd S.ordinaryDimension j) : ℝ) : ℂ) := by
          simp [c, Fin.append_left]
        rw [hc, hw]
        have hp : 0 < Real.rpow Rt (additiveSlowWeight S.slow j : ℝ) :=
          Real.rpow_pos_of_pos hRtR _
        rw [norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hmrg, abs_of_pos hp]
      · have hw : (slotWeight (Fin.castAdd S.ordinaryDimension j) : ℝ) = 0 := by
          simp [slotWeight, Fin.append_left, max_eq_right (le_of_not_gt hj)]
        have hc : c (Fin.castAdd S.ordinaryDimension j) =
            (mrg / Real.rpow Rt (slotWeight (Fin.castAdd S.ordinaryDimension j) : ℝ) : ℂ) := by
          simp [c, Fin.append_left]
        rw [hc, hw]
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmrg]
    · simp [c, slotWeight, Fin.append_right, Real.rpow_zero,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmrg]
  have hwordNorm : ∀ w : List (Fin (S.slow.count + 1 + S.ordinaryDimension)),
      ‖weightedWordScale c w‖ = mrg ^ w.length /
        Real.rpow Rt (radialJetWeight S.slow w : ℝ) := by
    intro w
    induction w with
    | nil => simp [weightedWordScale, radialJetWeight]
    | cons i w ih =>
        have ih' : ‖(List.map c w).prod‖ =
            mrg ^ w.length / Real.rpow Rt (radialJetWeight S.slow w : ℝ) := by
          simpa [weightedWordScale] using ih
        rw [weightedWordScale, List.map_cons, List.prod_cons, norm_mul,
          hslotNorm i, ih']
        have hweight : radialJetWeight S.slow (i :: w) =
            slotWeight i + radialJetWeight S.slow w := rfl
        rw [hweight]
        have hcombine : Real.rpow Rt (slotWeight i : ℝ) *
            Real.rpow Rt (radialJetWeight S.slow w : ℝ) =
            Real.rpow Rt ((slotWeight i + radialJetWeight S.slow w : ℚ) : ℝ) := by
          rw [show Real.rpow Rt (slotWeight i : ℝ) = Rt ^ (slotWeight i : ℝ) from rfl,
            show Real.rpow Rt (radialJetWeight S.slow w : ℝ) =
              Rt ^ (radialJetWeight S.slow w : ℝ) from rfl,
            show Real.rpow Rt ((slotWeight i + radialJetWeight S.slow w : ℚ) : ℝ) =
              Rt ^ ((slotWeight i + radialJetWeight S.slow w : ℚ) : ℝ) from rfl]
          rw [← Real.rpow_add hRtR]
          congr 1
          push_cast
          rfl
        have hA : 0 < Real.rpow Rt (slotWeight i : ℝ) := Real.rpow_pos_of_pos hRtR _
        have hB : 0 < Real.rpow Rt (radialJetWeight S.slow w : ℝ) :=
          Real.rpow_pos_of_pos hRtR _
        rw [← hcombine]
        field_simp [ne_of_gt hmrg, ne_of_gt hA, ne_of_gt hB]
        rw [List.length_cons, pow_succ]
        ring
  have hscalePos : 0 < ‖weightedWordScale c word‖ := by
    rw [hwordNorm word]
    exact div_pos (pow_pos hmrg _) (Real.rpow_pos_of_pos hRtR _)
  have hproduct : ‖weightedWordScale c word‖ *
      ‖complexProfileJet word φ a‖ ≤ B * (word.length : ℝ) ^ word.length := by
    rw [← hscaleJetNorm]
    simpa using hjet
  have hquot : ‖complexProfileJet word φ a‖ ≤
      (B * (word.length : ℝ) ^ word.length) / ‖weightedWordScale c word‖ := by
    apply (le_div_iff₀ hscalePos).2
    simpa [mul_comm] using hproduct
  have hformula :
      (B * (word.length : ℝ) ^ word.length) / ‖weightedWordScale c word‖ =
        B * ((word.length : ℝ) / mrg) ^ word.length *
          Real.rpow Rt (radialJetWeight S.slow word : ℝ) := by
    rw [hwordNorm word]
    have hpow : 0 < Real.rpow Rt (radialJetWeight S.slow word : ℝ) :=
      Real.rpow_pos_of_pos hRtR _
    rw [div_pow]
    field_simp [ne_of_gt hmrg, ne_of_gt hpow]
  calc
    ‖complexProfileJet word φ a‖ ≤
        (B * (word.length : ℝ) ^ word.length) / ‖weightedWordScale c word‖ := hquot
    _ = B * ((word.length : ℝ) / mrg) ^ word.length *
        Real.rpow Rt (radialJetWeight S.slow word : ℝ) := hformula
    _ = B * ((word.length : ℝ) / min ρ' η') ^ word.length *
        Real.rpow Rt (radialJetWeight S.slow word : ℝ) := by rfl

end Hilbert16.AdditiveA
