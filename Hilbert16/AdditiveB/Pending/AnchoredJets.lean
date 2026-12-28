import Hilbert16.AdditiveA.LateralEngine
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.AbsorbExp
import Hilbert16.AdditiveA.Pending.AnchorGeometry
import Hilbert16.AdditiveA.Pending.ChainSum
import Hilbert16.AdditiveA.Pending.JetWeightBound
import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Weighted jets by a change of anchor, for any family on the lateral layout -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Filter
open scoped Topology

private def weightedDiagCLMB {m : ℕ} (c : ComplexSpace m) :
    ComplexSpace m →L[ℂ] ComplexSpace m :=
  ContinuousLinearMap.pi fun i => c i • ContinuousLinearMap.proj i

private theorem weightedDiagCLMB_applyB {m : ℕ} (c y : ComplexSpace m) (i : Fin m) :
    weightedDiagCLMB c y i = c i * y i := by
  simp [weightedDiagCLMB]

private theorem weightedDiagCLMB_singleB {m : ℕ} (c : ComplexSpace m) (i : Fin m) :
    weightedDiagCLMB c (Pi.single i (1 : ℂ)) = c i • Pi.single i (1 : ℂ) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [weightedDiagCLMB]
  · simp [weightedDiagCLMB, h]

private def weightedWordScaleB {m : ℕ} (c : ComplexSpace m) (word : List (Fin m)) : ℂ :=
  (word.map c).prod

private theorem weightedJet_comp_affineB {m : ℕ} {U V : Set (ComplexSpace m)}
    (hU : IsOpen U) {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f V)
    (a : ComplexSpace m) (c : ComplexSpace m)
    (hmaps : ∀ y ∈ U, a + weightedDiagCLMB c y ∈ V) :
    ∀ (word : List (Fin m)) {z : ComplexSpace m}, z ∈ U →
      complexProfileJet word (fun y => f (a + weightedDiagCLMB c y)) z =
        weightedWordScaleB c word * complexProfileJet word f (a + weightedDiagCLMB c z)
  | [], _, _ => by
      simp [weightedWordScaleB, complexProfileJet]
  | i :: word, z, hz => by
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv]
      have heq : complexProfileJet word (fun y => f (a + weightedDiagCLMB c y)) =ᶠ[𝓝 z]
          fun y => weightedWordScaleB c word *
            complexProfileJet word f (a + weightedDiagCLMB c y) := by
        filter_upwards [hU.mem_nhds hz] with y hy
        exact weightedJet_comp_affineB hU hf a c hmaps word hy
      rw [heq.fderiv_eq]
      have hd : DifferentiableAt ℂ (complexProfileJet word f)
          (a + weightedDiagCLMB c z) :=
        (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf word
          (a + weightedDiagCLMB c z) (hmaps z hz)).differentiableAt
      have hcomp : HasFDerivAt
          (fun y => complexProfileJet word f (a + weightedDiagCLMB c y))
          ((fderiv ℂ (complexProfileJet word f) (a + weightedDiagCLMB c z)).comp
            (weightedDiagCLMB c)) z := by
        have hinner : HasFDerivAt (fun y => a + weightedDiagCLMB c y)
            (weightedDiagCLMB c) z := by
          simpa using (ContinuousLinearMap.hasFDerivAt (weightedDiagCLMB c)).const_add a
        exact hd.hasFDerivAt.comp z hinner
      rw [fderiv_const_mul hcomp.differentiableAt, hcomp.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        weightedDiagCLMB_singleB, map_smul, smul_eq_mul,
        weightedWordScaleB, List.map_cons, List.prod_cons,
        Hilbert16.AdditivePrimitives.coordDeriv]
      ring

private theorem jet_le_weighted_general (Sl : SlowProfileList) {p : ℕ}
    (center : ComplexSpace p) {ρ η ρ' η' R Rt B : ℝ} (hρ' : 0 < ρ') (hη' : 0 < η')
    (hRt : 1 ≤ Rt) (hRR : Rt ≤ R)
    {φ : ComplexSpace (Sl.count + 1 + p) → ℂ}
    (hφ : AnalyticOnNhd ℂ φ
      (radialProfileBox Sl (center) (ρ + ρ') (η + η') Rt))
    (hB : ∀ y ∈ radialProfileBox Sl (center) (ρ + ρ') (η + η') Rt,
      ‖φ y‖ ≤ B)
    {a : ComplexSpace (Sl.count + 1 + p)}
    (ha : a ∈ radialProfileBox Sl (center) ρ η R)
    (word : List (Fin (Sl.count + 1 + p))) :
    ‖complexProfileJet word φ a‖ ≤
      B * ((word.length : ℝ) / min ρ' η') ^ word.length *
        Real.rpow Rt (radialJetWeight Sl word : ℝ) := by
  let mrg : ℝ := min ρ' η'
  let slotWeight : Fin (Sl.count + 1 + p) → ℚ :=
    Fin.append (fun i => max (additiveSlowWeight Sl i) 0)
      (fun _ : Fin p => 0)
  let c : ComplexSpace (Sl.count + 1 + p) :=
    Fin.append
      (fun i => (mrg / Real.rpow Rt (slotWeight (Fin.castAdd p i) : ℝ) : ℂ))
      (fun _ : Fin p => (mrg : ℂ))
  let D := weightedDiagCLMB c
  let L : ComplexSpace (Sl.count + 1 + p) →
      ComplexSpace (Sl.count + 1 + p) := fun y => a + D y
  let profileAt (r : ℝ) (z : ComplexSpace (Sl.count + 1 + p)) :=
    fun i : Fin (Sl.count + 1) => z (Fin.castAdd p i) *
      (if 0 < additiveSlowWeight Sl i then
        (Real.rpow r (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)
  let parameters (z : ComplexSpace (Sl.count + 1 + p)) :=
    fun i : Fin p => z (Fin.natAdd (Sl.count + 1) i)
  let moveProfile (y : ComplexSpace (Sl.count + 1 + p)) :=
    fun i : Fin (Sl.count + 1) => (mrg : ℂ) * y (Fin.castAdd p i)
  let moveParameters (y : ComplexSpace (Sl.count + 1 + p)) :=
    fun i : Fin p => (mrg : ℂ) * y (Fin.natAdd (Sl.count + 1) i)
  let g : ComplexSpace (Sl.count + 1 + p) → ℂ := fun y => φ (L y)
  let U : Set (ComplexSpace (Sl.count + 1 + p)) :=
    Metric.ball 0 1
  let K : Set (ComplexSpace (Sl.count + 1 + p)) :=
    Metric.closedBall 0 1
  have hmrg : 0 < mrg := by
    dsimp [mrg]
    exact lt_min hρ' hη'
  have hRtR : 0 < Rt := by linarith
  have haBox : ‖profileAt R a‖ < ρ ∧
      ‖parameters a - center‖ < η := by
    simpa [profileAt, parameters, radialProfileBox] using ha
  have hbaseMono : ‖profileAt Rt a‖ ≤ ‖profileAt R a‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    have hfac : ‖(if 0 < additiveSlowWeight Sl i then
        (Real.rpow Rt (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)‖ ≤
        ‖(if 0 < additiveSlowWeight Sl i then
        (Real.rpow R (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)‖ := by
      by_cases hi : 0 < additiveSlowWeight Sl i
      · have hp : Real.rpow Rt (additiveSlowWeight Sl i : ℝ) ≤
            Real.rpow R (additiveSlowWeight Sl i : ℝ) :=
          Real.rpow_le_rpow (by linarith) hRR (by exact_mod_cast hi.le)
        simpa [hi, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hRtR.le _),
          abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R) _)] using hp
      · simp [hi]
    calc
      ‖a (Fin.castAdd p i) *
          (if 0 < additiveSlowWeight Sl i then
            (Real.rpow Rt (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)‖ =
          ‖a (Fin.castAdd p i)‖ *
            ‖(if 0 < additiveSlowWeight Sl i then
              (Real.rpow Rt (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)‖ := norm_mul _ _
      _ ≤ ‖a (Fin.castAdd p i)‖ *
            ‖(if 0 < additiveSlowWeight Sl i then
              (Real.rpow R (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)‖ :=
          mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
      _ = ‖a (Fin.castAdd p i) *
          (if 0 < additiveSlowWeight Sl i then
            (Real.rpow R (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)‖ :=
          (norm_mul _ _).symm
      _ ≤ ‖profileAt R a‖ := norm_le_pi_norm (profileAt R a) i
  have hbaseLt : ‖profileAt Rt a‖ < ρ := hbaseMono.trans_lt haBox.1
  have hslotScale (i : Fin (Sl.count + 1)) :
      c (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight Sl i then
          (Real.rpow Rt (additiveSlowWeight Sl i : ℝ) : ℂ) else 1) = (mrg : ℂ) := by
    by_cases hi : 0 < additiveSlowWeight Sl i
    · have hw : (slotWeight (Fin.castAdd p i) : ℝ) =
          (additiveSlowWeight Sl i : ℝ) := by
        simp [slotWeight, Fin.append_left, max_eq_left hi.le]
      have hc : c (Fin.castAdd p i) =
          (mrg / Real.rpow Rt (slotWeight (Fin.castAdd p i) : ℝ) : ℂ) := by
        simp [c, Fin.append_left]
      rw [if_pos hi, hc, hw]
      have hp : 0 < Real.rpow Rt (additiveSlowWeight Sl i : ℝ) :=
        Real.rpow_pos_of_pos hRtR _
      exact_mod_cast (show mrg / Real.rpow Rt (additiveSlowWeight Sl i : ℝ) *
        Real.rpow Rt (additiveSlowWeight Sl i : ℝ) = mrg by
          field_simp [ne_of_gt hp])
    · have hw : (slotWeight (Fin.castAdd p i) : ℝ) = 0 := by
        simp [slotWeight, Fin.append_left, max_eq_right (le_of_not_gt hi)]
      have hc : c (Fin.castAdd p i) =
          (mrg / Real.rpow Rt (slotWeight (Fin.castAdd p i) : ℝ) : ℂ) := by
        simp [c, Fin.append_left]
      rw [if_neg hi, hc, hw]
      simp
  have hmoveProfile (y : ComplexSpace (Sl.count + 1 + p))
      (hy : ‖y‖ ≤ 1) : ‖moveProfile y‖ ≤ mrg := by
    apply (pi_norm_le_iff_of_nonneg hmrg.le).2
    intro i
    have hcoord : ‖y (Fin.castAdd p i)‖ ≤ ‖y‖ := by
      simpa using norm_le_pi_norm y (Fin.castAdd p i)
    calc
      ‖(mrg : ℂ) * y (Fin.castAdd p i)‖ =
          mrg * ‖y (Fin.castAdd p i)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmrg]
      _ ≤ mrg * ‖y‖ := mul_le_mul_of_nonneg_left hcoord hmrg.le
      _ ≤ mrg * 1 := mul_le_mul_of_nonneg_left hy hmrg.le
      _ = mrg := by ring
  have hmoveParameters (y : ComplexSpace (Sl.count + 1 + p))
      (hy : ‖y‖ ≤ 1) : ‖moveParameters y‖ ≤ mrg := by
    apply (pi_norm_le_iff_of_nonneg hmrg.le).2
    intro i
    have hcoord : ‖y (Fin.natAdd (Sl.count + 1) i)‖ ≤ ‖y‖ := by
      simpa using norm_le_pi_norm y (Fin.natAdd (Sl.count + 1) i)
    calc
      ‖(mrg : ℂ) * y (Fin.natAdd (Sl.count + 1) i)‖ =
          mrg * ‖y (Fin.natAdd (Sl.count + 1) i)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmrg]
      _ ≤ mrg * ‖y‖ := mul_le_mul_of_nonneg_left hcoord hmrg.le
      _ ≤ mrg * 1 := mul_le_mul_of_nonneg_left hy hmrg.le
      _ = mrg := by ring
  have hprofileAffine (y : ComplexSpace (Sl.count + 1 + p)) :
      profileAt Rt (L y) = profileAt Rt a + moveProfile y := by
    funext i
    simp only [profileAt, L, D, Pi.add_apply, weightedDiagCLMB_applyB]
    rw [add_mul]
    have hterm :
        (c (Fin.castAdd p i) * y (Fin.castAdd p i)) *
            (if 0 < additiveSlowWeight Sl i then
              (Real.rpow Rt (additiveSlowWeight Sl i : ℝ) : ℂ) else 1) =
          (mrg : ℂ) * y (Fin.castAdd p i) := by
      calc
        _ = y (Fin.castAdd p i) *
            (c (Fin.castAdd p i) *
              (if 0 < additiveSlowWeight Sl i then
                (Real.rpow Rt (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)) := by ring
        _ = y (Fin.castAdd p i) * (mrg : ℂ) := by rw [hslotScale]
        _ = _ := by ring
    rw [hterm]
  have hparEq (y : ComplexSpace (Sl.count + 1 + p)) :
      parameters (L y) - center =
        (parameters a - center) + moveParameters y := by
    funext i
    simp [parameters, L, D, weightedDiagCLMB,
      moveParameters, c, Fin.append_right]
    ring
  have hmaps : ∀ y ∈ K,
      L y ∈ radialProfileBox Sl (center)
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
    have hpar : ‖parameters (L y) - center‖ < η + η' := by
      rw [hparEq]
      calc
        ‖parameters a - center + moveParameters y‖ ≤
            ‖parameters a - center‖ + ‖moveParameters y‖ := norm_add_le _ _
        _ < η + mrg := add_lt_add_of_lt_of_le haBox.2 (hmoveParameters y hyNorm)
        _ ≤ η + η' := add_le_add_right (min_le_right ρ' η') η
    simpa [radialProfileBox, profileAt, parameters] using And.intro hprof hpar
  have hmapsOpen : ∀ y ∈ U,
      L y ∈ radialProfileBox Sl (center)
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
  have hscaleJet := weightedJet_comp_affineB (U := U)
    (V := radialProfileBox Sl (center) (ρ + ρ') (η + η') Rt)
    Metric.isOpen_ball hφ a c hmapsOpen word (z := 0) (by simp [U, Metric.mem_ball])
  have hscaleJetNorm : ‖complexProfileJet word g 0‖ =
      ‖weightedWordScaleB c word‖ * ‖complexProfileJet word φ a‖ := by
    calc
      ‖complexProfileJet word g 0‖ =
          ‖weightedWordScaleB c word *
            complexProfileJet word φ (a + D 0)‖ := by
              simpa [g, L] using congrArg (fun z : ℂ => ‖z‖) hscaleJet
      _ = ‖weightedWordScaleB c word‖ *
          ‖complexProfileJet word φ (a + D 0)‖ := norm_mul _ _
      _ = ‖weightedWordScaleB c word‖ * ‖complexProfileJet word φ a‖ := by
          have hD0 : D 0 = 0 := by
            ext i
            simp [D, weightedDiagCLMB]
          rw [hD0, add_zero]
  have hslotNorm (i : Fin (Sl.count + 1 + p)) :
      ‖c i‖ = mrg / Real.rpow Rt (slotWeight i : ℝ) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · by_cases hj : 0 < additiveSlowWeight Sl j
      · have hw : (slotWeight (Fin.castAdd p j) : ℝ) =
            (additiveSlowWeight Sl j : ℝ) := by
          simp [slotWeight, Fin.append_left, max_eq_left hj.le]
        have hc : c (Fin.castAdd p j) =
            (mrg / Real.rpow Rt (slotWeight (Fin.castAdd p j) : ℝ) : ℂ) := by
          simp [c, Fin.append_left]
        rw [hc, hw]
        have hp : 0 < Real.rpow Rt (additiveSlowWeight Sl j : ℝ) :=
          Real.rpow_pos_of_pos hRtR _
        rw [norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hmrg, abs_of_pos hp]
      · have hw : (slotWeight (Fin.castAdd p j) : ℝ) = 0 := by
          simp [slotWeight, Fin.append_left, max_eq_right (le_of_not_gt hj)]
        have hc : c (Fin.castAdd p j) =
            (mrg / Real.rpow Rt (slotWeight (Fin.castAdd p j) : ℝ) : ℂ) := by
          simp [c, Fin.append_left]
        rw [hc, hw]
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmrg]
    · simp [c, slotWeight, Fin.append_right, Real.rpow_zero,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmrg]
  have hwordNorm : ∀ w : List (Fin (Sl.count + 1 + p)),
      ‖weightedWordScaleB c w‖ = mrg ^ w.length /
        Real.rpow Rt (radialJetWeight Sl w : ℝ) := by
    intro w
    induction w with
    | nil => simp [weightedWordScaleB, radialJetWeight]
    | cons i w ih =>
        have ih' : ‖(List.map c w).prod‖ =
            mrg ^ w.length / Real.rpow Rt (radialJetWeight Sl w : ℝ) := by
          simpa [weightedWordScaleB] using ih
        rw [weightedWordScaleB, List.map_cons, List.prod_cons, norm_mul,
          hslotNorm i, ih']
        have hweight : radialJetWeight Sl (i :: w) =
            slotWeight i + radialJetWeight Sl w := rfl
        rw [hweight]
        have hcombine : Real.rpow Rt (slotWeight i : ℝ) *
            Real.rpow Rt (radialJetWeight Sl w : ℝ) =
            Real.rpow Rt ((slotWeight i + radialJetWeight Sl w : ℚ) : ℝ) := by
          rw [show Real.rpow Rt (slotWeight i : ℝ) = Rt ^ (slotWeight i : ℝ) from rfl,
            show Real.rpow Rt (radialJetWeight Sl w : ℝ) =
              Rt ^ (radialJetWeight Sl w : ℝ) from rfl,
            show Real.rpow Rt ((slotWeight i + radialJetWeight Sl w : ℚ) : ℝ) =
              Rt ^ ((slotWeight i + radialJetWeight Sl w : ℚ) : ℝ) from rfl]
          rw [← Real.rpow_add hRtR]
          congr 1
          push_cast
          rfl
        have hA : 0 < Real.rpow Rt (slotWeight i : ℝ) := Real.rpow_pos_of_pos hRtR _
        have hB : 0 < Real.rpow Rt (radialJetWeight Sl w : ℝ) :=
          Real.rpow_pos_of_pos hRtR _
        rw [← hcombine]
        field_simp [ne_of_gt hmrg, ne_of_gt hA, ne_of_gt hB]
        rw [List.length_cons, pow_succ]
        ring
  have hscalePos : 0 < ‖weightedWordScaleB c word‖ := by
    rw [hwordNorm word]
    exact div_pos (pow_pos hmrg _) (Real.rpow_pos_of_pos hRtR _)
  have hproduct : ‖weightedWordScaleB c word‖ *
      ‖complexProfileJet word φ a‖ ≤ B * (word.length : ℝ) ^ word.length := by
    rw [← hscaleJetNorm]
    simpa using hjet
  have hquot : ‖complexProfileJet word φ a‖ ≤
      (B * (word.length : ℝ) ^ word.length) / ‖weightedWordScaleB c word‖ := by
    apply (le_div_iff₀ hscalePos).2
    simpa [mul_comm] using hproduct
  have hformula :
      (B * (word.length : ℝ) ^ word.length) / ‖weightedWordScaleB c word‖ =
        B * ((word.length : ℝ) / mrg) ^ word.length *
          Real.rpow Rt (radialJetWeight Sl word : ℝ) := by
    rw [hwordNorm word]
    have hpow : 0 < Real.rpow Rt (radialJetWeight Sl word : ℝ) :=
      Real.rpow_pos_of_pos hRtR _
    rw [div_pow]
    field_simp [ne_of_gt hmrg, ne_of_gt hpow]
  calc
    ‖complexProfileJet word φ a‖ ≤
        (B * (word.length : ℝ) ^ word.length) / ‖weightedWordScaleB c word‖ := hquot
    _ = B * ((word.length : ℝ) / mrg) ^ word.length *
        Real.rpow Rt (radialJetWeight Sl word : ℝ) := hformula
    _ = B * ((word.length : ℝ) / min ρ' η') ^ word.length *
        Real.rpow Rt (radialJetWeight Sl word : ℝ) := by rfl

private theorem radialProfileBox_anchor_subset (Sl : SlowProfileList) {p : ℕ}
    (center : ComplexSpace p) {ρ η R₁ R₂ : ℝ}
    (hR₁ : 1 ≤ R₁) (hR₁₂ : R₁ ≤ R₂) :
    radialProfileBox Sl center ρ η R₂ ⊆ radialProfileBox Sl center ρ η R₁ := by
  intro a ha
  simp only [radialProfileBox, Set.mem_setOf_eq] at ha ⊢
  rcases ha with ⟨haProf, haPar⟩
  refine ⟨?_, haPar⟩
  apply lt_of_le_of_lt ?_ haProf
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  have hfac :
      ‖(if 0 < additiveSlowWeight Sl i then
        (Real.rpow R₁ (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)‖ ≤
      ‖(if 0 < additiveSlowWeight Sl i then
        (Real.rpow R₂ (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)‖ := by
    by_cases hi : 0 < additiveSlowWeight Sl i
    · have hp : Real.rpow R₁ (additiveSlowWeight Sl i : ℝ) ≤
          Real.rpow R₂ (additiveSlowWeight Sl i : ℝ) :=
        Real.rpow_le_rpow (by linarith) hR₁₂ (by exact_mod_cast hi.le)
      simpa [hi, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R₁) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R₂) _)] using hp
    · simp [hi]
  calc
    ‖a (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight Sl i then
          (Real.rpow R₁ (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)‖ =
        ‖a (Fin.castAdd p i)‖ *
          ‖(if 0 < additiveSlowWeight Sl i then
            (Real.rpow R₁ (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)‖ := norm_mul _ _
    _ ≤ ‖a (Fin.castAdd p i)‖ *
          ‖(if 0 < additiveSlowWeight Sl i then
            (Real.rpow R₂ (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)‖ :=
        mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
    _ = ‖a (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight Sl i then
          (Real.rpow R₂ (additiveSlowWeight Sl i : ℝ) : ℂ) else 1)‖ := (norm_mul _ _).symm
    _ ≤ ‖fun j : Fin (Sl.count + 1) => a (Fin.castAdd p j) *
        (if 0 < additiveSlowWeight Sl j then
          (Real.rpow R₂ (additiveSlowWeight Sl j : ℝ) : ℂ) else 1)‖ :=
            norm_le_pi_norm
              (fun j : Fin (Sl.count + 1) => a (Fin.castAdd p j) *
                (if 0 < additiveSlowWeight Sl j then
                  (Real.rpow R₂ (additiveSlowWeight Sl j : ℝ) : ℂ) else 1)) i


set_option maxHeartbeats 8000000 in
/- Proof sketch: port of `Hilbert16.AdditiveA.anchored_jet_bound` (AdditiveA/LateralEngine.lean:37–304)
with `L.entry e upper q R (z, w, a)` replaced by `E upper q R z w a`, `L.geometry` by `G`, the box
`radialProfileBox S.slow (complexify S.parameterCenter) (ε ρL) (ε ηL)` by
`radialProfileBox Sl center ρ₁ η₁`, and the analyticity `entry_analytic` by `hE` (the polygon is
inside the domain, so `hE` is stated on the polygon directly). Steps: `Rt := min R (A * max ‖w‖ q)`;
`anchor_change_geometry G` gives `z ∈ innerRoom Rt`, `w ∈ polygon Rt` (and the same for every anchor
between `Rt` and `R`); split the jet of `E R - g R` at `a₀` into `jet (E R - E Rt) + jet (E Rt - g Rt)`
(`g R = g Rt` by `hg`); the second by `jet_le_weighted` on the box of `Rt` (`a₀` is in the box of
radii `(ρ, η)` at `R ⊆` that at `Rt`; Cauchy loss `(max 1 (D / min (ρ₁/2) (η₁/2)))^D`, weight
`Rt^wt ≤ (A max ‖w‖ q)^wt`); the first by `chain_telescope` over the dyadic anchors
`Rt, 2 Rt, …` up to `R`, each step by `jet_le_weighted` on the box of the larger anchor with `hneigh`,
and `R₁^(W D) exp (-κ R₁) ≤ C exp (-(κ/2) R₁)` (`exists_rpow_mul_exp_le`). -/
/-- Weighted jets of the difference between a family on the lateral layout and an
anchor-independent comparison family, from a bound at the anchor `min (R, A max (‖w‖, q))` and
exponentially small differences of neighbouring anchors beyond `A max (‖w‖, q)`.
Source: `06-additive.tex:562–726`. -/
theorem residual_anchored_jets (G : AdditiveLateralGeometry) (Sl : SlowProfileList) {p : ℕ}
    (center : ComplexSpace p) {ρ₁ η₁ ρ η : ℝ} (hρ₁ : 0 < ρ₁) (hη₁ : 0 < η₁) (hρ : 0 < ρ)
    (hρρ : ρ ≤ ρ₁ / 2) (hη : 0 < η) (hηη : η ≤ η₁ / 2) (κ : ℝ) (hκ : 0 < κ) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E g : Bool → ℝ → ℝ → ℂ → ℂ → ComplexSpace (Sl.count + 1 + p) → ℂ)
      (upper : Bool) (q R : ℝ) (z w : ℂ) (a₀ : ComplexSpace (Sl.count + 1 + p)) (A Bc Kn : ℝ)
      (word : List (Fin (Sl.count + 1 + p))),
      G.threshold < q → 4 * q < R → z ∈ G.innerRoom upper q R →
      w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper →
      ball w (G.padding / 2 * ‖w‖) ⊆ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper →
      a₀ ∈ radialProfileBox Sl center ρ η R → word.length ≤ D → 16 ≤ A → 0 ≤ Bc → 0 ≤ Kn →
      (∀ R₁ : ℝ, 4 * q < R₁ → R₁ ≤ R → z ∈ G.innerRoom upper q R₁ →
        w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R₁ upper →
        AnalyticOnNhd ℂ (E upper q R₁ z w) (radialProfileBox Sl center ρ₁ η₁ R₁) ∧
        AnalyticOnNhd ℂ (g upper q R₁ z w) (radialProfileBox Sl center ρ₁ η₁ R₁)) →
      (∀ R₁ R₂ : ℝ, 4 * q < R₁ → R₁ ≤ R₂ → R₂ ≤ R →
        z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R₁ upper →
        w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R₁ upper →
        ∀ a, g upper q R₂ z w a = g upper q R₁ z w a) →
      (∀ a ∈ radialProfileBox Sl center ρ₁ η₁ (min R (A * max ‖w‖ q)),
        ‖E upper q (min R (A * max ‖w‖ q)) z w a - g upper q (min R (A * max ‖w‖ q)) z w a‖ ≤ Bc) →
      (∀ R₁ R₂ : ℝ, 4 * q < R₁ → A * max ‖w‖ q ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
        z ∈ G.innerRoom upper q R₁ →
        w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R₁ upper →
        ∀ a ∈ radialProfileBox Sl center ρ₁ η₁ R₂,
        ‖E upper q R₂ z w a - E upper q R₁ z w a‖ ≤ Kn * Real.exp (-κ * R₁)) →
      ‖complexProfileJet word (fun a => E upper q R z w a - g upper q R z w a) a₀‖ ≤
        Bc * (max 1 (D / min (ρ₁ / 2) (η₁ / 2))) ^ D *
            (A * max ‖w‖ q) ^ (radialJetWeight Sl word : ℝ) +
          C * Kn * Real.exp (-(κ / 2) * (A * max ‖w‖ q)) := by
  classical
  set W := Hilbert16.AdditiveA.profileWeightSum Sl with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set m₂ := min (ρ₁ / 2) (η₁ / 2) with hm₂
  have hm₂0 : 0 < m₂ := lt_min (by positivity) (by positivity)
  obtain ⟨Cabs, hCabs, habs⟩ := Hilbert16.AdditiveA.exists_rpow_mul_exp_le
    (W * D) κ (by positivity) hκ
  set C₁ : ℝ := (max 1 (D / m₂)) ^ D * 2 ^ (W * D) * Cabs with hC₁
  have hC₁0 : 0 < C₁ := by
    have : 0 < max 1 (D / m₂) := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  have hden0 : 0 < 1 - Real.exp (-8 * κ) := by
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_strictMono (by nlinarith)
  set Ctail : ℝ := C₁ / (1 - Real.exp (-8 * κ)) with hCtail
  have hCtail0 : 0 < Ctail := by
    rw [hCtail]
    exact div_pos hC₁0 hden0
  refine ⟨Ctail, hCtail0, ?_⟩
  intro E g upper q R z w a₀ A Bc Kn word hq hR hzR hwR hballR ha₀ hD hA hBc hKn hE hg hcore hneigh
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq0 : 0 < q := by linarith
  set mx := max ‖w‖ q with hmx
  have hmxq : q ≤ mx := le_max_right _ _
  have hmxw : ‖w‖ ≤ mx := le_max_left _ _
  set Rt := min R (A * mx) with hRt
  have hRtR : Rt ≤ R := min_le_left _ _
  have hAmx : 16 * q ≤ A * mx := by
    calc
      16 * q ≤ A * q := mul_le_mul_of_nonneg_right hA hq0.le
      _ ≤ A * mx := mul_le_mul_of_nonneg_left hmxq (by linarith)
  have hRt4 : 4 * q < Rt := lt_min hR (by linarith)
  have hRt1 : 1 ≤ Rt := by linarith
  have hsmallRt : Rt = R ∨ 2 * ‖w‖ ≤ Rt := by
    rcases le_total R (A * mx) with h | h
    · left; exact min_eq_left h
    · right; rw [hRt, min_eq_right h]; nlinarith [norm_nonneg w]
  obtain ⟨hzRt, hwRt, hballRt⟩ :=
    Hilbert16.AdditiveA.anchor_change_geometry G hq1 hRt4 hRtR hzR hwR hballR hsmallRt
  set n := word.length with hn
  have hwt := Hilbert16.AdditiveA.radialJetWeight_bounds Sl word
  set wt : ℝ := (radialJetWeight Sl word : ℝ) with hwtdef
  have hwtW : wt ≤ W * D :=
    hwt.2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hW0)
  have hboxρ : ∀ (ρ₁ ρ₂ η₁ η₂ R₁ : ℝ), ρ₁ ≤ ρ₂ → η₁ ≤ η₂ →
      radialProfileBox Sl center ρ₁ η₁ R₁ ⊆ radialProfileBox Sl center ρ₂ η₂ R₁ :=
    fun ρ₁ ρ₂ η₁ η₂ R₁ h1 h2 y hy =>
      ⟨lt_of_lt_of_le hy.1 h1, lt_of_lt_of_le hy.2 h2⟩
  have hboxR : ∀ ρ₁ η₁ R₁ R₂ : ℝ, 0 < ρ₁ → 0 < η₁ → 1 ≤ R₁ → R₁ ≤ R₂ →
      radialProfileBox Sl center ρ₁ η₁ R₂ ⊆ radialProfileBox Sl center ρ₁ η₁ R₁ :=
    fun ρ₁ η₁ R₁ R₂ _ _ h3 h4 => radialProfileBox_anchor_subset Sl center h3 h4
  have hopen : ∀ ρ₁ η₁ R₁ : ℝ, IsOpen (radialProfileBox Sl center ρ₁ η₁ R₁) :=
    fun ρ₁ η₁ R₁ => Hilbert16.AdditivePrimitives.isOpen_radialProfileBox (S := Sl) center _ _ _
  have hρfull : ρ ≤ ρ₁ := hρρ.trans (by linarith)
  have hηfull : η ≤ η₁ := hηη.trans (by linarith)
  have ha₀Rt : a₀ ∈ radialProfileBox Sl center ρ₁ η₁ Rt :=
    hboxR _ _ _ _ hρ₁ hη₁ hRt1 hRtR
      (hboxρ _ _ _ _ _ hρfull hηfull ha₀)
  have hentry : ∀ R₁ : ℝ, 4 * q < R₁ → R₁ ≤ R →
      z ∈ G.innerRoom upper q R₁ →
      w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R₁ upper →
      AnalyticOnNhd ℂ (E upper q R₁ z w) (radialProfileBox Sl center ρ₁ η₁ R₁) ∧
        AnalyticOnNhd ℂ (g upper q R₁ z w) (radialProfileBox Sl center ρ₁ η₁ R₁) := by
    intro R₁ hR₁ hR₁R hz₁ hw₁
    exact hE R₁ hR₁ hR₁R hz₁ hw₁
  set φ : ComplexSpace (Sl.count + 1 + p) → ℂ :=
    fun a => E upper q Rt z w a - g upper q Rt z w a with hφdef
  have hρ' : 0 < ρ₁ / 2 := by positivity
  have hη' : 0 < η₁ / 2 := by positivity
  have hφan : AnalyticOnNhd ℂ φ
      (radialProfileBox Sl center (ρ + ρ₁ / 2) (η + η₁ / 2) Rt) := by
    intro a ha
    have haFull : a ∈ radialProfileBox Sl center ρ₁ η₁ Rt :=
      hboxρ _ _ _ _ _ (by linarith [hρρ]) (by linarith [hηη]) ha
    exact ((hentry Rt hRt4 hRtR hzRt hwRt).1 a haFull).sub
      ((hentry Rt hRt4 hRtR hzRt hwRt).2 a haFull)
  have hφB : ∀ a ∈ radialProfileBox Sl center (ρ + ρ₁ / 2) (η + η₁ / 2) Rt,
      ‖φ a‖ ≤ Bc := by
    intro a ha
    have haFull : a ∈ radialProfileBox Sl center ρ₁ η₁ Rt :=
      hboxρ _ _ _ _ _ (by linarith [hρρ]) (by linarith [hηη]) ha
    exact hcore a haFull
  have hcorejet := jet_le_weighted_general Sl center hρ' hη' hRt1 hRtR hφan hφB ha₀ word
  have hgeq : ∀ a, g upper q R z w a = g upper q Rt z w a :=
    hg Rt R hRt4 hRtR le_rfl hzRt.1 hwRt
  set Φ : ℝ → ℂ := fun R' =>
    complexProfileJet word (fun a => E upper q R' z w a) a₀ with hΦdef
  have hchain : ‖Φ R - Φ Rt‖ ≤ Ctail * Kn * Real.exp (-(κ / 2) * (A * mx)) := by
    rcases le_total R (A * mx) with hle | hle
    · have heq : Rt = R := min_eq_left hle
      rw [heq, sub_self, norm_zero]
      positivity
    have hRtA : Rt = A * mx := min_eq_right hle
    have hstep : ∀ R₁ R₂ : ℝ, Rt ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ → R₂ ≤ R →
        ‖Φ R₂ - Φ R₁‖ ≤ C₁ * Kn * Real.exp (-(κ / 2) * R₁) := by
      intro R₁ R₂ h1 h2 h3 h4
      have hR₁4 : 4 * q < R₁ := lt_of_lt_of_le hRt4 h1
      have hR₂4 : 4 * q < R₂ := lt_of_lt_of_le hR₁4 h2
      have hR₁1 : 1 ≤ R₁ := by linarith
      have hR₁R : R₁ ≤ R := h2.trans h4
      have h2w : 2 * ‖w‖ ≤ R₁ := by
        rw [hRtA] at h1
        nlinarith [norm_nonneg w]
      obtain ⟨hz₁, hw₁, -⟩ :=
        Hilbert16.AdditiveA.anchor_change_geometry G hq1 hR₁4 hR₁R hzR hwR hballR (Or.inr h2w)
      obtain ⟨hz₂, hw₂, -⟩ :=
        Hilbert16.AdditiveA.anchor_change_geometry G hq1 hR₂4 h4 hzR hwR hballR
          (Or.inr (by linarith))
      have ha₀R₂ : a₀ ∈ radialProfileBox Sl center ρ η R₂ :=
        hboxR _ _ _ _ hρ hη (by linarith) h4 ha₀
      have ha₀R₂full : a₀ ∈ radialProfileBox Sl center ρ₁ η₁ R₂ :=
        hboxR _ _ _ _ hρ₁ hη₁ (by linarith) h4
          (hboxρ _ _ _ _ _ hρfull hηfull ha₀)
      have hsub := Hilbert16.AdditivePrimitives.complexProfileJet_sub (hopen ρ₁ η₁ R₂)
        (hentry R₂ hR₂4 h4 hz₂ hw₂).1
        (fun a ha => (hentry R₁ hR₁4 hR₁R hz₁ hw₁).1 a
          (hboxR _ _ _ _ hρ₁ hη₁ hR₁1 h2 ha)) word ha₀R₂full
      have hdan : AnalyticOnNhd ℂ (fun a => E upper q R₂ z w a - E upper q R₁ z w a)
          (radialProfileBox Sl center (ρ + ρ₁ / 2) (η + η₁ / 2) R₂) := by
        intro a ha
        have haFull : a ∈ radialProfileBox Sl center ρ₁ η₁ R₂ :=
          hboxρ _ _ _ _ _ (by linarith [hρρ]) (by linarith [hηη]) ha
        exact ((hentry R₂ hR₂4 h4 hz₂ hw₂).1 a haFull).sub
          ((hentry R₁ hR₁4 hR₁R hz₁ hw₁).1 a
            (hboxR _ _ _ _ hρ₁ hη₁ hR₁1 h2 haFull))
      have hdB : ∀ a ∈ radialProfileBox Sl center (ρ + ρ₁ / 2) (η + η₁ / 2) R₂,
          ‖E upper q R₂ z w a - E upper q R₁ z w a‖ ≤ Kn * Real.exp (-κ * R₁) := by
        intro a ha
        have haFull : a ∈ radialProfileBox Sl center ρ₁ η₁ R₂ :=
          hboxρ _ _ _ _ _ (by linarith [hρρ]) (by linarith [hηη]) ha
        exact hneigh R₁ R₂ hR₁4 (by rw [hRtA] at h1; exact h1) h2 h3 hz₁ hw₁ a haFull
      have hR₂1 : 1 ≤ R₂ := le_trans hR₁1 h2
      have hj := jet_le_weighted_general Sl center hρ' hη' hR₂1 h4 hdan hdB ha₀ word
      simp only [hΦdef]
      rw [← hsub]
      refine hj.trans ?_
      have hnm : ((n : ℝ) / m₂) ^ n ≤ (max 1 (D / m₂)) ^ D := by
        have h0 : 0 ≤ (n : ℝ) / m₂ := by positivity
        have h1' : (n : ℝ) / m₂ ≤ max 1 (D / m₂) := by
          refine le_trans ?_ (le_max_right _ _)
          exact div_le_div₀ (by positivity) (by exact_mod_cast hD) hm₂0 (le_rfl : m₂ ≤ m₂)
        calc
          ((n : ℝ) / m₂) ^ n ≤ (max 1 (D / m₂)) ^ n := pow_le_pow_left₀ h0 h1' n
          _ ≤ (max 1 (D / m₂)) ^ D := pow_le_pow_right₀ (le_max_left _ _) hD
      have hR₂w : Real.rpow R₂ wt ≤ 2 ^ (W * D) * Real.rpow R₁ (W * D) := by
        calc
          Real.rpow R₂ wt ≤ Real.rpow R₂ (W * D) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hwtW
          _ ≤ Real.rpow (2 * R₁) (W * D) :=
            Real.rpow_le_rpow (by linarith) h3 (by positivity)
          _ = 2 ^ (W * D) * Real.rpow R₁ (W * D) := by
            exact Real.mul_rpow (by norm_num) (by linarith)
      have hab := habs R₁ hR₁1
      have he : -(κ / 2) * R₁ = -(κ / 2 * R₁) := by ring
      calc
        Kn * Real.exp (-κ * R₁) * ((n : ℝ) / m₂) ^ n * Real.rpow R₂ wt
            ≤ Kn * Real.exp (-κ * R₁) * (max 1 (D / m₂)) ^ D *
                (2 ^ (W * D) * Real.rpow R₁ (W * D)) := by
              gcongr
              exact Real.rpow_nonneg (by linarith) _
        _ = Kn * (max 1 (D / m₂)) ^ D * 2 ^ (W * D) *
              (Real.rpow R₁ (W * D) * Real.exp (-(κ * R₁))) := by
              rw [show -κ * R₁ = -(κ * R₁) by ring]
              ring
        _ ≤ Kn * (max 1 (D / m₂)) ^ D * 2 ^ (W * D) *
              (Cabs * Real.exp (-(κ / 2 * R₁))) := by
              exact mul_le_mul_of_nonneg_left hab (by positivity)
        _ = C₁ * Kn * Real.exp (-(κ / 2) * R₁) := by
              rw [hC₁, he]
              ring
    have ht := Hilbert16.AdditiveA.chain_telescope (Φ := Φ) (R₀ := Rt) (R := R)
      (A := C₁ * Kn) (κ := κ / 2) (by linarith) hRtR (by positivity) (by linarith) hstep
    have hRt16 : 16 ≤ Rt := by
      rw [hRtA]
      have hmx1 : 1 ≤ mx := le_trans (by linarith) hmxq
      have hA0 : 0 ≤ A := by linarith
      have hAprod : A ≤ A * mx := by
        nlinarith [mul_nonneg hA0 (show 0 ≤ mx - 1 by linarith)]
      linarith
    have hκ16 : κ * 16 ≤ κ * Rt := mul_le_mul_of_nonneg_left hRt16 hκ.le
    have hexpArg : -(κ / 2) * Rt ≤ -8 * κ := by nlinarith [hκ16]
    have hexp : Real.exp (-(κ / 2) * Rt) ≤ Real.exp (-8 * κ) :=
      Real.exp_le_exp.mpr hexpArg
    have hden : 1 - Real.exp (-8 * κ) ≤ 1 - Real.exp (-(κ / 2) * Rt) := by linarith
    have hdenRt : 0 < 1 - Real.exp (-(κ / 2) * Rt) := lt_of_lt_of_le hden0 hden
    have hnum : 0 ≤ C₁ * Kn * Real.exp (-(κ / 2) * Rt) := by positivity
    have hquotEq :
        (C₁ * Kn * Real.exp (-(κ / 2) * Rt)) / (1 - Real.exp (-8 * κ)) =
          Ctail * Kn * Real.exp (-(κ / 2) * Rt) := by
      rw [hCtail]
      ring
    have hchain₀ : ‖Φ R - Φ Rt‖ ≤
        (C₁ * Kn * Real.exp (-(κ / 2) * Rt)) /
          (1 - Real.exp (-(κ / 2) * Rt)) := by
      simpa [mul_div_assoc] using ht
    calc
      ‖Φ R - Φ Rt‖ ≤
          (C₁ * Kn * Real.exp (-(κ / 2) * Rt)) /
            (1 - Real.exp (-(κ / 2) * Rt)) := hchain₀
      _ ≤ (C₁ * Kn * Real.exp (-(κ / 2) * Rt)) / (1 - Real.exp (-8 * κ)) :=
          div_le_div_of_nonneg_left hnum hden0 hden
      _ = Ctail * Kn * Real.exp (-(κ / 2) * Rt) := hquotEq
      _ = Ctail * Kn * Real.exp (-(κ / 2) * (A * mx)) := by rw [hRtA]
  have hsplit : complexProfileJet word (fun a => E upper q R z w a - g upper q R z w a) a₀ =
      complexProfileJet word φ a₀ + (Φ R - Φ Rt) := by
    have hRmem : a₀ ∈ radialProfileBox Sl center ρ η R := ha₀
    have hER := (hentry R hR le_rfl hzR hwR).1
    have hgR := (hentry R hR le_rfl hzR hwR).2
    have h1 := Hilbert16.AdditivePrimitives.complexProfileJet_sub (hopen ρ η R)
      (fun a ha => hER a (hboxρ _ _ _ _ _ hρfull hηfull ha))
      (fun a ha => hgR a (hboxρ _ _ _ _ _ hρfull hηfull ha)) word hRmem
    have ha₀RtBase : a₀ ∈ radialProfileBox Sl center ρ η Rt :=
      hboxR _ _ _ _ hρ hη hRt1 hRtR ha₀
    have h2 := Hilbert16.AdditivePrimitives.complexProfileJet_sub (hopen ρ η Rt)
      (fun a ha => (hentry Rt hRt4 hRtR hzRt hwRt).1 a
        (hboxρ _ _ _ _ _ hρfull hηfull ha))
      (fun a ha => (hentry Rt hRt4 hRtR hzRt hwRt).2 a
        (hboxρ _ _ _ _ _ hρfull hηfull ha)) word ha₀RtBase
    have hgfun : (fun a => g upper q R z w a) = (fun a => g upper q Rt z w a) := funext hgeq
    have hgjet : complexProfileJet word (g upper q R z w) a₀ =
        complexProfileJet word (g upper q Rt z w) a₀ :=
      congrArg (fun f : ComplexSpace (Sl.count + 1 + p) → ℂ => complexProfileJet word f a₀) hgfun
    rw [h1, hφdef, h2, hgjet]
    simp only [hΦdef]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ hchain)
  refine hcorejet.trans ?_
  have hnm : ((n : ℝ) / m₂) ^ n ≤ (max 1 (D / m₂)) ^ D := by
    have h0 : 0 ≤ (n : ℝ) / m₂ := by positivity
    have h1' : (n : ℝ) / m₂ ≤ max 1 (D / m₂) := by
      refine le_trans ?_ (le_max_right _ _)
      exact div_le_div₀ (by positivity) (by exact_mod_cast hD) hm₂0 (le_rfl : m₂ ≤ m₂)
    calc
      ((n : ℝ) / m₂) ^ n ≤ (max 1 (D / m₂)) ^ n := pow_le_pow_left₀ h0 h1' n
      _ ≤ (max 1 (D / m₂)) ^ D := pow_le_pow_right₀ (le_max_left _ _) hD
  have hRtw : Real.rpow Rt wt ≤ Real.rpow (A * mx) wt :=
    Real.rpow_le_rpow (by linarith) (min_le_right _ _) hwt.1
  calc
    Bc * ((n : ℝ) / m₂) ^ n * Real.rpow Rt wt ≤
        Bc * (max 1 (D / m₂)) ^ D * (A * mx) ^ wt := by
          have hfirst : Bc * ((n : ℝ) / m₂) ^ n ≤
              Bc * (max 1 (D / m₂)) ^ D := mul_le_mul_of_nonneg_left hnm hBc
          have hpow0 : 0 ≤ Real.rpow Rt wt := Real.rpow_nonneg (by linarith) _
          calc
            Bc * ((n : ℝ) / m₂) ^ n * Real.rpow Rt wt ≤
                (Bc * (max 1 (D / m₂)) ^ D) * Real.rpow Rt wt :=
              mul_le_mul_of_nonneg_right hfirst hpow0
            _ ≤ (Bc * (max 1 (D / m₂)) ^ D) * Real.rpow (A * mx) wt :=
              mul_le_mul_of_nonneg_left hRtw (by positivity)
    _ = _ := rfl

end Hilbert16.AdditiveB
