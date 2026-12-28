import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.PackageProofs.FiniteChildIsolation.Coupling.SeamValues
/-!
# Directional derivative bounds for a collar transition

A single bound for the derivative of the real transition controls both
coordinate derivatives of the actual complex-valued cutoff.
Source: 03-separation.tex:270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.Coupling

open Set Filter Hilbert16.Blueprint
open scoped Topology

private lemma fderiv_eq_deriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z v : ℂ} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ f z v = deriv (fun t : ℝ => f (z + t • v)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℝ) z).add h1
    rw [zero_add] at h2
    exact h2
  have hline_diff : DifferentiableAt ℝ (fun t : ℝ => z + t • v) 0 := hline.differentiableAt
  have e0 : (fun t : ℝ => z + t • v) 0 = z := by simp
  have hf0 : DifferentiableAt ℝ f ((fun t : ℝ => z + t • v) 0) := by
    rw [e0]; exact hf
  have hcomp := fderiv_comp_deriv (f := fun t : ℝ => z + t • v) (x := 0) hf0 hline_diff
  simp only [zero_smul, add_zero] at hcomp
  rw [hline.deriv] at hcomp
  simpa only [Function.comp_def] using hcomp.symm

open scoped Topology in
theorem smoothTransition_deriv_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (WithTop.coe_le_coe.2 le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with x hx
      exact Real.smoothTransition.zero_of_nonpos hx.le
    rw [heq.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  · rcases lt_or_ge 1 t with ht1 | ht1
    · have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht1] with x hx
        exact Real.smoothTransition.one_of_one_le hx.le
      rw [heq.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
    · have hmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht, ht1⟩
      have h := hM t hmem
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)

open scoped Topology in
private lemma seamCutoffValue_differentiableAt {sign : Bool} {g w : ℝ → ℝ} {S : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi S))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi S))
    (hw_pos : ∀ u, S < u → 0 < w u)
    {z : ℂ} (hz : S < z.re) :
    DifferentiableAt ℝ (seamCutoffValue sign g w) z := by
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) (seamCutoffValue sign g w) {w : ℂ | S < w.re} :=
    seamCutoffValue_contDiffOn hg hw hw_pos
  have hopen : IsOpen {w : ℂ | S < w.re} := isOpen_Ioi.preimage Complex.reCLM.continuous
  exact (hdiff.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hz)

open scoped Topology in
private lemma fderiv_seamCutoffValue_norm_le {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    {sign : Bool} {g w : ℝ → ℝ} {S : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi S))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi S))
    (hw_pos : ∀ u, S < u → 0 < w u)
    {z v : ℂ} (hz : S < z.re)
    {H' : ℝ}
    (hH : HasDerivAt (fun t : ℝ => (1 : ℝ) / 2 +
      (signedHeight sign (z + t • v) - g (z + t • v).re) / w (z + t • v).re) H' 0) :
    ‖fderiv ℝ (seamCutoffValue sign g w) z v‖ ≤ M * |H'| := by
  have hdiff : DifferentiableAt ℝ (seamCutoffValue sign g w) z :=
    seamCutoffValue_differentiableAt hg hw hw_pos hz
  rw [fderiv_eq_deriv_comp hdiff]
  let H := fun t : ℝ => (1 : ℝ) / 2 +
    (signedHeight sign (z + t • v) - g (z + t • v).re) / w (z + t • v).re
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (H 0)) (H 0) :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (H 0)).hasDerivAt
  have hcomp : HasDerivAt (Real.smoothTransition ∘ H) (deriv Real.smoothTransition (H 0) * H') 0 :=
    hst.comp 0 hH
  have hofReal : HasDerivAt (fun t => ((Real.smoothTransition (H t) : ℝ) : ℂ))
      ((deriv Real.smoothTransition (H 0) * H' : ℝ) : ℂ) 0 :=
    HasDerivAt.ofReal_comp hcomp
  have heq : (fun t : ℝ => seamCutoffValue sign g w (z + t • v)) =
      fun t => ((Real.smoothTransition (H t) : ℝ) : ℂ) := rfl
  rw [heq, hofReal.deriv]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM (H 0)) (abs_nonneg _)

private lemma abs_lateralSign (sign : Bool) : |lateralSign sign| = 1 := by
  cases sign <;> simp [lateralSign]

private lemma hasDerivAt_slice_I (sign : Bool) (g w : ℝ → ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => (1 : ℝ) / 2 +
      (signedHeight sign (z + t • Complex.I) - g (z + t • Complex.I).re) / w (z + t • Complex.I).re)
      (lateralSign sign / w z.re) 0 := by
  have heq : (fun t : ℝ => (1 : ℝ) / 2 +
      (signedHeight sign (z + t • Complex.I) - g (z + t • Complex.I).re) / w (z + t • Complex.I).re) =
      (fun t : ℝ => (1 : ℝ) / 2 + (signedHeight sign z - g z.re) / w z.re + t * (lateralSign sign / w z.re)) := by
    ext t
    simp only [Complex.add_re, Complex.smul_re, Complex.I_re,
      Complex.add_im, Complex.smul_im, Complex.I_im, signedHeight]
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ => t * (lateralSign sign / w z.re))
      (lateralSign sign / w z.re) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (lateralSign sign / w z.re)
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ) / 2 + (signedHeight sign z - g z.re) / w z.re) 0 0 :=
    hasDerivAt_const 0 _
  have hsum := hconst.add hlin
  rw [zero_add] at hsum
  exact hsum

private lemma fderiv_seamCutoffValue_norm_I_le {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    {sign : Bool} {g w : ℝ → ℝ} {S : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi S))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi S))
    (hw_pos : ∀ u, S < u → 0 < w u)
    {z : ℂ} (hz : S < z.re) :
    ‖fderiv ℝ (seamCutoffValue sign g w) z Complex.I‖ ≤ M / w z.re := by
  have hH := hasDerivAt_slice_I sign g w z
  have hbound := fderiv_seamCutoffValue_norm_le hM hg hw hw_pos hz hH
  have hpos : 0 < w z.re := hw_pos z.re hz
  have habs : |lateralSign sign / w z.re| = 1 / w z.re := by
    rw [abs_div, abs_lateralSign, abs_of_pos hpos]
  rw [habs] at hbound
  rw [div_eq_mul_one_div]
  exact hbound

private lemma hasDerivAt_slice_one (sign : Bool) {g w : ℝ → ℝ} {S : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi S))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi S))
    (hw_pos : ∀ u, S < u → 0 < w u)
    {z : ℂ} (hz : S < z.re) :
    HasDerivAt (fun t : ℝ => (1 : ℝ) / 2 +
      (signedHeight sign (z + t • (1 : ℂ)) - g (z + t • (1 : ℂ)).re) / w (z + t • (1 : ℂ)).re)
      ((- deriv g z.re * w z.re - (signedHeight sign z - g z.re) * deriv w z.re) / (w z.re) ^ 2) 0 := by
  have hg_diff : DifferentiableAt ℝ g z.re :=
    (hg.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hz)
  have hw_diff : DifferentiableAt ℝ w z.re :=
    (hw.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hz)
  have hshift : HasDerivAt (fun t : ℝ => z.re + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add z.re
  have hg0 : HasDerivAt g (deriv g z.re) ((fun t : ℝ => z.re + t) 0) := by
    simpa using hg_diff.hasDerivAt
  have hw0 : HasDerivAt w (deriv w z.re) ((fun t : ℝ => z.re + t) 0) := by
    simpa using hw_diff.hasDerivAt
  have hg_comp : HasDerivAt (fun t : ℝ => g (z.re + t)) (deriv g z.re) 0 := by
    have h := hg0.comp 0 hshift
    simpa only [Function.comp_def, mul_one] using h
  have hw_comp : HasDerivAt (fun t : ℝ => w (z.re + t)) (deriv w z.re) 0 := by
    have h := hw0.comp 0 hshift
    simpa only [Function.comp_def, mul_one] using h
  have hnum := (hasDerivAt_const 0 (signedHeight sign z)).sub hg_comp
  have hpos0 : w ((fun t : ℝ => z.re + t) 0) ≠ 0 := by
    have : 0 < w z.re := hw_pos z.re hz
    simpa using this.ne'
  have hquot := hnum.div hw_comp hpos0
  have hH := (hasDerivAt_const 0 ((1 : ℝ) / 2)).add hquot
  have heq : (fun t : ℝ => (1 : ℝ) / 2 +
      (signedHeight sign (z + t • (1 : ℂ)) - g (z + t • (1 : ℂ)).re) / w (z + t • (1 : ℂ)).re) =
      ((fun _ => (1 : ℝ) / 2) +
        ((fun _ => signedHeight sign z) - (fun t => g (z.re + t))) / (fun t => w (z.re + t))) := by
    ext t
    simp only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one,
      signedHeight, Complex.add_im, Complex.smul_im, Complex.one_im, mul_zero, add_zero,
      Pi.add_apply, Pi.div_apply, Pi.sub_apply]
  rw [heq]
  convert hH using 1
  simp only [zero_add, zero_sub, add_zero, Pi.sub_apply]

private lemma quotient_deriv_abs_le (A B C W cw : ℝ) (hW : 0 < W) (hB : |B| ≤ cw) :
    |(-A * W - B * C) / W ^ 2| ≤ (|A| + cw * |C| / W) / W := by
  have hW2 : 0 < W ^ 2 := pow_pos hW 2
  rw [abs_div, abs_of_pos hW2]
  have htri : |-A * W - B * C| ≤ |A| * W + cw * |C| := by
    calc |-A * W - B * C|
        = |- (A * W + B * C)| := by ring_nf
      _ = |A * W + B * C| := abs_neg _
      _ ≤ |A * W| + |B * C| := abs_add_le _ _
      _ = |A| * |W| + |B| * |C| := by rw [abs_mul, abs_mul]
      _ = |A| * W + |B| * |C| := by rw [abs_of_pos hW]
      _ ≤ |A| * W + cw * |C| := by
          nlinarith [abs_nonneg C]
  have hdiv : (|A| * W + cw * |C|) / W ^ 2 = (|A| + cw * |C| / W) / W := by
    have : W ≠ 0 := hW.ne'
    field_simp
  have hstep := div_le_div_of_nonneg_right htri hW2.le
  rw [hdiv] at hstep
  exact hstep

private lemma fderiv_seamCutoffValue_norm_one_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    {sign : Bool} {g w : ℝ → ℝ} {S : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi S))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi S))
    (hw_pos : ∀ u, S < u → 0 < w u)
    {z : ℂ} (hz : S < z.re) {cw : ℝ} (hB : |signedHeight sign z - g z.re| ≤ cw) :
    ‖fderiv ℝ (seamCutoffValue sign g w) z 1‖ ≤
      M * (|deriv g z.re| + cw * |deriv w z.re| / w z.re) / w z.re := by
  have hH := hasDerivAt_slice_one sign hg hw hw_pos hz
  have hbound := fderiv_seamCutoffValue_norm_le hM hg hw hw_pos hz hH
  have hpos : 0 < w z.re := hw_pos z.re hz
  have hle := quotient_deriv_abs_le (deriv g z.re) (signedHeight sign z - g z.re)
    (deriv w z.re) (w z.re) cw hpos hB
  calc ‖fderiv ℝ (seamCutoffValue sign g w) z 1‖
      ≤ M * |(-deriv g z.re * w z.re - (signedHeight sign z - g z.re) * deriv w z.re) / (w z.re) ^ 2| :=
        hbound
    _ ≤ M * ((|deriv g z.re| + cw * |deriv w z.re| / w z.re) / w z.re) :=
        mul_le_mul_of_nonneg_left hle hM0
    _ = M * (|deriv g z.re| + cw * |deriv w z.re| / w z.re) / w z.re := by ring

theorem fderiv_seamCutoffValue_bound {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    {sign : Bool} {g w : ℝ → ℝ} {S : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi S))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi S))
    (hw_pos : ∀ u, S < u → 0 < w u)
    {z : ℂ} (hz : S < z.re) {cw : ℝ → ℝ} (hcw_nonneg : 0 ≤ cw z.re)
    (hB : |signedHeight sign z - g z.re| ≤ cw z.re)
    {dir : ℂ} (hdir : dir ∈ ({1, Complex.I} : Finset ℂ)) :
    logPlusNorm (fderiv ℝ (seamCutoffValue sign g w) z dir) ≤
      Real.log (max 1 (M * (1 + |deriv g z.re| + cw z.re * |deriv w z.re| / w z.re) / w z.re)) := by
  have hpos : 0 < w z.re := hw_pos z.re hz
  have hK_nonneg : 0 ≤ M * (1 + |deriv g z.re| + cw z.re * |deriv w z.re| / w z.re) / w z.re := by
    have hnum : 0 ≤ 1 + |deriv g z.re| + cw z.re * |deriv w z.re| / w z.re := by
      have : 0 ≤ cw z.re * |deriv w z.re| / w z.re := by
        exact div_nonneg (mul_nonneg hcw_nonneg (abs_nonneg _)) hpos.le
      linarith [abs_nonneg (deriv g z.re)]
    exact div_nonneg (mul_nonneg hM0 hnum) hpos.le
  have hnorm_le : ‖fderiv ℝ (seamCutoffValue sign g w) z dir‖ ≤
      M * (1 + |deriv g z.re| + cw z.re * |deriv w z.re| / w z.re) / w z.re := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdir
    rcases hdir with rfl | rfl
    · have h1 := fderiv_seamCutoffValue_norm_one_le (sign := sign) hM0 hM hg hw hw_pos hz hB
      refine h1.trans ?_
      have hle : |deriv g z.re| + cw z.re * |deriv w z.re| / w z.re ≤
          1 + |deriv g z.re| + cw z.re * |deriv w z.re| / w z.re := by linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hM0) hpos.le
    · have hI := fderiv_seamCutoffValue_norm_I_le (sign := sign) hM hg hw hw_pos hz
      refine hI.trans ?_
      have hle : (1 : ℝ) ≤ 1 + |deriv g z.re| + cw z.re * |deriv w z.re| / w z.re := by
        have : 0 ≤ cw z.re * |deriv w z.re| / w z.re := by
          exact div_nonneg (mul_nonneg hcw_nonneg (abs_nonneg _)) hpos.le
        linarith [abs_nonneg (deriv g z.re)]
      calc M / w z.re
          = M * 1 / w z.re := by ring
        _ ≤ M * (1 + |deriv g z.re| + cw z.re * |deriv w z.re| / w z.re) / w z.re :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hM0) hpos.le
  unfold logPlusNorm
  have hmax : max 1 ‖fderiv ℝ (seamCutoffValue sign g w) z dir‖ ≤
      max 1 (M * (1 + |deriv g z.re| + cw z.re * |deriv w z.re| / w z.re) / w z.re) :=
    max_le_max le_rfl hnorm_le
  exact Real.log_le_log (by positivity) hmax

end Hilbert16.PackageProofs.FiniteChildIsolation.Coupling
