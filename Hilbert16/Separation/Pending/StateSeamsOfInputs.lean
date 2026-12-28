import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SeamCutoffs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.StateSeams
/-!
# Seam cutoffs from a slope bound and a smooth width

If the good contours of a state have eventually exponentially bounded slopes and
its collars contain smooth widths with exponentially bounded derivatives and
reciprocals, the smooth seam cutoffs centred at the good contours have
derivatives eventually `exp (O(referenceLog))`, a vanishing fraction of the join
cost.
Source: 03-separation.tex:270–294, 379–411.
-/

noncomputable section

namespace Hilbert16.Separation

open scoped Topology
open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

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
private lemma smoothTransition_deriv_bounded :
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

private lemma fderiv_seamCutoffValue_bound {M : ℝ} (hM0 : 0 ≤ M)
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

open scoped Topology in
private lemma poly2_exp_neg_tendsto (N : ℕ) :
    Tendsto (fun t : ℝ => t ^ 2 * (1 + Real.log t) ^ N * Real.exp (-t)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 2))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have : 0 ≤ Real.log t := Real.log_nonneg ht
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hpos : (0 : ℝ) ≤ 1 + Real.log t := by
      have : 0 ≤ Real.log t := Real.log_nonneg ht
      linarith
    have hle : 1 + Real.log t ≤ t := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)
      linarith
    have hpow : (1 + Real.log t) ^ N ≤ t ^ N := pow_le_pow_left₀ hpos hle N
    have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    calc t ^ 2 * (1 + Real.log t) ^ N * Real.exp (-t)
        = t ^ 2 * ((1 + Real.log t) ^ N * Real.exp (-t)) := by ring
      _ ≤ t ^ 2 * (t ^ N * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hexp) (by positivity)
      _ = t ^ (N + 2) * Real.exp (-t) := by
          have : t ^ 2 * (t ^ N * Real.exp (-t)) = (t ^ 2 * t ^ N) * Real.exp (-t) := by ring
          rw [this, ← pow_add, add_comm 2 N]

private lemma K_le_of_bounds {M g' w' cw w_inv Lu c C_cw : ℝ}
    (hM : 0 ≤ M) (hcw : 0 ≤ cw) (hcw_le : cw ≤ C_cw)
    (hLu : 1 ≤ Lu) (hc : 0 ≤ c)
    (hg : g' ≤ Real.exp (c * Lu))
    (hw' : w' ≤ Real.exp (c * Lu))
    (hw_inv : w_inv ≤ Real.exp (c * Lu))
    (hg0 : 0 ≤ g') (hw'_nonneg : 0 ≤ w') (hw_inv0 : 0 ≤ w_inv) :
    M * (1 + g' + cw * w' * w_inv) * w_inv ≤
      (M * (2 + C_cw)) * Real.exp (3 * c * Lu) := by
  have hpos_cL : 0 ≤ c * Lu := mul_nonneg hc (by linarith)
  have h1_le_exp : 1 ≤ Real.exp (c * Lu) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp_of_le hpos_cL
  have hexp_le_2 : Real.exp (c * Lu) ≤ Real.exp (2 * c * Lu) := by
    apply Real.exp_le_exp_of_le
    nlinarith
  have hexp_le_3 : Real.exp (2 * c * Lu) ≤ Real.exp (3 * c * Lu) := by
    apply Real.exp_le_exp_of_le
    nlinarith
  have h_prod : cw * w' * w_inv ≤ C_cw * Real.exp (2 * c * Lu) := by
    have hww : w' * w_inv ≤ Real.exp (c * Lu) * Real.exp (c * Lu) :=
      mul_le_mul hw' hw_inv hw_inv0 (Real.exp_pos _).le
    rw [← Real.exp_add] at hww
    have heq : c * Lu + c * Lu = 2 * c * Lu := by ring
    rw [heq] at hww
    have hC_pos : 0 ≤ C_cw := hcw.trans hcw_le
    calc cw * w' * w_inv
        = cw * (w' * w_inv) := by ring
      _ ≤ C_cw * Real.exp (2 * c * Lu) :=
        mul_le_mul hcw_le hww (mul_nonneg hw'_nonneg hw_inv0) hC_pos
  have h_sum : 1 + g' + cw * w' * w_inv ≤ (2 + C_cw) * Real.exp (2 * c * Lu) := by
    calc 1 + g' + cw * w' * w_inv
        ≤ Real.exp (c * Lu) + Real.exp (c * Lu) + C_cw * Real.exp (2 * c * Lu) := by
          linarith [h1_le_exp, hg, h_prod]
      _ ≤ Real.exp (2 * c * Lu) + Real.exp (2 * c * Lu) + C_cw * Real.exp (2 * c * Lu) := by
          linarith [hexp_le_2]
      _ = (2 + C_cw) * Real.exp (2 * c * Lu) := by ring
  have hM_sum : 0 ≤ M * (1 + g' + cw * w' * w_inv) := by
    have : 0 ≤ 1 + g' + cw * w' * w_inv := by
      have : 0 ≤ cw * w' * w_inv := mul_nonneg (mul_nonneg hcw hw'_nonneg) hw_inv0
      linarith [hg0]
    exact mul_nonneg hM this
  have hpos_C : 0 ≤ M * ((2 + C_cw) * Real.exp (2 * c * Lu)) := by
    have : 0 ≤ 2 + C_cw := by linarith [hcw.trans hcw_le]
    exact mul_nonneg hM (mul_nonneg this (Real.exp_pos _).le)
  calc M * (1 + g' + cw * w' * w_inv) * w_inv
      ≤ (M * ((2 + C_cw) * Real.exp (2 * c * Lu))) * Real.exp (c * Lu) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h_sum hM) hw_inv hw_inv0 hpos_C
    _ = (M * (2 + C_cw)) * (Real.exp (2 * c * Lu) * Real.exp (c * Lu)) := by ring
    _ = (M * (2 + C_cw)) * Real.exp (3 * c * Lu) := by
        rw [← Real.exp_add]
        have : 2 * c * Lu + c * Lu = 3 * c * Lu := by ring
        rw [this]

private lemma real_log_max_one_mul_exp_le {C c L : ℝ} (hC : 1 ≤ C) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hLC : Real.log C ≤ L) :
    Real.log (max 1 (C * Real.exp (c * L))) ≤ (1 + c) * L := by
  have hexp_ge : 1 ≤ Real.exp (c * L) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp_of_le (mul_nonneg hc hL)
  have hprod_ge : 1 ≤ C * Real.exp (c * L) := by
    nlinarith
  rw [max_eq_right hprod_ge]
  have hposC : 0 < C := by linarith
  have hexp_pos : 0 < Real.exp (c * L) := Real.exp_pos _
  rw [Real.log_mul hposC.ne' hexp_pos.ne', Real.log_exp]
  linarith

private def seamCutoffRatio {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) (M : ℝ) (g w : ℝ → ℝ) (u : ℝ) : ℝ :=
  if (T.geometry.room sign j).start < u then
    Real.log (max 1 (M * (1 + |deriv g u| + (T.geometry.room sign j).collarWidth u * |deriv w u| / w u) / w u)) /
      T.path.joinCost j u
  else 0

private lemma seamCutoffRatio_nonneg {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) (M : ℝ) (hM : 0 ≤ M) (g w : ℝ → ℝ)
    (hw_pos : ∀ u, (T.geometry.room sign j).start < u → 0 < w u) (u : ℝ) :
    0 ≤ seamCutoffRatio T sign j M g w u := by
  unfold seamCutoffRatio
  split_ifs with hu
  · have hpos : 0 < w u := hw_pos u hu
    have hcw : 0 ≤ (T.geometry.room sign j).collarWidth u :=
      ((T.geometry.room sign j).collar_positive u hu).le
    have hK_nonneg : 0 ≤ M * (1 + |deriv g u| + (T.geometry.room sign j).collarWidth u * |deriv w u| / w u) / w u := by
      have hnum : 0 ≤ 1 + |deriv g u| + (T.geometry.room sign j).collarWidth u * |deriv w u| / w u := by
        have : 0 ≤ (T.geometry.room sign j).collarWidth u * |deriv w u| / w u :=
          div_nonneg (mul_nonneg hcw (abs_nonneg _)) hpos.le
        linarith [abs_nonneg (deriv g u)]
      exact div_nonneg (mul_nonneg hM hnum) hpos.le
    have hlog : 0 ≤ Real.log (max 1 (M * (1 + |deriv g u| + (T.geometry.room sign j).collarWidth u * |deriv w u| / w u) / w u)) := by
      rw [← Real.log_one]
      exact Real.log_le_log (by positivity) (le_max_left 1 _)
    have hjoin : 0 < T.path.joinCost j u := by
      unfold FreePath.joinCost FreePath.scale
      have hrate : 0 < T.path.rate j u := T.geometry.rates_positive sign j u hu
      exact div_pos (Real.exp_pos _) hrate
    exact div_nonneg hlog hjoin.le
  · rfl

open scoped Topology in
private lemma seamCutoffRatio_tendsto_zero {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) (M : ℝ) (hM : 0 ≤ M)
    (g w : ℝ → ℝ) (c_g c_w U_g : ℝ)
    (hslope : ∀ u, U_g < u → |deriv g u| ≤ Real.exp (c_g * T.path.referenceLog j u))
    (hw_pos : ∀ u, (T.geometry.room sign j).start < u → 0 < w u)
    (hw_cw : ∀ u, (T.geometry.room sign j).start < u → w u ≤ (T.geometry.room sign j).collarWidth u)
    (hw_deriv : ∀ u, (T.geometry.room sign j).start < u → |deriv w u| ≤ Real.exp (c_w * T.path.referenceLog j u))
    (hw_inv : ∀ u, (T.geometry.room sign j).start < u → 1 / w u ≤ Real.exp (c_w * T.path.referenceLog j u)) :
    Tendsto (seamCutoffRatio T sign j M g w) atTop (𝓝 0) := by
  let G := T.geometry
  let P := T.path
  let B := G.room sign j
  let L := P.referenceLog j
  let C_cw := G.constant * G.epsilon j
  let c := |c_g| + |c_w| + 1
  let C_M := max 1 (M * (2 + C_cw))
  let C_log := 1 + 3 * c
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have hcg : c_g ≤ c := by
    dsimp [c]
    linarith [le_abs_self c_g, abs_nonneg c_w]
  have hcw : c_w ≤ c := by
    dsimp [c]
    linarith [le_abs_self c_w, abs_nonneg c_g]
  have hC_M : 1 ≤ C_M := le_max_left 1 _
  have hpoly := (poly2_exp_neg_tendsto G.polylogPower).comp (G.reference_diverges j)
  have hbound_lim : Tendsto (fun u => (C_log * G.constant) *
      ((L u) ^ 2 * (1 + Real.log (L u)) ^ G.polylogPower * Real.exp (- L u))) atTop (𝓝 0) := by
    have h := hpoly.const_mul (C_log * G.constant)
    simpa [mul_zero] using h
  refine squeeze_zero' ?_ ?_ hbound_lim
  · filter_upwards with u
    exact seamCutoffRatio_nonneg T sign j M hM g w hw_pos u
  · filter_upwards [eventually_gt_atTop B.start,
        eventually_gt_atTop U_g,
        (G.reference_diverges j).eventually_ge_atTop 1,
        (G.reference_diverges j).eventually_ge_atTop G.constant,
        (G.reference_diverges j).eventually_ge_atTop (Real.log C_M)] with u huB huU huL1 huLC huLM
    unfold seamCutoffRatio
    rw [if_pos huB]
    have hpos : 0 < w u := hw_pos u huB
    have hcw_nonneg : 0 ≤ B.collarWidth u := (B.collar_positive u huB).le
    have hrate_pos : 0 < P.rate j u := G.rates_positive sign j u huB
    have hrate_bounds := G.real_rate_bounds sign j j u huB
    have hconst_pos : 0 < G.constant := G.constant_positive
    have hC_cw_nonneg : 0 ≤ C_cw :=
      (mul_pos G.constant_positive (G.epsilon_positive j)).le
    have hrate_ge1 : 1 ≤ P.rate j u := by
      calc 1 = G.constant / G.constant := (div_self hconst_pos.ne').symm
        _ ≤ L u / G.constant := div_le_div_of_nonneg_right huLC hconst_pos.le
        _ ≤ P.rate j u := hrate_bounds.1
    have hcw_upper := G.collar_width_upper sign j u huB
    have hcw_le : B.collarWidth u ≤ C_cw := by
      have hsq : 1 ≤ (P.rate j u) ^ 2 := by
        nlinarith
      calc B.collarWidth u
          ≤ G.constant * G.epsilon j / (P.rate j u) ^ 2 := hcw_upper
        _ ≤ G.constant * G.epsilon j / 1 :=
            div_le_div_of_nonneg_left hC_cw_nonneg (by linarith) hsq
        _ = C_cw := by ring
    have hg_le : |deriv g u| ≤ Real.exp (c * L u) := by
      have h1 := hslope u huU
      have h2 : Real.exp (c_g * L u) ≤ Real.exp (c * L u) :=
        Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_right hcg (by linarith))
      exact h1.trans h2
    have hw'_le : |deriv w u| ≤ Real.exp (c * L u) := by
      have h1 := hw_deriv u huB
      have h2 : Real.exp (c_w * L u) ≤ Real.exp (c * L u) :=
        Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_right hcw (by linarith))
      exact h1.trans h2
    have hwinv_le : 1 / w u ≤ Real.exp (c * L u) := by
      have h1 := hw_inv u huB
      have h2 : Real.exp (c_w * L u) ≤ Real.exp (c * L u) :=
        Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_right hcw (by linarith))
      exact h1.trans h2
    have hK_le := K_le_of_bounds hM hcw_nonneg hcw_le huL1 hc hg_le hw'_le hwinv_le
      (abs_nonneg _) (abs_nonneg _) (by positivity)
    have hK_eq : M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| / w u) / w u =
        M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u) := by
      ring
    rw [hK_eq]
    have hK_bound : M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u) ≤
        C_M * Real.exp (3 * c * L u) := by
      calc M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u)
          ≤ (M * (2 + C_cw)) * Real.exp (3 * c * L u) := hK_le
        _ ≤ C_M * Real.exp (3 * c * L u) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_pos _).le
    have hlog_le : Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) ≤
        C_log * L u := by
      have hmax_le : max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u)) ≤
          max 1 (C_M * Real.exp (3 * c * L u)) :=
        max_le_max le_rfl hK_bound
      have hlog_step : Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) ≤
          Real.log (max 1 (C_M * Real.exp (3 * c * L u))) :=
        Real.log_le_log (by positivity) hmax_le
      have hlog_exp := real_log_max_one_mul_exp_le (c := 3 * c) hC_M (by positivity) (by linarith) huLM
      exact hlog_step.trans hlog_exp
    have hjoin : P.joinCost j u = Real.exp (L u) / P.rate j u := rfl
    rw [hjoin]
    have hdiv_eq : Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) /
        (Real.exp (L u) / P.rate j u) =
        Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) *
          P.rate j u * Real.exp (- L u) := by
      rw [Real.exp_neg]
      field_simp
    rw [hdiv_eq]
    have hrate_le := hrate_bounds.2
    have hexp_nn : 0 ≤ Real.exp (- L u) := (Real.exp_pos _).le
    have hrate_nn : 0 ≤ P.rate j u := hrate_pos.le
    have hlog_nn : 0 ≤ Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) := by
      rw [← Real.log_one]
      exact Real.log_le_log (by positivity) (le_max_left 1 _)
    calc Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) *
          P.rate j u * Real.exp (- L u)
        ≤ (C_log * L u) * (G.constant * L u * (1 + Real.log (L u)) ^ G.polylogPower) * Real.exp (- L u) := by
          have h1 : Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) * P.rate j u ≤
              (C_log * L u) * (G.constant * L u * (1 + Real.log (L u)) ^ G.polylogPower) :=
            mul_le_mul hlog_le hrate_le hrate_nn (by positivity)
          exact mul_le_mul_of_nonneg_right h1 hexp_nn
      _ = (C_log * G.constant) *
            ((L u) ^ 2 * (1 + Real.log (L u)) ^ G.polylogPower * Real.exp (- L u)) := by ring

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  norm_num at h
  exact h

private lemma two_mul_exp_le {c L : ℝ} (hL : 1 ≤ L) :
    2 * Real.exp (c * L) ≤ Real.exp ((c + 1) * L) := by
  have h2 : (2 : ℝ) ≤ Real.exp L := by
    have h1 : Real.exp 1 ≤ Real.exp L := Real.exp_le_exp.mpr hL
    exact two_le_exp_one.trans h1
  have hpos : 0 ≤ Real.exp (c * L) := (Real.exp_pos _).le
  have hprod : 2 * Real.exp (c * L) ≤ Real.exp L * Real.exp (c * L) :=
    mul_le_mul_of_nonneg_right h2 hpos
  rw [← Real.exp_add] at hprod
  have heq : L + c * L = (c + 1) * L := by ring
  rwa [heq] at hprod

private lemma exp_add_exp_le {c_g c_w L : ℝ} (hL : 1 ≤ L) :
    Real.exp (c_g * L) + Real.exp (c_w * L) ≤ Real.exp ((max c_g c_w + 1) * L) := by
  have hL0 : 0 ≤ L := by linarith
  have hg : c_g * L ≤ max c_g c_w * L :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hL0
  have hw : c_w * L ≤ max c_g c_w * L :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hL0
  have hg_exp : Real.exp (c_g * L) ≤ Real.exp (max c_g c_w * L) := Real.exp_le_exp.mpr hg
  have hw_exp : Real.exp (c_w * L) ≤ Real.exp (max c_g c_w * L) := Real.exp_le_exp.mpr hw
  have hsum : Real.exp (c_g * L) + Real.exp (c_w * L) ≤ 2 * Real.exp (max c_g c_w * L) := by
    linarith
  exact hsum.trans (two_mul_exp_le hL)

private lemma seamCutoffRatio_comparison {M : ℝ} (hM0 : 0 ≤ M)
    {g' dw cw w' : ℝ} (hg' : 0 ≤ g') (hw_pos : 0 < w') :
    M * (1 + g' + 2 * cw * dw / w') / w' ≤
      (2 * M) * (1 + g' + cw * dw / w') / w' := by
  have hpos : 0 < w' := hw_pos
  have hle : M * (1 + g' + 2 * cw * dw / w') ≤ (2 * M) * (1 + g' + cw * dw / w') := by
    calc M * (1 + g' + 2 * cw * dw / w')
        = M * (1 + g') + M * (2 * cw * dw / w') := by ring
      _ ≤ (2 * M) * (1 + g') + M * (2 * cw * dw / w') := by
          have h1 : M ≤ 2 * M := by linarith
          have h2 : 0 ≤ 1 + g' := by linarith
          have := mul_le_mul_of_nonneg_right h1 h2
          linarith
      _ = (2 * M) * (1 + g') + (2 * M) * (cw * dw / w') := by ring
      _ = (2 * M) * (1 + g' + cw * dw / w') := by ring
  exact div_le_div_of_nonneg_right hle hpos.le

theorem exists_state_seams_of_inputs (S : PacketPathState C) (p : Fin m)
    (hslope : ∀ sign (j : Fin m), j < p → ∃ c U : ℝ, ∀ u, U < u →
      |deriv ((S.family.test ()).geometry.room sign j).good u| ≤
        Real.exp (c * (S.family.test ()).path.referenceLog j u))
    (hwidth : ∀ sign (j : Fin m), j < p → ∃ (w : ℝ → ℝ) (c : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi ((S.family.test ()).geometry.room sign j).start) ∧
      ∀ u, ((S.family.test ()).geometry.room sign j).start < u →
        0 < w u ∧ w u ≤ ((S.family.test ()).geometry.room sign j).collarWidth u ∧
        |deriv w u| ≤ Real.exp (c * (S.family.test ()).path.referenceLog j u) ∧
        1 / w u ≤ Real.exp (c * (S.family.test ()).path.referenceLog j u)) :
    ∃ L : VanishingModulus, ∀ H : RateThreshold m,
      ∃ σ : StateSeams (S.family.test ()) H p, σ.loss = L := by
  let T := S.family.test ()
  obtain ⟨M, hM_nonneg, hM_bound⟩ := smoothTransition_deriv_bounded
  let rule (sign : Bool) (j : Fin m) (hj : j < p) : SeamCutoff (T.geometry.room sign j).collar :=
    let B := T.geometry.room sign j
    let w := Classical.choose (hwidth sign j hj)
    let hw_spec := Classical.choose_spec (Classical.choose_spec (hwidth sign j hj))
    let w1 := fun u => w u / 2
    let g1 := fun u => B.good u + w u / 4
    have hw1_diff : ContDiffOn ℝ (⊤ : ℕ∞) w1 (Set.Ioi B.start) := hw_spec.1.div_const 2
    have hg1_diff : ContDiffOn ℝ (⊤ : ℕ∞) g1 (Set.Ioi B.start) :=
      B.smooth_good.add (hw_spec.1.div_const 4)
    have hw1_pos : ∀ u, B.start < u → 0 < w1 u :=
      fun u hu => half_pos (hw_spec.2 u hu).1
    {
      value := seamCutoffValue sign g1 w1
      smooth := (seamCutoffValue_contDiffOn hg1_diff hw1_diff hw1_pos).mono (fun _ hz => hz.1.1)
      real_range := fun z _ => seamCutoffValue_mem_real_Icc sign g1 w1 z
    }
  have hleft : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0 := by
    intro sign j hj z hz hle
    have hu : (T.geometry.room sign j).start < z.re := hz.1.1
    have hw_spec := Classical.choose_spec (Classical.choose_spec (hwidth sign j hj))
    have hw_pos : 0 < (Classical.choose (hwidth sign j hj)) z.re := (hw_spec.2 z.re hu).1
    have hw1_pos : 0 < (Classical.choose (hwidth sign j hj)) z.re / 2 := half_pos hw_pos
    dsimp [rule]
    refine seamCutoffValue_eq_zero_of_le hw1_pos ?_
    linarith
  have hright : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1 := by
    intro sign j hj z hz hle
    have hu : (T.geometry.room sign j).start < z.re := hz.1.1
    have hw_spec := Classical.choose_spec (Classical.choose_spec (hwidth sign j hj))
    have hw_pos : 0 < (Classical.choose (hwidth sign j hj)) z.re := (hw_spec.2 z.re hu).1
    have hw_cw : (Classical.choose (hwidth sign j hj)) z.re ≤ (T.geometry.room sign j).collarWidth z.re :=
      (hw_spec.2 z.re hu).2.1
    have hw1_pos : 0 < (Classical.choose (hwidth sign j hj)) z.re / 2 := half_pos hw_pos
    dsimp [rule]
    refine seamCutoffValue_eq_one_of_le hw1_pos ?_
    linarith
  let ratio (sign : Bool) (j : Fin m) : ℝ → ℝ :=
    if hj : j < p then
      let B := T.geometry.room sign j
      let w := Classical.choose (hwidth sign j hj)
      let w1 := fun u => w u / 2
      let g1 := fun u => B.good u + w u / 4
      seamCutoffRatio T sign j (2 * M) g1 w1
    else
      fun _ => 0
  have hratio_nonneg : ∀ sign j u, 0 ≤ ratio sign j u := by
    intro sign j u
    dsimp [ratio]
    by_cases hj : j < p
    · rw [dif_pos hj]
      have hw_prop := Classical.choose_spec (Classical.choose_spec (hwidth sign j hj))
      exact seamCutoffRatio_nonneg T sign j (2 * M) (by linarith [hM_nonneg]) _ _
        (fun v hv => half_pos (hw_prop.2 v hv).1) u
    · rw [dif_neg hj]
  have hratio_tendsto : ∀ sign j, Tendsto (ratio sign j) atTop (𝓝 0) := by
    intro sign j
    dsimp [ratio]
    by_cases hj : j < p
    · rw [dif_pos hj]
      obtain ⟨c_w, hw_diff, hw_prop⟩ := Classical.choose_spec (hwidth sign j hj)
      obtain ⟨c_g, U_g, hs_bound⟩ := hslope sign j hj
      let B := T.geometry.room sign j
      let w := Classical.choose (hwidth sign j hj)
      let w1 := fun u => w u / 2
      let g1 := fun u => B.good u + w u / 4
      let c_g1 := max c_g c_w + 1
      let c_w1 := c_w + 1
      let U_g1 := max U_g B.start
      have hslope1 : ∀ u, U_g1 < u → |deriv g1 u| ≤ Real.exp (c_g1 * T.path.referenceLog j u) := by
        intro u hu_max
        have huB : B.start < u := (le_max_right U_g B.start).trans_lt hu_max
        have huUg : U_g < u := (le_max_left U_g B.start).trans_lt hu_max
        have hL : 1 ≤ T.path.referenceLog j u := (T.geometry.reference_positive sign j j u huB).le
        have hg_diff : DifferentiableAt ℝ B.good u :=
          (B.smooth_good.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds huB)
        have hw_diff_u : DifferentiableAt ℝ w u :=
          (hw_diff.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds huB)
        have hw4_diff : DifferentiableAt ℝ (fun v => w v / 4) u := hw_diff_u.div_const 4
        have hder : deriv g1 u = deriv B.good u + deriv w u / 4 :=
          (hg_diff.hasDerivAt.add (hw_diff_u.hasDerivAt.div_const 4)).deriv
        rw [hder]
        have htri : |deriv B.good u + deriv w u / 4| ≤ |deriv B.good u| + |deriv w u / 4| :=
          abs_add_le _ _
        have habs4 : |deriv w u / 4| = |deriv w u| / 4 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        rw [habs4] at htri
        have hbg : |deriv B.good u| ≤ Real.exp (c_g * T.path.referenceLog j u) := hs_bound u huUg
        have hbw : |deriv w u| ≤ Real.exp (c_w * T.path.referenceLog j u) := (hw_prop u huB).2.2.1
        have hbw4 : |deriv w u| / 4 ≤ Real.exp (c_w * T.path.referenceLog j u) := by
          have : 0 ≤ |deriv w u| := abs_nonneg _
          linarith [hbw]
        have htri_le : |deriv B.good u| + |deriv w u| / 4 ≤
            Real.exp (c_g * T.path.referenceLog j u) + Real.exp (c_w * T.path.referenceLog j u) := by
          linarith [hbg, hbw4]
        exact (htri.trans htri_le).trans (exp_add_exp_le hL)
      have hw1_pos : ∀ u, B.start < u → 0 < w1 u :=
        fun u hu => half_pos (hw_prop u hu).1
      have hw1_cw : ∀ u, B.start < u → w1 u ≤ B.collarWidth u := by
        intro u hu
        dsimp [w1]
        have hpos := (hw_prop u hu).1
        have hcw := (hw_prop u hu).2.1
        linarith
      have hw1_deriv : ∀ u, B.start < u → |deriv w1 u| ≤ Real.exp (c_w1 * T.path.referenceLog j u) := by
        intro u hu
        have hder : deriv w1 u = deriv w u / 2 := by
          dsimp [w1]
          rw [deriv_div_const]
        rw [hder, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : |deriv w u| / 2 ≤ |deriv w u| := by linarith [abs_nonneg (deriv w u)]
        have h2 : |deriv w u| ≤ Real.exp (c_w * T.path.referenceLog j u) := (hw_prop u hu).2.2.1
        have hL : 1 ≤ T.path.referenceLog j u := (T.geometry.reference_positive sign j j u hu).le
        have h3 : Real.exp (c_w * T.path.referenceLog j u) ≤ Real.exp (c_w1 * T.path.referenceLog j u) := by
          dsimp [c_w1]
          have hle : c_w * T.path.referenceLog j u ≤ (c_w + 1) * T.path.referenceLog j u := by
            nlinarith
          exact Real.exp_le_exp.mpr hle
        exact (h1.trans h2).trans h3
      have hw1_inv : ∀ u, B.start < u → 1 / w1 u ≤ Real.exp (c_w1 * T.path.referenceLog j u) := by
        intro u hu
        have hL : 1 ≤ T.path.referenceLog j u := (T.geometry.reference_positive sign j j u hu).le
        have hpos : w u ≠ 0 := (hw_prop u hu).1.ne'
        have hdiv : 1 / w1 u = 2 * (1 / w u) := by
          dsimp [w1]
          field_simp
        rw [hdiv]
        have hbound : 2 * (1 / w u) ≤ 2 * Real.exp (c_w * T.path.referenceLog j u) :=
          mul_le_mul_of_nonneg_left (hw_prop u hu).2.2.2 (by norm_num)
        exact hbound.trans (two_mul_exp_le hL)
      exact seamCutoffRatio_tendsto_zero T sign j (2 * M) (by linarith [hM_nonneg])
        g1 w1 c_g1 c_w1 U_g1 hslope1 hw1_pos hw1_cw hw1_deriv hw1_inv
    · rw [dif_neg hj]
      exact tendsto_const_nhds
  let loss : VanishingModulus := {
    value := fun u => ∑ sign : Bool, ∑ j : Fin m, ratio sign j u
    nonnegative := fun u =>
      Finset.sum_nonneg (fun sign _ => Finset.sum_nonneg (fun j _ => hratio_nonneg sign j u))
    tends_zero := by
      have h1 : Tendsto (fun u => ∑ sign : Bool, ∑ j : Fin m, ratio sign j u) atTop
          (𝓝 (∑ sign : Bool, (0 : ℝ))) :=
        tendsto_finset_sum Finset.univ (fun sign _ => by
          have h2 : Tendsto (fun u => ∑ j : Fin m, ratio sign j u) atTop (𝓝 (∑ j : Fin m, (0 : ℝ))) :=
            tendsto_finset_sum Finset.univ (fun j _ => hratio_tendsto sign j)
          simpa using h2)
      simpa using h1
  }
  have hloss_bound : ∀ (H : RateThreshold m) sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      H.Ready T.path z.re → ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
        logPlusNorm (fderiv ℝ (rule sign j hj).value z direction) ≤
          loss.value z.re * T.path.joinCost j z.re := by
    intro H sign j hj z hz _ dir hdir
    let B := T.geometry.room sign j
    have hu : B.start < z.re := hz.1.1
    have hw_spec := Classical.choose_spec (Classical.choose_spec (hwidth sign j hj))
    have hw_diff := hw_spec.1
    let w := Classical.choose (hwidth sign j hj)
    let w1 := fun u => w u / 2
    let g1 := fun u => B.good u + w u / 4
    have hw1_diff : ContDiffOn ℝ (⊤ : ℕ∞) w1 (Set.Ioi B.start) := hw_diff.div_const 2
    have hg1_diff : ContDiffOn ℝ (⊤ : ℕ∞) g1 (Set.Ioi B.start) :=
      B.smooth_good.add (hw_diff.div_const 4)
    have hw1_pos : ∀ u, B.start < u → 0 < w1 u :=
      fun u hu => half_pos (hw_spec.2 u hu).1
    let cw_fn : ℝ → ℝ := fun u => 2 * B.collarWidth u
    have hcw_nonneg : 0 ≤ cw_fn z.re := by
      dsimp [cw_fn]
      linarith [(B.collar_positive z.re hu).le]
    have hw_pos_z : 0 < w z.re := (hw_spec.2 z.re hu).1
    have hw_cw_z : w z.re ≤ B.collarWidth z.re := (hw_spec.2 z.re hu).2.1
    have hB : |signedHeight sign z - g1 z.re| ≤ cw_fn z.re := by
      dsimp [g1, cw_fn]
      have heq : signedHeight sign z - (B.good z.re + w z.re / 4) =
          (signedHeight sign z - B.good z.re) + (- (w z.re / 4)) := by ring
      rw [heq]
      have htri : |(signedHeight sign z - B.good z.re) + (- (w z.re / 4))| ≤
          |signedHeight sign z - B.good z.re| + |- (w z.re / 4)| := abs_add_le _ _
      have habs : |- (w z.re / 4)| = w z.re / 4 := by
        rw [abs_neg, abs_of_pos (by linarith [hw_pos_z])]
      rw [habs] at htri
      have hz_le : |signedHeight sign z - B.good z.re| ≤ B.collarWidth z.re := hz.2.le
      linarith
    have hfderiv_bound := fderiv_seamCutoffValue_bound (cw := cw_fn) hM_nonneg hM_bound
      hg1_diff hw1_diff hw1_pos hu hcw_nonneg hB hdir
    have hcomp := seamCutoffRatio_comparison hM_nonneg
      (abs_nonneg (deriv g1 z.re)) (hw1_pos z.re hu) (dw := |deriv w1 z.re|) (cw := B.collarWidth z.re)
    have heq_cw : cw_fn z.re = 2 * B.collarWidth z.re := rfl
    have hmax_le : max 1 (M * (1 + |deriv g1 z.re| + cw_fn z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re) ≤
        max 1 ((2 * M) * (1 + |deriv g1 z.re| + B.collarWidth z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re) := by
      rw [heq_cw]
      exact max_le_max le_rfl hcomp
    have hlog_le : Real.log (max 1 (M * (1 + |deriv g1 z.re| + cw_fn z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re)) ≤
        Real.log (max 1 ((2 * M) * (1 + |deriv g1 z.re| + B.collarWidth z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re)) :=
      Real.log_le_log (by positivity) hmax_le
    have hstep1 := hfderiv_bound.trans hlog_le
    have hratio_eq : ratio sign j z.re =
        Real.log (max 1 ((2 * M) * (1 + |deriv g1 z.re| + B.collarWidth z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re)) /
          T.path.joinCost j z.re := by
      dsimp [ratio]
      rw [dif_pos hj]
      unfold seamCutoffRatio
      rw [if_pos hu]
    have hrate_pos : 0 < T.path.rate j z.re := T.geometry.rates_positive sign j z.re hu
    have hscale_pos : 0 < T.path.scale j z.re := Real.exp_pos _
    have hjoin_pos : 0 < T.path.joinCost j z.re := div_pos hscale_pos hrate_pos
    have hK_eq : Real.log (max 1 ((2 * M) * (1 + |deriv g1 z.re| + B.collarWidth z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re)) =
        ratio sign j z.re * T.path.joinCost j z.re := by
      rw [hratio_eq, div_mul_cancel₀ _ hjoin_pos.ne']
    have hratio_le_sum_j : ratio sign j z.re ≤ ∑ i : Fin m, ratio sign i z.re :=
      Finset.single_le_sum (fun i _ => hratio_nonneg sign i z.re) (Finset.mem_univ j)
    have hsum_j_nonneg : ∀ s : Bool, 0 ≤ ∑ i : Fin m, ratio s i z.re :=
      fun s => Finset.sum_nonneg (fun i _ => hratio_nonneg s i z.re)
    have hratio_le_sum_sign : (∑ i : Fin m, ratio sign i z.re) ≤ ∑ s : Bool, ∑ i : Fin m, ratio s i z.re :=
      Finset.single_le_sum (fun s _ => hsum_j_nonneg s) (Finset.mem_univ sign)
    have hratio_le_loss : ratio sign j z.re ≤ loss.value z.re :=
      hratio_le_sum_j.trans hratio_le_sum_sign
    have hbound_le : ratio sign j z.re * T.path.joinCost j z.re ≤ loss.value z.re * T.path.joinCost j z.re :=
      mul_le_mul_of_nonneg_right hratio_le_loss hjoin_pos.le
    calc logPlusNorm (fderiv ℝ (rule sign j hj).value z dir)
        ≤ Real.log (max 1 ((2 * M) * (1 + |deriv g1 z.re| + B.collarWidth z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re)) := hstep1
      _ = ratio sign j z.re * T.path.joinCost j z.re := hK_eq
      _ ≤ loss.value z.re * T.path.joinCost j z.re := hbound_le
  refine ⟨loss, fun H => ⟨{
    rule := rule
    left := hleft
    right := hright
    loss := loss
    loss_bound := hloss_bound H
  }, rfl⟩⟩

end Hilbert16.Separation

