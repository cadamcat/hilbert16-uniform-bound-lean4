import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorAnalytic
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
/-! # Differentiated Taylor control on narrower scalar strips -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Filter Set
open scoped Topology

private def complexTaylor (f : ℂ → ℂ) (p : ℕ) (u : ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (p + 1), (z - (u : ℂ)) ^ k / (k.factorial : ℂ) *
    iteratedDeriv k f (u : ℂ)

private theorem hasDerivAt_complexTaylor_center {f : ℂ → ℂ} {U : Set ℂ}
    (analytic : AnalyticOnNhd ℂ f U) (z : ℂ) {u : ℝ} (hu : (u : ℂ) ∈ U) (p : ℕ) :
    HasDerivAt (fun x : ℝ => complexTaylor f p x z)
      ((z - (u : ℂ)) ^ p / (p.factorial : ℂ) * iteratedDeriv (p + 1) f (u : ℂ)) u := by
  have hj (k : ℕ) : HasDerivAt (fun x : ℝ => iteratedDeriv k f (x : ℂ))
      (iteratedDeriv (k + 1) f (u : ℂ)) u := by
    have han : AnalyticAt ℂ (iteratedDeriv k f) (u : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (analytic.iterated_deriv k) _ hu
    simpa only [iteratedDeriv_succ] using han.differentiableAt.hasDerivAt.comp_ofReal
  induction p with
  | zero => simpa [complexTaylor] using hj 0
  | succ p ih =>
    have hline : HasDerivAt (fun x : ℝ => z - (x : ℂ)) (-1) u := by
      simpa using Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_sub z
    have hterm := ((hline.pow (p + 1)).div_const (((p + 1).factorial : ℕ) : ℂ)).mul (hj (p + 1))
    have h := ih.add hterm
    have expand : (fun x : ℝ => complexTaylor f (p + 1) x z) =
        fun x => complexTaylor f p x z + (z - (x : ℂ)) ^ (p + 1) /
          ((p + 1).factorial : ℂ) * iteratedDeriv (p + 1) f (x : ℂ) := by
      funext x
      exact Finset.sum_range_succ _ (p + 1)
    rw [expand]
    convert h using 1
    have hn : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero p)
    have hf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero p)
    push_cast
    simp only [Pi.pow_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    <;> ring

private theorem analyticAt_complexTaylor (f : ℂ → ℂ) (k : ℕ) (u : ℝ) (z : ℂ) :
    AnalyticAt ℂ (complexTaylor f k u) z := by
  unfold complexTaylor
  apply Finset.analyticAt_fun_sum
  intro p _
  exact (((analyticAt_id.sub analyticAt_const).pow p).div analyticAt_const
    (by exact_mod_cast (Nat.factorial_ne_zero p))).mul analyticAt_const

private theorem iteratedDeriv_complexTaylor_succ (f : ℂ → ℂ) (k : ℕ) (u : ℝ) (z : ℂ) :
    iteratedDeriv (k + 1) (complexTaylor f k u) z = 0 := by
  unfold complexTaylor
  rw [iteratedDeriv_fun_sum]
  · apply Finset.sum_eq_zero
    intro p hp
    have hterm : (fun w : ℂ => (w - (u : ℂ)) ^ p / (p.factorial : ℂ) *
        iteratedDeriv p f (u : ℂ)) =
        fun w => ((p.factorial : ℂ)⁻¹ * iteratedDeriv p f (u : ℂ)) *
          (w - (u : ℂ)) ^ p := by
      funext w
      rw [div_eq_mul_inv]
      ring
    rw [hterm, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_sub_const (f := fun w : ℂ => w ^ p)]
    simp only [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr
      (Finset.mem_range.mp hp), Nat.cast_zero, zero_mul, mul_zero]
  · intro p _
    have h : AnalyticAt ℂ (fun w : ℂ => (w - (u : ℂ)) ^ p / (p.factorial : ℂ) *
        iteratedDeriv p f (u : ℂ)) z :=
      (((analyticAt_id.sub analyticAt_const).pow p).div analyticAt_const
        (by exact_mod_cast (Nat.factorial_ne_zero p))).mul analyticAt_const
    exact h.contDiffAt

private theorem scalarJets_of_relativeStrip {ι : Type} {N : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N) (start : ι → ℝ)
    (controls : ScalarForwardRealControls scalar start)
    (strip : ∀ a (z : ℂ), start a < z.re →
      |z.im| < (scalar a).halfWidth → z ∈ (scalar a).domain)
    (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a (z : ℂ), start a + 2 ≤ z.re →
      |z.im| ≤ min (1 / 2) ((scalar a).halfWidth / 8) →
      ‖iteratedDeriv (k + 1) (fun w => (scalar a).value w 0) z‖ ≤ B := by
  obtain ⟨vertical⟩ := controls k
  obtain ⟨real⟩ := controls (k + 1)
  let C := vertical.constant * 2 ^ (k + 1) + real.constant * 4 ^ k
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg vertical.constant_positive.le (by positivity))
    (mul_nonneg real.constant_positive.le (by positivity))
  refine ⟨((k + 1).factorial : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC, ?_⟩
  intro a z hz hzim
  let O := scalar a
  let f : ℂ → ℂ := fun w => O.value w 0
  let g : ℝ → ℂ := fun x => (O.real_reference x 0 : ℂ)
  let r : ℝ := min 1 (O.halfWidth / 4)
  have hr : 0 < r := lt_min one_pos (div_pos O.halfWidth_positive (by norm_num))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrw : r ≤ O.halfWidth / 4 := min_le_right _ _
  have him : |z.im| ≤ r / 2 := by
    have h := le_min_iff.mp hzim
    have : 2 * |z.im| ≤ r := le_min (by linarith) (by dsimp [O]; linarith)
    linarith
  have shape (w : ℂ) (hw : w ∈ Metric.closedBall z r) :
      |w.re - z.re| ≤ r ∧ |w.im| ≤ 2 * r ∧ |w.im| < O.halfWidth := by
    have hn : ‖w - z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hre := (Complex.abs_re_le_norm (w - z)).trans hn
    have hdiff := (Complex.abs_im_le_norm (w - z)).trans hn
    have hheight : |w.im| ≤ |w.im - z.im| + |z.im| := by
      calc
        |w.im| = |(w.im - z.im) + z.im| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
    exact ⟨hre, by linarith [show |w.im - z.im| ≤ r from hdiff],
      by linarith [show |w.im - z.im| ≤ r from hdiff]⟩
  let J := Icc (z.re - r) (z.re + r)
  have hzJ : z.re ∈ J := ⟨by linarith, by linarith⟩
  have hstart (x : ℝ) (hx : x ∈ J) : start a < x := by linarith [hx.1]
  have haxis (x : ℝ) (hx : start a < x) : (x : ℂ) ∈ O.domain :=
    strip a _ (by simpa using hx) (by simpa using O.halfWidth_positive)
  have disk : Metric.closedBall z r ⊆ O.domain := by
    intro w hw
    have h := shape w hw
    exact strip a w (hstart w.re (by constructor <;> linarith [(abs_le.mp h.1).1, (abs_le.mp h.1).2]))
      h.2.2
  have hf : AnalyticOnNhd ℂ f O.domain := fun w hw =>
    analyticAt_pi_iff.mp (O.holomorphic w hw) 0
  have jets (x : ℝ) (hx : start a < x) (p : ℕ) :
      realJet p g x = iteratedDeriv p f (x : ℂ) := by
    have eq : g =ᶠ[𝓝 x] fun y : ℝ => f (y : ℂ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (congrFun (O.real_agreement y (haxis y hy)) 0).symm
    have germ : realJet p g x = realJet p (fun y : ℝ => f (y : ℂ)) x := by
      simpa only [realJet, iteratedDeriv_eq_iterate] using eq.iteratedDeriv_eq p
    exact germ.trans (Hilbert16.ImplicitRoots.realJet_restrict O.domain_open hf p (haxis x hx))
  let G := fun w => f w - complexTaylor f k z.re w
  have hG : AnalyticOnNhd ℂ G O.domain := fun w hw =>
    (hf w hw).sub (analyticAt_complexTaylor f k z.re w)
  have hbound : ∀ w ∈ Metric.closedBall z r, ‖G w‖ ≤ C * r ^ (k + 1) := by
    intro w hw
    have h := shape w hw
    have habs := abs_le.mp h.1
    have hwJ : w.re ∈ J := ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have hsplit : (w.re : ℂ) + Complex.I * w.im = w := by
      simpa [mul_comm] using Complex.re_add_im w
    have hpoly : realTaylor k g w.re w.im = complexTaylor f k w.re w := by
      unfold realTaylor complexTaylor
      apply Finset.sum_congr rfl
      intro p _
      rw [jets _ (hstart _ hwJ)]
      have hsub : w - (w.re : ℂ) = Complex.I * w.im :=
        sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hsplit.symm)
      simp only [hsub]
    have hmem : (w.re : ℂ) + Complex.I * w.im ∈ O.domain := by rw [hsplit]; exact disk hw
    have hvertical := vertical.comparison a w.re w.im hmem (hstart _ hwJ).le
    change ‖f ((w.re : ℂ) + Complex.I * w.im) - realTaylor k g w.re w.im‖ ≤ _ at hvertical
    rw [hsplit, hpoly] at hvertical
    have hmove (x : ℝ) (hx : x ∈ J) := hasDerivAt_complexTaylor_center hf w
      (haxis x (hstart x hx)) k
    have hhorizontal : ‖complexTaylor f k w.re w - complexTaylor f k z.re w‖ ≤
        (real.constant * (4 * r) ^ k) * |w.re - z.re| := by
      rw [← Real.norm_eq_abs]
      apply (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
        (fun x hx => (hmove x hx).differentiableAt) ?_ hzJ hwJ
      intro x hx
      rw [(hmove x hx).deriv, norm_mul, norm_div, norm_pow]
      have hnorm : ‖w - (x : ℂ)‖ ≤ 4 * r := by
        have hreal : |w.re - x| ≤ 2 * r := abs_le.mpr ⟨by linarith [hx.2, hwJ.1],
          by linarith [hx.1, hwJ.2]⟩
        have hsum := Complex.norm_le_abs_re_add_abs_im (w - (x : ℂ))
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hsum
        linarith [h.2.1]
      have hfact : 1 ≤ ‖(k.factorial : ℂ)‖ := by
        rw [Complex.norm_natCast]
        exact_mod_cast Nat.factorial_pos k
      have hpower : ‖w - (x : ℂ)‖ ^ k / ‖(k.factorial : ℂ)‖ ≤ (4 * r) ^ k :=
        (div_le_self (by positivity) hfact).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm _)
      have hrbound := real.real_jet_bound a (k + 1) le_rfl x (haxis x (hstart x hx)) (hstart x hx).le
      change ‖realJet (k + 1) g x‖ ≤ real.constant at hrbound
      rw [jets x (hstart x hx)] at hrbound
      exact (mul_le_mul hpower hrbound (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    change ‖f w - complexTaylor f k z.re w‖ ≤ _
    calc
      _ ≤ ‖f w - complexTaylor f k w.re w‖ +
          ‖complexTaylor f k w.re w - complexTaylor f k z.re w‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ vertical.constant * (2 * r) ^ (k + 1) + real.constant * (4 * r) ^ k * r := by
        apply add_le_add
        · exact hvertical.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) h.2.1 _) vertical.constant_positive.le)
        · exact hhorizontal.trans (mul_le_mul_of_nonneg_left h.1
            (mul_nonneg real.constant_positive.le (by positivity)))
      _ = C * r ^ (k + 1) := by dsimp [C]; rw [mul_pow, mul_pow, pow_succ r]; ring
  have hcauchy := Hilbert16.ImplicitRoots.norm_iteratedDeriv_le_of_closedBall
    O.domain_open hG hr disk hbound (k + 1)
  have hhere := disk (Metric.mem_closedBall_self hr.le)
  unfold G at hcauchy
  rw [iteratedDeriv_fun_sub (hf _ hhere).contDiffAt
    (analyticAt_complexTaylor f k z.re z).contDiffAt, iteratedDeriv_complexTaylor_succ,
    sub_zero, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')] at hcauchy
  exact hcauchy

/-- Finite value comparisons on the full scalar strips bound all the complex
jets on a fixed relative fraction of those strips, uniformly even when the
widths vary. A polynomial centered at a real point is subtracted before
applying Cauchy's estimate.
Source: 04-calculus.tex:46–77,746–784. -/
theorem scalarTaylor_of_relativeStrip {ι : Type} {m N : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N) (start : ι → ℝ)
    (controls : ScalarForwardRealControls scalar start)
    (strip : ∀ a (z : ℂ), start a < z.re →
      |z.im| < (scalar a).halfWidth → z ∈ (scalar a).domain)
    (room : ι → Bool → Fin m → Set ℂ)
    (fit : ∀ a sign j z, z ∈ room a sign j →
      start a + 2 ≤ z.re ∧ |z.im| ≤ min (1 / 2) ((scalar a).halfWidth / 8))
    (M : ℕ) : OrdinaryDerivativeTaylor scalar room M := by
  classical
  choose B hB bound using scalarJets_of_relativeStrip scalar start controls strip
  let K := ∑ k ∈ Finset.range (max 1 M + 1), B k
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => hB k
  have hsegment (i : ι) (u v t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (base : start i + 2 ≤ u)
      (height : |v| ≤ min (1 / 2) ((scalar i).halfWidth / 8)) :
      start i + 2 ≤ ((u : ℂ) + (t : ℂ) * (Complex.I * v)).re ∧
        |((u : ℂ) + (t : ℂ) * (Complex.I * v)).im| ≤
          min (1 / 2) ((scalar i).halfWidth / 8) := by
    refine ⟨by simpa using base, ?_⟩
    have him : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
    rw [him, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg v) ht.2).trans height
  apply OrdinaryDerivativeTaylor.of_complexJetsOnSegments _ _ M K hK
  · intro i sign j u v inside t ht
    have h := fit i sign j _ inside
    obtain ⟨base, height⟩ := hsegment i u v t ht (by simpa using h.1) (by simpa using h.2)
    apply strip i _ (by linarith)
    exact (height.trans (min_le_right _ _)).trans_lt (by linarith [(scalar i).halfWidth_positive])
  · intro i sign band j u v inside p positive order t ht
    have h := fit i sign band _ inside
    obtain ⟨base, height⟩ := hsegment i u v t ht (by simpa using h.1) (by simpa using h.2)
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    exact (bound k i _ base height).trans
      (Finset.single_le_sum (f := B) (fun k _ => hB k) (Finset.mem_range.mpr (by omega)))

#print axioms scalarTaylor_of_relativeStrip

end Hilbert16.OrdinaryPacketPackages
