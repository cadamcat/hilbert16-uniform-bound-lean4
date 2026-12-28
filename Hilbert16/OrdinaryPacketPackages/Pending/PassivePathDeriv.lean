import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Path
/-! # Derivatives of an extended ordinary value with a rational passive path -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

-- Sum, constant multiple, constant shift and finite sum rules for derivatives of complex-valued
-- functions of one complex variable, derived from the Fréchet derivative.

private theorem passivePathDeriv_add {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z)
    (hg : HasDerivAt g g' z) : HasDerivAt (fun w => f w + g w) (f' + g') z := by
  refine (hf.hasFDerivAt.add hg.hasFDerivAt).hasDerivAt.congr_deriv ?_
  simp

private theorem passivePathDeriv_const_mul (c : ℂ) {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' z) : HasDerivAt (fun w => c * f w) (c * f') z := by
  refine (hf.hasFDerivAt.const_smul c).hasDerivAt.congr_deriv ?_
  simp

private theorem passivePathDeriv_sub_const (c : ℂ) {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' z) : HasDerivAt (fun w => f w - c) f' z := by
  refine (hf.hasFDerivAt.sub_const c).hasDerivAt.congr_deriv ?_
  simp

private theorem passivePathDeriv_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (F' : ι → ℂ)
    {z : ℂ} (h : ∀ i ∈ s, HasDerivAt (F i) (F' i) z) :
    HasDerivAt (fun w => ∑ i ∈ s, F i w) (∑ i ∈ s, F' i) z := by
  refine (HasFDerivAt.fun_sum (fun i hi => (h i hi).hasFDerivAt)).hasDerivAt.congr_deriv ?_
  simp

-- Derivative of `w ↦ a / (w - p)` at a point `z ≠ p`, from the definition of the derivative.
private theorem passivePathDeriv_div_sub (a p z : ℂ) (hzp : z - p ≠ 0) :
    HasDerivAt (fun w : ℂ => a / (w - p)) (-a / (z - p) ^ 2) z := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hg : ContinuousAt (fun w : ℂ => ‖a‖ * ‖w - z‖ / (‖w - p‖ * ‖z - p‖ ^ 2)) z := by
    refine ContinuousAt.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (norm_ne_zero_iff.2 hzp) (pow_ne_zero 2 (norm_ne_zero_iff.2 hzp))
  have hlt := (tendsto_order.1 hg.tendsto).2 c (by simpa using hc)
  have hne : ∀ᶠ w in nhds z, w - p ≠ 0 := by
    have hcont : Continuous (fun w : ℂ => w - p) := by fun_prop
    exact hcont.continuousAt.eventually_ne hzp
  filter_upwards [hlt, hne] with w hw hwp
  show ‖a / (w - p) - a / (z - p) - (w - z) • (-a / (z - p) ^ 2)‖ ≤ c * ‖w - z‖
  have hR : a / (w - p) - a / (z - p) - (w - z) • (-a / (z - p) ^ 2)
      = a * (w - z) ^ 2 / ((w - p) * (z - p) ^ 2) := by
    rw [smul_eq_mul]
    field_simp
    ring
  have hnorm : ‖a * (w - z) ^ 2 / ((w - p) * (z - p) ^ 2)‖
      = ‖w - z‖ * (‖a‖ * ‖w - z‖ / (‖w - p‖ * ‖z - p‖ ^ 2)) := by
    simp only [norm_div, norm_mul, norm_pow]
    ring
  rw [hR, hnorm, mul_comm c]
  exact mul_le_mul_of_nonneg_left hw.le (norm_nonneg _)

/- Proof sketch. Coordinatewise (`pi_norm_le_iff_of_nonneg`, `Fin.addCases`): the derivative of
`fun w => Fin.append (v w) (passivePath b r d v w)` at `z` is `Fin.append (deriv v z) p'`, where
`p' j = ∑ i, (d.linear j i : ℂ) * deriv v z i - (d.offset j : ℂ) * ((d.anchor - d.pole : ℝ) : ℂ) /
(z - d.pole) ^ 2` (`hv`, `differentiableAt_pi`, `HasDerivAt.sum`, `hasDerivAt_inv` at
`z ≠ d.pole`, which holds since `d.pole < z.re`). Old coordinates: `‖deriv v z i‖ ≤ ‖deriv v z‖`.
Passive coordinates: `‖∑ i, linear j i * deriv v z i‖ ≤ n * ‖d.linear‖ * ‖deriv v z‖`
(`norm_sum_le`, `norm_le_pi_norm` twice); `‖z - d.pole‖ ≥ z.re - d.pole ≥ 1` (`hz`,
`Complex.abs_re_le_abs`), so `(d.anchor - d.pole) / ‖z - d.pole‖ ^ 2 ≤ c * (z.re - d.pole) /
(z.re - d.pole) ^ 2 ≤ c` (`hratio`, `d.pole_lt`), and the rational term is at most `c * ‖d.offset‖`.
The maximum of the two coordinate bounds is at most their sum.
source: 04-calculus.tex:1089–1144 (the passive path), 04-calculus.tex:46–62.
constants: `1 + n * ‖d.linear‖` and `c * ‖d.offset‖`. -/
/-- Right of its pole, the extended value of an old value function by a rational passive path has
derivative at most a fixed affine function of the old derivative.
Source: 04-calculus.tex:46–62,1089–1144. -/
theorem passivePath_append_deriv_le {n q : ℕ} (b : Space n) (r : Space q) (d : PassiveDatum n q)
    (v : ℂ → ComplexSpace n) (z : ℂ) (hv : DifferentiableAt ℂ v z) (c : ℝ) (hc : 0 ≤ c)
    (hz : d.pole + 1 ≤ z.re) (hratio : d.anchor - d.pole ≤ c * (z.re - d.pole)) :
    ‖deriv (fun w => Fin.append (v w) (passivePath b r d v w)) z‖ ≤
      (1 + n * ‖d.linear‖) * ‖deriv v z‖ + c * ‖d.offset‖ := by
  have hA : 0 < d.anchor - d.pole := by linarith [d.pole_lt]
  have hs : 1 ≤ z.re - d.pole := by linarith
  have hzp : z - (d.pole : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h1
    linarith
  have hdv : HasDerivAt v (deriv v z) z := hv.hasDerivAt
  -- each passive coordinate is differentiable at `z`
  have hcomp : ∀ j : Fin q, HasDerivAt (fun w => passivePath b r d v w j)
      (∑ i, (d.linear j i : ℂ) * deriv v z i -
        (d.offset j : ℂ) * ((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ)) ^ 2) z := by
    intro j
    have hS : HasDerivAt (fun w => ∑ i, (d.linear j i : ℂ) * (v w i - (b i : ℂ)))
        (∑ i, (d.linear j i : ℂ) * deriv v z i) z :=
      passivePathDeriv_sum Finset.univ (fun i w => (d.linear j i : ℂ) * (v w i - (b i : ℂ)))
        (fun i => (d.linear j i : ℂ) * deriv v z i)
        (fun i _ => passivePathDeriv_const_mul (d.linear j i : ℂ)
          (passivePathDeriv_sub_const (b i : ℂ) (hasDerivAt_pi.1 hdv i)))
    have hR : HasDerivAt
        (fun w => (d.offset j : ℂ) * (((d.anchor - d.pole : ℝ) : ℂ) / (w - (d.pole : ℂ))))
        ((d.offset j : ℂ) * (-((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ)) ^ 2)) z :=
      passivePathDeriv_const_mul (d.offset j : ℂ)
        (passivePathDeriv_div_sub ((d.anchor - d.pole : ℝ) : ℂ) (d.pole : ℂ) z hzp)
    have hC := passivePathDeriv_add (passivePathDeriv_add (hasDerivAt_const z (r j : ℂ)) hS) hR
    refine hC.congr_deriv ?_
    ring
  -- the derivative of the extended value, coordinate by coordinate
  have hF : HasDerivAt (fun w => Fin.append (v w) (passivePath b r d v w))
      (Fin.append (deriv v z) (fun j => ∑ i, (d.linear j i : ℂ) * deriv v z i -
        (d.offset j : ℂ) * ((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ)) ^ 2)) z := by
    rw [hasDerivAt_pi]
    intro i
    induction i using Fin.addCases with
    | left k =>
      simp only [Fin.append_left]
      exact hasDerivAt_pi.1 hdv k
    | right j =>
      simp only [Fin.append_right]
      exact hcomp j
  rw [hF.deriv]
  -- bounds for the rational term, uniformly in the passive coordinate
  have hNs : z.re - d.pole ≤ ‖z - (d.pole : ℂ)‖ := by
    have h := Complex.re_le_norm (z - (d.pole : ℂ))
    simpa using h
  have hN1 : 1 ≤ ‖z - (d.pole : ℂ)‖ := hs.trans hNs
  have hNpos : 0 < ‖z - (d.pole : ℂ)‖ := by linarith
  have hNsq : z.re - d.pole ≤ ‖z - (d.pole : ℂ)‖ ^ 2 := by
    have h : ‖z - (d.pole : ℂ)‖ ≤ ‖z - (d.pole : ℂ)‖ ^ 2 := by nlinarith
    exact hNs.trans h
  have hrat1 : (d.anchor - d.pole) / ‖z - (d.pole : ℂ)‖ ^ 2 ≤ c :=
    (div_le_iff₀ (pow_pos hNpos 2)).2 (hratio.trans (mul_le_mul_of_nonneg_left hNsq hc))
  have hrat : ∀ j : Fin q,
      ‖(d.offset j : ℂ) * ((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ)) ^ 2‖
        ≤ c * ‖d.offset‖ := by
    intro j
    have hfac : ‖(d.offset j : ℂ) * ((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ)) ^ 2‖
        = ‖d.offset j‖ * ((d.anchor - d.pole) / ‖z - (d.pole : ℂ)‖ ^ 2) := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hA.le, mul_div_assoc]
    rw [hfac, mul_comm c]
    exact mul_le_mul (norm_le_pi_norm d.offset j) hrat1 (div_nonneg hA.le (sq_nonneg _))
      (norm_nonneg _)
  have hB0 : 0 ≤ (1 + n * ‖d.linear‖) * ‖deriv v z‖ + c * ‖d.offset‖ :=
    add_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (mul_nonneg hc (norm_nonneg _))
  rw [pi_norm_le_iff_of_nonneg hB0]
  intro i
  induction i using Fin.addCases with
  | left k =>
    simp only [Fin.append_left]
    have h1 : ‖deriv v z k‖ ≤ ‖deriv v z‖ := norm_le_pi_norm (deriv v z) k
    have h2 : (1 : ℝ) ≤ 1 + n * ‖d.linear‖ :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _))
    have h3 : ‖deriv v z‖ ≤ (1 + n * ‖d.linear‖) * ‖deriv v z‖ :=
      le_mul_of_one_le_left (norm_nonneg _) h2
    have h4 : 0 ≤ c * ‖d.offset‖ := mul_nonneg hc (norm_nonneg _)
    linarith
  | right j =>
    simp only [Fin.append_right]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ‖(d.linear j i : ℂ) * deriv v z i‖ ≤ ‖d.linear‖ * ‖deriv v z‖ := by
      intro i _
      rw [norm_mul]
      refine mul_le_mul ?_ (norm_le_pi_norm (deriv v z) i) (norm_nonneg _) (norm_nonneg _)
      rw [Complex.norm_real]
      exact (norm_le_pi_norm (d.linear j) i).trans (norm_le_pi_norm d.linear j)
    have hsum : ‖∑ i, (d.linear j i : ℂ) * deriv v z i‖ ≤ n * ‖d.linear‖ * ‖deriv v z‖ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hp := (norm_sub_le _ _).trans (add_le_add hsum (hrat j))
    have hB : (1 + n * ‖d.linear‖) * ‖deriv v z‖ + c * ‖d.offset‖
        = ‖deriv v z‖ + n * ‖d.linear‖ * ‖deriv v z‖ + c * ‖d.offset‖ := by ring
    have h0 : 0 ≤ ‖deriv v z‖ := norm_nonneg _
    have h5 : 0 ≤ n * ‖d.linear‖ * ‖deriv v z‖ := by positivity
    rw [hB]
    linarith

end Hilbert16.OrdinaryPacketPackages
