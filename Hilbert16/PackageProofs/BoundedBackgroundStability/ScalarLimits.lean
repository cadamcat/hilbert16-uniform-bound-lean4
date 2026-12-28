import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
# Affine comparison from an already ordered suffix

Only the leading scale and its later ratios are needed for an affine
comparison. Earlier coefficients vanish, so earlier scales need not yet be
ordered in the descending construction of the current hierarchy.
-/

noncomputable section

namespace Hilbert16.PackageProofs.BoundedBackgroundStability

open Set Filter
open scoped Topology Asymptotics

universe u

/-- Affine comparison uses only the current leading scale and the suffix
following it. Source: 02-flags.tex:232–247. -/
theorem suffix_affine_limit {ι : Type u} {l : Filter ι} {m : ℕ}
    (R : Fin m → ι → ℝ) (first : Fin m) (hpositive : ∀ t, 0 < R first t)
    (hdiv : Tendsto (R first) l atTop)
    (hsep : ∀ j, first < j → Tendsto (fun t => R j t / R first t) l (𝓝 0))
    (c : Fin m → ℝ) (hbefore : ∀ j, j < first → c j = 0)
    (b : ι → ℝ) (hbound : ∃ C : ℝ, ∀ᶠ t in l, |b t| ≤ C) :
    Tendsto (fun t => ((∑ j, c j * R j t) + b t) / R first t) l (𝓝 (c first)) := by
  classical
  have hterm : ∀ j : Fin m, Tendsto (fun t => c j * R j t / R first t)
      l (𝓝 (if j = first then c first else 0)) := by
    intro j
    rcases lt_trichotomy j first with hj | hj | hj
    · simpa [hbefore j hj, ne_of_lt hj] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))
    · subst j
      have heq : (fun t => c first * R first t / R first t) = fun _ : ι => c first := by
        funext t
        simp [(hpositive t).ne']
      simpa only [heq, ite_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => c first) l (𝓝 (c first)))
    · simpa [ne_of_gt hj, mul_div_assoc] using (hsep j hj).const_mul (c j)
  have hsum : Tendsto (fun t => (∑ j, c j * R j t) / R first t) l (𝓝 (c first)) := by
    simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have hbone : b =O[l] (fun _ : ι => (1 : ℝ)) := by
    obtain ⟨C, hC⟩ := hbound
    rw [Asymptotics.isBigO_iff]
    exact ⟨C, by simpa only [Real.norm_eq_abs, norm_one, mul_one] using hC⟩
  have hone : (fun _ : ι => (1 : ℝ)) =o[l] R first := by
    apply (Asymptotics.isLittleO_one_left_iff ℝ).mpr
    have hnorm : (fun t => ‖R first t‖) = R first := by
      funext t
      exact Real.norm_of_nonneg (hpositive t).le
    simpa only [hnorm] using hdiv
  have hbzero : Tendsto (fun t => b t / R first t) l (𝓝 0) :=
    (hbone.trans_isLittleO hone).tendsto_div_nhds_zero
  simpa only [add_div, add_zero] using hsum.add hbzero

/-- Dividing an affine expression by its actual first nonzero current term gives
one, uniformly on the same filter as its ordered suffix.
Source: 02-flags.tex:248–259. -/
theorem affine_div_leading_limit {ι : Type u} {l : Filter ι} {m : ℕ}
    (R : Fin m → ι → ℝ) (first : Fin m) (hpositive : ∀ t, 0 < R first t)
    (hdiv : Tendsto (R first) l atTop)
    (hsep : ∀ j, first < j → Tendsto (fun t => R j t / R first t) l (𝓝 0))
    (c : Fin m → ℝ) (hc : c first ≠ 0) (hbefore : ∀ j, j < first → c j = 0)
    (b : ι → ℝ) (hbound : ∃ C : ℝ, ∀ᶠ t in l, |b t| ≤ C) :
    Tendsto (fun t => ((∑ j, c j * R j t) + b t) / (c first * R first t))
      l (𝓝 1) := by
  have h := suffix_affine_limit R first hpositive hdiv hsep c hbefore b hbound
  have heq : (fun t => ((∑ j, c j * R j t) + b t) / (c first * R first t)) =
      fun t => (((∑ j, c j * R j t) + b t) / R first t) / c first := by
    funext t
    rw [div_div, mul_comm (R first t) (c first)]
  rw [heq]
  simpa only [div_self hc] using h.div_const (c first)

/-- A positive normalized leading limit and a divergent denominator force
actual divergence of the numerator. -/
theorem divergent_of_positive_ratio {ι : Type u} {l : Filter ι} {f g : ι → ℝ} {c : ℝ}
    (hg : Tendsto g l atTop) (hc : 0 < c)
    (h : Tendsto (fun t => f t / g t) l (𝓝 c)) : Tendsto f l atTop := by
  have hbase : Tendsto (fun t => (c / 2) * g t) l atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) hg
  apply tendsto_atTop_mono' l ?_ hbase
  filter_upwards [hg.eventually_gt_atTop 0,
    h.eventually (lt_mem_nhds (show c / 2 < c by linarith))] with t ht hr
  exact ((lt_div_iff₀ ht).mp hr).le

/-- A divergent logarithmic gap is exactly a vanishing ratio of positive
current scales. -/
theorem ratio_zero_of_log_gap {ι : Type u} {l : Filter ι} (x y : ι → ℝ)
    (hx : ∀ t, 0 < x t) (hy : ∀ t, 0 < y t)
    (hgap : Tendsto (fun t => Real.log (x t) - Real.log (y t)) l atTop) :
    Tendsto (fun t => y t / x t) l (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hgap)
  apply h.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_def, neg_sub, Real.exp_sub, Real.exp_log (hx t), Real.exp_log (hy t)]

/-- The logarithm of a divergent scale is negligible relative to that scale. -/
theorem divergent_log_div_self {ι : Type u} {l : Filter ι} {x : ι → ℝ}
    (hx : Tendsto x l atTop) : Tendsto (fun t => Real.log (x t) / x t) l (𝓝 0) := by
  simpa only [Function.comp_def, id_eq] using
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx

/-- A later ordered scale has logarithm negligible relative to an earlier
scale that has already been processed. -/
theorem log_ratio_zero_of_scale_ratio {ι : Type u} {l : Filter ι} (x y : ι → ℝ)
    (hx : ∀ t, 0 < x t) (hdiv : Tendsto x l atTop)
    (hratio : Tendsto (fun t => x t / y t) l (𝓝 0)) :
    Tendsto (fun t => Real.log (x t) / y t) l (𝓝 0) := by
  have h := (divergent_log_div_self hdiv).mul hratio
  simp only [mul_zero] at h
  apply h.congr' (Eventually.of_forall fun t => ?_)
  field_simp [(hx t).ne']

#print axioms suffix_affine_limit
#print axioms affine_div_leading_limit
#print axioms divergent_of_positive_ratio
#print axioms ratio_zero_of_log_gap
#print axioms divergent_log_div_self
#print axioms log_ratio_zero_of_scale_ratio

end Hilbert16.PackageProofs.BoundedBackgroundStability
