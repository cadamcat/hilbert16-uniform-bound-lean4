import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
Finite triangular logarithmic flags and their selected real realizations.
The hierarchy, exact relations, height comparability and saturation follow
the definitions in §2, lines 15–77. Leading-term asymptotics are derived
from the hierarchy rather than included among the data.
-/

open Set Filter
open scoped Topology BigOperators Asymptotics

namespace Hilbert16.Separation

universe u

/-- A finite ordered family of positive divergent scales. The filter can describe
a selected sequence, a real path, or uniform escape in a controlled family. -/
structure OrderedScaleFamily {ι : Type u} (l : Filter ι) (m : ℕ) where
  value : Fin m → ι → ℝ
  positive : ∀ i t, 0 < value i t
  divergent : ∀ i, Tendsto (value i) l atTop
  separated : ∀ i j, i < j → Tendsto (fun t => value j t / value i t) l (𝓝 0)

variable {ι : Type u} {l : Filter ι} {m : ℕ}

namespace LogarithmicFlag

end LogarithmicFlag

/-- A fixed affine combination of ordered scales has the asymptotic value of
its first nonzero term, even with an eventually bounded background. -/
theorem OrderedScaleFamily.tendsto_affine_div_leading (S : OrderedScaleFamily l m)
    {c : Fin m → ℝ} {k : Fin m} {b : ι → ℝ}
    (hc : c k ≠ 0) (hzero : ∀ j, j < k → c j = 0)
    (hbound : ∃ M : ℝ, ∀ᶠ t in l, |b t| ≤ M) :
    Tendsto (fun t => ((∑ j, c j * S.value j t) + b t) / (c k * S.value k t))
      l (𝓝 1) := by
  have hterm : ∀ j : Fin m, Tendsto (fun t => c j * S.value j t / S.value k t)
      l (𝓝 (if j = k then c k else 0)) := by
    intro j
    rcases lt_trichotomy j k with hj | hj | hj
    · simpa [hzero j hj, ne_of_lt hj] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))
    · subst j
      have hfun : (fun t => c k * S.value k t / S.value k t) = fun _ : ι => c k := by
        funext t
        simp [(S.positive k t).ne']
      simpa [hfun] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => c k) l (𝓝 (c k)))
    · simpa [ne_of_gt hj, mul_div_assoc] using
        (S.separated k j hj).const_mul (c j)
  have hsum : Tendsto (fun t => (∑ j, c j * S.value j t) / S.value k t)
      l (𝓝 (c k)) := by
    simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have hbone : b =O[l] (fun _ : ι => (1 : ℝ)) := by
    obtain ⟨M, hM⟩ := hbound
    rw [Asymptotics.isBigO_iff]
    exact ⟨M, by simpa only [Real.norm_eq_abs, norm_one, mul_one] using hM⟩
  have hone : (fun _ : ι => (1 : ℝ)) =o[l] S.value k := by
    apply (Asymptotics.isLittleO_one_left_iff ℝ).mpr
    have hnorm : (fun t => ‖S.value k t‖) = S.value k := by
      funext t
      exact Real.norm_of_nonneg (S.positive k t).le
    simpa only [hnorm] using S.divergent k
  have hbzero : Tendsto (fun t => b t / S.value k t) l (𝓝 0) :=
    (hbone.trans_isLittleO hone).tendsto_div_nhds_zero
  have htotal : Tendsto (fun t => ((∑ j, c j * S.value j t) + b t) / S.value k t)
      l (𝓝 (c k)) := by
    simpa only [add_div, add_zero] using hsum.add hbzero
  have hfun : (fun t => ((∑ j, c j * S.value j t) + b t) / (c k * S.value k t)) =
      fun t => (((∑ j, c j * S.value j t) + b t) / S.value k t) / c k := by
    funext t
    rw [div_div, mul_comm (S.value k t) (c k)]
  rw [hfun]
  simpa only [div_self hc] using htotal.div_const (c k)

end Hilbert16.Separation
