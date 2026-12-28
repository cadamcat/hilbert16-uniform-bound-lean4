import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
/-!
# The leading coefficient of a difference of dependent relations

For dependent nodes `d < e`, the logarithmic gap `log Z_d - log Z_e` tends
to infinity, so the coefficient vector of the difference of their relations
has a positive first nonzero entry. Source: 02-flags.tex:493–498.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)

theorem tendsto_log_gap {i j : Fin m} (hij : i < j) :
    Tendsto (fun q => Real.log (A.scale q i) - Real.log (A.scale q j)) atTop atTop := by
  have h1 : Tendsto (fun q => A.scale q j / A.scale q i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨A.hierarchy i j hij,
      Eventually.of_forall fun q => div_pos (A.positive q j) (A.positive q i)⟩
  have h3 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  refine h3.congr fun q => ?_
  simp only [Function.comp_apply]
  rw [Real.log_div (A.positive _ j).ne' (A.positive _ i).ne']
  ring

theorem exists_leading_difference (A : FlagSequence F) {d e : Fin m} (hd : d ∉ Set.range F.freeNode)
    (he : e ∉ Set.range F.freeNode) (hde : d < e) :
    ∃ j₀ : Fin m, (∀ j, j < j₀ → F.coefficient d j - F.coefficient e j = 0) ∧
      0 < F.coefficient d j₀ - F.coefficient e j₀ := by
  classical
  set c : Fin m → ℝ := fun j => F.coefficient d j - F.coefficient e j with hc
  have hgap := tendsto_log_gap A hde
  have hdiff : ∀ q, Real.log (A.scale q d) - Real.log (A.scale q e) =
      ∑ j, c j * A.scale q j + (A.background q d - A.background q e) := by
    intro q
    rw [A.exact_dependency q d hd, A.exact_dependency q e he]
    simp only [hc, sub_mul, Finset.sum_sub_distrib]
    ring
  set K := |A.backgroundLimit d| + 1 + (|A.backgroundLimit e| + 1)
  have hbnd : ∀ᶠ q in atTop, |A.background q d - A.background q e| ≤ K := by
    filter_upwards [eventually_abs_background_le A d, eventually_abs_background_le A e]
      with q h1 h2
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  by_cases hzero : ∀ j, c j = 0
  · exfalso
    have hev := hgap.eventually (eventually_gt_atTop K)
    obtain ⟨q, hq1, hq2⟩ := (hev.and hbnd).exists
    rw [hdiff q] at hq1
    simp only [hzero, zero_mul, Finset.sum_const_zero, zero_add] at hq1
    exact absurd (lt_of_lt_of_le hq1 ((le_abs_self _).trans hq2)) (lt_irrefl _)
  push Not at hzero
  set T := Finset.univ.filter (fun j => c j ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨j, hj⟩ := hzero; exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  set j₀ := T.min' hT
  have hj₀ : c j₀ ≠ 0 := (Finset.mem_filter.1 (T.min'_mem hT)).2
  have hbefore : ∀ j, j < j₀ → c j = 0 := by
    intro j hj
    by_contra hne
    exact absurd (T.min'_le j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)) (not_le.2 hj)
  refine ⟨j₀, hbefore, ?_⟩
  by_contra hneg
  push Not at hneg
  have hneg' : c j₀ < 0 := lt_of_le_of_ne hneg hj₀
  exfalso
  set M := ∑ j, |c j|
  set ε := |c j₀| / (2 * (M + 1))
  have hε : 0 < ε := by have := abs_pos.2 hj₀; positivity
  have hsmall : ∀ j, ∀ᶠ q in atTop, j₀ < j → A.scale q j ≤ ε * A.scale q j₀ := by
    intro j
    by_cases hj : j₀ < j
    · filter_upwards [(A.hierarchy j₀ j hj).eventually (gt_mem_nhds hε)] with q hq _
      have := A.positive q j₀
      rw [div_lt_iff₀ this] at hq
      linarith
    · exact Eventually.of_forall fun _ h => absurd h hj
  have hsmall' := eventually_all.2 hsmall
  have hlarge := (A.diverges j₀).eventually (eventually_gt_atTop (4 * K / |c j₀|))
  obtain ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩ :=
    (((hgap.eventually (eventually_ge_atTop 0)).and hbnd).and hsmall').and hlarge |>.exists
  rw [hdiff q] at hq1
  -- bound the sum by its leading term
  have hsplit : ∑ j, c j * A.scale q j =
      c j₀ * A.scale q j₀ + ∑ j ∈ Finset.univ.filter (j₀ < ·), c j * A.scale q j := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j₀ < j)
      (fun j => c j * A.scale q j)
    rw [← this, add_comm]
    congr 1
    rw [Finset.sum_eq_single j₀]
    · intro j hj hne
      have hj' : j < j₀ := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) hne
      rw [hbefore j hj', zero_mul]
    · intro hj; exfalso; apply hj; simp
  have hlater : ∑ j ∈ Finset.univ.filter (j₀ < ·), c j * A.scale q j ≤
      ε * M * A.scale q j₀ := by
    have : ∀ j ∈ Finset.univ.filter (j₀ < ·), c j * A.scale q j ≤ |c j| * (ε * A.scale q j₀) := by
      intro j hj
      have hj' := (Finset.mem_filter.1 hj).2
      calc c j * A.scale q j ≤ |c j| * A.scale q j :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (A.positive q j).le
        _ ≤ |c j| * (ε * A.scale q j₀) := mul_le_mul_of_nonneg_left (hq3 j hj') (abs_nonneg _)
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.sum_mul]
    have hsub : ∑ j ∈ Finset.univ.filter (j₀ < ·), |c j| ≤ M :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    have := A.positive q j₀
    nlinarith [mul_nonneg hε.le this.le]
  have hεM : ε * M ≤ |c j₀| / 2 := by
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [ε]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg (c j₀)]
  have habs : |c j₀| = -c j₀ := abs_of_neg hneg'
  have hS := A.positive q j₀
  have hK : 0 ≤ K := by positivity
  have hq4' : 4 * K < |c j₀| * A.scale q j₀ := by
    rw [div_lt_iff₀ (abs_pos.2 hj₀)] at hq4
    linarith [mul_comm (A.scale q j₀) (|c j₀|)]
  have := le_abs_self (A.background q d - A.background q e)
  nlinarith

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
