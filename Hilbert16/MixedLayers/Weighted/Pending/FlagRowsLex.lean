import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem flag_rows_first_positive (A : FlagSequence F) {i l : Fin m}
    (hi : i ∉ Set.range F.freeNode) (hl : l ∉ Set.range F.freeNode) (hil : i < l) :
    ∃ j₀ : Fin m, (∀ j, j < j₀ → F.coefficient i j - F.coefficient l j = 0) ∧
      0 < F.coefficient i j₀ - F.coefficient l j₀ := by
  classical
  set c : Fin m → ℝ := fun j => F.coefficient i j - F.coefficient l j with hc
  have hgap : Tendsto (fun q => Real.log (A.scale q i) - Real.log (A.scale q l)) atTop atTop := by
    have hratio : Tendsto (fun q => A.scale q l / A.scale q i) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨A.hierarchy i l hil,
        Eventually.of_forall fun q => div_pos (A.positive q l) (A.positive q i)⟩
    have hlog := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hratio)
    refine hlog.congr fun q => ?_
    simp only [Function.comp_apply]
    rw [Real.log_div (A.positive q l).ne' (A.positive q i).ne']
    ring
  have hback_i : Tendsto (fun q => A.background q i) atTop (𝓝 (A.backgroundLimit i)) :=
    (continuous_apply i).continuousAt.tendsto.comp A.background_converges
  have hback_l : Tendsto (fun q => A.background q l) atTop (𝓝 (A.backgroundLimit l)) :=
    (continuous_apply l).continuousAt.tendsto.comp A.background_converges
  have hback : Tendsto (fun q => A.background q i - A.background q l) atTop
      (𝓝 (A.backgroundLimit i - A.backgroundLimit l)) := hback_i.sub hback_l
  set K := |A.backgroundLimit i - A.backgroundLimit l| + 1
  have hbnd : ∀ᶠ q in atTop, |A.background q i - A.background q l| ≤ K := by
    filter_upwards [hback.eventually (Metric.ball_mem_nhds _ one_pos)] with q hq
    rw [Real.dist_eq] at hq
    have := abs_sub_abs_le_abs_sub (A.background q i - A.background q l)
      (A.backgroundLimit i - A.backgroundLimit l)
    linarith
  have hdiff : ∀ q, Real.log (A.scale q i) - Real.log (A.scale q l) =
      ∑ j, c j * A.scale q j + (A.background q i - A.background q l) := by
    intro q
    rw [A.exact_dependency q i hi, A.exact_dependency q l hl]
    simp only [hc, sub_mul, Finset.sum_sub_distrib]
    ring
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
    obtain ⟨j, hj⟩ := hzero
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  set j₀ := T.min' hT
  have hj₀ : c j₀ ≠ 0 := (Finset.mem_filter.1 (T.min'_mem hT)).2
  have hbefore : ∀ j, j < j₀ → c j = 0 := by
    intro j hj
    by_contra hne
    exact absurd (T.min'_le j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩))
      (not_le.2 hj)
  refine ⟨j₀, ?_, ?_⟩
  · intro j hj
    simpa [hc] using hbefore j hj
  · by_contra hneg
    push Not at hneg
    have hneg' : c j₀ < 0 := lt_of_le_of_ne hneg hj₀
    exfalso
    set M := ∑ j, |c j|
    set ε := |c j₀| / (2 * (M + 1))
    have hε : 0 < ε := by
      have := abs_pos.2 hj₀
      positivity
    have hsmall : ∀ j, ∀ᶠ q in atTop, j₀ < j → A.scale q j ≤ ε * A.scale q j₀ := by
      intro j
      by_cases hj : j₀ < j
      · filter_upwards [(A.hierarchy j₀ j hj).eventually (gt_mem_nhds hε)] with q hq _
        have := A.positive q j₀
        rw [div_lt_iff₀ this] at hq
        linarith
      · exact Eventually.of_forall fun _ h => absurd h hj
    have hsmall' := eventually_all.2 hsmall
    have hlarge := (A.diverges j₀).eventually
      (eventually_gt_atTop (4 * K / |c j₀|))
    obtain ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩ :=
      (((hgap.eventually (eventually_ge_atTop 0)).and hbnd).and hsmall').and hlarge |>.exists
    rw [hdiff q] at hq1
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
      · intro hj
        exfalso
        apply hj
        simp
    have hlater : ∑ j ∈ Finset.univ.filter (j₀ < ·), c j * A.scale q j ≤
        ε * M * A.scale q j₀ := by
      have : ∀ j ∈ Finset.univ.filter (j₀ < ·),
          c j * A.scale q j ≤ |c j| * (ε * A.scale q j₀) := by
        intro j hj
        have hj' := (Finset.mem_filter.1 hj).2
        calc c j * A.scale q j ≤ |c j| * A.scale q j :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (A.positive q j).le
          _ ≤ |c j| * (ε * A.scale q j₀) :=
              mul_le_mul_of_nonneg_left (hq3 j hj') (abs_nonneg _)
      refine (Finset.sum_le_sum this).trans ?_
      rw [← Finset.sum_mul]
      have hsub : ∑ j ∈ Finset.univ.filter (j₀ < ·), |c j| ≤ M :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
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
    have := le_abs_self (A.background q i - A.background q l)
    nlinarith

private theorem exponentOfCoordinates_pos_of_leading {m : ℕ} {c : Space m}
    (hleading : ∃ i, 0 < c i ∧ ∀ j, j < i → c j = 0) :
    0 < exponentOfCoordinates m c := by
  induction m with
  | zero =>
    rcases hleading with ⟨i, _, _⟩
    exact Fin.elim0 i
  | succ m ih =>
    rcases hleading with ⟨i, hi, hzero⟩
    change toLex (0, (0 : Retest.FlagExponent m)) <
      toLex (c 0, exponentOfCoordinates m (Fin.tail c))
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hi0 : i = 0
    · exact Or.inl (by simpa [hi0] using hi)
    · have hval : 0 < i.val := by
        have hne : i.val ≠ 0 := by
          intro h
          exact hi0 (Fin.ext h)
        omega
      have hc0 : c 0 = 0 := hzero 0 hval
      let i' : Fin m := ⟨i.val - 1, by omega⟩
      have hisucc : i'.succ = i := by
        apply Fin.ext
        simp [i']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simpa [hc0]
      · apply ih
        refine ⟨i', ?_, ?_⟩
        · simpa [Fin.tail, hisucc] using hi
        · intro j hj
          apply hzero j.succ
          rw [← hisucc]
          exact Fin.succ_lt_succ_iff.mpr hj

/-- Along a flag sequence, the coefficient rows of two dependent nodes decrease lexicographically: the
row of the earlier node minus that of the later one is a positive exponent.
Source: `02-flags.tex:17–71`. -/
theorem flag_rows_lex (D : RealFlagCoordinates F n b) {i l : Fin m}
    (hi : i ∉ Set.range F.freeNode) (hl : l ∉ Set.range F.freeNode) (hil : i < l) :
    0 < exponentOfCoordinates m (F.coefficient i - F.coefficient l) := by
  apply exponentOfCoordinates_pos_of_leading
  obtain ⟨j₀, hbefore, hpos⟩ := flag_rows_first_positive D.flag hi hl hil
  exact ⟨j₀, by simpa using hpos, by simpa using hbefore⟩

end Hilbert16.MixedLayers
