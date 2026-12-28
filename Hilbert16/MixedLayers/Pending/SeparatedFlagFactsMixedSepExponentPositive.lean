import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

private theorem exponentOfCoordinates_pos_of_first {m : ℕ} (c : Space m) (j : Fin m)
    (hzero : ∀ l : Fin m, l < j → c l = 0) (hpos : 0 < c j) :
    0 < exponentOfCoordinates m c := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex ((0 : Space (m + 1)) 0,
        exponentOfCoordinates m (Fin.tail (0 : Space (m + 1)))) <
      toLex (c 0, exponentOfCoordinates m (Fin.tail c))
    rw [show (0 : Space (m + 1)) 0 = (0 : ℝ) from rfl]
    rw [show Fin.tail (0 : Space (m + 1)) = (0 : Space m) by
      ext i; simp [Fin.tail]]
    rw [exponentOfCoordinates_zero, Prod.Lex.toLex_lt_toLex]
    by_cases hj : j = 0
    · exact Or.inl (by simpa [hj] using hpos)
    · refine Or.inr ⟨?_, ?_⟩
      · have h0j : (0 : Fin (m + 1)) < j := by
          have : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
          exact this
        exact (hzero 0 h0j).symm
      · have hv : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        let j' : Fin m := ⟨j.val - 1, by omega⟩
        have hj' : j'.succ = j := by
          apply Fin.ext
          rw [Fin.val_succ]
          show j'.val + 1 = j.val
          have : j'.val = j.val - 1 := rfl
          rw [this]
          exact Nat.sub_add_cancel (Nat.succ_le_of_lt hv)
        apply ih (Fin.tail c) j'
        · intro l hl
          have hls : l.succ < j := by
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl
          simpa [Fin.tail] using hzero l.succ hls
        · simpa [Fin.tail, hj'] using hpos

private theorem flag_eventually_scale_le (A : FlagSequence F) {i j : Fin m} (hij : i ≤ j) :
    ∀ᶠ q in atTop, A.scale q j ≤ A.scale q i := by
  rcases lt_or_eq_of_le hij with hij | rfl
  · filter_upwards [(A.hierarchy i j hij).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with q hq
    have hpos := A.positive q i
    exact (div_lt_one hpos).mp hq |>.le
  · exact Eventually.of_forall fun _ => le_rfl

private theorem eventually_abs_flag_background_le (A : FlagSequence F) (i : Fin m) :
    ∀ᶠ q in atTop, |A.background q i| ≤ |A.backgroundLimit i| + 1 := by
  have h : Tendsto (fun q => A.background q i) atTop (𝓝 (A.backgroundLimit i)) :=
    (continuous_apply i).continuousAt.tendsto.comp A.background_converges
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ one_pos)] with q hq
  rw [Real.dist_eq] at hq
  have habs := abs_sub_abs_le_abs_sub (A.background q i) (A.backgroundLimit i)
  linarith

private theorem flag_leading_log_bound (A : FlagSequence F) {d j : Fin m}
    (hd : d ∉ Set.range F.freeNode) (hdj : d < j)
    (hpos : 0 < F.coefficient d j) (hzero : ∀ l, l < j → F.coefficient d l = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in atTop, Real.log (A.scale q d) ≤ K * A.scale q j := by
  refine ⟨(∑ l, |F.coefficient d l|) + |A.backgroundLimit d| + 2, by positivity, ?_⟩
  have hle : ∀ l : Fin m, ∀ᶠ q in atTop, j ≤ l → A.scale q l ≤ A.scale q j := by
    intro l
    by_cases hjl : j ≤ l
    · exact (flag_eventually_scale_le A hjl).mono fun _ hq _ => hq
    · exact Eventually.of_forall fun _ h => absurd h hjl
  have hall : ∀ᶠ q in atTop, ∀ l : Fin m, j ≤ l → A.scale q l ≤ A.scale q j :=
    eventually_all.2 hle
  have hone : ∀ᶠ q in atTop, 1 ≤ A.scale q j :=
    (A.diverges j).eventually (eventually_ge_atTop 1)
  filter_upwards [hall, hone, eventually_abs_flag_background_le A d] with q hq h1 hb
  rw [A.exact_dependency q d hd]
  have hterm : ∀ l, F.coefficient d l * A.scale q l ≤
      |F.coefficient d l| * A.scale q j := by
    intro l
    by_cases hjl : j ≤ l
    · calc F.coefficient d l * A.scale q l ≤ |F.coefficient d l| * A.scale q l :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (A.positive q l).le
        _ ≤ |F.coefficient d l| * A.scale q j :=
            mul_le_mul_of_nonneg_left (hq l hjl) (abs_nonneg _)
    · have hlj : l < j := lt_of_not_ge hjl
      rw [hzero l hlj, zero_mul]
      exact mul_nonneg (abs_nonneg _) (A.positive q j).le
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hterm l)
  rw [← Finset.sum_mul] at hsum
  have hbq : A.background q d ≤ (|A.backgroundLimit d| + 2) * A.scale q j := by
    have habs := le_abs_self (A.background q d)
    have h2 : (|A.backgroundLimit d| + 2) * 1 ≤
        (|A.backgroundLimit d| + 2) * A.scale q j :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  linarith

private theorem flag_leading_sameHeight (A : FlagSequence F) {d j : Fin m}
    (hd : d ∉ Set.range F.freeNode) (hdj : d < j)
    (hpos : 0 < F.coefficient d j) (hzero : ∀ l, l < j → F.coefficient d l = 0) :
    SameHeight A d j := by
  obtain ⟨K, hK, hlog⟩ := flag_leading_log_bound A hd hdj hpos hzero
  have hexp : ∀ᶠ q in atTop, K * A.scale q j ≤ Real.exp (A.scale q j) := by
    filter_upwards [(A.diverges j).eventually (eventually_ge_atTop (2 * K))] with q hq
    have hq0 : 0 ≤ A.scale q j := (A.positive q j).le
    have hquad := Real.quadratic_le_exp_of_nonneg hq0
    nlinarith
  constructor
  · refine ⟨2, ?_⟩
    filter_upwards [hlog, hexp] with q hq hq'
    change A.scale q d ≤ Real.exp (Real.exp (A.scale q j))
    calc A.scale q d = Real.exp (Real.log (A.scale q d)) :=
          (Real.exp_log (A.positive q d)).symm
      _ ≤ _ := Real.exp_le_exp.2 (hq.trans hq')
  · exact ⟨0, flag_eventually_scale_le A hdj.le⟩

private theorem flag_sameHeight_middle (A : FlagSequence F) {i l j : Fin m}
    (hil : i ≤ l) (hlj : l ≤ j) (hij : SameHeight A i j) : SameHeight A l j := by
  obtain ⟨N, hN⟩ := hij.1
  refine ⟨⟨N, ?_⟩, ⟨0, flag_eventually_scale_le A hlj⟩⟩
  filter_upwards [flag_eventually_scale_le A hil, hN] with q hli hbound
  exact hli.trans hbound

private theorem exists_coeff_row_difference (D : RealFlagCoordinates F n b) {d e : Fin m}
    (hd : d ∉ Set.range F.freeNode) (he : e ∉ Set.range F.freeNode) (hde : d < e) :
    ∃ j₀ : Fin m, (∀ j, j < j₀ → F.coefficient d j - F.coefficient e j = 0) ∧
      0 < F.coefficient d j₀ - F.coefficient e j₀ := by
  classical
  set c : Space m := fun j => F.coefficient d j - F.coefficient e j with hc
  have hgap : Tendsto (fun q => Real.log (D.flag.scale q d) - Real.log (D.flag.scale q e))
      atTop atTop := by
    have h1 : Tendsto (fun q => D.flag.scale q e / D.flag.scale q d) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨D.flag.hierarchy d e hde,
        Eventually.of_forall fun q => div_pos (D.flag.positive q e) (D.flag.positive q d)⟩
    have h3 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
    refine h3.congr fun q => ?_
    simp only [Function.comp_apply]
    rw [Real.log_div (D.flag.positive q e).ne' (D.flag.positive q d).ne']
    ring
  have hbg (q : ℕ) (r : Fin m) : |D.flag.background q r| ≤ D.backgroundBound := by
    have hnorm := D.background_bounded _ (D.reference_ordinary q)
    rw [← D.reference_background q] at hnorm
    have hi : ‖D.flag.background q r‖ ≤ D.backgroundBound :=
      ((pi_norm_le_iff_of_nonneg D.backgroundBound_positive.le).1 hnorm) r
    simpa [Real.norm_eq_abs] using hi
  have hid : ∀ q, Real.log (D.flag.scale q d) - Real.log (D.flag.scale q e) =
      (∑ j, c j * D.flag.scale q j) + (D.flag.background q d - D.flag.background q e) := by
    intro q
    rw [D.flag.exact_dependency q d hd, D.flag.exact_dependency q e he]
    simp only [hc, sub_mul, Finset.sum_sub_distrib]
    ring
  have hsum : Tendsto (fun q => ∑ j, c j * D.flag.scale q j) atTop atTop := by
    have hge : ∀ q,
        (Real.log (D.flag.scale q d) - Real.log (D.flag.scale q e)) -
            (2 * D.backgroundBound) ≤
          ∑ j, c j * D.flag.scale q j := by
      intro q
      rw [hid q]
      have hdiff : D.flag.background q d - D.flag.background q e ≤
          2 * D.backgroundBound := by
        have := le_abs_self (D.flag.background q d - D.flag.background q e)
        have habs : |D.flag.background q d - D.flag.background q e| ≤
            |D.flag.background q d| + |D.flag.background q e| := by
          simpa [Real.norm_eq_abs] using norm_sub_le (D.flag.background q d) (D.flag.background q e)
        have hbd := hbg q d
        have hbe := hbg q e
        linarith
      linarith
    have hshift := tendsto_atTop_add_const_right atTop
      (-(2 * D.backgroundBound)) hgap
    exact tendsto_atTop_mono hge hshift
  by_cases hzero : ∀ j, c j = 0
  · exfalso
    obtain ⟨q, hq⟩ := (hsum.eventually (eventually_gt_atTop 0)).exists
    have hz : ∑ j, c j * D.flag.scale q j = 0 := by
      simp [hzero, zero_mul, Finset.sum_const_zero]
    linarith
  · push Not at hzero
    let T := Finset.univ.filter (fun j => c j ≠ 0)
    have hT : T.Nonempty := by
      obtain ⟨j, hj⟩ := hzero
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let j₀ := T.min' hT
    have hne : c j₀ ≠ 0 := (Finset.mem_filter.mp (T.min'_mem hT)).2
    have hbefore : ∀ j, j < j₀ → c j = 0 := by
      intro j hj
      by_contra hnz
      exact (not_le_of_gt hj) (T.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩))
    refine ⟨j₀, ?_, ?_⟩
    · intro j hj
      simpa [hc] using hbefore j hj
    · by_contra hneg
      have hlt : c j₀ < 0 := lt_of_le_of_ne (not_lt.mp hneg) hne
      let later : Finset (Fin m) := Finset.univ.filter (fun j => j₀ < j)
      let bracket : ℕ → ℝ := fun q =>
        c j₀ + ∑ j ∈ later, c j * (D.flag.scale q j / D.flag.scale q j₀)
      have hsplit : ∀ q, ∑ j, c j * D.flag.scale q j =
          D.flag.scale q j₀ * bracket q := by
        intro q
        have hZ := D.flag.positive q j₀
        have hunion := Finset.sum_filter_not_add_sum_filter Finset.univ (fun j => j₀ < j)
          (fun j => c j * D.flag.scale q j)
        have hsingle :
            ∑ j ∈ Finset.univ.filter (fun j => ¬ j₀ < j), c j * D.flag.scale q j =
              c j₀ * D.flag.scale q j₀ := by
          rw [Finset.sum_eq_single j₀]
          · intro j hj hneq
            have hjle : j ≤ j₀ := not_lt.mp (Finset.mem_filter.mp hj).2
            rw [hbefore j (lt_of_le_of_ne hjle hneq), zero_mul]
          · intro hnot
            exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr le_rfl⟩)).elim
        have hlater : ∑ j ∈ later, c j * D.flag.scale q j =
            D.flag.scale q j₀ * ∑ j ∈ later, c j * (D.flag.scale q j / D.flag.scale q j₀) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs => rw [← mul_div_cancel₀ (D.flag.scale q j) hZ.ne']
          ring
        rw [← hunion, hsingle, hlater]
        simp only [bracket]
        ring
      have htail : Tendsto (fun q => ∑ j ∈ later,
          c j * (D.flag.scale q j / D.flag.scale q j₀)) atTop (𝓝 0) := by
        have hterms : ∀ j ∈ later, Tendsto (fun q =>
            c j * (D.flag.scale q j / D.flag.scale q j₀)) atTop (𝓝 0) := by
          intro j hj
          have hltj : j₀ < j := (Finset.mem_filter.mp hj).2
          simpa using (D.flag.hierarchy j₀ j hltj).const_mul (c j)
        simpa using tendsto_finsetSum later hterms
      have hbr : Tendsto bracket atTop (𝓝 (c j₀)) := by
        have hconst : Tendsto (fun _ : ℕ => c j₀) atTop (𝓝 (c j₀)) := tendsto_const_nhds
        simpa [bracket, add_zero] using hconst.add htail
      have hbrneg : ∀ᶠ q in atTop, bracket q < 0 := by
        simpa [Set.mem_Iio] using hbr.eventually (Iio_mem_nhds hlt)
      have hsumneg : ∀ᶠ q in atTop, ∑ j, c j * D.flag.scale q j < 0 := by
        filter_upwards [hbrneg] with q hq
        rw [hsplit q]
        exact mul_neg_of_pos_of_neg (D.flag.positive q j₀) hq
      obtain ⟨q, hn, hp⟩ := (hsumneg.and (hsum.eventually (eventually_gt_atTop 0))).exists
      exact (not_lt_of_ge hp.le) hn

private theorem flag_rows_lex_local (D : RealFlagCoordinates F n b) {i l : Fin m}
    (hi : i ∉ Set.range F.freeNode) (hl : l ∉ Set.range F.freeNode) (hil : i < l) :
    0 < exponentOfCoordinates m (F.coefficient i - F.coefficient l) := by
  obtain ⟨j₀, hbefore, hpos⟩ := exists_coeff_row_difference D hi hl hil
  apply exponentOfCoordinates_pos_of_first _ j₀
  · intro j hj
    simpa [Pi.sub_apply] using hbefore j hj
  · simpa [Pi.sub_apply] using hpos

private theorem mixedRow_ratio_positive (A : PrimitiveFlagMap (.mixed S C) D)
    {d : Fin m} (hd : d ∉ Set.range F.freeNode)
    (hsupport : ∀ j, F.coefficient d j ≠ 0 → j ∉ Set.range F.freeNode)
    {l : Fin m} (hdl : d < l) :
    0 < exponentOfCoordinates m (F.coefficient d - F.coefficient l) := by
  by_cases hl : l ∉ Set.range F.freeNode
  · exact flag_rows_lex_local D hd hl hdl
  · obtain ⟨j₀, hjd, hjpos, hjzero⟩ := F.leading d hd
    have hjdep : j₀ ∉ Set.range F.freeNode := hsupport j₀ (ne_of_gt hjpos)
    have hj0 : d < j₀ := hjd
    have hfree : l ∈ Set.range F.freeNode := by
      by_contra hfree
      exact hl hfree
    have hjle : j₀ ≤ l := by
      by_contra hnot
      have hjlt : l < j₀ := lt_of_not_ge hnot
      have hlead := flag_leading_sameHeight D.flag hd hj0 hjpos hjzero
      have hmiddle : SameHeight D.flag l j₀ :=
        flag_sameHeight_middle D.flag (le_of_lt hdl) (le_of_lt hjlt) hlead
      have hsat := D.flag_saturated.2 j₀ l hjdep hfree ⟨hmiddle.2, hmiddle.1⟩
      exact (not_lt_of_ge (le_of_lt hjlt)) hsat.1
    refine exponentOfCoordinates_pos_of_first _ j₀ ?_ ?_
    · intro j hj
      change F.coefficient d j - F.coefficient l j = 0
      rw [hjzero j hj]
      rw [F.triangular l j (le_of_lt (hj.trans_le hjle))]
      simp
    · simp only [Pi.sub_apply]
      rw [F.triangular l j₀ hjle]
      simpa using hjpos

private theorem mixedDetuning_leadIndex (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) :
    leadIndex (mixedDetuningCoeff A c₀) = (mixedDetuningNode A c₀ : WithTop (Fin m)) := by
  cases hidx : leadIndex (mixedDetuningCoeff A c₀) with
  | top =>
      have hnode : mixedDetuningNode A c₀ = mixedLeadNode A := by
        unfold mixedDetuningNode
        rw [hidx, ← WithTop.none_eq_top]
        rfl
      rw [hnode] at hlead
      exact False.elim (lt_irrefl _ hlead)
  | coe j =>
      have hnode : mixedDetuningNode A c₀ = j := by
        unfold mixedDetuningNode
        rw [hidx, ← WithTop.some_eq_coe]
        rfl
      rw [hnode]

private theorem mixedDetuning_zero_before (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) {l : Fin m}
    (hl : l < mixedDetuningNode A c₀) : mixedDetuningCoeff A c₀ l = 0 := by
  classical
  by_contra hnz
  have hmem : l ∈ Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
  have hmin : leadIndex (mixedDetuningCoeff A c₀) ≤ (l : WithTop (Fin m)) := by
    unfold leadIndex
    exact Finset.min_le hmem
  rw [mixedDetuning_leadIndex A c₀ hlead] at hmin
  exact (not_le_of_gt hl) (WithTop.coe_le_coe.mp hmin)

private theorem mixedDetuning_ne_at_lead (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) :
    mixedDetuningCoeff A c₀ (mixedDetuningNode A c₀) ≠ 0 := by
  classical
  let cH := mixedDetuningCoeff A c₀
  let T := Finset.univ.filter (fun j : Fin m => cH j ≠ 0)
  have hT : T.Nonempty := by
    by_contra h
    have hall : ∀ j, cH j = 0 := by
      intro j
      by_contra hj
      exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have htop : leadIndex cH = ⊤ := by
      unfold leadIndex
      simp [hall]
    have hnode : mixedDetuningNode A c₀ = mixedLeadNode A := by
      unfold mixedDetuningNode
      rw [htop, ← WithTop.none_eq_top]
      rfl
    rw [hnode] at hlead
    exact False.elim (lt_irrefl _ hlead)
  let j := T.min' hT
  have hjmem : j ∈ T := Finset.min'_mem T hT
  have hidxj : leadIndex cH = (j : WithTop (Fin m)) := by
    unfold leadIndex
    change T.min = (j : WithTop (Fin m))
    rw [← Finset.coe_min' hT]
  have hnodej : mixedDetuningNode A c₀ = j := by
    unfold mixedDetuningNode
    rw [hidxj, ← WithTop.some_eq_coe]
    rfl
  have hji : j = mixedDetuningNode A c₀ := hnodej.symm
  have hjne : cH j ≠ 0 := (Finset.mem_filter.mp hjmem).2
  simpa [cH, hji] using hjne

private theorem mixed_second_clock_primary (A : PrimitiveFlagMap (.mixed S C) D) :
    ∃ r, A.clockExpression 1 = .primary r := by
  have hprimary : (A.clockExpression 1).IsPrimary := A.large_clock_regime.2.1
  cases hclock : A.clockExpression 1 with
  | primary r => exact ⟨r, rfl⟩
  | ordinary value => simp only [hclock, ClockExpression.IsPrimary] at hprimary

/- Proof sketch. As `mixedExponent_positive` (Pending/ComparableFlagFacts.lean). The leading node `i` of `L` is dependent, `F_i`
is lexicographically positive with first index `> i`; the detuning coefficient vector `c_H` vanishes up to its leading node
`i' > i` (`hlead`; `mixedDetuningNode` is the first index where `c_H` is nonzero (`leadIndex`), so `c_H` vanishes
at every `l ≤ i`; without `hlead` an arbitrary `B` in a clock slot can make the node-`i` entry negative); a clock slot has exponent `ν c_L + B c_H - a F_i - τ (F_i - F_{i'})` with first nonzero entry
`ν A_L > 0` at `i` (`ν > 0`; at `ν = 0` the slot carries `F_i`), `h₀` and `h_H` carry the positive rows `F_i`, `F_{i'}`, and the
ratio slots `F_i - F_l` (`l > i`) and `F_{i'} - F_l` (`l > i'`) are positive (rows start after their node). -/
theorem mixedSepExponent_positive (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) {ν : ℝ} (hν : 0 ≤ ν) (Q : ℕ)
    (dec : Fin Q → ℚ × ℕ × ℕ) (t : Fin (Q + 2 * m + 2)) :
    0 < exponentOfCoordinates m (mixedSepExponent A c₀ ν Q dec t) := by
  classical
  let i := mixedLeadNode A
  let i' := mixedDetuningNode A c₀
  let P := mixedPrimary A
  have hclock0 : A.clockExpression 0 = .primary (mixed_first_clock_primary A).choose :=
    (mixed_first_clock_primary A).choose_spec
  have hcoeff0 : clockCoefficients (A.clockExpression 0) = P.coefficient := by
    funext l
    change clockCoefficients (A.clockExpression 0) l =
      clockCoefficients (.primary (mixed_first_clock_primary A).choose) l
    exact congrArg (fun c : ClockExpression D A.primaryCount A.primary =>
      clockCoefficients c l) hclock0
  have hLbefore : ∀ l : Fin m, l < i → clockCoefficients (A.clockExpression 0) l = 0 := by
    intro l hl
    rw [hcoeff0]
    exact P.positive_leading.choose_spec.2 l (by simpa [i, mixedLeadNode] using hl)
  have hLpos : 0 < mixedLeadCoeff A := mixedLeadCoeff_pos A
  have hL_at : clockCoefficients (A.clockExpression 0) i = mixedLeadCoeff A := by
    rw [hcoeff0]
    rfl
  have hdep_i : i ∉ Set.range F.freeNode := P.primary_logs i (ne_of_gt hLpos)
  have hdetIndex := mixedDetuning_leadIndex A c₀ hlead
  have hdetbefore : ∀ l : Fin m, l < i' → mixedDetuningCoeff A c₀ l = 0 := by
    intro l hl
    exact mixedDetuning_zero_before A c₀ hlead hl
  have hdetAt : mixedDetuningCoeff A c₀ i' ≠ 0 :=
    mixedDetuning_ne_at_lead A c₀ hlead
  have hprimary1 : ∃ r, A.clockExpression 1 = .primary r := mixed_second_clock_primary A
  obtain ⟨r1, hclock1⟩ := hprimary1
  let P1 := A.primary r1
  have hcoeff1 : clockCoefficients (A.clockExpression 1) = P1.coefficient := by
    funext l
    change clockCoefficients (A.clockExpression 1) l = (A.primary r1).coefficient l
    rw [hclock1]
    rfl
  have hdetSupport : ∀ l : Fin m, F.coefficient i' l ≠ 0 → l ∉ Set.range F.freeNode := by
    have hnotboth : clockCoefficients (A.clockExpression 1) i' ≠ 0 ∨
        clockCoefficients (A.clockExpression 0) i' ≠ 0 := by
      by_contra h
      push Not at h
      apply hdetAt
      simp [mixedDetuningCoeff, h.1, h.2]
    rcases hnotboth with hW | hL
    · intro l hl
      have hW' : P1.coefficient i' ≠ 0 := by
        rw [← hcoeff1]
        exact hW
      exact P1.polynomial_logs i' hW' l hl
    · intro l hl
      have hprimary0 : clockCoefficients (A.clockExpression 0) i' = P.coefficient i' :=
        congrFun hcoeff0 i'
      rw [hprimary0] at hL
      exact P.polynomial_logs i' hL l hl
  have hdep_i' : i' ∉ Set.range F.freeNode := by
    intro hfree
    have hnotboth : clockCoefficients (A.clockExpression 1) i' ≠ 0 ∨
        clockCoefficients (A.clockExpression 0) i' ≠ 0 := by
      by_contra h
      push Not at h
      apply hdetAt
      simp [mixedDetuningCoeff, h.1, h.2]
    rcases hnotboth with hW | hL
    · have hW' : P1.coefficient i' ≠ 0 := by
        rw [← hcoeff1]
        exact hW
      exact (P1.primary_logs i' hW') hfree
    · have hprimary0 : clockCoefficients (A.clockExpression 0) i' = P.coefficient i' :=
        congrFun hcoeff0 i'
      rw [hprimary0] at hL
      exact (P.primary_logs i' hL) hfree
  have hrowI : 0 < exponentOfCoordinates m (F.coefficient i) := by
    obtain ⟨j, hj, hp, hz⟩ := F.leading i hdep_i
    exact exponentOfCoordinates_pos_of_first _ j hz hp
  have hrowI' : 0 < exponentOfCoordinates m (F.coefficient i') := by
    obtain ⟨j, hj, hp, hz⟩ := F.leading i' hdep_i'
    exact exponentOfCoordinates_pos_of_first _ j hz hp
  have hratioI := fun {l : Fin m} (hl : i < l) =>
    mixedRow_ratio_positive A hdep_i
      (fun j hj => P.polynomial_logs i (ne_of_gt hLpos) j hj) hl
  have hratioI' := fun {l : Fin m} (hl : i' < l) =>
    mixedRow_ratio_positive A hdep_i' hdetSupport hl
  have hdet_i : mixedDetuningCoeff A c₀ i = 0 := by
    exact mixedDetuning_zero_before A c₀ hlead (by simpa [i, i'] using hlead)
  have hFi_i : F.coefficient i i = 0 := F.triangular i i le_rfl
  have hFip_i : F.coefficient i' i = 0 := F.triangular i' i (le_of_lt hlead)
  have hFi_before : ∀ l : Fin m, l < i → F.coefficient i l = 0 := by
    intro l hl
    exact F.triangular i l (le_of_lt hl)
  have hFip_before : ∀ l : Fin m, l < i → F.coefficient i' l = 0 := by
    intro l hl
    exact F.triangular i' l (le_of_lt (hl.trans hlead))
  by_cases hQ : t.val < Q
  · by_cases hν0 : ν = 0
    · simpa [mixedSepExponent, hQ, hν0, i] using hrowI
    · apply exponentOfCoordinates_pos_of_first _ i
      · intro l hl
        have hL := hLbefore l hl
        have hH := hdetbefore l (by omega)
        have hFi := hFi_before l hl
        have hFip := hFip_before l hl
        simp [mixedSepExponent, hQ, hν0, i, i', hL, hH, hFi, hFip, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
      · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
        have hmul : 0 < ν * mixedLeadCoeff A := mul_pos hνpos hLpos
        simpa [mixedSepExponent, hQ, hν0, i, i', hL_at, hdet_i, hFi_i, hFip_i,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hmul
  · simp only [mixedSepExponent, dif_neg hQ]
    by_cases hQeq : t.val = Q
    · simpa [hQeq, i] using hrowI
    · simp only [if_neg hQeq]
      by_cases h1 : t.val < Q + 1 + m
      · simp only [dif_pos h1]
        by_cases hratio : i.val < t.val - (Q + 1)
        · have hil : i < (⟨t.val - (Q + 1), by omega⟩ : Fin m) :=
            Fin.lt_iff_val_lt_val.mpr hratio
          simpa [hratio, i] using hratioI hil
        · simpa [hratio, i] using hrowI
      · simp only [dif_neg h1]
        by_cases hdet : t.val = Q + 1 + m
        · simpa [hdet, i'] using hrowI'
        · simp only [if_neg hdet]
          by_cases h2 : t.val < Q + 2 + 2 * m
          · simp only [dif_pos h2]
            by_cases hratio : i'.val < t.val - (Q + 2 + m)
            · have hil : i' < (⟨t.val - (Q + 2 + m), by omega⟩ : Fin m) :=
                Fin.lt_iff_val_lt_val.mpr hratio
              simpa [hratio, i'] using hratioI' hil
            · simpa [hratio, i'] using hrowI
          · simpa [h2] using hrowI

end Hilbert16.MixedLayers
