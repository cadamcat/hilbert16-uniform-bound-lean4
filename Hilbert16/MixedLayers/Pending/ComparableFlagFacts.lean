import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ComparableFactorAnalytic
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.PrefixSupport
/-!
# Elementary facts of the comparable mixed presentation
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/-- A vector whose first nonzero coordinate is positive has a positive exponent in the
lexicographic order on exponent tuples. -/
private theorem mixedExp_pos_of_first {m : ℕ} (c : Space m) (j : Fin m)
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

/-- Along the reference flag, `log Z_i - log Z_j` tends to `+∞` for `i < j`. -/
private theorem mixedExp_log_gap_tendsto (D : RealFlagCoordinates F n b) {i j : Fin m}
    (hij : i < j) :
    Tendsto (fun q => Real.log (D.flag.scale q i) - Real.log (D.flag.scale q j)) atTop atTop := by
  have h1 : Tendsto (fun q => D.flag.scale q j / D.flag.scale q i) atTop
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨D.flag.hierarchy i j hij,
      Eventually.of_forall fun q => div_pos (D.flag.positive q j) (D.flag.positive q i)⟩
  have h3 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  refine h3.congr fun q => ?_
  simp only [Function.comp_apply]
  rw [Real.log_div (D.flag.positive q j).ne' (D.flag.positive q i).ne']
  ring

private theorem mixedExp_background_coord_abs_le (D : RealFlagCoordinates F n b) (i : Fin m)
    (q : ℕ) : |D.flag.background q i| ≤ D.backgroundBound := by
  have hnorm := D.background_bounded _ (D.reference_ordinary q)
  rw [← D.reference_background q] at hnorm
  have hi : ‖D.flag.background q i‖ ≤ D.backgroundBound :=
    ((pi_norm_le_iff_of_nonneg D.backgroundBound_positive.le).1 hnorm) i
  simpa [Real.norm_eq_abs] using hi

private theorem mixedExp_background_diff_le (D : RealFlagCoordinates F n b) (d e : Fin m)
    (q : ℕ) : |D.flag.background q d - D.flag.background q e| ≤ 2 * D.backgroundBound := by
  have hd := mixedExp_background_coord_abs_le D d q
  have he := mixedExp_background_coord_abs_le D e q
  have habs : |D.flag.background q d - D.flag.background q e| ≤
      |D.flag.background q d| + |D.flag.background q e| := by
    simpa [Real.norm_eq_abs] using norm_sub_le (D.flag.background q d) (D.flag.background q e)
  linarith

/-- For dependent `d < e`, the affine combination `∑ (F_d - F_e)_j Z_j` tends to `+∞`. -/
private theorem mixedExp_coeff_gap_tendsto (D : RealFlagCoordinates F n b) {d e : Fin m}
    (hd : d ∉ Set.range F.freeNode) (he : e ∉ Set.range F.freeNode) (hde : d < e) :
    Tendsto (fun q => ∑ j : Fin m, (F.coefficient d j - F.coefficient e j) * D.flag.scale q j)
      atTop atTop := by
  have hgap := mixedExp_log_gap_tendsto D hde
  have hid : ∀ q, Real.log (D.flag.scale q d) - Real.log (D.flag.scale q e) =
      (∑ j, (F.coefficient d j - F.coefficient e j) * D.flag.scale q j) +
        (D.flag.background q d - D.flag.background q e) := by
    intro q
    rw [D.flag.exact_dependency q d hd, D.flag.exact_dependency q e he]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hge : ∀ q, (Real.log (D.flag.scale q d) - Real.log (D.flag.scale q e)) +
      -(2 * D.backgroundBound) ≤
        ∑ j, (F.coefficient d j - F.coefficient e j) * D.flag.scale q j := by
    intro q
    rw [hid q]
    have hbg := le_abs_self (D.flag.background q d - D.flag.background q e)
    linarith [mixedExp_background_diff_le D d e q]
  exact tendsto_atTop_mono hge
    (tendsto_atTop_add_const_right atTop (-(2 * D.backgroundBound)) hgap)

/-- For dependent `d < e` there is a first index `j₀` where the rows `F_d` and `F_e` differ,
and the difference is positive there. -/
private theorem mixedExp_coeff_row_difference (D : RealFlagCoordinates F n b) {d e : Fin m}
    (hd : d ∉ Set.range F.freeNode) (he : e ∉ Set.range F.freeNode) (hde : d < e) :
    ∃ j₀ : Fin m, (∀ j, j < j₀ → F.coefficient d j - F.coefficient e j = 0) ∧
      0 < F.coefficient d j₀ - F.coefficient e j₀ := by
  classical
  set c : Space m := fun j => F.coefficient d j - F.coefficient e j with hc
  have hsum : Tendsto (fun q => ∑ j, c j * D.flag.scale q j) atTop atTop :=
    mixedExp_coeff_gap_tendsto D hd he hde
  by_cases hzero : ∀ j, c j = 0
  · exfalso
    obtain ⟨q, hq⟩ := (hsum.eventually (eventually_gt_atTop 0)).exists
    have hz : ∑ j, c j * D.flag.scale q j = 0 := by
      simp [hzero, zero_mul, Finset.sum_const_zero]
    linarith
  · push Not at hzero
    set T := Finset.univ.filter (fun j => c j ≠ 0) with hTdef
    have hT : T.Nonempty := by
      obtain ⟨j, hj⟩ := hzero
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    set j₀ := T.min' hT with hj₀
    have hne : c j₀ ≠ 0 := (Finset.mem_filter.mp (T.min'_mem hT)).2
    have hbefore : ∀ j, j < j₀ → c j = 0 := by
      intro j hj
      by_contra hnz
      exact absurd (T.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩))
        (not_le.mpr hj)
    refine ⟨j₀, ?_, ?_⟩
    · intro j hj
      simpa [hc] using hbefore j hj
    · by_contra hneg
      have hlt : c j₀ < 0 := lt_of_le_of_ne (not_lt.mp hneg) hne
      exfalso
      set later : Finset (Fin m) := Finset.univ.filter (fun j => j₀ < j) with hlaterdef
      set bracket : ℕ → ℝ := fun q =>
        c j₀ + ∑ j ∈ later, c j * (D.flag.scale q j / D.flag.scale q j₀) with hbdef
      have hsplit : ∀ q, ∑ j, c j * D.flag.scale q j = D.flag.scale q j₀ * bracket q := by
        intro q
        have hZ : 0 < D.flag.scale q j₀ := D.flag.positive q j₀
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
            exfalso
            apply hnot
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr le_rfl⟩
        have hlater : ∑ j ∈ later, c j * D.flag.scale q j =
            D.flag.scale q j₀ * ∑ j ∈ later, c j * (D.flag.scale q j / D.flag.scale q j₀) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs => rw [← mul_div_cancel₀ (D.flag.scale q j) hZ.ne']
          ring
        rw [← hunion, hsingle, hlater]
        simp only [hbdef]
        ring
      have htail : Tendsto (fun q => ∑ j ∈ later,
          c j * (D.flag.scale q j / D.flag.scale q j₀)) atTop (nhds 0) := by
        have hterms : ∀ j ∈ later, Tendsto (fun q =>
            c j * (D.flag.scale q j / D.flag.scale q j₀)) atTop (nhds 0) := by
          intro j hj
          have hltj : j₀ < j := (Finset.mem_filter.mp hj).2
          simpa using Filter.Tendsto.const_mul (c j) (D.flag.hierarchy j₀ j hltj)
        simpa using tendsto_finsetSum later hterms
      have hbr : Tendsto bracket atTop (nhds (c j₀)) := by
        have hconst : Tendsto (fun _ : ℕ => c j₀) atTop (nhds (c j₀)) := tendsto_const_nhds
        have hsumbr := hconst.add htail
        simpa [hbdef, add_zero] using hsumbr
      have hbr_neg : ∀ᶠ q in atTop, bracket q < 0 := by
        simpa [Set.mem_Iio] using hbr.eventually (Iio_mem_nhds hlt)
      have hsum_neg : ∀ᶠ q in atTop, ∑ j, c j * D.flag.scale q j < 0 := by
        filter_upwards [hbr_neg] with q hq
        rw [hsplit q]
        exact mul_neg_of_pos_of_neg (D.flag.positive q j₀) hq
      obtain ⟨q, hqn, hqp⟩ := (hsum_neg.and (hsum.eventually (eventually_gt_atTop 0))).exists
      exact lt_irrefl _ (hqn.trans hqp)

/-- The row `F_i` of the leading node is lexicographically positive. -/
private theorem mixedExp_row_pos (A : PrimitiveFlagMap (.mixed S C) D) :
    0 < exponentOfCoordinates m (F.coefficient (mixedLeadNode A)) := by
  have hi : mixedLeadNode A ∉ Set.range F.freeNode :=
    (mixedPrimary A).primary_logs (mixedLeadNode A) (mixedLeadCoeff_pos A).ne'
  obtain ⟨j, _, hpos, hzero⟩ := F.leading (mixedLeadNode A) hi
  exact mixedExp_pos_of_first (F.coefficient (mixedLeadNode A)) j hzero hpos

/-- A used ratio slot `F_i - F_l` is lexicographically positive. -/
private theorem mixedExp_ratio_pos (A : PrimitiveFlagMap (.mixed S C) D) {l : Fin m}
    (hl : MixedRatioUsed A l) :
    0 < exponentOfCoordinates m (F.coefficient (mixedLeadNode A) - F.coefficient l) := by
  have hil : mixedLeadNode A < l := by
    rcases lt_trichotomy (mixedLeadNode A) l with h | h | h
    · exact h
    · exact (hl.1 h.symm).elim
    · exact (hl.2 ((mixedPrimary A).positive_leading.choose_spec.2 l h)).elim
  have hi : mixedLeadNode A ∉ Set.range F.freeNode :=
    (mixedPrimary A).primary_logs (mixedLeadNode A) (mixedLeadCoeff_pos A).ne'
  have hldep : l ∉ Set.range F.freeNode := (mixedPrimary A).primary_logs l hl.2
  obtain ⟨j₀, hzero, hpos⟩ := mixedExp_coeff_row_difference D hi hldep hil
  refine mixedExp_pos_of_first _ j₀ ?_ ?_
  · intro j hj
    simpa [Pi.sub_apply] using hzero j hj
  · simpa [Pi.sub_apply] using hpos

/-- The slot `ν c_L - p F_i` (`ν > 0`) has first nonzero entry `ν c_L` at the leading node. -/
private theorem mixedExp_affine_pos (A : PrimitiveFlagMap (.mixed S C) D) {ν p : ℝ}
    (hν : 0 < ν) :
    0 < exponentOfCoordinates m
      (ν • (mixedPrimary A).coefficient - p • F.coefficient (mixedLeadNode A)) := by
  refine mixedExp_pos_of_first _ (mixedLeadNode A) ?_ ?_
  · intro j hj
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      (mixedPrimary A).positive_leading.choose_spec.2 j hj,
      F.triangular (mixedLeadNode A) j hj.le, mul_zero, sub_self]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      F.triangular (mixedLeadNode A) (mixedLeadNode A) le_rfl, mul_zero, sub_zero]
    exact mul_pos hν (mixedLeadCoeff_pos A)

/-- The unused slot `ν c_L` (`ν > 0`) has first nonzero entry `ν c_L` at the leading node. -/
private theorem mixedExp_smul_pos (A : PrimitiveFlagMap (.mixed S C) D) {ν : ℝ} (hν : 0 < ν) :
    0 < exponentOfCoordinates m (ν • (mixedPrimary A).coefficient) := by
  refine mixedExp_pos_of_first _ (mixedLeadNode A) ?_ ?_
  · intro j hj
    simp only [Pi.smul_apply, smul_eq_mul, (mixedPrimary A).positive_leading.choose_spec.2 j hj,
      mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos hν (mixedLeadCoeff_pos A)

/- Proof sketch. As `layerExponent_positive` (Pending/LayerExponentPos.lean): the leading node `i` of the first clock is
dependent (`primary_logs`), its row `F.coefficient i` is lexicographically positive with first index `> i`, the clock
coefficients vanish before `i` with `c_i > 0`; so `ν c - p F_i` has first nonzero entry `ν c_i > 0` at `i` (for `ν > 0`;
at `ν = 0` the slot carries `F_i`), `F_i` is positive, and a used ratio `F_i - F_l` (`l > i` since `c_l ≠ 0`, `l ≠ i`; row `l` starts after `l`) is positive;
an unused ratio slot (and the unreachable last branch) carries `ν c` for `ν > 0` and `F_i` at `ν = 0`. -/
/-- The small arguments of the charge-`ν` presentation have strictly positive exponents. -/
theorem mixedExponent_positive (A : PrimitiveFlagMap (.mixed S C) D) {ν : ℝ} (hν : 0 ≤ ν) (P : ℕ)
    (t : Fin (P + m + 2)) : 0 < exponentOfCoordinates m (mixedExponent A ν P t) := by
  unfold mixedExponent
  by_cases hP : t.val ≤ P
  · rw [if_pos hP]
    by_cases hν0 : ν = 0
    · rw [if_pos hν0]
      exact mixedExp_row_pos A
    · rw [if_neg hν0]
      exact mixedExp_affine_pos A (lt_of_le_of_ne hν (Ne.symm hν0))
  · rw [if_neg hP]
    by_cases h1 : t.val = P + 1
    · rw [if_pos h1]
      exact mixedExp_row_pos A
    · rw [if_neg h1]
      by_cases h2 : P + 2 ≤ t.val
      · rw [dif_pos h2]
        by_cases hu : MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩
        · rw [if_pos hu]
          exact mixedExp_ratio_pos A hu
        · rw [if_neg hu]
          by_cases hν0 : ν = 0
          · rw [if_pos hν0]
            exact mixedExp_row_pos A
          · rw [if_neg hν0]
            exact mixedExp_smul_pos A (lt_of_le_of_ne hν (Ne.symm hν0))
      · exfalso
        omega

/- Proof sketch. Finite intersection of open sets (`FlagChartExtension.domain_open`, `FlagOrdinaryExtension.domain_open`). -/
theorem isOpen_mixedChartData_ordinaryDomain {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) :
    IsOpen Y.ordinaryDomain := by
  unfold MixedChartData.ordinaryDomain
  exact IsOpen.inter
    (IsOpen.inter (IsOpen.inter E.domain_open (Y.clock 0).domain_open) (Y.clock 1).domain_open)
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)

end Hilbert16.MixedLayers
