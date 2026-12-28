import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FlagRowsLex
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastExponentOfCoordinates_pos_of_first {m : ℕ} (x : Space m) (j : Fin m)
    (hzero : ∀ i : Fin m, i < j → x i = 0) (hpos : 0 < x j) :
    0 < exponentOfCoordinates m x := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex ((0 : Space (m + 1)) 0,
        exponentOfCoordinates m (Fin.tail (0 : Space (m + 1)))) <
      toLex (x 0, exponentOfCoordinates m (Fin.tail x))
    rw [show (0 : Space (m + 1)) 0 = (0 : ℝ) from rfl]
    rw [show Fin.tail (0 : Space (m + 1)) = (0 : Space m) by
      ext i
      simp [Fin.tail]]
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
        apply ih (Fin.tail x) j'
        · intro i hi
          have his : i.succ < j := by
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hi
          simpa [Fin.tail] using hzero i.succ his
        · simpa [Fin.tail, hj'] using hpos

open scoped Topology BigOperators

private theorem fastLogScaleGapTendsto (D : RealFlagCoordinates F n b) {i j : Fin m}
    (hij : i < j) :
    Tendsto (fun q => Real.log (D.flag.scale q i) - Real.log (D.flag.scale q j)) atTop atTop := by
  have h1 : Tendsto (fun q => D.flag.scale q j / D.flag.scale q i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨D.flag.hierarchy i j hij,
      Eventually.of_forall fun q => div_pos (D.flag.positive q j) (D.flag.positive q i)⟩
  have h3 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  refine h3.congr fun q => ?_
  simp only [Function.comp_apply]
  rw [Real.log_div (D.flag.positive q j).ne' (D.flag.positive q i).ne']
  ring

private theorem fastBackgroundCoordAbsLe (D : RealFlagCoordinates F n b)
    (i : Fin m) (q : ℕ) : |D.flag.background q i| ≤ D.backgroundBound := by
  have hnorm := D.background_bounded _ (D.reference_ordinary q)
  rw [← D.reference_background q] at hnorm
  have hi : ‖D.flag.background q i‖ ≤ D.backgroundBound :=
    ((pi_norm_le_iff_of_nonneg D.backgroundBound_positive.le).1 hnorm) i
  simpa [Real.norm_eq_abs] using hi

private theorem fastBackgroundDiffLe (D : RealFlagCoordinates F n b) (i j : Fin m)
    (q : ℕ) : |D.flag.background q i - D.flag.background q j| ≤ 2 * D.backgroundBound := by
  have hi := fastBackgroundCoordAbsLe D i q
  have hj := fastBackgroundCoordAbsLe D j q
  calc
    |D.flag.background q i - D.flag.background q j|
      ≤ |D.flag.background q i| + |D.flag.background q j| := by
        simpa [Real.norm_eq_abs] using norm_sub_le (D.flag.background q i) (D.flag.background q j)
    _ ≤ D.backgroundBound + D.backgroundBound := add_le_add hi hj
    _ = 2 * D.backgroundBound := by ring

private theorem fastCoeffGapTendstoAtTop (D : RealFlagCoordinates F n b) {i j : Fin m}
    (hi : i ∉ Set.range F.freeNode) (hj : j ∉ Set.range F.freeNode) (hij : i < j) :
    Tendsto (fun q => ∑ l : Fin m,
      (F.coefficient i l - F.coefficient j l) * D.flag.scale q l) atTop atTop := by
  have hgap := fastLogScaleGapTendsto D hij
  have hid : ∀ q, Real.log (D.flag.scale q i) - Real.log (D.flag.scale q j) =
      (∑ l, (F.coefficient i l - F.coefficient j l) * D.flag.scale q l) +
        (D.flag.background q i - D.flag.background q j) := by
    intro q
    rw [D.flag.exact_dependency q i hi, D.flag.exact_dependency q j hj]
    have heq :
        (∑ l, F.coefficient i l * D.flag.scale q l + D.flag.background q i) -
          (∑ l, F.coefficient j l * D.flag.scale q l + D.flag.background q j) =
        (∑ l, F.coefficient i l * D.flag.scale q l -
            ∑ l, F.coefficient j l * D.flag.scale q l) +
          (D.flag.background q i - D.flag.background q j) := by ring
    rw [heq]
    congr 1
    simp only [← Finset.sum_sub_distrib, sub_mul]
  have hge : ∀ q,
      (Real.log (D.flag.scale q i) - Real.log (D.flag.scale q j)) -
          2 * D.backgroundBound ≤
        ∑ l, (F.coefficient i l - F.coefficient j l) * D.flag.scale q l := by
    intro q
    rw [hid q]
    have hbg : D.flag.background q i - D.flag.background q j ≤ 2 * D.backgroundBound :=
      (le_abs_self _).trans (fastBackgroundDiffLe D i j q)
    linarith
  exact tendsto_atTop_mono hge
    (tendsto_atTop_add_const_right atTop (-(2 * D.backgroundBound)) hgap)

private theorem fastExistsCoeffRowDifference (D : RealFlagCoordinates F n b) {i j : Fin m}
    (hi : i ∉ Set.range F.freeNode) (hj : j ∉ Set.range F.freeNode) (hij : i < j) :
    ∃ l : Fin m, (∀ t, t < l → F.coefficient i t - F.coefficient j t = 0) ∧
      0 < F.coefficient i l - F.coefficient j l := by
  classical
  set c : Space m := fun l => F.coefficient i l - F.coefficient j l with hc
  have hsum : Tendsto (fun q => ∑ l, c l * D.flag.scale q l) atTop atTop := by
    simpa [hc] using fastCoeffGapTendstoAtTop D hi hj hij
  by_cases hzero : ∀ l, c l = 0
  · exfalso
    obtain ⟨q, hq⟩ := (hsum.eventually (eventually_gt_atTop 0)).exists
    have hsum_zero : ∑ l, c l * D.flag.scale q l = 0 := by
      simp [hzero, zero_mul, Finset.sum_const_zero]
    linarith
  · push Not at hzero
    set T := Finset.univ.filter (fun l => c l ≠ 0)
    have hT : T.Nonempty := by
      obtain ⟨l, hl⟩ := hzero
      exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
    set l₀ := T.min' hT
    have hne : c l₀ ≠ 0 := (Finset.mem_filter.mp (T.min'_mem hT)).2
    have hbefore : ∀ l, l < l₀ → c l = 0 := by
      intro l hlt
      by_contra hnz
      exact absurd (T.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩))
        (not_le.mpr hlt)
    refine ⟨l₀, ?_, ?_⟩
    · intro l hlt
      simpa [hc] using hbefore l hlt
    · by_contra hneg
      have hlt : c l₀ < 0 := lt_of_le_of_ne (not_lt.mp hneg) hne
      exfalso
      set later : Finset (Fin m) := Finset.univ.filter (fun l => l₀ < l)
      set bracket : ℕ → ℝ := fun q =>
        c l₀ + ∑ l ∈ later, c l * (D.flag.scale q l / D.flag.scale q l₀)
      have hsplit : ∀ q, ∑ l, c l * D.flag.scale q l =
          D.flag.scale q l₀ * bracket q := by
        intro q
        have hZ : 0 < D.flag.scale q l₀ := D.flag.positive q l₀
        have hunion := Finset.sum_filter_not_add_sum_filter Finset.univ (fun l => l₀ < l)
          (fun l => c l * D.flag.scale q l)
        have hsingle :
            ∑ l ∈ Finset.univ.filter (fun l => ¬ l₀ < l), c l * D.flag.scale q l =
              c l₀ * D.flag.scale q l₀ := by
          rw [Finset.sum_eq_single l₀]
          · intro l hl hne'
            have hle : l ≤ l₀ := not_lt.mp (Finset.mem_filter.mp hl).2
            rw [hbefore l (lt_of_le_of_ne hle hne'), zero_mul]
          · intro hnot
            exfalso
            apply hnot
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr le_rfl⟩
        have hlater :
            ∑ l ∈ later, c l * D.flag.scale q l =
              D.flag.scale q l₀ * ∑ l ∈ later, c l * (D.flag.scale q l / D.flag.scale q l₀) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          conv_lhs => rw [← mul_div_cancel₀ (D.flag.scale q l) hZ.ne']
          ring
        rw [← hunion, hsingle, hlater]
        dsimp [bracket]
        ring
      have htail : Tendsto (fun q => ∑ l ∈ later,
          c l * (D.flag.scale q l / D.flag.scale q l₀)) atTop (𝓝 0) := by
        have hterms : ∀ l ∈ later, Tendsto (fun q =>
            c l * (D.flag.scale q l / D.flag.scale q l₀)) atTop (𝓝 0) := by
          intro l hl
          have hltj : l₀ < l := (Finset.mem_filter.mp hl).2
          simpa using Filter.Tendsto.const_mul (c l) (D.flag.hierarchy l₀ l hltj)
        simpa using tendsto_finsetSum later hterms
      have hbr : Tendsto bracket atTop (𝓝 (c l₀)) := by
        have hconst : Tendsto (fun _ : ℕ => c l₀) atTop (𝓝 (c l₀)) := tendsto_const_nhds
        have hsumbr := hconst.add htail
        simpa [bracket, add_zero] using hsumbr
      have hbr_neg : ∀ᶠ q in atTop, bracket q < 0 := by
        simpa [Set.mem_Iio] using hbr.eventually (Iio_mem_nhds hlt)
      have hsum_neg : ∀ᶠ q in atTop, ∑ l, c l * D.flag.scale q l < 0 := by
        filter_upwards [hbr_neg] with q hq
        rw [hsplit q]
        exact mul_neg_of_pos_of_neg (D.flag.positive q l₀) hq
      obtain ⟨q, hqn, hqp⟩ := (hsum_neg.and (hsum.eventually (eventually_gt_atTop 0))).exists
      exact lt_irrefl _ (hqn.trans hqp)

private theorem fastFlagRowsLex (D : RealFlagCoordinates F n b) {i j : Fin m}
    (hi : i ∉ Set.range F.freeNode) (hj : j ∉ Set.range F.freeNode) (hij : i < j) :
    0 < exponentOfCoordinates m (F.coefficient i - F.coefficient j) := by
  obtain ⟨l, hzero, hpos⟩ := fastExistsCoeffRowDifference D hi hj hij
  exact fastExponentOfCoordinates_pos_of_first (F.coefficient i - F.coefficient j) l
    (by
      intro t ht
      simpa [Pi.sub_apply] using hzero t ht)
    (by simpa [Pi.sub_apply] using hpos)

/-- Every used slot has a positive shift exponent. Source: `08-mixed.tex:105–127,1041–1048,1170–1175`. -/
theorem fastSlot_exponent_pos {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {ω ν : ℝ} (hω : 0 < ω) (hν : 0 ≤ ν) (s : FastSlotIndex g) :
    0 < exponentOfCoordinates m (fastSlotExponent g ω ν s.1) := by
  classical
  rcases s with ⟨slot, hslot⟩
  cases slot with
  | charge =>
      have hw : 0 < fastChargeWeight ν := by
        by_cases hν0 : ν = 0
        · simp [fastChargeWeight, hν0]
        · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
          simpa [fastChargeWeight, hν0] using hνpos
      exact fastExponentOfCoordinates_pos_of_first
        (fastChargeWeight ν • g.clockRow d) (g.leadingNode d)
        (by
          intro j hj
          change fastChargeWeight ν * (A.primary (g.primaryIndex d)).coefficient j = 0
          rw [g.leading_before d j hj]
          exact mul_zero _)
        (by
          simpa [Pi.smul_apply, smul_eq_mul, MixedUnbalancedGeometry.clockRow]
            using mul_pos hw (g.leading_pos d))
  | shift =>
      exact fastExponentOfCoordinates_pos_of_first
        (ω • g.clockRow (otherMixedClock d)) (g.leadingNode (otherMixedClock d))
        (by
          intro j hj
          change ω * (A.primary (g.primaryIndex (otherMixedClock d))).coefficient j = 0
          rw [g.leading_before (otherMixedClock d) j hj]
          exact mul_zero _)
        (by
          simpa [Pi.smul_apply, smul_eq_mul, MixedUnbalancedGeometry.clockRow]
            using mul_pos hω (g.leading_pos (otherMixedClock d)))
  | shiftNode l =>
      let o := g.leadingNode (otherMixedClock d)
      have hnot : ¬ l < o := by
        intro hlo
        apply hslot
        simpa [MixedUnbalancedGeometry.clockRow] using
          g.leading_before (otherMixedClock d) l hlo
      have hol : o ≤ l := le_of_not_gt hnot
      exact fastExponentOfCoordinates_pos_of_first
        (ω • g.clockRow (otherMixedClock d) - F.coefficient l) o
        (by
          intro j hj
          have hjo : j < o := hj
          have hjl : j ≤ l := (le_of_lt hj).trans hol
          change ω * (A.primary (g.primaryIndex (otherMixedClock d))).coefficient j -
            F.coefficient l j = 0
          rw [g.leading_before (otherMixedClock d) j hjo, F.triangular l j hjl]
          simp)
        (by
          have htri := F.triangular l o hol
          simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            MixedUnbalancedGeometry.clockRow, htri] using
            mul_pos hω (g.leading_pos (otherMixedClock d)))
  | shiftOrdinary =>
      exact fastExponentOfCoordinates_pos_of_first
        (ω • g.clockRow (otherMixedClock d)) (g.leadingNode (otherMixedClock d))
        (by
          intro j hj
          change ω * (A.primary (g.primaryIndex (otherMixedClock d))).coefficient j = 0
          rw [g.leading_before (otherMixedClock d) j hj]
          exact mul_zero _)
        (by
          simpa [Pi.smul_apply, smul_eq_mul, MixedUnbalancedGeometry.clockRow]
            using mul_pos hω (g.leading_pos (otherMixedClock d)))
  | inverse =>
      obtain ⟨j, _, hpos, hzero⟩ := F.leading g.ratioNode g.ratio_dependent
      exact fastExponentOfCoordinates_pos_of_first (F.coefficient g.ratioNode) j hzero hpos
  | thetaNode c l =>
      rcases hslot with ⟨hrow, hne⟩
      have hle : g.leadingNode c ≤ l := by
        by_contra hnot
        have hlt : l < g.leadingNode c := lt_of_not_ge hnot
        exact hrow (by simpa [MixedUnbalancedGeometry.clockRow] using g.leading_before c l hlt)
      have hlt : g.leadingNode c < l := lt_of_le_of_ne hle hne.symm
      have hdep_l : l ∉ Set.range F.freeNode :=
        (A.primary (g.primaryIndex c)).primary_logs l
          (by simpa [MixedUnbalancedGeometry.clockRow] using hrow)
      exact fastFlagRowsLex D (g.leading_dependent c) hdep_l hlt
  | thetaOrdinary c =>
      obtain ⟨j, _, hpos, hzero⟩ := F.leading (g.leadingNode c) (g.leading_dependent c)
      exact fastExponentOfCoordinates_pos_of_first (F.coefficient (g.leadingNode c)) j hzero hpos
  | leadInverse c =>
      obtain ⟨j, _, hpos, hzero⟩ := F.leading (g.leadingNode c) (g.leading_dependent c)
      exact fastExponentOfCoordinates_pos_of_first (F.coefficient (g.leadingNode c)) j hzero hpos

end Hilbert16.MixedLayers
