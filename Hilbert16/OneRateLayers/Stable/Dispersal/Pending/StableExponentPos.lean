import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.LayerExponentPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.Retest.PrefixSupport
/-!
# The small arguments of a stable presentation are strict-small

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

/-- A vector with a first nonzero coordinate that is positive is positive in the
first-coordinate-first exponent order. -/
private theorem exponentOfCoordinates_pos_of_first {m : ℕ} (x : Space m) (j : Fin m)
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
        apply ih (Fin.tail x) j'
        · intro i hi
          have his : i.succ < j := by
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hi
          simpa [Fin.tail] using hzero i.succ his
        · simpa [Fin.tail, hj'] using hpos

private theorem coefficient_exponent_pos (A : PrimitiveFlagMap (.stable S C) D) :
    0 < exponentOfCoordinates m (stablePrimary A).coefficient :=
  exponentOfCoordinates_pos_of_first (stablePrimary A).coefficient (stableLeadNode A)
    (fun j hj => (stablePrimary A).positive_leading.choose_spec.2 j hj) (stableLeadCoeff_pos A)

private theorem sub_row_exponent_pos (A : PrimitiveFlagMap (.stable S C) D) :
    0 < exponentOfCoordinates m
      ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A)) := by
  set i := stableLeadNode A
  refine exponentOfCoordinates_pos_of_first _ i ?_ ?_
  · intro j hj
    simp only [Pi.sub_apply, (stablePrimary A).positive_leading.choose_spec.2 j hj,
      F.triangular i j hj.le, sub_self]
  · simp only [Pi.sub_apply, F.triangular i i le_rfl, sub_zero]
    exact stableLeadCoeff_pos A

private theorem row_exponent_pos (A : PrimitiveFlagMap (.stable S C) D) :
    0 < exponentOfCoordinates m (F.coefficient (stableLeadNode A)) := by
  set i := stableLeadNode A
  have hi : i ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs i (stableLeadCoeff_pos A).ne'
  obtain ⟨j, _, hpos, hzero⟩ := F.leading i hi
  exact exponentOfCoordinates_pos_of_first (F.coefficient i) j hzero hpos

/-- Along the reference, `log Z_i - log Z_j → +∞` whenever `i < j`. -/
private theorem log_scale_gap_tendsto (D : RealFlagCoordinates F n b) {i j : Fin m} (hij : i < j) :
    Tendsto (fun q => Real.log (D.flag.scale q i) - Real.log (D.flag.scale q j)) atTop atTop := by
  have h1 : Tendsto (fun q => D.flag.scale q j / D.flag.scale q i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨D.flag.hierarchy i j hij,
      Eventually.of_forall fun q => div_pos (D.flag.positive q j) (D.flag.positive q i)⟩
  have h3 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  refine h3.congr fun q => ?_
  simp only [Function.comp_apply]
  rw [Real.log_div (D.flag.positive q j).ne' (D.flag.positive q i).ne']
  ring

private theorem background_coord_abs_le (D : RealFlagCoordinates F n b) (i : Fin m) (q : ℕ) :
    |D.flag.background q i| ≤ D.backgroundBound := by
  have hnorm := D.background_bounded _ (D.reference_ordinary q)
  rw [← D.reference_background q] at hnorm
  have hi : ‖D.flag.background q i‖ ≤ D.backgroundBound :=
    ((pi_norm_le_iff_of_nonneg D.backgroundBound_positive.le).1 hnorm) i
  simpa [Real.norm_eq_abs] using hi

private theorem background_diff_le (D : RealFlagCoordinates F n b) (d e : Fin m) (q : ℕ) :
    |D.flag.background q d - D.flag.background q e| ≤ 2 * D.backgroundBound := by
  have hd := background_coord_abs_le D d q
  have he := background_coord_abs_le D e q
  calc |D.flag.background q d - D.flag.background q e|
      ≤ |D.flag.background q d| + |D.flag.background q e| := by
        simpa [Real.norm_eq_abs] using norm_sub_le (D.flag.background q d) (D.flag.background q e)
    _ ≤ D.backgroundBound + D.backgroundBound := add_le_add hd he
    _ = 2 * D.backgroundBound := by ring

/-- The affine combination of scales in the gap of two dependent logarithms diverges. -/
private theorem coeff_gap_tendsto_atTop (D : RealFlagCoordinates F n b) {d e : Fin m}
    (hd : d ∉ Set.range F.freeNode) (he : e ∉ Set.range F.freeNode) (hde : d < e) :
    Tendsto (fun q => ∑ j : Fin m,
      (F.coefficient d j - F.coefficient e j) * D.flag.scale q j) atTop atTop := by
  have hgap := log_scale_gap_tendsto D hde
  have hid : ∀ q, Real.log (D.flag.scale q d) - Real.log (D.flag.scale q e) =
      (∑ j, (F.coefficient d j - F.coefficient e j) * D.flag.scale q j) +
        (D.flag.background q d - D.flag.background q e) := by
    intro q
    rw [D.flag.exact_dependency q d hd, D.flag.exact_dependency q e he]
    have :
        (∑ j, F.coefficient d j * D.flag.scale q j + D.flag.background q d) -
          (∑ j, F.coefficient e j * D.flag.scale q j + D.flag.background q e) =
        (∑ j, F.coefficient d j * D.flag.scale q j -
            ∑ j, F.coefficient e j * D.flag.scale q j) +
          (D.flag.background q d - D.flag.background q e) := by ring
    rw [this]
    congr 1
    simp only [← Finset.sum_sub_distrib, sub_mul]
  have hge : ∀ q,
      (Real.log (D.flag.scale q d) - Real.log (D.flag.scale q e)) - 2 * D.backgroundBound ≤
        ∑ j, (F.coefficient d j - F.coefficient e j) * D.flag.scale q j := by
    intro q
    rw [hid q]
    have hbg : D.flag.background q d - D.flag.background q e ≤ 2 * D.backgroundBound :=
      (le_abs_self _).trans (background_diff_le D d e q)
    linarith
  exact tendsto_atTop_mono hge
    (tendsto_atTop_add_const_right atTop (-(2 * D.backgroundBound)) hgap)

/-- For dependent nodes `d < e`, `F_d - F_e` has a positive first nonzero coordinate.
The logarithmic gap tends to `+∞`, so a vanishing or negative leading coefficient is impossible. -/
private theorem exists_coeff_row_difference (D : RealFlagCoordinates F n b) {d e : Fin m}
    (hd : d ∉ Set.range F.freeNode) (he : e ∉ Set.range F.freeNode) (hde : d < e) :
    ∃ j₀ : Fin m, (∀ j, j < j₀ → F.coefficient d j - F.coefficient e j = 0) ∧
      0 < F.coefficient d j₀ - F.coefficient e j₀ := by
  classical
  set c : Space m := fun j => F.coefficient d j - F.coefficient e j with hc
  have hsum : Tendsto (fun q => ∑ j, c j * D.flag.scale q j) atTop atTop := by
    simpa [hc] using coeff_gap_tendsto_atTop D hd he hde
  by_cases hzero : ∀ j, c j = 0
  · exfalso
    obtain ⟨q, hq⟩ := (hsum.eventually (eventually_gt_atTop 0)).exists
    have : ∑ j, c j * D.flag.scale q j = 0 := by
      simp [hzero, zero_mul, Finset.sum_const_zero]
    linarith
  · push Not at hzero
    set T := Finset.univ.filter (fun j => c j ≠ 0)
    have hT : T.Nonempty := by
      obtain ⟨j, hj⟩ := hzero
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    set j₀ := T.min' hT
    have hne : c j₀ ≠ 0 := (Finset.mem_filter.mp (T.min'_mem hT)).2
    have hbefore : ∀ j, j < j₀ → c j = 0 := by
      intro j hj
      by_contra hnz
      exact absurd (T.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)) (not_le.mpr hj)
    refine ⟨j₀, ?_, ?_⟩
    · intro j hj
      simpa [hc] using hbefore j hj
    · by_contra hneg
      have hlt : c j₀ < 0 := lt_of_le_of_ne (not_lt.mp hneg) hne
      exfalso
      set later : Finset (Fin m) := Finset.univ.filter (fun j => j₀ < j)
      set bracket : ℕ → ℝ := fun q =>
        c j₀ + ∑ j ∈ later, c j * (D.flag.scale q j / D.flag.scale q j₀)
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
        have hlater :
            ∑ j ∈ later, c j * D.flag.scale q j =
              D.flag.scale q j₀ *
                ∑ j ∈ later, c j * (D.flag.scale q j / D.flag.scale q j₀) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs => rw [← mul_div_cancel₀ (D.flag.scale q j) hZ.ne']
          ring
        rw [← hunion, hsingle, hlater]
        unfold bracket
        ring
      have htail : Tendsto (fun q => ∑ j ∈ later,
          c j * (D.flag.scale q j / D.flag.scale q j₀)) atTop (𝓝 0) := by
        have hterms : ∀ j ∈ later, Tendsto (fun q =>
            c j * (D.flag.scale q j / D.flag.scale q j₀)) atTop (𝓝 0) := by
          intro j hj
          have hltj : j₀ < j := (Finset.mem_filter.mp hj).2
          simpa using Filter.Tendsto.const_mul (c j) (D.flag.hierarchy j₀ j hltj)
        simpa using tendsto_finsetSum later hterms
      have hbr : Tendsto bracket atTop (𝓝 (c j₀)) := by
        have hconst : Tendsto (fun _ : ℕ => c j₀) atTop (𝓝 (c j₀)) := tendsto_const_nhds
        have hsumbr := hconst.add htail
        simpa [bracket, add_zero] using hsumbr
      have hbr_neg : ∀ᶠ q in atTop, bracket q < 0 := by
        simpa [Set.mem_Iio] using hbr.eventually (Iio_mem_nhds hlt)
      have hsum_neg : ∀ᶠ q in atTop, ∑ j, c j * D.flag.scale q j < 0 := by
        filter_upwards [hbr_neg] with q hq
        rw [hsplit q]
        exact mul_neg_of_pos_of_neg (D.flag.positive q j₀) hq
      obtain ⟨q, hqn, hqp⟩ := (hsum_neg.and (hsum.eventually (eventually_gt_atTop 0))).exists
      exact lt_irrefl _ (hqn.trans hqp)

private theorem ratio_exponent_pos (A : PrimitiveFlagMap (.stable S C) D) {l : Fin m}
    (hl : StableRatioUsed A l) :
    0 < exponentOfCoordinates m
      (F.coefficient (stableLeadNode A) - F.coefficient l) := by
  set i := stableLeadNode A
  have hil : i < l := by
    rcases lt_trichotomy i l with h | h | h
    · exact h
    · exact (hl.1 h.symm).elim
    · exact (hl.2 ((stablePrimary A).positive_leading.choose_spec.2 l h)).elim
  have hi : i ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs i (stableLeadCoeff_pos A).ne'
  have hldep : l ∉ Set.range F.freeNode := (stablePrimary A).primary_logs l hl.2
  obtain ⟨j₀, hzero, hpos⟩ := exists_coeff_row_difference D hi hldep hil
  refine exponentOfCoordinates_pos_of_first _ j₀ ?_ ?_
  · intro j hj
    simpa [Pi.sub_apply] using hzero j hj
  · simpa [Pi.sub_apply] using hpos

/- Proof sketch. Write `c = (stablePrimary A).coefficient`, `i = stableLeadNode A`; `c i > 0` and `c j = 0`
for `j < i` (`positive_leading.choose_spec`), `i` is dependent (`primary_logs`). The lexicographic
order on `exponentOfCoordinates` is decided by the first nonzero coordinate (induction on `m`). Index 0:
`c` has first nonzero entry `c i > 0`. Index 1: `F.triangular` gives `F_i j = 0` for `j ≤ i`, so
`c - F_i` agrees with `c` up to `i`. Index 2: `F.leading i` gives the first nonzero entry of `F_i`
positive. Ratio of a used node `l` (`l ≠ i`, `c l ≠ 0`, hence `i < l` and `l` dependent): `F_i - F_l` is
lexicographically positive, as in the sketch of `primary_formalClock_unit`: along the reference
(`D.reference_scale`, `D.dependency`, `D.background_bounded`) `Z_l / Z_i = exp ((F_l - F_i)·Z + β_l - β_i)`
tends to zero by the hierarchy of the flag sequence, which excludes a zero or lexicographically
negative difference. Unused slots repeat index 0. -/
/-- Every small argument of the stable presentation is a strict-small shift monomial.
Source: `07-regular.tex:436–447`. -/
theorem stableExponent_positive (A : PrimitiveFlagMap (.stable S C) D) (t : Fin (m + 3)) :
    0 < exponentOfCoordinates m (stableExponent A t) := by
  classical
  unfold stableExponent
  split_ifs with h0 h1 h2 h3 hused
  · exact coefficient_exponent_pos A
  · exact sub_row_exponent_pos A
  · exact row_exponent_pos A
  · exact ratio_exponent_pos A hused
  · exact coefficient_exponent_pos A
  · exact coefficient_exponent_pos A

end Hilbert16.OneRateLayers
