import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Facts for the raw jet of a comparable mixed passage
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/-- Lead pattern of a pair of coefficient vectors: either the first coordinate of `c` is positive
and `u` vanishes there, or both vanish there and the tails satisfy the pattern. -/
private def MixedLeadPattern : (n : ℕ) → Space n → Space n → Prop
  | 0, _, _ => True
  | n + 1, c, u => (0 < c 0 ∧ u 0 = 0) ∨
      (c 0 = 0 ∧ u 0 = 0 ∧ MixedLeadPattern n (Fin.tail c) (Fin.tail u))

/-- If `c` vanishes before a node `i`, is positive at `i`, and `u` vanishes up to `i`, the lead pattern holds. -/
private theorem mixedLeadPattern_of_lead : ∀ (n : ℕ) (c u : Space n) (i : Fin n),
    (∀ j : Fin n, j < i → c j = 0) → 0 < c i → (∀ j : Fin n, j ≤ i → u j = 0) →
    MixedLeadPattern n c u
  | 0, _, _, i, _, _, _ => i.elim0
  | n + 1, c, u, i, hc, hci, hu => by
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨i', rfl⟩
    · subst h
      exact Or.inl ⟨hci, hu 0 le_rfl⟩
    · refine Or.inr ⟨hc 0 (Fin.succ_pos i'), hu 0 (Fin.zero_le _), ?_⟩
      exact mixedLeadPattern_of_lead n (Fin.tail c) (Fin.tail u) i'
        (fun j hj => hc j.succ (Fin.succ_lt_succ_iff.mpr hj))
        hci (fun j hj => hu j.succ (Fin.succ_le_succ_iff.mpr hj))

private theorem exponentOfCoordinates_succ_eq (n : ℕ) (v : Space (n + 1)) :
    exponentOfCoordinates (n + 1) v = toLex (v 0, exponentOfCoordinates n (Fin.tail v)) :=
  rfl

/-- The family `ν c - q u` (`ν` in a set finite below every bound, `q ≤ size ν`) has prefix-left-finite
exponents, provided the lead pattern holds. -/
private theorem mixedFamily_prefixLeftFinite : ∀ (n : ℕ) (c u : Space n) (T : Set ℝ) (size : ℝ → ℕ),
    MixedLeadPattern n c u → (∀ M : ℝ, (T ∩ Set.Iic M).Finite) →
    Retest.PrefixLeftFinite
      {x : Retest.FlagExponent n | ∃ ν ∈ T, ∃ q : ℕ, q ≤ size ν ∧
        x = exponentOfCoordinates n (ν • c - (q : ℝ) • u)}
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, c, u, T, size, hpat, hT => by
    have htail : ∀ (ν : ℝ) (q : ℕ), Fin.tail (ν • c - (q : ℝ) • u) =
        ν • Fin.tail c - (q : ℝ) • Fin.tail u := by
      intro ν q
      funext i
      simp [Fin.tail]
    have hhead : ∀ (ν : ℝ) (q : ℕ), (ν • c - (q : ℝ) • u) 0 = ν * c 0 - (q : ℝ) * u 0 := by
      intro ν q
      simp
    rcases hpat with ⟨hc0, hu0⟩ | ⟨hc0, hu0, hrec⟩
    · have hc0ne : c 0 ≠ 0 := hc0.ne'
      refine ⟨fun M => ?_, fun a => ?_⟩
      · refine ((hT (M / c 0)).image (fun ν : ℝ => ν * c 0)).subset ?_
        rintro x ⟨⟨y, ⟨ν, hν, q, hq, rfl⟩, hyx⟩, hxM⟩
        simp only [exponentOfCoordinates_succ_eq, ofLex_toLex, hhead, hu0, mul_zero, sub_zero] at hyx
        refine ⟨ν, ⟨hν, (le_div_iff₀ hc0).2 ?_⟩, hyx⟩
        rw [hyx]
        exact hxM
      · refine Retest.PrefixLeftFinite.of_finite
          (((Set.finite_Iic (size (a / c 0))).image
            (fun q : ℕ => exponentOfCoordinates n ((a / c 0) • Fin.tail c - (q : ℝ) • Fin.tail u))).subset ?_)
        rintro x' hx'
        obtain ⟨ν, hν, q, hq, heq⟩ := hx'
        rw [exponentOfCoordinates_succ_eq] at heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj (toLex.injective heq)
        rw [hhead, hu0, mul_zero, sub_zero] at h1
        rw [htail] at h2
        have hνa : ν = a / c 0 := by
          rw [eq_div_iff hc0ne]
          exact h1.symm
        refine ⟨q, Set.mem_Iic.mpr (by rw [← hνa]; exact hq), ?_⟩
        rw [h2, hνa]
    · refine ⟨fun M => ?_, fun a => ?_⟩
      · refine (Set.finite_singleton (0 : ℝ)).subset ?_
        rintro x ⟨⟨y, ⟨ν, hν, q, hq, rfl⟩, hyx⟩, _⟩
        show x = 0
        simp only [exponentOfCoordinates_succ_eq, ofLex_toLex, hhead, hc0, hu0, mul_zero, sub_zero] at hyx
        linarith
      · by_cases ha : a = 0
        · subst ha
          refine (mixedFamily_prefixLeftFinite n (Fin.tail c) (Fin.tail u) T size hrec hT).mono ?_
          intro x' hx'
          obtain ⟨ν, hν, q, hq, heq⟩ := hx'
          rw [exponentOfCoordinates_succ_eq] at heq
          obtain ⟨_, h2⟩ := Prod.mk.inj (toLex.injective heq)
          exact ⟨ν, hν, q, hq, by rw [h2, htail]⟩
        · refine Retest.PrefixLeftFinite.of_finite (Set.finite_empty.subset ?_)
          intro x' hx'
          obtain ⟨ν, hν, q, hq, heq⟩ := hx'
          rw [exponentOfCoordinates_succ_eq] at heq
          obtain ⟨h1, _⟩ := Prod.mk.inj (toLex.injective heq)
          rw [hhead, hc0, hu0] at h1
          exact absurd (by simpa using h1) ha
/-- A vector whose coordinates vanish before `j` and whose `j`-th coordinate is positive has a positive
exponent in the first-coordinate-first order. -/
private theorem mixedExponent_pos_of_first {m : ℕ} (x : Space m) (j : Fin m)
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

/-- The row of the leading node is lexicographically positive. -/
private theorem mixed_row_exponent_pos (A : PrimitiveFlagMap (.mixed S C) D) :
    0 < exponentOfCoordinates m (F.coefficient (mixedLeadNode A)) := by
  set i := mixedLeadNode A
  have hi : i ∉ Set.range F.freeNode :=
    (mixedPrimary A).primary_logs i (mixedLeadCoeff_pos A).ne'
  obtain ⟨j, _, hpos, hzero⟩ := F.leading i hi
  exact mixedExponent_pos_of_first (F.coefficient i) j hzero hpos

/-- `ν c - q F_i` is positive for `ν > 0`: its first nonzero coordinate is the leading one, `ν c_i > 0`. -/
private theorem mixed_combo_exponent_pos (A : PrimitiveFlagMap (.mixed S C) D) {ν : ℝ} (hν : 0 < ν)
    (q : ℝ) :
    0 < exponentOfCoordinates m (ν • (mixedPrimary A).coefficient - q • F.coefficient (mixedLeadNode A)) := by
  set i := mixedLeadNode A
  refine mixedExponent_pos_of_first _ i ?_ ?_
  · intro j hj
    simp [(mixedPrimary A).positive_leading.choose_spec.2 j hj, F.triangular i j hj.le]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, F.triangular i i le_rfl, mul_zero, sub_zero]
    exact mul_pos hν (mixedLeadCoeff_pos A)

/-- `ν c` is positive for `ν > 0`. -/
private theorem mixed_smul_exponent_pos (A : PrimitiveFlagMap (.mixed S C) D) {ν : ℝ} (hν : 0 < ν) :
    0 < exponentOfCoordinates m (ν • (mixedPrimary A).coefficient) := by
  simpa using mixed_combo_exponent_pos A hν 0

open scoped Topology in
/-- Along the reference, `log Z_i - log Z_j → +∞` whenever `i < j`. -/
private theorem mixed_log_scale_gap_tendsto (D : RealFlagCoordinates F n b) {i j : Fin m} (hij : i < j) :
    Tendsto (fun q => Real.log (D.flag.scale q i) - Real.log (D.flag.scale q j)) atTop atTop := by
  have h1 : Tendsto (fun q => D.flag.scale q j / D.flag.scale q i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨D.flag.hierarchy i j hij,
      Eventually.of_forall fun q => div_pos (D.flag.positive q j) (D.flag.positive q i)⟩
  have h3 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  refine h3.congr fun q => ?_
  simp only [Function.comp_apply]
  rw [Real.log_div (D.flag.positive q j).ne' (D.flag.positive q i).ne']
  ring

private theorem mixed_background_coord_abs_le (D : RealFlagCoordinates F n b) (i : Fin m) (q : ℕ) :
    |D.flag.background q i| ≤ D.backgroundBound := by
  have hnorm := D.background_bounded _ (D.reference_ordinary q)
  rw [← D.reference_background q] at hnorm
  have hi : ‖D.flag.background q i‖ ≤ D.backgroundBound :=
    ((pi_norm_le_iff_of_nonneg D.backgroundBound_positive.le).1 hnorm) i
  simpa [Real.norm_eq_abs] using hi

private theorem mixed_background_diff_le (D : RealFlagCoordinates F n b) (d e : Fin m) (q : ℕ) :
    |D.flag.background q d - D.flag.background q e| ≤ 2 * D.backgroundBound := by
  have hd := mixed_background_coord_abs_le D d q
  have he := mixed_background_coord_abs_le D e q
  calc |D.flag.background q d - D.flag.background q e|
      ≤ |D.flag.background q d| + |D.flag.background q e| := by
        simpa [Real.norm_eq_abs] using norm_sub_le (D.flag.background q d) (D.flag.background q e)
    _ ≤ D.backgroundBound + D.backgroundBound := add_le_add hd he
    _ = 2 * D.backgroundBound := by ring

/-- The affine combination of scales in the gap of two dependent logarithms diverges. -/
private theorem mixed_coeff_gap_tendsto (D : RealFlagCoordinates F n b) {d e : Fin m}
    (hd : d ∉ Set.range F.freeNode) (he : e ∉ Set.range F.freeNode) (hde : d < e) :
    Tendsto (fun q => ∑ j : Fin m,
      (F.coefficient d j - F.coefficient e j) * D.flag.scale q j) atTop atTop := by
  have hgap := mixed_log_scale_gap_tendsto D hde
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
      (le_abs_self _).trans (mixed_background_diff_le D d e q)
    linarith
  exact tendsto_atTop_mono hge
    (tendsto_atTop_add_const_right atTop (-(2 * D.backgroundBound)) hgap)

open scoped Topology in
/-- For dependent nodes `d < e`, `F_d - F_e` has a positive first nonzero coordinate. -/
private theorem mixed_exists_row_difference (D : RealFlagCoordinates F n b) {d e : Fin m}
    (hd : d ∉ Set.range F.freeNode) (he : e ∉ Set.range F.freeNode) (hde : d < e) :
    ∃ j₀ : Fin m, (∀ j, j < j₀ → F.coefficient d j - F.coefficient e j = 0) ∧
      0 < F.coefficient d j₀ - F.coefficient e j₀ := by
  classical
  set c : Space m := fun j => F.coefficient d j - F.coefficient e j with hc
  have hsum : Tendsto (fun q => ∑ j, c j * D.flag.scale q j) atTop atTop := by
    simpa [hc] using mixed_coeff_gap_tendsto D hd he hde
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

/-- Ratio of a used node: `F_i - F_l` is lexicographically positive. -/
private theorem mixed_ratio_exponent_pos (A : PrimitiveFlagMap (.mixed S C) D) {l : Fin m}
    (hl : MixedRatioUsed A l) :
    0 < exponentOfCoordinates m (F.coefficient (mixedLeadNode A) - F.coefficient l) := by
  set i := mixedLeadNode A
  have hil : i < l := by
    rcases lt_trichotomy i l with h | h | h
    · exact h
    · exact (hl.1 h.symm).elim
    · exact (hl.2 ((mixedPrimary A).positive_leading.choose_spec.2 l h)).elim
  have hi : i ∉ Set.range F.freeNode :=
    (mixedPrimary A).primary_logs i (mixedLeadCoeff_pos A).ne'
  have hldep : l ∉ Set.range F.freeNode := (mixedPrimary A).primary_logs l hl.2
  obtain ⟨j₀, hzero, hpos⟩ := mixed_exists_row_difference D hi hldep hil
  refine mixedExponent_pos_of_first _ j₀ ?_ ?_
  · intro j hj
    simpa [Pi.sub_apply] using hzero j hj
  · simpa [Pi.sub_apply] using hpos

/-- Every small argument of the charge-`ν` presentation has a strictly positive exponent, for `ν ≥ 0`. -/
private theorem mixedExponent_pos_vec (A : PrimitiveFlagMap (.mixed S C) D) {ν : ℝ} (hν : 0 ≤ ν)
    (P : ℕ) (t : Fin (P + m + 2)) : 0 < exponentOfCoordinates m (mixedExponent A ν P t) := by
  classical
  unfold mixedExponent
  by_cases h0 : t.val ≤ P
  · rw [if_pos h0]
    by_cases hz : ν = 0
    · rw [if_pos hz]
      exact mixed_row_exponent_pos A
    · rw [if_neg hz]
      exact mixed_combo_exponent_pos A (lt_of_le_of_ne hν (Ne.symm hz)) _
  · rw [if_neg h0]
    by_cases h1 : t.val = P + 1
    · rw [if_pos h1]
      exact mixed_row_exponent_pos A
    · rw [if_neg h1]
      by_cases h2 : P + 2 ≤ t.val
      · rw [dif_pos h2]
        by_cases hu : MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩
        · rw [if_pos hu]
          exact mixed_ratio_exponent_pos A hu
        · rw [if_neg hu]
          by_cases hz : ν = 0
          · rw [if_pos hz]
            exact mixed_row_exponent_pos A
          · rw [if_neg hz]
            exact mixed_smul_exponent_pos A (lt_of_le_of_ne hν (Ne.symm hz))
      · rw [dif_neg h2]
        by_cases hz : ν = 0
        · rw [if_pos hz]
          exact mixed_row_exponent_pos A
        · rw [if_neg hz]
          exact mixed_smul_exponent_pos A (lt_of_le_of_ne hν (Ne.symm hz))

/-- A list sum of values in `{0, 1}` is a natural number. -/
private theorem mixedFinPairCost_list_sum_nat {α : Type*} (l : List α) (φ : α → ℚ)
    (hφ : ∀ x, φ x = 0 ∨ φ x = 1) : ∃ n : ℕ, (l.map φ).sum = n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, hn⟩ := ih
    rcases hφ x with h | h
    · exact ⟨n, by simp [h, hn]⟩
    · exact ⟨n + 1, by simp [h, hn]; ring⟩

/-- The homogeneous count of a tree at a gap is a natural number. -/
private theorem mixedFinPairCost_hom_nat {S : MixedSpec} (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    ∃ n : ℕ, T.homogeneousCost g = n := by
  have hpar : ∀ parent : Fin T.eventCount,
      ∃ n : ℕ, ((T.children parent).map (fun child => match child with
        | none => if g.val ≤ parent.val then (1 : ℚ) else 0
        | some i => if i.val < g.val ∧ g.val ≤ parent.val then 1 else 0)).sum = (n : ℚ) := by
    intro parent
    apply mixedFinPairCost_list_sum_nat
    intro x
    rcases x with _ | i <;> dsimp only <;> split_ifs <;> norm_num
  choose m hm using hpar
  refine ⟨(if g.val = T.eventCount then 1 else 0) + ∑ parent, m parent, ?_⟩
  unfold OrderedMixedTree.homogeneousCost
  rw [Nat.cast_add, Nat.cast_sum]
  congr 1
  · split_ifs <;> norm_num
  · exact Finset.sum_congr rfl (fun parent _ => hm parent)

/-- Splitting the left and right gap costs of one flag by the gap position: the cost is linear in
the multiplicities `∑_{p ≥ g} μ_p(left j)` and `∑_{p < g} μ_p(right j)`. -/
private theorem mixedFinPairCost_split {S : MixedSpec} (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1))
    (flag : Bool) :
    ∑ p, (if g.val ≤ p.val then mixedLeftCost S flag (T.index p)
      else mixedRightCost S flag (T.index p)) =
    ∑ j, (if flag then S.left.slope j else S.left.intercept j) *
        ((∑ p, if g.val ≤ p.val then T.index p (Fin.castAdd S.right.count j) else 0 : ℕ) : ℚ) +
      ∑ j, (if flag then S.right.slope j else S.right.intercept j) *
        ((∑ p, if g.val ≤ p.val then 0 else T.index p (Fin.natAdd S.left.count j) : ℕ) : ℚ) := by
  have e : ∀ p : Fin T.eventCount,
      (if g.val ≤ p.val then mixedLeftCost S flag (T.index p) else mixedRightCost S flag (T.index p)) =
      ∑ j, (if flag then S.left.slope j else S.left.intercept j) *
          (if g.val ≤ p.val then (T.index p (Fin.castAdd S.right.count j) : ℚ) else 0) +
        ∑ j, (if flag then S.right.slope j else S.right.intercept j) *
          (if g.val ≤ p.val then 0 else (T.index p (Fin.natAdd S.left.count j) : ℚ)) := by
    intro p
    unfold mixedLeftCost mixedRightCost
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun p _ => e p), Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs <;> simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs <;> simp

/- Proof sketch. `T.cost g = (∑_j n_j ι_j, ∑_j n_j σ_j + h)` over the left and right rate types `j` (intercept `ι_j`, slope `σ_j`;
`n_j` the sum of the corresponding fast indices of the events on that side of the gap; `h` the homogeneous count when damped,
else `0`), `OrderedMixedTree.cost`, `mixedLeftCost`, `mixedRightCost`. Its main cost is `∑_j n_j rate_j(c₀) + c₀ h` with every
`rate_j(c₀) = ι_j + c₀ σ_j > 0` (`hrates`) and `c₀ > 0`, so main cost `≤ N` forces `n_j ≤ N / min rate` and `h ≤ N / c₀`: the
cost lies in the image of a finite box of multiplicities under a fixed linear map. -/
/-- The rate-weighted sum of multiplicities splits into intercept and slope sums. -/
private theorem mixedFinPairCost_affine_key {L : ℕ} (c₀ : ℝ) (inter slope : Fin L → ℚ) (nn : Fin L → ℕ) :
    ∑ j, ((inter j : ℝ) + (slope j : ℝ) * c₀) * (nn j : ℝ) =
      ∑ j, (inter j : ℝ) * (nn j : ℝ) + c₀ * ∑ j, (slope j : ℝ) * (nn j : ℝ) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- A bound `r * x ≤ N` with `r > 0` bounds the natural number `x` by `⌊N / r⌋₊`. -/
private theorem mixedFinPairCost_floor_bound (x : ℕ) (r N : ℝ) (hr : 0 < r) (h : r * (x : ℝ) ≤ N) :
    x ≤ ⌊N / r⌋₊ :=
  Nat.le_floor ((le_div_iff₀ hr).2 (by linarith [mul_comm r (x : ℝ)]))

/-- Below any bound on the main cost only finitely many gap costs occur. -/
private theorem mixedFin_cost_finite {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (N : ℝ) :
    {p : ℚ × ℚ | ∃ (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)),
      T.cost g = p ∧ mixedMainCost T.cost c₀ g ≤ N}.Finite := by
  obtain ⟨hLr, hRr⟩ := hrates
  let Φ : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) × ℕ → ℚ × ℚ := fun x =>
    (∑ j, S.left.intercept j * (x.1 j : ℚ) + ∑ j, S.right.intercept j * (x.2.1 j : ℚ),
      ∑ j, S.left.slope j * (x.1 j : ℚ) + ∑ j, S.right.slope j * (x.2.1 j : ℚ) +
        (if S.damped then (x.2.2 : ℚ) else 0))
  let box : Finset ((Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) × ℕ) :=
    Fintype.piFinset (fun j => Finset.range (⌊N / S.left.rate c₀ j⌋₊ + 1)) ×ˢ
      (Fintype.piFinset (fun j => Finset.range (⌊N / S.right.rate c₀ j⌋₊ + 1)) ×ˢ
        Finset.range (⌊N / c₀⌋₊ + 1))
  refine Set.Finite.subset (box.image Φ).finite_toSet ?_
  rintro p ⟨T, g, rfl, hmain⟩
  obtain ⟨nL, hnL⟩ : ∃ nL : Fin S.left.count → ℕ, ∀ j, nL j =
      ∑ p, if g.val ≤ p.val then T.index p (Fin.castAdd S.right.count j) else 0 :=
    ⟨_, fun j => rfl⟩
  obtain ⟨nR, hnR⟩ : ∃ nR : Fin S.right.count → ℕ, ∀ j, nR j =
      ∑ p, if g.val ≤ p.val then 0 else T.index p (Fin.natAdd S.left.count j) :=
    ⟨_, fun j => rfl⟩
  obtain ⟨h0, hh0⟩ := mixedFinPairCost_hom_nat T g
  obtain ⟨hw, hhw⟩ : ∃ hw : ℕ, hw = if S.damped then h0 else 0 := ⟨_, rfl⟩
  have hcost : T.cost g = Φ (nL, nR, hw) := by
    have h1 := mixedFinPairCost_split T g false
    have h2 := mixedFinPairCost_split T g true
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    refine Prod.ext ?_ ?_
    · simp only [OrderedMixedTree.cost, Φ]
      rw [h1]
      simp only [hnL, hnR]
    · simp only [OrderedMixedTree.cost, Φ]
      rw [h2, hh0]
      by_cases hd : S.damped <;> simp [hd, hhw, hnL, hnR]
  have hmainR : ∑ j, S.left.rate c₀ j * (nL j : ℝ) + ∑ j, S.right.rate c₀ j * (nR j : ℝ) +
      c₀ * (if S.damped then (hw : ℝ) else 0) ≤ N := by
    have e : mixedMainCost T.cost c₀ g = ∑ j, S.left.rate c₀ j * (nL j : ℝ) +
        ∑ j, S.right.rate c₀ j * (nR j : ℝ) + c₀ * (if S.damped then (hw : ℝ) else 0) := by
      unfold mixedMainCost
      rw [hcost]
      simp only [Φ]
      unfold MixedRateList.rate
      rw [mixedFinPairCost_affine_key c₀ S.left.intercept S.left.slope nL,
        mixedFinPairCost_affine_key c₀ S.right.intercept S.right.slope nR]
      push_cast
      by_cases hd : S.damped <;> simp [hd] <;> ring
    rw [← e]
    exact hmain
  have hnonL : ∀ j, 0 ≤ S.left.rate c₀ j * (nL j : ℝ) := fun j =>
    mul_nonneg (hLr j).le (Nat.cast_nonneg _)
  have hnonR : ∀ j, 0 ≤ S.right.rate c₀ j * (nR j : ℝ) := fun j =>
    mul_nonneg (hRr j).le (Nat.cast_nonneg _)
  have hsumR : 0 ≤ ∑ j, S.right.rate c₀ j * (nR j : ℝ) :=
    Finset.sum_nonneg (fun j _ => hnonR j)
  have hsumL : 0 ≤ ∑ j, S.left.rate c₀ j * (nL j : ℝ) :=
    Finset.sum_nonneg (fun j _ => hnonL j)
  have hTH : 0 ≤ c₀ * (if S.damped then (hw : ℝ) else 0) := by
    apply mul_nonneg hc₀.le
    split_ifs <;> positivity
  have hboundL : ∀ j, nL j ≤ ⌊N / S.left.rate c₀ j⌋₊ := by
    intro j
    apply mixedFinPairCost_floor_bound _ _ _ (hLr j)
    have hle := Finset.single_le_sum (f := fun j' => S.left.rate c₀ j' * (nL j' : ℝ))
      (fun j' _ => hnonL j') (Finset.mem_univ j)
    linarith
  have hboundR : ∀ j, nR j ≤ ⌊N / S.right.rate c₀ j⌋₊ := by
    intro j
    apply mixedFinPairCost_floor_bound _ _ _ (hRr j)
    have hle := Finset.single_le_sum (f := fun j' => S.right.rate c₀ j' * (nR j' : ℝ))
      (fun j' _ => hnonR j') (Finset.mem_univ j)
    linarith
  have hboundH : hw ≤ ⌊N / c₀⌋₊ := by
    by_cases hd : S.damped
    · apply mixedFinPairCost_floor_bound _ _ _ hc₀
      rw [if_pos hd] at hmainR
      linarith
    · have hw0 : hw = 0 := by rw [hhw, if_neg hd]
      rw [hw0]
      exact Nat.zero_le _
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(nL, nR, hw), ?_, hcost.symm⟩)
  simp only [box, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun j => Nat.lt_succ_of_le (hboundL j),
    ⟨fun j => Nat.lt_succ_of_le (hboundR j), Nat.lt_succ_of_le hboundH⟩⟩

/-- Below any bound only finitely many main charges of the mixed trees, and the two charges `0` and `c₀`,
occur among the nonnegative main charges. -/
private theorem mixedFin_mainCharge_finite {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (M : ℝ) :
    (mixedMainChargeSet S c₀ ∩ Set.Iic M).Finite := by
  have hfin := ((mixedFin_cost_finite hc₀ hrates M).image
    (fun p : ℚ × ℚ => (p.1 : ℝ) + c₀ * (p.2 : ℝ))).union (Set.toFinite ({0, c₀} : Set ℝ))
  refine hfin.subset ?_
  rintro ν ⟨hν, hνM⟩
  rcases hν with hT | h0 | hc
  · obtain ⟨T, hTν⟩ := hT
    simp only [mixedMainCharges, Finset.mem_image, Finset.mem_univ, true_and] at hTν
    obtain ⟨j, rfl⟩ := hTν
    exact Or.inl ⟨(T.cost j), ⟨T, j, rfl, hνM⟩, rfl⟩
  · exact Or.inr (by simp [h0])
  · exact Or.inr (by simp [hc])


/-- Each mixed exponent vector is either one of the finitely many fixed vectors `F_i` and `F_i - F_l`, or of the form
`ν c - q F_i` with `q ≤ P`. -/
private theorem mixedExponent_mem_family (A : PrimitiveFlagMap (.mixed S C) D) (ν : ℝ) (P : ℕ)
    (t : Fin (P + m + 2)) :
    mixedExponent A ν P t ∈ insert (F.coefficient (mixedLeadNode A))
        (Set.range fun l : Fin m => F.coefficient (mixedLeadNode A) - F.coefficient l) ∨
      ∃ q : ℕ, q ≤ P ∧
        mixedExponent A ν P t = ν • (mixedPrimary A).coefficient - (q : ℝ) • F.coefficient (mixedLeadNode A) := by
  classical
  unfold mixedExponent
  by_cases h0 : t.val ≤ P
  · rw [if_pos h0]
    by_cases hz : ν = 0
    · rw [if_pos hz]
      exact Or.inl (Set.mem_insert _ _)
    · rw [if_neg hz]
      exact Or.inr ⟨t.val, h0, rfl⟩
  · rw [if_neg h0]
    by_cases h1 : t.val = P + 1
    · rw [if_pos h1]
      exact Or.inl (Set.mem_insert _ _)
    · rw [if_neg h1]
      by_cases h2 : P + 2 ≤ t.val
      · rw [dif_pos h2]
        by_cases hu : MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩
        · rw [if_pos hu]
          exact Or.inl (Set.mem_insert_of_mem _ ⟨_, rfl⟩)
        · rw [if_neg hu]
          by_cases hz : ν = 0
          · rw [if_pos hz]
            exact Or.inl (Set.mem_insert _ _)
          · rw [if_neg hz]
            exact Or.inr ⟨0, Nat.zero_le _, by simp⟩
      · rw [dif_neg h2]
        by_cases hz : ν = 0
        · rw [if_pos hz]
          exact Or.inl (Set.mem_insert _ _)
        · rw [if_neg hz]
          exact Or.inr ⟨0, Nat.zero_le _, by simp⟩

/- Proof sketch. `Retest.PrefixLeftFinite.addSubmonoid_closure`: the generators are positive (`mixedExponent_positive`) and
prefix-left finite: their coordinates vanish before the leading node `i`, the node-`i` coordinate is `ν c_i` (the `Q` slots)
or `0` (the others and the dummy slots of charge zero), and the charges below any bound are finitely many (main charges
are sums of the finitely many positive limiting rates, `mixedMainCost`, with multiplicities bounded by the bound over the
smallest rate; besides them only `0` and `c₀`); each charge has finitely many slots. The finiteness of the main costs
below a bound needs `hc₀` and `hrates` (without them tree charges accumulate); compare `mixedCost_finite`
(Pending/SeparatedEstimatePieces.lean). -/
theorem mixedExponentMonoid_prefixLeftFinite {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (A : PrimitiveFlagMap (.mixed S C) D) {Y : MixedChartData A E} {R : MixedComplexRecipe S}
    (M : MixedChargeRooms G Y R c₀) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) :
    Retest.PrefixLeftFinite (mixedExponentMonoid A M) := by
  have hpat : MixedLeadPattern m (mixedPrimary A).coefficient (F.coefficient (mixedLeadNode A)) :=
    mixedLeadPattern_of_lead m _ _ (mixedLeadNode A)
      (fun j hj => (mixedPrimary A).positive_leading.choose_spec.2 j hj) (mixedLeadCoeff_pos A)
      (fun j hj => F.triangular (mixedLeadNode A) j hj)
  have hTfin : ∀ N : ℝ, ({ν : ℝ | ν ∈ mixedMainChargeSet S c₀ ∧ 0 ≤ ν} ∩ Set.Iic N).Finite :=
    fun N => (mixedFin_mainCharge_finite hc₀ hrates N).subset (fun ν hν => ⟨hν.1.1, hν.2⟩)
  have hclaim := mixedFamily_prefixLeftFinite m (mixedPrimary A).coefficient
    (F.coefficient (mixedLeadNode A)) {ν : ℝ | ν ∈ mixedMainChargeSet S c₀ ∧ 0 ≤ ν} M.size hpat hTfin
  have hfix : (insert (F.coefficient (mixedLeadNode A))
      (Set.range fun l : Fin m => F.coefficient (mixedLeadNode A) - F.coefficient l)).Finite :=
    (Set.finite_range (fun l : Fin m => F.coefficient (mixedLeadNode A) - F.coefficient l)).insert _
  have hV := (Retest.PrefixLeftFinite.of_finite
    (hfix.image (fun v : Space m => exponentOfCoordinates m v))).union hclaim
  unfold mixedExponentMonoid
  refine Retest.PrefixLeftFinite.addSubmonoid_closure (hV.mono ?_) ?_
  · rintro e ⟨ν, hν, hν0, t, rfl⟩
    rcases mixedExponent_mem_family A ν (M.size ν) t with h | ⟨q, hq, h⟩
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr ⟨ν, ⟨hν, hν0⟩, q, hq, by rw [h]⟩
  · rintro e ⟨ν, _, hν0, t, rfl⟩
    exact mixedExponent_pos_vec A hν0 _ t

/- Proof sketch. `IndependentBefore … 0` constrains no node (all free nodes have index `≥ 0`, the condition is vacuous or
reduces to the central function being a function of the inputs; unfold `LiftedFunction.IndependentBefore`). -/
theorem mixedCentral_independent {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (word : List (Fin a)) :
    (mixedCentral P Y word).IndependentBefore (fun l => (F.freeNode l).val) 0 := by
  intro r x y _ _ ordinary free
  have hxy : x = y := by
    funext i
    exact Fin.addCases (fun j => ordinary j) (fun j => free j (Nat.zero_le _)) i
  rw [hxy]

/- Proof sketch. `x = Fin.append t s` with `t := x ∘ castAdd ∈ ball b E.radius` and `s := x ∘ natAdd ∈ mixedFreeDomain P Y ⊆`
the defining set (`interior_subset`), whose property at `t` is the claim (`Fin.append_castAdd_natAdd`-type identity). -/
theorem complexify_mem_mixedCentralDomain {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) {x : Space (n + k)}
    (hx : x ∈ flagRealDomain E (mixedFreeDomain P Y)) : complexify x ∈ mixedCentralDomain P Y := by
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have hs : s ∈ mixedFreeDomain P Y := hx.2
  have hsplit : Fin.append t s = x := Fin.append_castAdd_natAdd
  rw [← hsplit]
  exact (interior_subset hs).2 t ht

/-- The doubled comparable room on which the passage output is holomorphic. -/
private def jetFactRoom {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀) :
    Set ((ℂ × ℂ) × MixedCoefficientPoint S) :=
  mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
    mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
      (2 * (mixedTreeSize G).parameterRadius)

private theorem jetFact_flagScaleVector_eq {m k : ℕ} (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    (hfree : ∀ l, Z (F.freeNode l) = X l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) :
    flagScaleVector F B X = Z := by
  classical
  let T := flagScaleStep F B X
  have hiterate : ∀ r (i : Fin m), m ≤ r + i.val → (T^[r] 0) i = Z i := by
    intro r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        by_cases hfreei : i ∈ Set.range F.freeNode
        · rw [Function.iterate_succ_apply']
          simp only [T, flagScaleStep, dif_pos hfreei]
          obtain ⟨l, hl⟩ := Set.mem_range.mp hfreei
          have hchoose : Classical.choose (Set.mem_range.mp hfreei) = l := by
            apply F.freeNode.injective
            calc
              F.freeNode (Classical.choose (Set.mem_range.mp hfreei)) = i :=
                Classical.choose_spec (Set.mem_range.mp hfreei)
              _ = F.freeNode l := hl.symm
          rw [hchoose, ← hl, hfree l]
        · rw [Function.iterate_succ_apply']
          simp only [T, flagScaleStep, dif_neg hfreei]
          have hsum : (∑ j, (F.coefficient i j : ℂ) * (T^[r] 0) j) =
              ∑ j, (F.coefficient i j : ℂ) * Z j := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient i j = 0
            · simp [hzero]
            · have hij : i < j := by
                by_contra hnot
                have hji : j ≤ i := le_of_not_gt hnot
                have htri := F.triangular i j hji
                exact hzero htri
              rw [ih j (by omega)]
          rw [hsum]
          exact (hdep i hfreei).symm
  unfold flagScaleVector
  funext i
  exact hiterate m i (by omega)

private theorem jetFact_flagScales_real (E : FlagChartExtension D) {x : Space (n + k)}
    (hx : x ∈ flagRealDomain E D.freeDomain) :
    flagScales E (complexify x) = complexify (D.scale x) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have htball : t ∈ Metric.ball b E.radius := hx.1
  have htdom : t ∈ D.ordinaryDomain := E.ball_inside (Metric.ball_subset_closedBall htball)
  have hsdom : s ∈ D.freeDomain := hx.2
  have happend : Fin.append t s = x := Fin.append_castAdd_natAdd
  have hbackground : E.background (complexify t) = complexify (D.background t) := by
    ext i
    exact E.real_agreement t htball i
  have hordinary : complexOrdinaryPart (complexify x) = complexify t := by
    ext j
    rfl
  have hfree : complexFreePart (complexify x) = complexify s := by
    ext l
    rfl
  have hequations : flagScaleVector F (E.background (complexify t)) (complexify s) =
      complexify (D.scale (Fin.append t s)) := by
    apply jetFact_flagScaleVector_eq F (E.background (complexify t)) (complexify s)
      (complexify (D.scale (Fin.append t s)))
    · intro l
      simp only [complexify]
      rw [D.free_identity t htdom s hsdom l]
    · intro i hi
      have hpos : 0 < D.scale (Fin.append t s) i := D.positive t htdom s hsdom i
      have hdep := D.dependency t htdom s hsdom i hi
      have hreal : D.scale (Fin.append t s) i = Real.exp
          (∑ j, F.coefficient i j * D.scale (Fin.append t s) j + D.background t i) := by
        rw [← Real.exp_log hpos, hdep]
      have hcast : ((∑ j, F.coefficient i j * D.scale (Fin.append t s) j +
          D.background t i : ℝ) : ℂ) =
          (∑ j, (F.coefficient i j : ℂ) * (D.scale (Fin.append t s) j : ℂ)) +
            E.background (complexify t) i := by
        rw [hbackground]
        simp only [complexify, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul]
      change (D.scale (Fin.append t s) i : ℂ) =
        Complex.exp (∑ j, (F.coefficient i j : ℂ) *
          (D.scale (Fin.append t s) j : ℂ) + E.background (complexify t) i)
      rw [hreal, Complex.ofReal_exp, hcast]
  change flagScaleVector F (E.background (complexOrdinaryPart (complexify x)))
    (complexFreePart (complexify x)) = complexify (D.scale x)
  rw [hordinary, hfree, ← happend]
  exact hequations

private theorem jetFact_flagComplexClock_real (E : FlagChartExtension D) {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (c : ClockExpression D r primary)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart c)) {x : Space (n + k)}
    (hx : x ∈ flagRealDomain E D.freeDomain) :
    flagComplexClock E c o (complexify x) = (c.eval x : ℂ) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  have htball : t ∈ Metric.ball b E.radius := hx.1
  have hordpart : complexOrdinaryPart (complexify x) = complexify t := by
    ext j
    rfl
  have hscales := jetFact_flagScales_real E hx
  cases c with
  | primary i =>
      simp [flagComplexClock, clockCoefficients, clockOrdinaryPart, ClockExpression.eval,
        PrimaryCombination.eval, hordpart, hscales, o.real_agreement t htball,
        Complex.ofReal_sum, Complex.ofReal_mul, t, complexify]
  | ordinary v =>
      simp [flagComplexClock, clockCoefficients, clockOrdinaryPart, ClockExpression.eval,
        hordpart, o.real_agreement t htball, t]

private theorem jetFact_layout_complexify (y : Space a) :
    mixedComplexLayout C (complexify y) = mixedDirection (C.layout y) := by
  classical
  have hdecomp : y = ∑ j : Fin a, y j • (Pi.single j 1 : Space a) := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
      (Finset.univ_sum_single y).symm
  have hlayout : C.layout y = ∑ j : Fin a, y j • C.layout (Pi.single j 1) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul]
  ext <;>
    simp only [mixedComplexLayout, mixedDirection, complexify, hlayout, Finset.sum_apply,
      Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem jetFact_isOpen_clockSector (T κ : ℝ) : IsOpen (clockSector T κ) := by
  let f : ℂ → ℝ := fun q => q.re - κ * Real.log ‖q‖
  have hcont : ContinuousOn f {q : ℂ | q ≠ 0} := by
    intro q hq
    have hnorm : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hlog : ContinuousAt (fun z : ℂ => Real.log ‖z‖) q :=
      (Real.continuousAt_log hnorm).comp continuous_norm.continuousAt
    exact (Complex.continuous_re.continuousAt.sub
      ((continuousAt_const : ContinuousAt (fun _ : ℂ => κ) q).mul hlog)).continuousWithinAt
  have hD : IsOpen {q : ℂ | q ≠ 0} := by
    have hnorm : IsOpen {q : ℂ | (0 : ℝ) < ‖q‖} :=
      isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) continuous_norm
    simpa only [norm_pos_iff] using hnorm
  have hrest : IsOpen ({q : ℂ | q ≠ 0} ∩ f ⁻¹' Set.Ioi (0 : ℝ)) :=
    hcont.isOpen_inter_preimage hD isOpen_Ioi
  have hfirst : IsOpen {q : ℂ | T < q.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have heq : clockSector T κ =
      {q : ℂ | T < q.re} ∩ ({q : ℂ | q ≠ 0} ∩ f ⁻¹' Set.Ioi (0 : ℝ)) := by
    ext q
    constructor
    · intro hq
      change T < q.re ∧ κ * Real.log ‖q‖ < q.re at hq
      have hq0 : q ≠ 0 := by
        intro hzero
        rw [hzero] at hq
        simp only [Complex.zero_re, norm_zero, Real.log_zero, mul_zero] at hq
        exact lt_irrefl (0 : ℝ) hq.2
      refine ⟨hq.1, hq0, ?_⟩
      change 0 < f q
      change 0 < q.re - κ * Real.log ‖q‖
      linarith
    · rintro ⟨hqre, _hq0, hqf⟩
      change 0 < f q at hqf
      change 0 < q.re - κ * Real.log ‖q‖ at hqf
      change T < q.re ∧ κ * Real.log ‖q‖ < q.re
      exact ⟨hqre, by linarith⟩
  rw [heq]
  exact hfirst.inter hrest

private theorem jetFact_isOpen_comparable (c₀ threshold slope δ₀ : ℝ) :
    IsOpen (mixedComparableDomain c₀ threshold slope δ₀) := by
  have hW : IsOpen (Prod.fst ⁻¹' clockSector threshold slope : Set (ℂ × ℂ)) :=
    (jetFact_isOpen_clockSector threshold slope).preimage continuous_fst
  have hne : ∀ p ∈ (Prod.fst ⁻¹' clockSector threshold slope : Set (ℂ × ℂ)), p.1 ≠ 0 := by
    intro p hp hzero
    have hq : threshold < p.1.re ∧ slope * Real.log ‖p.1‖ < p.1.re := hp
    rw [hzero] at hq
    simp only [Complex.zero_re, norm_zero, Real.log_zero, mul_zero] at hq
    exact lt_irrefl (0 : ℝ) hq.2
  have hdiv : ContinuousOn (fun p : ℂ × ℂ => p.2 / p.1)
      (Prod.fst ⁻¹' clockSector threshold slope : Set (ℂ × ℂ)) :=
    continuous_snd.continuousOn.div continuous_fst.continuousOn hne
  have hratio : ContinuousOn (fun p : ℂ × ℂ => ‖p.2 / p.1 - (c₀ : ℂ)‖)
      (Prod.fst ⁻¹' clockSector threshold slope : Set (ℂ × ℂ)) :=
    (hdiv.sub continuousOn_const).norm
  have hA : IsOpen ((Prod.fst ⁻¹' clockSector threshold slope : Set (ℂ × ℂ)) ∩
      (fun p : ℂ × ℂ => ‖p.2 / p.1 - (c₀ : ℂ)‖) ⁻¹' Set.Iio δ₀) :=
    hratio.isOpen_inter_preimage hW isOpen_Iio
  have hB : IsOpen {p : ℂ × ℂ | |(p.2 - (c₀ : ℂ) * p.1).re| < δ₀ * p.1.re} :=
    isOpen_lt (Complex.continuous_re.comp (continuous_snd.sub (continuous_const.mul continuous_fst))).abs
      (continuous_const.mul (Complex.continuous_re.comp continuous_fst))
  have heq : mixedComparableDomain c₀ threshold slope δ₀ =
      ((Prod.fst ⁻¹' clockSector threshold slope : Set (ℂ × ℂ)) ∩
        (fun p : ℂ × ℂ => ‖p.2 / p.1 - (c₀ : ℂ)‖) ⁻¹' Set.Iio δ₀) ∩
        {p : ℂ × ℂ | |(p.2 - (c₀ : ℂ) * p.1).re| < δ₀ * p.1.re} := by
    ext p
    simp only [mixedComparableDomain, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Iio]
    tauto
  rw [heq]
  exact hA.inter hB

private theorem jetFact_isOpen_box (rE rv reta : ℝ) :
    IsOpen (mixedCoefficientBox S rE rv reta) := by
  have hleft : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < rE} := by
    rw [show {x : MixedCoefficientPoint S | ‖x.1‖ < rE} =
        (fun x : MixedCoefficientPoint S => x.1) ⁻¹'
          Metric.ball (0 : ComplexSpace S.left.count) rE by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]]
    exact Metric.isOpen_ball.preimage continuous_fst
  have hright : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < rE} := by
    rw [show {x : MixedCoefficientPoint S | ‖x.2.1‖ < rE} =
        (fun x : MixedCoefficientPoint S => x.2.1) ⁻¹'
          Metric.ball (0 : ComplexSpace S.right.count) rE by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]]
    exact Metric.isOpen_ball.preimage (continuous_fst.comp continuous_snd)
  have hstate : IsOpen {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < rv} := by
    rw [show {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < rv} =
        (fun x : MixedCoefficientPoint S => x.2.2.1) ⁻¹'
          Metric.ball (S.stateCenter : ℂ) rv by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]]
    exact Metric.isOpen_ball.preimage
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hparameter : IsOpen
      {x : MixedCoefficientPoint S | ‖x.2.2.2 - complexify S.parameterCenter‖ < reta} := by
    rw [show {x : MixedCoefficientPoint S | ‖x.2.2.2 - complexify S.parameterCenter‖ < reta} =
        (fun x : MixedCoefficientPoint S => x.2.2.2) ⁻¹'
          Metric.ball (complexify S.parameterCenter) reta by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]]
    exact Metric.isOpen_ball.preimage
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  unfold mixedCoefficientBox
  simpa only [Set.setOf_and] using hleft.inter (hright.inter (hstate.inter hparameter))

private theorem jetFact_box_subset {r₁ r₂ r₃ : ℝ} {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S (5 / 4 * r₁) (5 / 4 * r₂) (5 / 4 * r₃)) :
    x ∈ mixedCoefficientBox S (2 * r₁) (2 * r₂) (2 * r₃) := by
  simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hx ⊢
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
  exact ⟨by linarith [norm_nonneg x.1], by linarith [norm_nonneg x.2.1],
    by linarith [norm_nonneg (x.2.2.1 - (S.stateCenter : ℂ))],
    by linarith [norm_nonneg (x.2.2.2 - complexify S.parameterCenter)]⟩

private theorem jetFact_chartPoint {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) {x : Space (n + k)}
    (hx : x ∈ flagRealDomain E (mixedFreeDomain P Y)) :
    Y.point (complexify x) = mixedDirection (C.layout (A.arguments x)) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have htball : t ∈ Metric.ball b E.radius := hx.1
  have hs : s ∈ mixedFreeDomain P Y := hx.2
  have hsD : s ∈ D.freeDomain := (interior_subset hs).1
  have hxE : x ∈ flagRealDomain E D.freeDomain := ⟨htball, hsD⟩
  have hxD : x ∈ D.domain := by
    change t ∈ D.ordinaryDomain ∧ s ∈ D.freeDomain
    exact ⟨E.ball_inside (Metric.ball_subset_closedBall htball), hsD⟩
  have hordinary : complexOrdinaryPart (complexify x) = complexify t := by
    ext j
    rfl
  have hclock (i : Fin 2) : flagComplexClock E (A.clockExpression i) (Y.clock i)
      (complexify x) = (((if i = 0 then (C.layout (A.arguments x)).1
        else (C.layout (A.arguments x)).2.1 : ℝ) : ℂ)) := by
    rw [jetFact_flagComplexClock_real E (A.clockExpression i) (Y.clock i) hxE]
    have h := A.clock_identity x hxD i
    simpa [PrimitiveCertificate.clock] using (congrArg (fun z : ℝ => (z : ℂ)) h).symm
  have hvals : (fun j => (Y.bounded j).value (complexOrdinaryPart (complexify x))) =
      complexify (A.boundedArguments t) := by
    ext j
    rw [hordinary]
    exact (Y.bounded j).real_agreement t htball
  have hboundedLayout : C.layout (A.boundedArguments t) =
      (0, 0, (C.layout (A.arguments x)).2.2.1, (C.layout (A.arguments x)).2.2.2.1,
        (C.layout (A.arguments x)).2.2.2.2.1, (C.layout (A.arguments x)).2.2.2.2.2) := by
    rw [← A.bounded_identity x hxD]
    simp [PrimitiveCertificate.withoutClocks]
  have hcoeff : (mixedComplexLayout C (complexify (A.boundedArguments t))).2 =
      (mixedDirection (C.layout (A.arguments x))).2 := by
    rw [jetFact_layout_complexify, hboundedLayout]
    simp [mixedDirection]
  change ((flagComplexClock E (A.clockExpression 0) (Y.clock 0) (complexify x),
      flagComplexClock E (A.clockExpression 1) (Y.clock 1) (complexify x)),
      (mixedComplexLayout C (fun j => (Y.bounded j).value
        (complexOrdinaryPart (complexify x)))).2) = _
  rw [hclock 0, hclock 1, hvals, hcoeff]
  simp [mixedDirection]

private theorem jetFact_transfer_eq {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) (hC : (mixedTreeSize G).Compatible C)
    {y : Space a} (hy : y ∈ K.domain)
    (hclock : (mixedDirection (C.layout y)).1 ∈
      mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius) :
    (K.transfer y : ℂ) = Function.uncurry P.output (mixedDirection (C.layout y)) := by
  classical
  rcases hlayout : C.layout y with ⟨L, W, e, d, z₀, η⟩
  have hid := P.real_identity a K C hC y hy
  rw [hlayout] at hid
  have hmem : ((L : ℂ), (W : ℂ)) ∈
      mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius := by
    simpa [mixedDirection, hlayout] using hclock
  have hEq := hid hmem
  simpa [mixedDirection, mixedKernelPoint, hlayout, Function.uncurry] using hEq

private theorem jetFact_analytic_complexJet {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (mixedComplexJet P C word) (jetFactRoom P) := by
  induction word with
  | nil => simpa [mixedComplexJet, jetFactRoom] using P.analytic
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (mixedComplexJet P C rest)) (jetFactRoom P) :=
        ih.fderiv
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ
              (mixedDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (mixedComplexJet P C rest)) (jetFactRoom P) :=
        (ContinuousLinearMap.apply ℂ ℂ
          (mixedDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd hderiv
      have heq : ((ContinuousLinearMap.apply ℂ ℂ
          (mixedDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (mixedComplexJet P C rest)) =
          (fun p => fderiv ℂ (mixedComplexJet P C rest) p
            (mixedDirection (C.layout (Pi.single j 1)))) := rfl
      rw [heq] at happly
      exact happly

private theorem jetFact_analytic_realJet (word : List (Fin a)) :
    AnalyticOnNhd ℝ (independentJet word K.transfer) K.domain := by
  induction word with
  | nil => exact K.transfer_analytic
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℝ (fderiv ℝ (independentJet rest K.transfer)) K.domain :=
        ih.fderiv
      have happly : AnalyticOnNhd ℝ
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘
            fderiv ℝ (independentJet rest K.transfer)) K.domain :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp_analyticOnNhd hderiv
      have heq : ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘
          fderiv ℝ (independentJet rest K.transfer)) =
          (fun y => fderiv ℝ (independentJet rest K.transfer) y (Pi.single j 1)) := rfl
      rw [heq] at happly
      exact happly

private theorem jetFact_jet_at_layout {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) (hC : (mixedTreeSize G).Compatible C)
    {y : Space a} (hy : y ∈ K.domain)
    (hclock : (mixedDirection (C.layout y)).1 ∈
      mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius)
    (hbox : (mixedDirection (C.layout y)).2 ∈
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius))
    (word : List (Fin a)) :
    mixedComplexJet P C word (mixedDirection (C.layout y)) =
      (independentJet word K.transfer y : ℂ) := by
  classical
  let M : Space a →L[ℝ] ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    ∑ j, (ContinuousLinearMap.proj j).smulRight
      (mixedDirection (C.layout (Pi.single j 1)))
  have hM (z : Space a) : M z = mixedDirection (C.layout z) := by
    have hdecomp : z = ∑ j : Fin a, z j • (Pi.single j (1 : ℝ) : Space a) := by
      simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
        (Finset.univ_sum_single z).symm
    have hlayout : C.layout z = ∑ j : Fin a, z j • C.layout (Pi.single j 1) := by
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul]
    simp only [M, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    rw [hlayout]
    ext <;>
      simp only [mixedDirection, complexify, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum,
        Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul]
  have hdir (j : Fin a) : M (Pi.single j (1 : ℝ)) =
      mixedDirection (C.layout (Pi.single j 1)) := by rw [hM]
  have hclocksOpen : IsOpen (mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius) :=
    jetFact_isOpen_comparable _ _ _ _
  have hboxOpen : IsOpen (mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)) :=
    jetFact_isOpen_box _ _ _
  let Q := jetFactRoom P
  let U : Set (Space a) := K.domain ∩ M ⁻¹' Q
  have hQopen : IsOpen Q := by
    simpa [Q, jetFactRoom] using hclocksOpen.prod hboxOpen
  have hU : IsOpen U := K.domain_open.inter (hQopen.preimage M.continuous)
  have hyU : y ∈ U := by
    refine ⟨hy, ?_⟩
    change M y ∈ Q
    rw [hM y]
    exact ⟨hclock, hbox⟩
  have hrealIdentity {z : Space a} (hz : z ∈ U) :
      Function.uncurry P.output (M z) = (K.transfer z : ℂ) := by
    have hzK : z ∈ K.domain := hz.1
    have hzQ : M z ∈ Q := hz.2
    rw [hM z] at hzQ
    have hclockz : (mixedDirection (C.layout z)).1 ∈
        mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius := hzQ.1
    have htr := (jetFact_transfer_eq P hC hzK hclockz).symm
    rwa [← hM z] at htr
  have hjets : ∀ word : List (Fin a), ∀ z ∈ U,
      mixedComplexJet P C word (M z) = (independentJet word K.transfer z : ℂ) := by
    intro word
    induction word with
    | nil =>
        intro z hz
        simpa [mixedComplexJet, independentJet] using hrealIdentity hz
    | cons j rest ih =>
        intro z hz
        have hzparts : z ∈ K.domain ∧ M z ∈ Q := hz
        have hanalytic := jetFact_analytic_complexJet (C := C) P rest
        have hdiff : DifferentiableAt ℂ (mixedComplexJet P C rest) (M z) :=
          (hanalytic (M z) hzparts.2).differentiableAt
        have hF : HasFDerivAt (mixedComplexJet P C rest)
            (fderiv ℂ (mixedComplexJet P C rest) (M z)) (M z) := hdiff.hasFDerivAt
        have hFr : HasFDerivAt (mixedComplexJet P C rest)
            ((fderiv ℂ (mixedComplexJet P C rest) (M z)).restrictScalars ℝ) (M z) :=
          hF.restrictScalars (𝕜 := ℝ)
        have hcomp := hFr.comp z M.hasFDerivAt
        have hchain : fderiv ℝ (fun z' : Space a => mixedComplexJet P C rest (M z')) z =
            ((fderiv ℂ (mixedComplexJet P C rest) (M z)).restrictScalars ℝ).comp M :=
          hcomp.fderiv
        have hrealJetDiff : DifferentiableAt ℝ (independentJet rest K.transfer) z :=
          (jetFact_analytic_realJet rest z hzparts.1).differentiableAt
        have hcastComp := (Complex.ofRealCLM.hasFDerivAt).comp z hrealJetDiff.hasFDerivAt
        have hcast : fderiv ℝ (fun z' : Space a =>
            ((independentJet rest K.transfer z' : ℝ) : ℂ)) z =
            (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
              (fderiv ℝ (independentJet rest K.transfer) z) := by
          have hcastfun : (fun z' : Space a =>
              ((independentJet rest K.transfer z' : ℝ) : ℂ)) =
              (Complex.ofRealCLM ∘ independentJet rest K.transfer) := rfl
          rw [hcastfun, hcastComp.fderiv]
        have hUnhd : U ∈ nhds z := hU.mem_nhds hz
        have heq : (fun z' : Space a => mixedComplexJet P C rest (M z')) =ᶠ[nhds z]
            (fun z' => ((independentJet rest K.transfer z' : ℝ) : ℂ)) := by
          filter_upwards [hUnhd] with z' hz'
          exact ih z' hz'
        have hfdEq := heq.fderiv_eq (𝕜 := ℝ)
        have hderivValue := congrArg
          (fun T : Space a →L[ℝ] ℂ => T (Pi.single j (1 : ℝ))) hfdEq
        rw [hchain, hcast] at hderivValue
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          hdir, Complex.ofRealCLM_apply] at hderivValue
        simpa only [mixedComplexJet, independentJet] using hderivValue
  simpa [hM y] using hjets word y hyU

private theorem jetFact_central_real {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) (hC : (mixedTreeSize G).Compatible C)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (word : List (Fin a))
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E (mixedFreeDomain P Y)) :
    mixedComplexJet P C word (Y.point (complexify x)) =
      (independentJet word K.transfer (A.arguments x) : ℂ) := by
  let t : Space n := fun j => x (Fin.castAdd k j)
  have htball : t ∈ Metric.ball b E.radius := hx.1
  have hs : (fun j => x (Fin.natAdd n j)) ∈ mixedFreeDomain P Y := hx.2
  have hxD : x ∈ D.domain := by
    change t ∈ D.ordinaryDomain ∧ (fun j => x (Fin.natAdd n j)) ∈ D.freeDomain
    exact ⟨E.ball_inside (Metric.ball_subset_closedBall htball), (interior_subset hs).1⟩
  have hy : A.arguments x ∈ K.domain := A.admitted x hxD
  have hpoint : Y.point (complexify x) = mixedDirection (C.layout (A.arguments x)) :=
    jetFact_chartPoint P Y hx
  have hcentral := complexify_mem_mixedCentralDomain P Y hx
  have hclock : (mixedDirection (C.layout (A.arguments x))).1 ∈
      mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius := by
    have h := hcentral.2.1
    simpa [hpoint] using h
  have hbox5 : (mixedDirection (C.layout (A.arguments x))).2 ∈
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius)
        (5 / 4 * (mixedTreeSize G).parameterRadius) := by
    have h := hcentral.2.2
    simpa [hpoint] using h
  have hbox := jetFact_box_subset hbox5
  have hjet := jetFact_jet_at_layout P hC hy hclock hbox word
  simpa [hpoint] using hjet

private abbrev jetFactExtraCount (S : MixedSpec) : ℕ :=
  S.left.count + (S.right.count + (1 + S.ordinaryDimension))

private def jetFactExtraLinear (C : MixedCertificate K S) :
    Fin (jetFactExtraCount S) → (Space a →L[ℝ] ℝ) :=
  let tail1 := (ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap
  let tail2 := (ContinuousLinearMap.snd ℝ ℝ _).comp tail1
  let tail3 := (ContinuousLinearMap.snd ℝ _ _).comp tail2
  let tail4 := (ContinuousLinearMap.snd ℝ _ _).comp tail3
  Fin.addCases
    (fun i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp tail2))
    (Fin.addCases
      (fun i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp tail3))
      (Fin.addCases
        (fun _ => (ContinuousLinearMap.fst ℝ _ _).comp tail4)
        (fun i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp tail4))))

private def jetFactExtraCenter (S : MixedSpec) : Fin (jetFactExtraCount S) → ℝ :=
  Fin.addCases (fun _ => 0)
    (Fin.addCases (fun _ => 0)
      (Fin.addCases (fun _ => S.stateCenter)
        (fun i => S.parameterCenter i)))

private def jetFactExtraRadius (C : MixedCertificate K S) (G : MixedTreeCoefficients S) :
    Fin (jetFactExtraCount S) → ℝ :=
  Fin.addCases (fun _ => min C.amplitude G.amplitude)
    (Fin.addCases (fun _ => min C.amplitude G.amplitude)
      (Fin.addCases (fun _ => min C.inputRadius G.inputRadius)
        (fun _ => min C.parameterSlack G.parameterRadius)))

private def jetFactExtraMargin (C : MixedCertificate K S) (G : MixedTreeCoefficients S)
    (j : Fin (jetFactExtraCount S)) (y : Space a) : ℝ :=
  (jetFactExtraRadius C G j) ^ 2 - (jetFactExtraLinear C j y - jetFactExtraCenter S j) ^ 2

private theorem jetFactExtraMargin_continuous (C : MixedCertificate K S)
    (G : MixedTreeCoefficients S) (j : Fin (jetFactExtraCount S)) :
    Continuous (jetFactExtraMargin C G j) := by
  unfold jetFactExtraMargin
  exact continuous_const.sub (((jetFactExtraLinear C j).continuous.sub continuous_const).pow 2)

private theorem jetFactExtraMargin_analytic (C : MixedCertificate K S)
    (G : MixedTreeCoefficients S) (j : Fin (jetFactExtraCount S)) (U : Set (Space a)) :
    AnalyticOnNhd ℝ (jetFactExtraMargin C G j) U := by
  unfold jetFactExtraMargin
  exact analyticOnNhd_const.sub
    ((((jetFactExtraLinear C j).analyticOnNhd U).sub analyticOnNhd_const).pow 2)

private theorem jetFact_sq_margin_iff {r u : ℝ} (hr : 0 < r) :
    0 < r ^ 2 - u ^ 2 ↔ |u| < r := by
  constructor
  · intro h
    exact (sq_lt_sq₀ (abs_nonneg u) hr.le).mp (by simpa only [sq_abs] using sub_pos.mp h)
  · intro h
    have hs := (sq_lt_sq₀ (abs_nonneg u) hr.le).mpr h
    rw [sq_abs] at hs
    linarith

private theorem jetFactExtraLinear_left (C : MixedCertificate K S) (i : Fin S.left.count)
    (y : Space a) :
    jetFactExtraLinear C (Fin.castAdd _ i) y = (C.layout y).2.2.1 i := by
  simp only [jetFactExtraLinear, Fin.addCases_left]
  rfl

private theorem jetFactExtraLinear_right (C : MixedCertificate K S) (i : Fin S.right.count)
    (y : Space a) :
    jetFactExtraLinear C (Fin.natAdd S.left.count (Fin.castAdd _ i)) y =
      (C.layout y).2.2.2.1 i := by
  simp only [jetFactExtraLinear, Fin.addCases_right, Fin.addCases_left]
  rfl

private theorem jetFactExtraLinear_state (C : MixedCertificate K S) (i : Fin 1)
    (y : Space a) :
    jetFactExtraLinear C
      (Fin.natAdd S.left.count (Fin.natAdd S.right.count (Fin.castAdd _ i))) y =
      (C.layout y).2.2.2.2.1 := by
  simp only [jetFactExtraLinear, Fin.addCases_right, Fin.addCases_left]
  rfl

private theorem jetFactExtraLinear_param (C : MixedCertificate K S)
    (i : Fin S.ordinaryDimension) (y : Space a) :
    jetFactExtraLinear C
      (Fin.natAdd S.left.count (Fin.natAdd S.right.count (Fin.natAdd 1 i))) y =
      (C.layout y).2.2.2.2.2 i := by
  simp only [jetFactExtraLinear, Fin.addCases_right]
  rfl

private theorem jetFactExtraMargin_pos_iff (C : MixedCertificate K S)
    (G : MixedTreeCoefficients S) (y : Space a) :
    (∀ j, 0 < jetFactExtraMargin C G j y) ↔
      ‖(C.layout y).2.2.1‖ < min C.amplitude G.amplitude ∧
        ‖(C.layout y).2.2.2.1‖ < min C.amplitude G.amplitude ∧
        |(C.layout y).2.2.2.2.1 - S.stateCenter| < min C.inputRadius G.inputRadius ∧
        ‖(C.layout y).2.2.2.2.2 - S.parameterCenter‖ < min C.parameterSlack G.parameterRadius := by
  have hamp : 0 < min C.amplitude G.amplitude := lt_min C.amplitude_positive G.amplitude_positive
  have hin : 0 < min C.inputRadius G.inputRadius := lt_min C.inputRadius_positive G.input_positive
  have hpar : 0 < min C.parameterSlack G.parameterRadius :=
    lt_min C.parameterSlack_positive G.parameter_positive
  constructor
  · intro h
    refine ⟨(pi_norm_lt_iff hamp).mpr fun i => ?_, (pi_norm_lt_iff hamp).mpr fun i => ?_, ?_,
      (pi_norm_lt_iff hpar).mpr fun i => ?_⟩
    · have hi := h (Fin.castAdd _ i)
      simp only [jetFactExtraMargin, jetFactExtraRadius, jetFactExtraCenter,
        jetFactExtraLinear_left, Fin.addCases_left, sub_zero] at hi
      simpa only [Real.norm_eq_abs] using (jetFact_sq_margin_iff hamp).mp hi
    · have hi := h (Fin.natAdd S.left.count (Fin.castAdd _ i))
      simp only [jetFactExtraMargin, jetFactExtraRadius, jetFactExtraCenter,
        jetFactExtraLinear_right, Fin.addCases_right, Fin.addCases_left, sub_zero] at hi
      simpa only [Real.norm_eq_abs] using (jetFact_sq_margin_iff hamp).mp hi
    · have hi := h (Fin.natAdd S.left.count (Fin.natAdd S.right.count (Fin.castAdd _ (0 : Fin 1))))
      simp only [jetFactExtraMargin, jetFactExtraRadius, jetFactExtraCenter,
        jetFactExtraLinear_state, Fin.addCases_right, Fin.addCases_left] at hi
      exact (jetFact_sq_margin_iff hin).mp hi
    · have hi := h (Fin.natAdd S.left.count (Fin.natAdd S.right.count (Fin.natAdd 1 i)))
      simp only [jetFactExtraMargin, jetFactExtraRadius, jetFactExtraCenter,
        jetFactExtraLinear_param, Fin.addCases_right] at hi
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (jetFact_sq_margin_iff hpar).mp hi
  · rintro ⟨he, hd, hz, hη⟩ j
    refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) (fun i => ?_))) j
    · simp only [jetFactExtraMargin, jetFactExtraRadius, jetFactExtraCenter,
        jetFactExtraLinear_left, Fin.addCases_left, sub_zero]
      have hlt : |(C.layout y).2.2.1 i| < min C.amplitude G.amplitude := by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (C.layout y).2.2.1 i).trans_lt he
      exact (jetFact_sq_margin_iff hamp).mpr hlt
    · simp only [jetFactExtraMargin, jetFactExtraRadius, jetFactExtraCenter,
        jetFactExtraLinear_right, Fin.addCases_right, Fin.addCases_left, sub_zero]
      have hlt : |(C.layout y).2.2.2.1 i| < min C.amplitude G.amplitude := by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (C.layout y).2.2.2.1 i).trans_lt hd
      exact (jetFact_sq_margin_iff hamp).mpr hlt
    · simp only [jetFactExtraMargin, jetFactExtraRadius, jetFactExtraCenter,
        jetFactExtraLinear_state, Fin.addCases_right, Fin.addCases_left]
      exact (jetFact_sq_margin_iff hin).mpr hz
    · simp only [jetFactExtraMargin, jetFactExtraRadius, jetFactExtraCenter,
        jetFactExtraLinear_param, Fin.addCases_right]
      have hlt : |(C.layout y).2.2.2.2.2 i - S.parameterCenter i| <
          min C.parameterSlack G.parameterRadius := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using
          (norm_le_pi_norm ((C.layout y).2.2.2.2.2 - S.parameterCenter) i).trans_lt hη
      exact (jetFact_sq_margin_iff hpar).mpr hlt

private def jetFactLocalKernel (C : MixedCertificate K S) (G : MixedTreeCoefficients S) :
    ScalarKernel a where
  kind := K.kind
  role := K.role
  domain := K.domain ∩ {y | ∀ j, 0 < jetFactExtraMargin C G j y}
  domain_open := K.domain_open.inter
    (by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const (jetFactExtraMargin_continuous C G j))
  marginCount := K.marginCount + jetFactExtraCount S
  margin := Fin.addCases K.margin (jetFactExtraMargin C G)
  margin_analytic := Fin.addCases
    (fun j => by
      simpa only [Fin.addCases_left] using (K.margin_analytic j).mono Set.inter_subset_left)
    (fun j => by
      simpa only [Fin.addCases_right] using jetFactExtraMargin_analytic C G j _)
  margin_positive := fun p hp => Fin.addCases
    (fun j => by
      simpa only [Fin.addCases_left] using K.margin_positive p hp.1 j)
    (fun j => by
      simpa only [Fin.addCases_right] using hp.2 j)
  positive_margin_complete := by
    intro p b hp hlim hmargin
    refine ⟨K.positive_margin_complete p b (fun k => (hp k).1) hlim
      (fun j => by simpa [Fin.addCases] using hmargin (Fin.castAdd _ j)), fun j => ?_⟩
    obtain ⟨c, hc, hbound⟩ := hmargin (Fin.natAdd K.marginCount j)
    simp only [Fin.addCases_right] at hbound
    have hle : c ≤ jetFactExtraMargin C G j b :=
      ge_of_tendsto (((jetFactExtraMargin_continuous C G j).tendsto b).comp hlim)
        (Filter.Eventually.of_forall hbound)
    exact lt_of_lt_of_le hc hle
  stateDomain := K.stateDomain
  stateDomain_open := K.stateDomain_open
  field := K.field
  field_analytic := K.field_analytic
  input := K.input
  input_analytic := K.input_analytic.mono Set.inter_subset_left
  solution := K.solution
  solution_initial := fun p hp => K.solution_initial p hp.1
  solution_room := fun p hp => K.solution_room p hp.1
  solution_derivative := fun p hp => K.solution_derivative p hp.1
  transfer := K.transfer
  transfer_identity := fun p hp => K.transfer_identity p hp.1
  transfer_analytic := K.transfer_analytic.mono Set.inter_subset_left

private def jetFactLocalCertificate (C : MixedCertificate K S) (G : MixedTreeCoefficients S) :
    MixedCertificate (jetFactLocalKernel C G) S where
  kind_eq := C.kind_eq
  layout := C.layout
  amplitude := min C.amplitude G.amplitude
  amplitude_positive := lt_min C.amplitude_positive G.amplitude_positive
  amplitude_small := lt_of_le_of_lt (min_le_left _ _) C.amplitude_small
  inputRadius := min C.inputRadius G.inputRadius
  inputRadius_positive := lt_min C.inputRadius_positive G.input_positive
  inputRadius_small := lt_of_le_of_lt (min_le_left _ _) C.inputRadius_small
  parameterSlack := min C.parameterSlack G.parameterRadius
  parameterSlack_positive := lt_min C.parameterSlack_positive G.parameter_positive
  parameterSlack_small := lt_of_le_of_lt (min_le_left _ _) C.parameterSlack_small
  maxSlope := C.maxSlope
  maxSlope_large := C.maxSlope_large
  admitted := by
    intro x
    have hadm := C.admitted x
    have hextra := jetFactExtraMargin_pos_iff C G x
    rcases hlay : C.layout x with ⟨L, W, e, d, z, η⟩
    rw [hlay] at hadm hextra
    change (x ∈ K.domain ∧ ∀ j, 0 < jetFactExtraMargin C G j x) ↔ _
    dsimp only at hadm hextra ⊢
    rw [hadm, hextra]
    simp only [lt_min_iff]
    tauto
  input_identity := fun x hx => C.input_identity x hx.1
  trajectory_room := fun x hx => C.trajectory_room x hx.1
  field_identity := fun x t z hst hx => C.field_identity x t z hst hx.1

private theorem jetFact_norm_complexify {d : ℕ} (v : Space d) :
    ‖complexify v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm v j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify v))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify v) j

private theorem jetFact_transfer_eq_of_box {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) {y : Space a} (hy : y ∈ K.domain)
    (hclock : (mixedDirection (C.layout y)).1 ∈
      mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius)
    (hbox : (mixedDirection (C.layout y)).2 ∈
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)) :
    (K.transfer y : ℂ) = Function.uncurry P.output (mixedDirection (C.layout y)) := by
  classical
  have hadm := C.admitted y
  have hextra := jetFactExtraMargin_pos_iff C G y
  rcases hlay : C.layout y with ⟨L, W, e, d, z, η⟩
  rw [hlay] at hadm hextra
  dsimp only at hadm hextra
  obtain ⟨_, _, _, _, _, _, _, heC, hdC, hzC, hηC⟩ := hadm.mp hy
  have hbox' : (complexify e, complexify d, (z : ℂ), complexify η) ∈
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) := by
    simpa [mixedDirection, hlay] using hbox
  have hclock' : ((L : ℂ), (W : ℂ)) ∈
      mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius := by
    simpa [mixedDirection, hlay] using hclock
  have ⟨heB, hdB, hzB, hηB⟩ := hbox'
  rw [jetFact_norm_complexify] at heB hdB
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hzB
  have hηsub : complexify η - complexify S.parameterCenter = complexify (η - S.parameterCenter) := by
    funext i
    simp [complexify]
  rw [hηsub, jetFact_norm_complexify] at hηB
  have htreeAmp := (mixedTreeSize G).tree_amplitude
  have htreeIn := (mixedTreeSize G).tree_input
  have htreePar := (mixedTreeSize G).tree_parameter
  have hampPos := (mixedTreeSize G).amplitude_positive
  have hinPos := (mixedTreeSize G).input_positive
  have hparPos := (mixedTreeSize G).parameter_positive
  have heG : ‖e‖ < G.amplitude := by linarith
  have hdG : ‖d‖ < G.amplitude := by linarith
  have hzG : |z - S.stateCenter| < G.inputRadius := by linarith
  have hηG : ‖η - S.parameterCenter‖ < G.parameterRadius := by linarith
  have hyLocal : y ∈ (jetFactLocalKernel C G).domain :=
    ⟨hy, hextra.mpr ⟨lt_min heC heG, lt_min hdC hdG, lt_min hzC hzG, lt_min hηC hηG⟩⟩
  have hreal := G.real_expansion a (jetFactLocalKernel C G) (jetFactLocalCertificate C G)
    (min_le_right _ _) (min_le_right _ _) (min_le_right _ _) y hyLocal
  change (let (L', W', _, _, _, _) := C.layout y
    HasSum (fun T : OrderedMixedTree S => T.term (L' : ℂ) (W' : ℂ) (mixedKernelPoint C y))
      ((K.transfer y : ℂ) - mixedFreeOutput S (W' : ℂ) (mixedKernelPoint C y))) at hreal
  rw [hlay] at hreal
  dsimp only at hreal
  have hpt : mixedKernelPoint C y = (complexify e, complexify d, (z : ℂ), complexify η) := by
    simp [mixedKernelPoint, hlay]
  have htree := P.tree_expansion ((L : ℂ), (W : ℂ)) hclock' (mixedKernelPoint C y)
    (by rwa [hpt])
  have huniq := hreal.unique htree
  have hEq : (K.transfer y : ℂ) = P.output ((L : ℂ), (W : ℂ)) (mixedKernelPoint C y) :=
    sub_left_inj.mp huniq
  simpa [mixedDirection, hpt, Function.uncurry] using hEq

private theorem jetFact_jet_at_layout_of_box {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀)
    {y : Space a} (hy : y ∈ K.domain)
    (hclock : (mixedDirection (C.layout y)).1 ∈
      mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius)
    (hbox : (mixedDirection (C.layout y)).2 ∈
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius))
    (word : List (Fin a)) :
    mixedComplexJet P C word (mixedDirection (C.layout y)) =
      (independentJet word K.transfer y : ℂ) := by
  classical
  let M : Space a →L[ℝ] ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    ∑ j, (ContinuousLinearMap.proj j).smulRight
      (mixedDirection (C.layout (Pi.single j 1)))
  have hM (z : Space a) : M z = mixedDirection (C.layout z) := by
    have hdecomp : z = ∑ j : Fin a, z j • (Pi.single j (1 : ℝ) : Space a) := by
      simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
        (Finset.univ_sum_single z).symm
    have hlayout : C.layout z = ∑ j : Fin a, z j • C.layout (Pi.single j 1) := by
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul]
    simp only [M, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    rw [hlayout]
    ext <;>
      simp only [mixedDirection, complexify, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum,
        Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul]
  have hdir (j : Fin a) : M (Pi.single j (1 : ℝ)) =
      mixedDirection (C.layout (Pi.single j 1)) := by rw [hM]
  have hclocksOpen : IsOpen (mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius) :=
    jetFact_isOpen_comparable _ _ _ _
  have hboxOpen : IsOpen (mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)) :=
    jetFact_isOpen_box _ _ _
  let Q := jetFactRoom P
  let U : Set (Space a) := K.domain ∩ M ⁻¹' Q
  have hQopen : IsOpen Q := by
    simpa [Q, jetFactRoom] using hclocksOpen.prod hboxOpen
  have hU : IsOpen U := K.domain_open.inter (hQopen.preimage M.continuous)
  have hyU : y ∈ U := by
    refine ⟨hy, ?_⟩
    change M y ∈ Q
    rw [hM y]
    exact ⟨hclock, hbox⟩
  have hrealIdentity {z : Space a} (hz : z ∈ U) :
      Function.uncurry P.output (M z) = (K.transfer z : ℂ) := by
    have hzK : z ∈ K.domain := hz.1
    have hzQ : M z ∈ Q := hz.2
    rw [hM z] at hzQ
    have htr := (jetFact_transfer_eq_of_box P hzK hzQ.1 hzQ.2).symm
    rwa [← hM z] at htr
  have hjets : ∀ word : List (Fin a), ∀ z ∈ U,
      mixedComplexJet P C word (M z) = (independentJet word K.transfer z : ℂ) := by
    intro word
    induction word with
    | nil =>
        intro z hz
        simpa [mixedComplexJet, independentJet] using hrealIdentity hz
    | cons j rest ih =>
        intro z hz
        have hzparts : z ∈ K.domain ∧ M z ∈ Q := hz
        have hanalytic := jetFact_analytic_complexJet (C := C) P rest
        have hdiff : DifferentiableAt ℂ (mixedComplexJet P C rest) (M z) :=
          (hanalytic (M z) hzparts.2).differentiableAt
        have hF : HasFDerivAt (mixedComplexJet P C rest)
            (fderiv ℂ (mixedComplexJet P C rest) (M z)) (M z) := hdiff.hasFDerivAt
        have hFr : HasFDerivAt (mixedComplexJet P C rest)
            ((fderiv ℂ (mixedComplexJet P C rest) (M z)).restrictScalars ℝ) (M z) :=
          hF.restrictScalars (𝕜 := ℝ)
        have hcomp := hFr.comp z M.hasFDerivAt
        have hchain : fderiv ℝ (fun z' : Space a => mixedComplexJet P C rest (M z')) z =
            ((fderiv ℂ (mixedComplexJet P C rest) (M z)).restrictScalars ℝ).comp M :=
          hcomp.fderiv
        have hrealJetDiff : DifferentiableAt ℝ (independentJet rest K.transfer) z :=
          (jetFact_analytic_realJet rest z hzparts.1).differentiableAt
        have hcastComp := (Complex.ofRealCLM.hasFDerivAt).comp z hrealJetDiff.hasFDerivAt
        have hcast : fderiv ℝ (fun z' : Space a =>
            ((independentJet rest K.transfer z' : ℝ) : ℂ)) z =
            (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
              (fderiv ℝ (independentJet rest K.transfer) z) := by
          have hcastfun : (fun z' : Space a =>
              ((independentJet rest K.transfer z' : ℝ) : ℂ)) =
              (Complex.ofRealCLM ∘ independentJet rest K.transfer) := rfl
          rw [hcastfun, hcastComp.fderiv]
        have hUnhd : U ∈ nhds z := hU.mem_nhds hz
        have heq : (fun z' : Space a => mixedComplexJet P C rest (M z')) =ᶠ[nhds z]
            (fun z' => ((independentJet rest K.transfer z' : ℝ) : ℂ)) := by
          filter_upwards [hUnhd] with z' hz'
          exact ih z' hz'
        have hfdEq := heq.fderiv_eq (𝕜 := ℝ)
        have hderivValue := congrArg
          (fun T : Space a →L[ℝ] ℂ => T (Pi.single j (1 : ℝ))) hfdEq
        rw [hchain, hcast] at hderivValue
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          hdir, Complex.ofRealCLM_apply] at hderivValue
        simpa only [mixedComplexJet, independentJet] using hderivValue
  simpa [hM y] using hjets word y hyU

/- Proof sketch. As `layerCentral_real` (OneRateLayers/Pending/LayerCentralReal.lean): at real points the passage point is the
complexified layout of the actual kernel argument (`clock_identity`, `bounded_identity`, real agreement of the extensions),
`P.real_identity` gives `K.transfer = output` on the real comparable points (the point lies in the comparable domain:
`complexify_mem_mixedCentralDomain`), and the complex jet along the word restricts to the real jet in the layout directions
(chain rule; `independentJet` of the real-analytic transfer equals the complex derivative of its holomorphic extension). -/
theorem mixedCentral_real {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (word : List (Fin a)) {x : Space (n + k)}
    (hx : x ∈ flagRealDomain E (mixedFreeDomain P Y)) :
    mixedComplexJet P C word (Y.point (complexify x)) = (independentJet word K.transfer (A.arguments x) : ℂ) := by
  let t : Space n := fun j => x (Fin.castAdd k j)
  have htball : t ∈ Metric.ball b E.radius := hx.1
  have hs : (fun j => x (Fin.natAdd n j)) ∈ mixedFreeDomain P Y := hx.2
  have hxD : x ∈ D.domain := by
    change t ∈ D.ordinaryDomain ∧ (fun j => x (Fin.natAdd n j)) ∈ D.freeDomain
    exact ⟨E.ball_inside (Metric.ball_subset_closedBall htball), (interior_subset hs).1⟩
  have hy : A.arguments x ∈ K.domain := A.admitted x hxD
  have hpoint : Y.point (complexify x) = mixedDirection (C.layout (A.arguments x)) :=
    jetFact_chartPoint P Y hx
  have hcentral := complexify_mem_mixedCentralDomain P Y hx
  have hclock : (mixedDirection (C.layout (A.arguments x))).1 ∈
      mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius := by
    have h := hcentral.2.1
    simpa [hpoint] using h
  have hbox5 : (mixedDirection (C.layout (A.arguments x))).2 ∈
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius)
        (5 / 4 * (mixedTreeSize G).parameterRadius) := by
    have h := hcentral.2.2
    simpa [hpoint] using h
  have hbox := jetFact_box_subset hbox5
  have hjet := jetFact_jet_at_layout_of_box P hy hclock hbox word
  simpa [hpoint] using hjet

end Hilbert16.MixedLayers
