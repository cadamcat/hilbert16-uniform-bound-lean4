import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Endpoint
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Kernel
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Pending.OuterEndSpec
import Hilbert16.BoxKernels.AdditiveKernel.Room
/-!
# Analytic room for nested damped additive passages

The numerical caps can be enlarged without changing the original passage.
The fixed action-ratio guard needs a smaller ratio region when taking closure.
The forcing tube is centered at the full profiles at real normalized time.
Source: 06-additive.tex:28–61,129–170; 10-terminal.tex:973–1029.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.TerminalModels.OuterDomains

open Hilbert16.Blueprint Hilbert16.BoxKernels Hilbert16.TerminalAnnuli Set

section AdditiveOuterSupport

open Hilbert16.Blueprint.Elimination
open scoped Topology

private lemma additiveJetEventuallyEq {n : ℕ} {x : Space n} (word : List (Fin n)) :
    ∀ {f g : Space n → ℝ}, Filter.EventuallyEq (nhds x) f g →
      Filter.EventuallyEq (nhds x) (independentJet word f) (independentJet word g) := by
  induction word with
  | nil =>
      intro f g h
      exact h
  | cons j rest ih =>
      intro f g h
      have hd : Filter.EventuallyEq (nhds x) (fderiv ℝ (independentJet rest f))
          (fderiv ℝ (independentJet rest g)) :=
        (ih h).fderiv
      filter_upwards [hd] with y hy
      show fderiv ℝ (independentJet rest f) y (Pi.single j 1) =
        fderiv ℝ (independentJet rest g) y (Pi.single j 1)
      rw [hy]

private def additiveGuardedClosed {S : AdditiveASpec} (thr amp pSlack : ℝ) : Set (APoint S) :=
  {x | thr ≤ addInner x} ∩ ({x | 5 * addInner x ≤ addOuter x} ∩
    ({x | |addDelta x| ≤ amp} ∩ ({x | ‖addAmp x‖ ≤ amp} ∩
      ({x | |addInput x| ≤ amp} ∩ {x | ‖addParam x - S.parameterCenter‖ ≤ pSlack}))))

private lemma additiveGuardedClosed_isClosed {S : AdditiveASpec} (thr amp pSlack : ℝ) :
    IsClosed (additiveGuardedClosed (S := S) thr amp pSlack) := by
  have c1 := addInner_cont (s := S.slow.count) (p := S.ordinaryDimension)
  have c2 := addOuter_cont (s := S.slow.count) (p := S.ordinaryDimension)
  have c3 := addDelta_cont (s := S.slow.count) (p := S.ordinaryDimension)
  have c4 := addAmp_cont (s := S.slow.count) (p := S.ordinaryDimension)
  have c5 := addInput_cont (s := S.slow.count) (p := S.ordinaryDimension)
  have c6 := addParam_cont (s := S.slow.count) (p := S.ordinaryDimension)
  exact IsClosed.inter (isClosed_le continuous_const c1)
    (IsClosed.inter (isClosed_le (continuous_const.mul c1) c2)
      (IsClosed.inter (isClosed_le c3.abs continuous_const)
        (IsClosed.inter (isClosed_le c4.norm continuous_const)
          (IsClosed.inter (isClosed_le c5.abs continuous_const)
            (isClosed_le (c6.sub continuous_const).norm continuous_const)))))

private theorem additiveNormComplexify {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) j

private theorem additiveNormComplexifySub {n : ℕ} (x y : Space n) :
    ‖complexify x - complexify y‖ = ‖x - y‖ := by
  have heq : complexify x - complexify y = complexify (x - y) := by
    ext j
    simp only [complexify, Pi.sub_apply, Complex.ofReal_sub]
  rw [heq, additiveNormComplexify]

private theorem additiveAddExpAbsLe (L : SlowProfileList) (j : Fin L.count) :
    |(L.exponent j : ℝ)| ≤ addExpSum L := by
  unfold addExpSum
  calc
    |(L.exponent j : ℝ)| ≤ |(L.exponent j : ℝ)| + 1 / |(L.exponent j : ℝ)| :=
      le_add_of_nonneg_right (by positivity)
    _ ≤ ∑ i : Fin L.count,
        (|(L.exponent i : ℝ)| + 1 / |(L.exponent i : ℝ)|) :=
      Finset.single_le_sum
        (f := fun i : Fin L.count => |(L.exponent i : ℝ)| + 1 / |(L.exponent i : ℝ)|)
        (fun i _ => by positivity) (Finset.mem_univ j)

private theorem additiveFourThirds : (4 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  norm_num at h ⊢
  linarith

private theorem additiveSlowFactorLe (L : SlowProfileList) (j : Fin L.count) {q Q w : ℝ}
    (hq : 0 < q) (hQ : 0 < Q) (hwq : q ≤ w) (hwQ : w / Q ≤ 4 / 3) :
    Real.rpow (if L.exponent j < 0 then w / q else w / Q) (L.exponent j : ℝ) ≤
      Real.exp (addExpSum L) := by
  have hE : 0 ≤ addExpSum L := addExpSum_nonneg L
  by_cases hj : L.exponent j < 0
  · have hbase : 1 ≤ w / q := by
      rw [le_div_iff₀ hq]
      nlinarith
    have hjR : (L.exponent j : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt hj)
    rw [if_pos hj]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hbase hjR).trans (Real.one_le_exp hE)
  · have he : 0 ≤ (L.exponent j : ℝ) := by exact_mod_cast (le_of_not_gt hj)
    have hwpos : 0 < w := lt_of_lt_of_le hq hwq
    have hbase : 0 ≤ w / Q := div_nonneg hwpos.le hQ.le
    rw [if_neg hj]
    calc
      Real.rpow (w / Q) (L.exponent j : ℝ) ≤ Real.rpow (4 / 3) (L.exponent j : ℝ) :=
        Real.rpow_le_rpow hbase hwQ he
      _ ≤ Real.rpow (Real.exp 1) (L.exponent j : ℝ) :=
        Real.rpow_le_rpow (by norm_num) additiveFourThirds he
      _ = Real.exp (L.exponent j : ℝ) := Real.exp_one_rpow _
      _ ≤ Real.exp (addExpSum L) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (additiveAddExpAbsLe L j))

private theorem additiveSlowNormLe (L : SlowProfileList) {q Q w : ℝ} (hq : 0 < q) (hQ : 0 < Q)
    (hwq : q ≤ w) (hwQ : w / Q ≤ 4 / 3) (χ : Space L.count) :
    ‖slowProfiles L q Q w χ‖ ≤ ‖χ‖ * Real.exp (addExpSum L) := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg χ) (Real.exp_nonneg _))).mpr
  intro j
  have hfactor := additiveSlowFactorLe L j hq hQ hwq hwQ
  have hfactor_nonneg : 0 ≤ Real.rpow
      (if L.exponent j < 0 then w / q else w / Q) (L.exponent j : ℝ) := by
    by_cases hj : L.exponent j < 0
    · simp only [if_pos hj]
      exact Real.rpow_nonneg (div_nonneg (le_trans hq.le hwq) hq.le) _
    · simp only [if_neg hj]
      exact Real.rpow_nonneg (div_nonneg (le_trans hq.le hwq) hQ.le) _
  have hχj : ‖χ j‖ ≤ ‖χ‖ := norm_le_pi_norm χ j
  simp only [slowProfiles]
  calc
    ‖χ j * Real.rpow (if L.exponent j < 0 then w / q else w / Q)
        (L.exponent j : ℝ)‖ = ‖χ j‖ * Real.rpow
          (if L.exponent j < 0 then w / q else w / Q) (L.exponent j : ℝ) := by
            simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hfactor_nonneg]
    _ ≤ ‖χ j‖ * Real.exp (addExpSum L) :=
      mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)
    _ ≤ ‖χ‖ * Real.exp (addExpSum L) :=
      mul_le_mul_of_nonneg_right hχj (Real.exp_nonneg _)

private theorem additiveAmpExpLe {S : AdditiveASpec} (M : AddRoom S) :
    M.amp * Real.exp (addExpSum S.slow) ≤
      min (min 1 S.profileRadius) S.stateRadius / 16 := by
  have hE : 0 ≤ addExpSum S.slow := addExpSum_nonneg S.slow
  have hfactor : 1 ≤ 1 + |(additiveARoomData S).boundRatio| * addExpSum S.slow := by
    have hnonneg : 0 ≤ |(additiveARoomData S).boundRatio| * addExpSum S.slow :=
      mul_nonneg (abs_nonneg _) hE
    linarith
  have hden : 16 * Real.exp (addExpSum S.slow) ≤
      16 * Real.exp (addExpSum S.slow) *
        (1 + |(additiveARoomData S).boundRatio| * addExpSum S.slow) := by
    calc
      16 * Real.exp (addExpSum S.slow) =
          16 * Real.exp (addExpSum S.slow) * 1 := by ring
      _ ≤ 16 * Real.exp (addExpSum S.slow) *
            (1 + |(additiveARoomData S).boundRatio| * addExpSum S.slow) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
  have hbudget : addBudget (additiveARoomData S) ≤
      1 / (16 * Real.exp (addExpSum S.slow)) := by
    unfold addBudget
    change 1 / (16 * Real.exp (addExpSum S.slow) *
        (1 + |(additiveARoomData S).boundRatio| * addExpSum S.slow)) ≤
      1 / (16 * Real.exp (addExpSum S.slow))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul] using hden
  have hm_pos : 0 < min (min 1 S.profileRadius) S.stateRadius :=
    lt_min (lt_min one_pos S.profileRadius_positive) S.stateRadius_positive
  have hm_nonneg : 0 ≤ min (min 1 S.profileRadius) S.stateRadius := hm_pos.le
  have hamp : M.amp ≤
      (1 / (16 * Real.exp (addExpSum S.slow))) *
        min (min 1 S.profileRadius) S.stateRadius := by
    calc
      M.amp ≤ addBudget (additiveARoomData S) *
          min (min 1 S.profileRadius) S.stateRadius := M.amp_le
      _ ≤ (1 / (16 * Real.exp (addExpSum S.slow))) *
          min (min 1 S.profileRadius) S.stateRadius :=
        mul_le_mul_of_nonneg_right hbudget hm_nonneg
  calc
    M.amp * Real.exp (addExpSum S.slow) ≤
        ((1 / (16 * Real.exp (addExpSum S.slow))) *
          min (min 1 S.profileRadius) S.stateRadius) * Real.exp (addExpSum S.slow) :=
      mul_le_mul_of_nonneg_right hamp (Real.exp_nonneg _)
    _ = min (min 1 S.profileRadius) S.stateRadius / 16 := by
      field_simp

/-- On a room domain the normalized action stays between the inner value and the
outer endpoint, and the positive-power base is at most `4/3`. -/
private theorem additiveAddWBounds {S : AdditiveASpec} (M : AddRoom S) {x : APoint S}
    (hx : x ∈ M.domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    addInner x ≤ addW S x t ∧ addW S x t ≤ addEnd S x ∧
      addW S x t / addOuter x ≤ (4 : ℝ) / 3 := by
  obtain ⟨hq0, hqQ0, hδ0⟩ := M.domain_triple hx
  have hq : 0 < addInner x := by simpa [addTriple] using hq0
  have hqQ : addInner x < addOuter x := by simpa [addTriple] using hqQ0
  have hδ : |addDelta x| < 1 / 4 := by simpa [addTriple] using hδ0
  have hend := outerEnd_spec hq hqQ hδ
  have hpq : addInner x < addEnd S x := by simpa [addEnd] using hend.1
  have hp4 : 3 * addEnd S x ≤ 4 * addOuter x := by simpa [addEnd] using hend.2.2.1
  have hw : addInner x ≤ addW S x t ∧ addW S x t ≤ addEnd S x := by
    rcases S.sign_choice with hs | hs
    · simp only [addW, if_pos hs]
      constructor
      · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hpq.le)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hpq.le)]
    · have hs' : S.sign ≠ -1 := by rw [hs]; norm_num
      simp only [addW, if_neg hs']
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hpq.le)]
      · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hpq.le)]
  have hQ : 0 < addOuter x := hq.trans hqQ
  have hpRatio : addEnd S x / addOuter x ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hQ (by norm_num)]
    nlinarith [hp4]
  exact ⟨hw.1, hw.2, (div_le_div_of_nonneg_right hw.2 hQ.le).trans hpRatio⟩

private theorem additiveSlowHalf {S : AdditiveASpec} (M : AddRoom S) {x : APoint S}
    (hx : x ∈ M.domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x)‖ <
      S.profileRadius / 2 := by
  obtain ⟨hq0, hqQ0, _⟩ := M.domain_triple hx
  have hq : 0 < addInner x := by simpa [addTriple] using hq0
  have hqQ : addInner x < addOuter x := by simpa [addTriple] using hqQ0
  have hQ : 0 < addOuter x := hq.trans hqQ
  have hw := additiveAddWBounds M hx ht
  change M.thr < addInner x ∧ 4 * addInner x < addOuter x ∧ |addDelta x| < M.amp ∧
      ‖addAmp x‖ < M.amp ∧ |addInput x| < M.amp ∧
      ‖addParam x - S.parameterCenter‖ < M.pSlack at hx
  have hχ : ‖addAmp x‖ < M.amp := hx.2.2.2.1
  calc
    ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x)‖ ≤
        ‖addAmp x‖ * Real.exp (addExpSum S.slow) :=
      additiveSlowNormLe S.slow hq hQ hw.1 hw.2.2 (addAmp x)
    _ < M.amp * Real.exp (addExpSum S.slow) :=
      mul_lt_mul_of_pos_right hχ (Real.exp_pos _)
    _ ≤ min (min 1 S.profileRadius) S.stateRadius / 16 := additiveAmpExpLe M
    _ ≤ S.profileRadius / 16 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact (min_le_left _ _).trans (min_le_right _ _)
    _ < S.profileRadius / 2 := by linarith [S.profileRadius_positive]

end AdditiveOuterSupport

/- Close the six continuous domain inequalities on the smaller Q > 5q region.
The positive inner threshold turns its weak ratio bound into the outer Q > 4q guard.
Use actual_unique with the original solution_spec and its quarter-state bound.
Endpoint equality and locality of fderiv give every old independent jet.
The existing slow-profile estimates and amplitude budget give the half-profile bound;
complex norm triangles then put the displayed tube in S.larger_room. -/
/-- Nested damped additive rooms retain the same passage and its ambient jets.
Closure is taken on a smaller action-ratio region, while equality holds on
the whole inner domain. The source tube uses the original real-time profiles.
Source: 06-additive.tex:28–61,129–170; 10-terminal.tex:973–1029. -/
theorem additiveRooms_outer_extension {S : AdditiveASpec} (inner outer : AddRoom S)
    (hthreshold : outer.thr < inner.thr)
    (hamplitude : inner.amp < outer.amp)
    (hparameter : inner.pSlack < outer.pSlack) :
    inner.domain ⊆ outer.domain ∧
      closure (inner.domain ∩ {x : APoint S | 5 * addInner x < addOuter x}) ⊆
        outer.domain ∧
      (∀ x ∈ inner.domain,
        EqOn (inner.solution x) (outer.solution x) (Icc (0 : ℝ) 1)) ∧
      EqOn inner.kernel.transfer outer.kernel.transfer inner.domain ∧
      (∀ word : List (Fin (addDim S.slow.count S.ordinaryDimension)),
        EqOn (independentJet word inner.kernel.transfer)
          (independentJet word outer.kernel.transfer) inner.domain) ∧
      (∀ x ∈ outer.domain, ∀ t ∈ Icc (0 : ℝ) 1,
        |outer.solution x t| ≤ S.stateRadius / 4 ∧
          ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x)‖ <
            S.profileRadius / 2 ∧
          ∀ (X : ComplexSpace S.slow.count) (z : ℂ)
            (η : ComplexSpace S.ordinaryDimension),
            ‖X - complexify (slowProfiles S.slow (addInner x) (addOuter x)
              (addW S x t) (addAmp x))‖ < S.profileRadius / 4 →
            ‖z - (outer.solution x t : ℂ)‖ < S.stateRadius / 4 →
            ‖η - complexify (addParam x)‖ <
                (S.parameterRadius - outer.pSlack) / 2 →
            Fin.append (Fin.append X (fun _ : Fin 1 => z)) η ∈ S.field.domain) := by
  have hinner_sub_outer : inner.domain ⊆ outer.domain := by
    intro x hx
    change inner.thr < addInner x ∧ 4 * addInner x < addOuter x ∧ |addDelta x| < inner.amp ∧
        ‖addAmp x‖ < inner.amp ∧ |addInput x| < inner.amp ∧
        ‖addParam x - S.parameterCenter‖ < inner.pSlack at hx
    obtain ⟨hq, h4, hδ, hχ, hin, hη⟩ := hx
    exact ⟨lt_trans hthreshold hq, h4, lt_trans hδ hamplitude, lt_trans hχ hamplitude,
      lt_trans hin hamplitude, lt_trans hη hparameter⟩
  have hpiece : inner.domain ∩ {x : APoint S | 5 * addInner x < addOuter x} ⊆
      additiveGuardedClosed (S := S) inner.thr inner.amp inner.pSlack := by
    rintro x ⟨hx, h5⟩
    change inner.thr < addInner x ∧ 4 * addInner x < addOuter x ∧ |addDelta x| < inner.amp ∧
        ‖addAmp x‖ < inner.amp ∧ |addInput x| < inner.amp ∧
        ‖addParam x - S.parameterCenter‖ < inner.pSlack at hx
    obtain ⟨hq, _, hδ, hχ, hin, hη⟩ := hx
    change 5 * addInner x < addOuter x at h5
    change inner.thr ≤ addInner x ∧ 5 * addInner x ≤ addOuter x ∧ |addDelta x| ≤ inner.amp ∧
      ‖addAmp x‖ ≤ inner.amp ∧ |addInput x| ≤ inner.amp ∧
      ‖addParam x - S.parameterCenter‖ ≤ inner.pSlack
    exact ⟨hq.le, h5.le, hδ.le, hχ.le, hin.le, hη.le⟩
  have hclosure : closure (inner.domain ∩ {x : APoint S | 5 * addInner x < addOuter x}) ⊆
      outer.domain := by
    refine (closure_minimal hpiece (additiveGuardedClosed_isClosed _ _ _)).trans ?_
    intro x hx
    have hq : inner.thr ≤ addInner x := hx.1
    have h5 : 5 * addInner x ≤ addOuter x := hx.2.1
    have hδ : |addDelta x| ≤ inner.amp := hx.2.2.1
    have hχ : ‖addAmp x‖ ≤ inner.amp := hx.2.2.2.1
    have hin : |addInput x| ≤ inner.amp := hx.2.2.2.2.1
    have hη : ‖addParam x - S.parameterCenter‖ ≤ inner.pSlack := hx.2.2.2.2.2
    have hqpos : 0 < addInner x := by linarith [inner.thr_large, hq]
    have h4 : 4 * addInner x < addOuter x := by
      have h45 : 4 * addInner x < 5 * addInner x := by nlinarith [hqpos]
      exact lt_of_lt_of_le h45 h5
    exact ⟨lt_of_lt_of_le hthreshold hq, h4, lt_of_le_of_lt hδ hamplitude,
      lt_of_le_of_lt hχ hamplitude, lt_of_le_of_lt hin hamplitude,
      lt_of_le_of_lt hη hparameter⟩
  have hsol : ∀ x ∈ inner.domain,
      EqOn (inner.solution x) (outer.solution x) (Icc (0 : ℝ) 1) := by
    intro x hx
    have hx_outer : x ∈ outer.domain := hinner_sub_outer hx
    have hspec := inner.solution_spec hx
    exact outer.actual_unique hx_outer (inner.solution x) hspec.1
      (fun t ht => (hspec.2 t ht).1) (fun t ht => by
        have hquarter : |inner.solution x t| ≤ S.stateRadius / 4 := (hspec.2 t ht).2
        have hdisk : S.stateRadius / 4 < S.stateRadius := by linarith [S.stateRadius_positive]
        exact lt_of_le_of_lt hquarter hdisk)
  have htransfer : EqOn inner.kernel.transfer outer.kernel.transfer inner.domain := by
    intro x hx
    rw [inner.kernel_transfer, outer.kernel_transfer]
    exact hsol x hx ⟨zero_le_one, le_rfl⟩
  have hjets : ∀ word : List (Fin (addDim S.slow.count S.ordinaryDimension)),
      EqOn (independentJet word inner.kernel.transfer)
        (independentJet word outer.kernel.transfer) inner.domain := by
    intro word x hx
    have h_eq : Filter.EventuallyEq (nhds x) inner.kernel.transfer outer.kernel.transfer :=
      Filter.eventuallyEq_of_mem (inner.domain_open.mem_nhds hx) htransfer
    exact (additiveJetEventuallyEq word h_eq).eq_of_nhds
  refine ⟨hinner_sub_outer, hclosure, hsol, htransfer, hjets, ?_⟩
  intro x hx t ht
  have hstate : |outer.solution x t| ≤ S.stateRadius / 4 := ((outer.solution_spec hx).2 t ht).2
  refine ⟨hstate, additiveSlowHalf outer hx ht, ?_⟩
  intro X z η hX hz hη
  have hhalf := additiveSlowHalf outer hx ht
  have hprofile : ‖complexify (slowProfiles S.slow (addInner x) (addOuter x)
      (addW S x t) (addAmp x))‖ < S.profileRadius / 2 := by
    rw [additiveNormComplexify]
    exact hhalf
  have hXlt : ‖X‖ < S.profileRadius := by
    set Y := complexify (slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x))
    have htri : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
      conv_lhs => rw [show X = (X - Y) + Y from (sub_add_cancel X Y).symm]
      exact norm_add_le (X - Y) Y
    linarith [hX, hprofile, htri, S.profileRadius_positive]
  have hzlt : ‖z‖ < S.stateRadius := by
    set s : ℂ := (outer.solution x t : ℂ)
    have hznorm : ‖s‖ ≤ S.stateRadius / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hstate
    have htri : ‖z‖ ≤ ‖z - s‖ + ‖s‖ := by
      conv_lhs => rw [show z = (z - s) + s from (sub_add_cancel z s).symm]
      exact norm_add_le (z - s) s
    linarith [hz, hznorm, htri, S.stateRadius_positive]
  have hηlt : ‖η - complexify S.parameterCenter‖ < S.parameterRadius := by
    change outer.thr < addInner x ∧ 4 * addInner x < addOuter x ∧ |addDelta x| < outer.amp ∧
        ‖addAmp x‖ < outer.amp ∧ |addInput x| < outer.amp ∧
        ‖addParam x - S.parameterCenter‖ < outer.pSlack at hx
    have hcenter : ‖complexify (addParam x) - complexify S.parameterCenter‖ < outer.pSlack := by
      rw [additiveNormComplexifySub]
      exact hx.2.2.2.2.2
    set c := complexify S.parameterCenter
    set p := complexify (addParam x)
    have htri : ‖η - c‖ ≤ ‖η - p‖ + ‖p - c‖ := by
      conv_lhs => rw [show η - c = (η - p) + (p - c) from (sub_add_sub_cancel η p c).symm]
      exact norm_add_le (η - p) (p - c)
    have hmid : (S.parameterRadius - outer.pSlack) / 2 + outer.pSlack < S.parameterRadius := by
      linarith [outer.pSlack_small]
    linarith [hη, hcenter, htri, hmid]
  exact S.larger_room X z η hXlt hzlt hηlt

end Hilbert16.TerminalModels.OuterDomains
