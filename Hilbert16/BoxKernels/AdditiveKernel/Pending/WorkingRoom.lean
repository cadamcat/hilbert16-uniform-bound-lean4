import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Endpoint
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Kernel
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Pending.OuterEndSpec
import Hilbert16.BoxKernels.AdditiveKernel.Room
set_option autoImplicit false
noncomputable section
namespace Hilbert16.BoxKernels
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli Set

private theorem workingRoom_addExp_abs_le (L : SlowProfileList) (j : Fin L.count) :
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

private theorem workingRoom_four_thirds_le_exp_one : (4 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  norm_num at h ⊢
  linarith

private theorem workingRoom_slowFactor_le (L : SlowProfileList) (j : Fin L.count)
    {q Q w : ℝ} (hq : 0 < q) (hQ : 0 < Q) (hwq : q ≤ w)
    (hwQ : w / Q ≤ 4 / 3) :
    Real.rpow (if L.exponent j < 0 then w / q else w / Q) (L.exponent j : ℝ) ≤
      Real.exp (addExpSum L) := by
  have hE : 0 ≤ addExpSum L := addExpSum_nonneg L
  by_cases hj : L.exponent j < 0
  · have hbase : 1 ≤ w / q := by
      rw [le_div_iff₀ hq]
      nlinarith
    have hjR : (L.exponent j : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt hj)
    rw [if_pos hj]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hbase hjR).trans
      (Real.one_le_exp hE)
  · have he : 0 ≤ (L.exponent j : ℝ) := by exact_mod_cast (le_of_not_gt hj)
    have hwpos : 0 < w := lt_of_lt_of_le hq hwq
    have hbase : 0 ≤ w / Q := div_nonneg hwpos.le hQ.le
    rw [if_neg hj]
    calc
      Real.rpow (w / Q) (L.exponent j : ℝ) ≤ Real.rpow (4 / 3) (L.exponent j : ℝ) :=
        Real.rpow_le_rpow hbase hwQ he
      _ ≤ Real.rpow (Real.exp 1) (L.exponent j : ℝ) :=
        Real.rpow_le_rpow (by norm_num) workingRoom_four_thirds_le_exp_one he
      _ = Real.exp (L.exponent j : ℝ) := Real.exp_one_rpow _
      _ ≤ Real.exp (addExpSum L) := Real.exp_le_exp.mpr
        ((le_abs_self _).trans (workingRoom_addExp_abs_le L j))

private theorem workingRoom_slowProfiles_norm_le (L : SlowProfileList) {q Q w : ℝ}
    (hq : 0 < q) (hQ : 0 < Q) (hwq : q ≤ w) (hwQ : w / Q ≤ 4 / 3)
    (χ : Space L.count) :
    ‖slowProfiles L q Q w χ‖ ≤ ‖χ‖ * Real.exp (addExpSum L) := by
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (norm_nonneg χ) (Real.exp_nonneg _))).mpr
  intro j
  have hfactor := workingRoom_slowFactor_le L j hq hQ hwq hwQ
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

private theorem workingRoom_amp_exp_le {S : AdditiveASpec} (M : AddRoom S) :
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

/-- The original independent room has fixed strict profile and state bounds
inside the analytic field box, before any sequence is selected.
Source: 10-terminal.tex:973–1005; 06-additive.tex:129–170. -/
theorem AddRoom.workingRoom_bounds {S : AdditiveASpec} (M : AddRoom S) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ 0 < r ∧ r < S.stateRadius ∧
      ∀ x ∈ M.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖slowProfiles S.slow (addInner x) (addOuter x)
          (addInner x + t * (addEnd S x - addInner x)) (addAmp x)‖ ≤ ρ ∧
          |M.solution x t| ≤ r := by
  have hRp : 0 < S.profileRadius := S.profileRadius_positive
  have hRs : 0 < S.stateRadius := S.stateRadius_positive
  refine ⟨S.profileRadius / 2, S.stateRadius / 2,
    by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro x hx t ht
  have htriple := M.domain_triple hx
  change 0 < addInner x ∧ addInner x < addOuter x ∧ |addDelta x| < 1 / 4 at htriple
  obtain ⟨hq, hqQ, hδ⟩ := htriple
  have hQpos : 0 < addOuter x := lt_trans hq hqQ
  have hspec := outerEnd_spec hq hqQ hδ
  have hpq : addInner x < addEnd S x := by
    simpa [addEnd] using hspec.1
  have hp4 : 3 * addEnd S x ≤ 4 * addOuter x := by
    simpa [addEnd] using hspec.2.2.1
  set w : ℝ := addInner x + t * (addEnd S x - addInner x)
  have hwq : addInner x ≤ w := by
    dsimp [w]
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hpq.le)]
  have hwp : w ≤ addEnd S x := by
    dsimp [w]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hpq.le)]
  have hwRatio : w / addOuter x ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hQpos (by norm_num)]
    nlinarith [hwp, hp4]
  have hamp : ‖addAmp x‖ < M.amp := hx.2.2.2.1
  have hprof :
      ‖slowProfiles S.slow (addInner x) (addOuter x) w (addAmp x)‖ ≤ S.profileRadius / 2 := by
    calc
      ‖slowProfiles S.slow (addInner x) (addOuter x) w (addAmp x)‖ ≤
          ‖addAmp x‖ * Real.exp (addExpSum S.slow) :=
        workingRoom_slowProfiles_norm_le S.slow hq hQpos hwq hwRatio (addAmp x)
      _ ≤ M.amp * Real.exp (addExpSum S.slow) :=
        mul_le_mul_of_nonneg_right hamp.le (Real.exp_nonneg _)
      _ ≤ min (min 1 S.profileRadius) S.stateRadius / 16 := workingRoom_amp_exp_le M
      _ ≤ S.profileRadius / 16 := by
        apply div_le_div_of_nonneg_right ?_ (by norm_num)
        exact (min_le_left _ _).trans (min_le_right _ _)
      _ ≤ S.profileRadius / 2 := by linarith
  have hsol : |M.solution x t| ≤ S.stateRadius / 2 := by
    have hs := ((M.solution_spec hx).2 t ht).2
    linarith
  exact ⟨hprof, hsol⟩

end Hilbert16.BoxKernels
