import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Barrier
import Hilbert16.BoxKernels.DampedMixed.Domain
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedUnique
import Hilbert16.TerminalAnnuli.MixedVariation
/-!
# Damped mixed passages in a fixed state tube

For admitted arguments the forcing of the damped mixed equation is bounded
by the length times the fast layers, and the damping `-W z` never increases
the state: by a barrier argument `|z(t)| ≤ |z(0)| + V` with the same
variation bound `V` as in the undamped case, uniformly in both clocks. A
clamped Lipschitz extension has a Picard solution which never meets the
clamps; it is unique in the state disk, and its transfer is analytic.
Source: 08-mixed.tex:3-65.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology NNReal

/-- The variation bound of a mixed spec at amplitude `amp`. -/
def mixedVariation (S : MixedSpec) (amp : ℝ) : ℝ :=
  (2 * S.field.bound / S.profileRadius) *
    ((S.left.fast.card + S.right.fast.card) * (2 * amp / S.fastLower))

section Bound

variable (S : MixedSpec) (amp inRad pSlack : ℝ)

/-- Barrier bound for damped mixed states: wherever the state is inside the
cap its velocity is `-W y` plus the mixed field at some state of the disk. -/
theorem damped_state_bound (hamp : 0 < amp) (hamp2 : amp < S.profileRadius / 2)
    (hpS : pSlack < S.parameterRadius) (x : MixedPoint S)
    (hx : x ∈ dampedMixedDomain S amp inRad pSlack)
    (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (cap κ : ℝ) (hκ : 0 < κ)
    (y y' : ℝ → ℝ)
    (hy : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Ico (0 : ℝ) b, |y t| < cap → ∃ w, |w - S.stateCenter| < S.stateRadius ∧
      y' t = -(mixedSlope S.left.count S.right.count S.ordinaryDimension x) * y t +
        mixedField S x t w)
    (hroom : |y 0| + mixedVariation S amp + κ ≤ cap) :
    ∀ t ∈ Icc (0 : ℝ) b, |y t| ≤ |y 0| + mixedVariation S amp := by
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  obtain ⟨hL, hrL, hrR, hfL, hfR, hE, hD, _, _⟩ :=
    undampedMixedDomain_facts S amp inRad pSlack m x hm
  have hW := dampedMixedDomain_slope S amp inRad pSlack x hx
  set Lx := mixedLength S.left.count S.right.count S.ordinaryDimension x with hLx
  set Wx := mixedSlope S.left.count S.right.count S.ordinaryDimension x with hWx
  set C := 2 * S.field.bound / S.profileRadius with hC
  have hC0 : 0 ≤ C := div_nonneg (by linarith [S.field.bound_positive]) S.profileRadius_positive.le
  have hlow := S.fastLower_positive
  have hposL : ∀ j ∈ S.left.fast, 0 < S.left.rate (Wx / Lx) j :=
    fun j hj => lt_trans (by linarith) (hfL j hj)
  have hposR : ∀ j ∈ S.right.fast, 0 < S.right.rate (Wx / Lx) j :=
    fun j hj => lt_trans (by linarith) (hfR j hj)
  set e := mixedLeft S.left.count S.right.count S.ordinaryDimension x
  set dd := mixedRight S.left.count S.right.count S.ordinaryDimension x
  set Ψ : ℝ → ℝ := fun t => C * (fastPsiLeft S.left (Wx / Lx) Lx e t +
    fastPsiRight S.right (Wx / Lx) Lx dd t) with hΨ
  set Ψ' : ℝ → ℝ := fun t => C * (Lx * fastSum S.left (Wx / Lx) Lx e t +
    Lx * fastSum S.right (Wx / Lx) Lx dd (1 - t)) with hΨ'
  have hΨd : ∀ t, HasDerivAt Ψ (Ψ' t) t :=
    fun t => ((fastPsiLeft_hasDerivAt S.left _ Lx e (fun j hj => (hposL j hj).ne') t).add
      (fastPsiRight_hasDerivAt S.right _ Lx dd (fun j hj => (hposR j hj).ne') t)).const_mul C
  have hfs : ∀ (R : MixedRateList) (c L : ℝ) (v : Space R.count) (s : ℝ),
      0 ≤ fastSum R c L v s := fun R c L v s =>
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hΨ'0 : ∀ t, 0 ≤ Ψ' t := fun t =>
    mul_nonneg hC0 (add_nonneg (mul_nonneg hL.le (hfs _ _ _ _ _)) (mul_nonneg hL.le (hfs _ _ _ _ _)))
  have hmono : Monotone Ψ := monotone_of_deriv_nonneg
    (fun t => (hΨd t).differentiableAt) (fun t => by rw [(hΨd t).deriv]; exact hΨ'0 t)
  have hvar : ∀ t ∈ Icc (0 : ℝ) b, Ψ t - Ψ 0 ≤ mixedVariation S amp := by
    intro t ht
    have h := mixed_tube_variation S Lx Wx amp C b hb1 e dd hL hC0 hfL hfR hE hD Ψ Ψ'
      (fun t _ => hΨd t) (fun t _ => by rw [abs_of_nonneg (hΨ'0 t), hΨ', mul_add]) t ht
    exact (le_abs_self _).trans h
  -- the forcing is dominated by `Ψ'`
  have hforce : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, |w - S.stateCenter| < S.stateRadius →
      |mixedField S x t w| ≤ Ψ' t := by
    intro t ht w hw
    have h := mixedField_abs_le_fast S amp inRad pSlack m hamp hamp2 hpS x hm t
      ⟨ht.1, ht.2.trans hb1⟩ w hw
    simpa [hΨ', mul_add] using h
  set Bf : ℝ → ℝ := fun t => |y 0| + (Ψ t - Ψ 0) with hBf
  have hB : ∀ t, HasDerivAt Bf (Ψ' t) t := fun t => by
    have := ((hΨd t).sub_const (Ψ 0)).const_add (|y 0|)
    simpa [hBf] using this
  have hres := abs_le_of_barrier (y := y) (y' := y') (Bf := Bf) (Bf' := Ψ') (cap := cap) hb0 hκ hy hB
    (fun t ht => by
      have := hmono ht.1
      simp only [hBf]; linarith [abs_nonneg (y 0)])
    (fun t ht => by simp only [hBf]; linarith [hvar t ht])
    (by simp [hBf])
    (fun t ht hpos hlt => by
      have habs : |y t| < cap := by rw [abs_of_pos hpos]; exact hlt
      obtain ⟨w, hw, heq⟩ := hy' t ht habs
      have hf := hforce t (Ico_subset_Icc_self ht) w hw
      rw [heq]
      have : -Wx * y t ≤ 0 := by nlinarith
      linarith [le_abs_self (mixedField S x t w)])
    (fun t ht hneg hgt => by
      have habs : |y t| < cap := by rw [abs_of_neg hneg]; linarith
      obtain ⟨w, hw, heq⟩ := hy' t ht habs
      have hf := hforce t (Ico_subset_Icc_self ht) w hw
      rw [heq]
      have : 0 ≤ -Wx * y t := by nlinarith
      linarith [neg_abs_le (mixedField S x t w)])
  intro t ht
  have h := hres t ht
  simp only [hBf] at h
  linarith [hvar t ht]

end Bound

end Hilbert16.BoxKernels
