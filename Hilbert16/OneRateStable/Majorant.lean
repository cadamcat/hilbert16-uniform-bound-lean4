import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateStable.Analytic
import Hilbert16.OneRateStable.Arrays
import Hilbert16.OneRateStable.Composition
import Hilbert16.OneRateStable.Pending.NagumoDeriv
import Hilbert16.OneRateStable.Recursion
/-!
# Weighted majorants of the stable coefficients

The coefficient of slow order `j` is weighted by the `j`-th power of its room
to the boundary of the time slack (Nagumo's weight). The weighted suprema
satisfy a recursion: the slow derivative costs `3 (j + 2)`, the inverse of
the fiber diagonal `m - 1` costs at most `2`, and the forcing enters through
Cauchy's estimate. Summing the fiber degree against a fixed fiber radius
gives a scalar recursion.
Source: `07-regular.tex:305–332`.
-/

noncomputable section

namespace Hilbert16.OneRateStable

open Set Finset Metric
open scoped ENNReal
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The closed slow interval in the complex plane. -/
def slowSegment : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc (0 : ℝ) 1

theorem slowSegment_nonempty : slowSegment.Nonempty :=
  ⟨((0 : ℝ) : ℂ), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- Nagumo's room: distance to the boundary of the time slack. -/
def slowRoom (S : StableSpec) (x : StableSlowPoint S) : ℝ :=
  S.timeSlack - infDist x.1 slowSegment

theorem slowRoom_le (S : StableSpec) (x : StableSlowPoint S) : slowRoom S x ≤ S.timeSlack := by
  unfold slowRoom
  linarith [infDist_nonneg (x := x.1) (s := slowSegment)]

theorem infDist_slowSegment_lt {s : ℂ} {r : ℝ} (h : ∃ t ∈ Icc (0 : ℝ) 1, ‖s - (t : ℂ)‖ < r) :
    infDist s slowSegment < r := by
  obtain ⟨t, ht, hst⟩ := h
  exact lt_of_le_of_lt (infDist_le_dist_of_mem ⟨t, ht, rfl⟩) (by rwa [dist_eq_norm])

theorem exists_of_infDist_slowSegment_lt {s : ℂ} {r : ℝ} (h : infDist s slowSegment < r) :
    ∃ t ∈ Icc (0 : ℝ) 1, ‖s - (t : ℂ)‖ < r := by
  obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := (infDist_lt_iff slowSegment_nonempty).mp h
  exact ⟨t, ht, by rwa [dist_eq_norm] at hy⟩

theorem slowRoom_pos (S : StableSpec) {x : StableSlowPoint S} (hx : x ∈ fieldRoom S) :
    0 < slowRoom S x := by
  unfold slowRoom
  linarith [infDist_slowSegment_lt hx.1]

/-- On the box of a quarter of the time slack the room is at least three quarters
of the slack. -/
theorem slowRoom_ge (S : StableSpec) {pr : ℝ} {x : StableSlowPoint S}
    (hx : x ∈ stableSlowBox S (S.timeSlack / 4) pr) : 3 * S.timeSlack / 4 ≤ slowRoom S x := by
  unfold slowRoom
  linarith [infDist_slowSegment_lt hx.1]

/-- A time slice of the field room. -/
def timeSlice (S : StableSpec) (η : ComplexSpace S.ordinaryDimension) : Set ℂ :=
  {s | (s, η) ∈ fieldRoom S}

theorem timeSlice_ball (S : StableSpec) (η : ComplexSpace S.ordinaryDimension) :
    ∀ z ∈ timeSlice S η, ball z (slowRoom S (z, η)) ⊆ timeSlice S η := by
  intro z hz w hw
  refine ⟨exists_of_infDist_slowSegment_lt ?_, hz.2⟩
  have h1 := infDist_le_infDist_add_dist (s := slowSegment) (x := w) (y := z)
  rw [mem_ball] at hw
  unfold slowRoom at hw
  linarith

theorem timeSlice_lip (S : StableSpec) (η : ComplexSpace S.ordinaryDimension) :
    ∀ z ∈ timeSlice S η, ∀ w ∈ timeSlice S η,
      slowRoom S (z, η) - ‖w - z‖ ≤ slowRoom S (w, η) := by
  intro z _ w _
  have h1 := infDist_le_infDist_add_dist (s := slowSegment) (x := w) (y := z)
  rw [dist_eq_norm] at h1
  unfold slowRoom
  linarith

/-- The weighted supremum of a stable coefficient. -/
def coeffMajorant (S : StableSpec) (j m : ℕ) : ℝ≥0∞ :=
  ⨆ x ∈ fieldRoom S, ENNReal.ofReal (‖stableTransform S j m x‖ * slowRoom S x ^ j)

/-- The weighted supremum of a slope coefficient. -/
def slopeMajorant (S : StableSpec) (r : ℕ) : ℝ≥0∞ :=
  ⨆ x ∈ fieldRoom S, ENNReal.ofReal (‖stableSlope S r x‖ * slowRoom S x ^ r)

theorem le_coeffMajorant (S : StableSpec) {x : StableSlowPoint S} (hx : x ∈ fieldRoom S)
    (j m : ℕ) :
    ENNReal.ofReal (‖stableTransform S j m x‖ * slowRoom S x ^ j) ≤ coeffMajorant S j m :=
  le_iSup₂ (f := fun x (_ : x ∈ fieldRoom S) =>
    ENNReal.ofReal (‖stableTransform S j m x‖ * slowRoom S x ^ j)) x hx

theorem le_slopeMajorant (S : StableSpec) {x : StableSlowPoint S} (hx : x ∈ fieldRoom S)
    (r : ℕ) : ENNReal.ofReal (‖stableSlope S r x‖ * slowRoom S x ^ r) ≤ slopeMajorant S r :=
  le_iSup₂ (f := fun x (_ : x ∈ fieldRoom S) =>
    ENNReal.ofReal (‖stableSlope S r x‖ * slowRoom S x ^ r)) x hx

theorem coeffMajorant_zero_le (S : StableSpec) (m : ℕ) :
    coeffMajorant S 0 m ≤ if m = 1 then 1 else 0 := by
  refine iSup₂_le fun x _ => ?_
  rw [stableTransform_zero]
  split_ifs <;> simp

theorem coeffMajorant_succ_one (S : StableSpec) (j : ℕ) : coeffMajorant S (j + 1) 1 = 0 := by
  refine le_antisymm (iSup₂_le fun x _ => ?_) bot_le
  rw [stableTransform_linear]
  simp

/-- Nagumo's estimate for the slow derivative of a coefficient. -/
theorem ofReal_norm_deriv_le (S : StableSpec) (j m : ℕ) {x : StableSlowPoint S}
    (hx : x ∈ fieldRoom S) :
    ENNReal.ofReal (‖deriv (fun s => stableTransform S j m (s, x.2)) x.1‖ *
      slowRoom S x ^ (j + 1)) ≤ ENNReal.ofReal (3 * (j + 2)) * coeffMajorant S j m := by
  by_cases htop : coeffMajorant S j m = ⊤
  · rw [htop, ENNReal.mul_top (by positivity)]
    exact le_top
  · have hA : ∀ w ∈ timeSlice S x.2, ‖(fun s => stableTransform S j m (s, x.2)) w‖ *
        slowRoom S (w, x.2) ^ j ≤ (coeffMajorant S j m).toReal := fun w hw =>
      (ENNReal.ofReal_le_iff_le_toReal htop).mp (le_coeffMajorant S hw j m)
    have hdiff : DifferentiableOn ℂ (fun s => stableTransform S j m (s, x.2))
        (timeSlice S x.2) := by
      intro s hs
      exact ((analyticOnNhd_stableTransform S j m (s, x.2) hs).comp
        (f := fun s : ℂ => (s, x.2)) (analyticAt_id.prod analyticAt_const)).differentiableAt
          |>.differentiableWithinAt
    have h := norm_deriv_mul_room_pow_le hdiff (δ := fun s => slowRoom S (s, x.2))
      (fun z hz => slowRoom_pos S hz) (timeSlice_ball S x.2) (timeSlice_lip S x.2) hA x.1 hx
    calc _ ≤ ENNReal.ofReal (3 * ((j : ℝ) + 2) * (coeffMajorant S j m).toReal) :=
          ENNReal.ofReal_le_ofReal h
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal htop]

/-- The inverse of the fiber diagonal `m - 1` costs at most `2`. -/
theorem norm_div_cast_sub_one_le {m : ℕ} (hm : m ≠ 1) (A B C : ℂ) :
    ‖(A + (m : ℂ) * B - C) / ((m : ℂ) - 1)‖ ≤ ‖A‖ + 2 * ‖B‖ + ‖C‖ := by
  have hnorm : ‖(m : ℂ) - 1‖ = |(m : ℝ) - 1| := by
    rw [show (m : ℂ) - 1 = (((m : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_real _
  have hge : 1 ≤ ‖(m : ℂ) - 1‖ ∧ (m : ℝ) ≤ 2 * ‖(m : ℂ) - 1‖ := by
    rw [hnorm]
    rcases Nat.lt_or_ge m 1 with h | h
    · obtain rfl : m = 0 := by omega
      norm_num
    · have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      rw [abs_of_nonneg (by linarith)]
      constructor <;> linarith
  rw [norm_div, div_le_iff₀ (by linarith [hge.1])]
  have h1 : ‖A + (m : ℂ) * B - C‖ ≤ ‖A‖ + m * ‖B‖ + ‖C‖ := by
    calc _ ≤ ‖A + (m : ℂ) * B‖ + ‖C‖ := norm_sub_le _ _
      _ ≤ ‖A‖ + ‖(m : ℂ) * B‖ + ‖C‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_natCast]
  nlinarith [norm_nonneg A, norm_nonneg B, norm_nonneg C, hge.1, hge.2]

/-- The slope majorant through the coefficient majorants. -/
theorem slopeMajorant_le (S : StableSpec) (r : ℕ) :
    slopeMajorant S r ≤ ∑ k ∈ range (r + 1),
      ENNReal.ofReal ((k + 1) * S.field.bound / (S.stateRadius / 2) ^ (k + 1)) *
        pow2 (coeffMajorant S) k r 0 := by
  refine iSup₂_le fun x hx => ?_
  have hw0 : 0 ≤ slowRoom S x := (slowRoom_pos S hx).le
  show ENNReal.ofReal (‖stableComposition S (stableTransform S) 1 r 0 x‖ *
    slowRoom S x ^ r) ≤ _
  rw [stableComposition_eq, show r + 0 + 1 = r + 1 by omega]
  have hreal : ‖∑ k ∈ range (r + 1), fieldCoeff S 1 k x *
      pow2 (pointArray (stableTransform S) x) k r 0‖ * slowRoom S x ^ r ≤
      ∑ k ∈ range (r + 1), ((k + 1) * S.field.bound / (S.stateRadius / 2) ^ (k + 1)) *
        (‖pow2 (pointArray (stableTransform S) x) k r 0‖ * slowRoom S x ^ r) := by
    calc _ ≤ (∑ k ∈ range (r + 1), ‖fieldCoeff S 1 k x‖ *
          ‖pow2 (pointArray (stableTransform S) x) k r 0‖) * slowRoom S x ^ r := by
          gcongr
          exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_mul _ _).le)
      _ ≤ (∑ k ∈ range (r + 1), ((k + 1) * S.field.bound / (S.stateRadius / 2) ^ (k + 1)) *
          ‖pow2 (pointArray (stableTransform S) x) k r 0‖) * slowRoom S x ^ r := by
          gcongr with k _
          exact norm_fieldCoeff_one_le S hx k
      _ = _ := by
          rw [sum_mul]
          exact sum_congr rfl fun _ _ => by ring
  have hbound : ∀ k : ℕ, 0 ≤ ((k : ℝ) + 1) * S.field.bound / (S.stateRadius / 2) ^ (k + 1) :=
    fun k => div_nonneg (mul_nonneg (by positivity) S.field.bound_positive.le)
      (pow_nonneg (by linarith [S.stateRadius_positive]) _)
  calc _ ≤ ENNReal.ofReal (∑ k ∈ range (r + 1), ((k + 1) * S.field.bound /
        (S.stateRadius / 2) ^ (k + 1)) * (‖pow2 (pointArray (stableTransform S) x) k r 0‖ *
          slowRoom S x ^ r)) := ENNReal.ofReal_le_ofReal hreal
    _ = ∑ k ∈ range (r + 1), ENNReal.ofReal ((k + 1) * S.field.bound /
        (S.stateRadius / 2) ^ (k + 1)) * ENNReal.ofReal
          (‖pow2 (pointArray (stableTransform S) x) k r 0‖ * slowRoom S x ^ r) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hbound k) (by positivity))]
        exact sum_congr rfl fun k _ => ENNReal.ofReal_mul (hbound k)
    _ ≤ _ := by
        gcongr with k _
        exact ofReal_norm_pow2_le hw0 (fun a p => le_coeffMajorant S hx a p) k r 0

/-- One step of the coefficient majorant recursion, off the linear fiber degree. -/
theorem coeffMajorant_succ_le (S : StableSpec) (j : ℕ) {m : ℕ} (hm : m ≠ 1) :
    coeffMajorant S (j + 1) m ≤ ENNReal.ofReal (3 * (j + 2)) * coeffMajorant S j m +
      2 * ENNReal.ofReal S.timeSlack * ∑ r ∈ range (j + 1),
        slopeMajorant S r * coeffMajorant S (j - r) m +
      ENNReal.ofReal S.timeSlack * ∑ r ∈ range (j + m + 1),
        ENNReal.ofReal (S.field.bound / (S.stateRadius / 2) ^ r) *
          pow2 (coeffMajorant S) r j m := by
  refine iSup₂_le fun x hx => ?_
  have hw0 : 0 ≤ slowRoom S x := (slowRoom_pos S hx).le
  have hwD : slowRoom S x ≤ S.timeSlack := slowRoom_le S x
  rw [stableTransform_succ_of_ne j hm x]
  set w := slowRoom S x with hw
  set A := deriv (fun s => stableTransform S j m (s, x.2)) x.1 with hA
  set B := ∑ r ∈ range (j + 1), stableSlope S r x * stableTransform S (j - r) m x with hB
  set C := stableComposition S (stableTransform S) 0 j m x with hC
  have hreal : ‖(A + (m : ℂ) * B - C) / ((m : ℂ) - 1)‖ * w ^ (j + 1) ≤
      ‖A‖ * w ^ (j + 1) + 2 * (‖B‖ * w ^ (j + 1)) + w * (‖C‖ * w ^ j) := by
    calc _ ≤ (‖A‖ + 2 * ‖B‖ + ‖C‖) * w ^ (j + 1) :=
          mul_le_mul_of_nonneg_right (norm_div_cast_sub_one_le hm A B C) (pow_nonneg hw0 _)
      _ = _ := by ring
  have hBb : ENNReal.ofReal (‖B‖ * w ^ (j + 1)) ≤ ENNReal.ofReal S.timeSlack *
      ∑ r ∈ range (j + 1), slopeMajorant S r * coeffMajorant S (j - r) m := by
    have hBr : ‖B‖ * w ^ (j + 1) ≤ ∑ r ∈ range (j + 1), w * ((‖stableSlope S r x‖ * w ^ r) *
        (‖stableTransform S (j - r) m x‖ * w ^ (j - r))) := by
      calc ‖B‖ * w ^ (j + 1) ≤ (∑ r ∈ range (j + 1), ‖stableSlope S r x‖ *
            ‖stableTransform S (j - r) m x‖) * w ^ (j + 1) := by
            gcongr
            exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_mul _ _).le)
        _ = _ := by
            rw [sum_mul]
            refine sum_congr rfl fun r hr => ?_
            have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
            have hpow : w ^ (j + 1) = w * (w ^ r * w ^ (j - r)) := by
              rw [← pow_add, Nat.add_sub_cancel' hrj, pow_succ]
              ring
            rw [hpow]
            ring
    calc _ ≤ ENNReal.ofReal (∑ r ∈ range (j + 1), w * ((‖stableSlope S r x‖ * w ^ r) *
          (‖stableTransform S (j - r) m x‖ * w ^ (j - r)))) := ENNReal.ofReal_le_ofReal hBr
      _ = ∑ r ∈ range (j + 1), ENNReal.ofReal w * (ENNReal.ofReal (‖stableSlope S r x‖ * w ^ r) *
          ENNReal.ofReal (‖stableTransform S (j - r) m x‖ * w ^ (j - r))) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => by positivity)]
          refine sum_congr rfl fun r _ => ?_
          rw [ENNReal.ofReal_mul hw0, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ∑ r ∈ range (j + 1), ENNReal.ofReal S.timeSlack *
          (slopeMajorant S r * coeffMajorant S (j - r) m) := by
          gcongr with r _
          · exact le_slopeMajorant S hx r
          · exact le_coeffMajorant S hx (j - r) m
      _ = _ := by rw [mul_sum]
  have hCb : ENNReal.ofReal (‖C‖ * w ^ j) ≤ ∑ r ∈ range (j + m + 1),
      ENNReal.ofReal (S.field.bound / (S.stateRadius / 2) ^ r) *
        pow2 (coeffMajorant S) r j m := by
    have hbound : ∀ r : ℕ, 0 ≤ S.field.bound / (S.stateRadius / 2) ^ r :=
      fun r => div_nonneg S.field.bound_positive.le
        (pow_nonneg (by linarith [S.stateRadius_positive]) _)
    rw [hC, stableComposition_eq]
    have hCr : ‖∑ r ∈ range (j + m + 1), fieldCoeff S 0 r x *
        pow2 (pointArray (stableTransform S) x) r j m‖ * w ^ j ≤
        ∑ r ∈ range (j + m + 1), (S.field.bound / (S.stateRadius / 2) ^ r) *
          (‖pow2 (pointArray (stableTransform S) x) r j m‖ * w ^ j) := by
      calc _ ≤ (∑ r ∈ range (j + m + 1), ‖fieldCoeff S 0 r x‖ *
            ‖pow2 (pointArray (stableTransform S) x) r j m‖) * w ^ j := by
            gcongr
            exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_mul _ _).le)
        _ ≤ (∑ r ∈ range (j + m + 1), (S.field.bound / (S.stateRadius / 2) ^ r) *
            ‖pow2 (pointArray (stableTransform S) x) r j m‖) * w ^ j := by
            gcongr with r _
            exact norm_fieldCoeff_zero_le S hx r
        _ = _ := by
            rw [sum_mul]
            exact sum_congr rfl fun _ _ => by ring
    calc _ ≤ ENNReal.ofReal (∑ r ∈ range (j + m + 1), (S.field.bound /
          (S.stateRadius / 2) ^ r) * (‖pow2 (pointArray (stableTransform S) x) r j m‖ *
            w ^ j)) := ENNReal.ofReal_le_ofReal hCr
      _ = ∑ r ∈ range (j + m + 1), ENNReal.ofReal (S.field.bound / (S.stateRadius / 2) ^ r) *
          ENNReal.ofReal (‖pow2 (pointArray (stableTransform S) x) r j m‖ * w ^ j) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (hbound r) (by positivity))]
          exact sum_congr rfl fun r _ => ENNReal.ofReal_mul (hbound r)
      _ ≤ _ := by
          gcongr with r _
          exact ofReal_norm_pow2_le hw0 (fun a p => le_coeffMajorant S hx a p) r j m
  have hAb := ofReal_norm_deriv_le S j m hx
  calc ENNReal.ofReal (‖(A + (m : ℂ) * B - C) / ((m : ℂ) - 1)‖ * w ^ (j + 1))
      ≤ ENNReal.ofReal (‖A‖ * w ^ (j + 1) + 2 * (‖B‖ * w ^ (j + 1)) + w * (‖C‖ * w ^ j)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (‖A‖ * w ^ (j + 1)) + 2 * ENNReal.ofReal (‖B‖ * w ^ (j + 1)) +
        ENNReal.ofReal w * ENNReal.ofReal (‖C‖ * w ^ j) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul hw0,
          ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (3 * (j + 2)) * coeffMajorant S j m +
        2 * (ENNReal.ofReal S.timeSlack * ∑ r ∈ range (j + 1),
          slopeMajorant S r * coeffMajorant S (j - r) m) +
        ENNReal.ofReal S.timeSlack * ∑ r ∈ range (j + m + 1),
          ENNReal.ofReal (S.field.bound / (S.stateRadius / 2) ^ r) *
            pow2 (coeffMajorant S) r j m := by
        gcongr
    _ = _ := by ring

end Hilbert16.OneRateStable
