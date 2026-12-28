import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.PrimitiveModels
/-! # Kernel constants of the fast indices: bounded on the pure sides, small on far tails -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Every generator weight is a positive integer, so a side degree is at most its charge and each
exponent on that side is at most the charge. -/

private lemma leftCharge_parts (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    additiveLeftCharge S μ = ∑ i, S.left.weight i * residualLeftPart μ i := by
  unfold additiveLeftCharge residualLeftPart
  rfl

private lemma rightCharge_parts (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    additiveRightCharge S μ = ∑ j, S.right.weight j * residualRightPart μ j := by
  unfold additiveRightCharge residualRightPart
  rfl

private lemma exponent_le_leftCharge (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (i : Fin S.left.count) : residualLeftPart μ i ≤ additiveLeftCharge S μ := by
  rw [leftCharge_parts]
  have hw : 1 ≤ S.left.weight i := Nat.succ_le_of_lt (S.left.positive i)
  calc
    residualLeftPart μ i = 1 * residualLeftPart μ i := (one_mul _).symm
    _ ≤ S.left.weight i * residualLeftPart μ i := Nat.mul_le_mul_right _ hw
    _ ≤ ∑ k, S.left.weight k * residualLeftPart μ k :=
      Finset.single_le_sum (f := fun k => S.left.weight k * residualLeftPart μ k)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma exponent_le_rightCharge (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (j : Fin S.right.count) : residualRightPart μ j ≤ additiveRightCharge S μ := by
  rw [rightCharge_parts]
  have hw : 1 ≤ S.right.weight j := Nat.succ_le_of_lt (S.right.positive j)
  calc
    residualRightPart μ j = 1 * residualRightPart μ j := (one_mul _).symm
    _ ≤ S.right.weight j * residualRightPart μ j := Nat.mul_le_mul_right _ hw
    _ ≤ ∑ k, S.right.weight k * residualRightPart μ k :=
      Finset.single_le_sum (f := fun k => S.right.weight k * residualRightPart μ k)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ j)

private lemma leftDegree_le_charge (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    ∑ i, residualLeftPart μ i ≤ additiveLeftCharge S μ := by
  rw [leftCharge_parts]
  refine Finset.sum_le_sum ?_
  intro i _
  have hw : 1 ≤ S.left.weight i := Nat.succ_le_of_lt (S.left.positive i)
  simpa [one_mul] using Nat.mul_le_mul_right (residualLeftPart μ i) hw

private lemma rightDegree_le_charge (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    ∑ j, residualRightPart μ j ≤ additiveRightCharge S μ := by
  rw [rightCharge_parts]
  refine Finset.sum_le_sum ?_
  intro j _
  have hw : 1 ≤ S.right.weight j := Nat.succ_le_of_lt (S.right.positive j)
  simpa [one_mul] using Nat.mul_le_mul_right (residualRightPart μ j) hw

private lemma leftCharge_append (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) :
    additiveLeftCharge S (Fin.append m (0 : Fin S.right.count → ℕ)) =
      ∑ i, S.left.weight i * m i := by
  unfold additiveLeftCharge
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Fin.append_left]

private lemma rightCharge_append (S : AdditiveBSpec) (n : Fin S.right.count → ℕ) :
    additiveRightCharge S (Fin.append (0 : Fin S.left.count → ℕ) n) =
      ∑ j, S.right.weight j * n j := by
  unfold additiveRightCharge
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Fin.append_right]

private lemma leftCharge_mono (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (m : Fin S.left.count → ℕ) (hm : residualLeftPart μ ≤ m) :
    additiveLeftCharge S μ ≤
      additiveLeftCharge S (Fin.append m (0 : Fin S.right.count → ℕ)) := by
  rw [leftCharge_parts, leftCharge_append]
  refine Finset.sum_le_sum ?_
  intro i _
  exact Nat.mul_le_mul_left _ (hm i)

private lemma rightCharge_mono (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (n : Fin S.right.count → ℕ) (hn : residualRightPart μ ≤ n) :
    additiveRightCharge S μ ≤
      additiveRightCharge S (Fin.append (0 : Fin S.left.count → ℕ) n) := by
  rw [rightCharge_parts, rightCharge_append]
  refine Finset.sum_le_sum ?_
  intro j _
  exact Nat.mul_le_mul_left _ (hn j)

private lemma leftCharge_of_part_zero (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (h : residualLeftPart μ = 0) : additiveLeftCharge S μ = 0 := by
  rw [leftCharge_parts, h]
  simp

private lemma rightCharge_of_part_zero (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (h : residualRightPart μ = 0) : additiveRightCharge S μ = 0 := by
  rw [rightCharge_parts, h]
  simp

private lemma imbalance_real (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    (additiveImbalance S μ : ℝ) =
      (additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ) := by
  unfold additiveImbalance
  push_cast
  rfl

private lemma abs_imbalance_right (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (h : additiveLeftCharge S μ ≤ additiveRightCharge S μ) :
    |(additiveImbalance S μ : ℝ)| =
      (additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ) := by
  rw [imbalance_real, abs_of_nonneg]
  exact sub_nonneg.mpr (Nat.cast_le.mpr h)

private lemma abs_imbalance_left (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (h : additiveRightCharge S μ ≤ additiveLeftCharge S μ) :
    |(additiveImbalance S μ : ℝ)| =
      (additiveLeftCharge S μ : ℝ) - (additiveRightCharge S μ : ℝ) := by
  rw [imbalance_real]
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  ring

private lemma kernel_rate_bounds (a b : ℕ) :
    2 * max ((b : ℝ) - (a : ℝ)) 0 ≤ 2 * (b : ℝ) ∧
      2 * max (-((b : ℝ) - (a : ℝ))) 0 ≤ 2 * (a : ℝ) := by
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    by_cases hba : (a : ℝ) ≤ (b : ℝ)
    · rw [max_eq_left (sub_nonneg.mpr hba)]
      exact sub_le_self _ (Nat.cast_nonneg a)
    · rw [max_eq_right (sub_nonpos.mpr (le_of_lt (not_le.mp hba)))]
      exact Nat.cast_nonneg _
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    by_cases hba : (a : ℝ) ≤ (b : ℝ)
    · rw [max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr hba))]
      exact Nat.cast_nonneg _
    · have hlt : (b : ℝ) < (a : ℝ) := not_le.mp hba
      rw [max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr hlt.le)), neg_sub]
      exact sub_le_self _ (Nat.cast_nonneg b)

private lemma rates_of_charges (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    2 * max (additiveImbalance S μ : ℝ) 0 ≤ 2 * (additiveRightCharge S μ : ℝ) ∧
      2 * max (-(additiveImbalance S μ : ℝ)) 0 ≤ 2 * (additiveLeftCharge S μ : ℝ) := by
  rw [imbalance_real]
  exact kernel_rate_bounds (additiveLeftCharge S μ) (additiveRightCharge S μ)

private lemma abs_term (β : ℚ) (m : ℕ) :
    |(β * (m : ℚ) : ℝ)| = |(β : ℝ)| * (m : ℝ) := by
  have hcast : (β * (m : ℚ) : ℝ) = (β : ℝ) * (m : ℝ) := by
    push_cast
    rfl
  have hm : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
  rw [hcast, abs_mul, hm]

private lemma abs_weighted_sum_le {n : ℕ} (β : Fin n → ℚ) (m : Fin n → ℕ) (A : ℕ)
    (hA : ∀ i, m i ≤ A) :
    |((∑ i, β i * (m i : ℚ)) : ℝ)| ≤ (∑ i, |(β i : ℝ)|) * (A : ℝ) := by
  calc
    |∑ i, (β i * (m i : ℚ) : ℝ)| ≤ ∑ i, |(β i * (m i : ℚ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |(β i : ℝ)| * (m i : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact abs_term (β i) (m i)
    _ ≤ ∑ i, |(β i : ℝ)| * (A : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hA i)) (abs_nonneg _)
    _ = (∑ i, |(β i : ℝ)|) * (A : ℝ) := by
      rw [Finset.sum_mul]

private lemma abs_fastPower_le (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    |(additiveFastPower S μ : ℝ)| ≤
      (∑ i, |(S.leftPower i : ℝ)|) * (additiveLeftCharge S μ : ℝ) +
        (∑ j, |(S.rightPower j : ℝ)|) * (additiveRightCharge S μ : ℝ) := by
  have hL := abs_weighted_sum_le S.leftPower (residualLeftPart μ) (additiveLeftCharge S μ)
    (fun i => exponent_le_leftCharge S μ i)
  have hR := abs_weighted_sum_le S.rightPower (residualRightPart μ) (additiveRightCharge S μ)
    (fun j => exponent_le_rightCharge S μ j)
  have hsplit : (additiveFastPower S μ : ℝ) =
      ((∑ i, S.leftPower i * (residualLeftPart μ i : ℚ)) : ℝ) +
        ((∑ j, S.rightPower j * (residualRightPart μ j : ℚ)) : ℝ) := by
    rw [additiveFastPower, Rat.cast_add]
    congr 1
    · have hmap := map_sum (Rat.castHom ℝ)
        (fun i => S.leftPower i * (μ (Fin.castAdd S.right.count i) : ℚ)) Finset.univ
      simp only [Rat.coe_castHom] at hmap
      rw [hmap]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Rat.cast_mul, residualLeftPart]
    · have hmap := map_sum (Rat.castHom ℝ)
        (fun j => S.rightPower j * (μ (Fin.natAdd S.left.count j) : ℚ)) Finset.univ
      simp only [Rat.coe_castHom] at hmap
      rw [hmap]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Rat.cast_mul, residualRightPart]
  calc
    |(additiveFastPower S μ : ℝ)| =
        |(((∑ i, S.leftPower i * (residualLeftPart μ i : ℚ)) : ℝ) +
          ((∑ j, S.rightPower j * (residualRightPart μ j : ℚ)) : ℝ))| := by rw [hsplit]
    _ ≤ |((∑ i, S.leftPower i * (residualLeftPart μ i : ℚ)) : ℝ)| +
          |((∑ j, S.rightPower j * (residualRightPart μ j : ℚ)) : ℝ)| := abs_add_le _ _
    _ ≤ (∑ i, |(S.leftPower i : ℝ)|) * (additiveLeftCharge S μ : ℝ) +
          (∑ j, |(S.rightPower j : ℝ)|) * (additiveRightCharge S μ : ℝ) := add_le_add hL hR

private lemma powerRatio_eq (S : AdditiveBSpec) :
    residualPowerRatio (additiveBRoomData S) =
      2 * ((∑ i, |(S.leftPower i : ℝ)|) + ∑ j, |(S.rightPower j : ℝ)|) := by
  unfold residualPowerRatio additiveBRoomData
  rfl

private lemma cast_le_div_three (a b : ℕ) (h : 3 * a ≤ b) :
    (a : ℝ) ≤ (b : ℝ) / 3 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  exact_mod_cast (show a * 3 ≤ b by simpa [mul_comm] using h)

private lemma two_thirds_gap (a b : ℕ) (h : 3 * a ≤ b) :
    2 * (b : ℝ) / 3 ≤ (b : ℝ) - (a : ℝ) := by
  linarith [cast_le_div_three a b h]

/-- If the first charge is at most one third of the second, the weighted power is at most the
room ratio times the charge gap. The factor `2` in `residualPowerRatio` absorbs the one-third
split of the two power sums. -/
private lemma dominated_power_le (Bβ Bν aR bR κ : ℝ) (hβ : 0 ≤ Bβ) (hν : 0 ≤ Bν) (hb : 0 ≤ bR)
    (hdom : aR ≤ bR / 3) (hκ : |κ| ≤ Bβ * aR + Bν * bR) :
    |κ| ≤ 2 * (Bβ + Bν) * (bR - aR) := by
  have hB : Bβ * aR ≤ Bβ * (bR / 3) := mul_le_mul_of_nonneg_left hdom hβ
  have hsum : Bβ * aR + Bν * bR ≤ Bβ * (bR / 3) + Bν * bR :=
    add_le_add hB le_rfl
  have hform : Bβ * (bR / 3) + Bν * bR = (Bβ / 3 + Bν) * bR := by ring
  have hgap : 2 * bR / 3 ≤ bR - aR := by linarith
  have hnum : Bβ + 3 * Bν ≤ 4 * (Bβ + Bν) := by linarith [hβ, hν]
  have hmul : (Bβ + 3 * Bν) * bR ≤ 4 * (Bβ + Bν) * bR := mul_le_mul_of_nonneg_right hnum hb
  have hleft : (Bβ / 3 + Bν) * bR = (Bβ + 3 * Bν) * bR / 3 := by ring
  have hright : 2 * (Bβ + Bν) * (2 * bR / 3) = 4 * (Bβ + Bν) * bR / 3 := by ring
  have hmid : (Bβ / 3 + Bν) * bR ≤ 2 * (Bβ + Bν) * (2 * bR / 3) := by
    rw [hleft, hright]
    exact div_le_div_of_nonneg_right hmul (by norm_num)
  have hnn : 0 ≤ 2 * (Bβ + Bν) := by linarith [hβ, hν]
  calc
    |κ| ≤ Bβ * aR + Bν * bR := hκ
    _ ≤ Bβ * (bR / 3) + Bν * bR := hsum
    _ = (Bβ / 3 + Bν) * bR := hform
    _ ≤ 2 * (Bβ + Bν) * (2 * bR / 3) := hmid
    _ ≤ 2 * (Bβ + Bν) * (bR - aR) := mul_le_mul_of_nonneg_left hgap hnn

private lemma fast_le_ratio_right (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (hdom : 3 * additiveLeftCharge S μ ≤ additiveRightCharge S μ) :
    |(additiveFastPower S μ : ℝ)| ≤
      residualPowerRatio (additiveBRoomData S) *
        ((additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ)) := by
  let a : ℕ := additiveLeftCharge S μ
  let b : ℕ := additiveRightCharge S μ
  let Bβ : ℝ := ∑ i, |(S.leftPower i : ℝ)|
  let Bν : ℝ := ∑ j, |(S.rightPower j : ℝ)|
  have hβ : 0 ≤ Bβ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hν : 0 ≤ Bν := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have hdomR : (a : ℝ) ≤ (b : ℝ) / 3 := cast_le_div_three a b hdom
  have hκ : |(additiveFastPower S μ : ℝ)| ≤ Bβ * (a : ℝ) + Bν * (b : ℝ) :=
    abs_fastPower_le S μ
  have hle := dominated_power_le Bβ Bν (a : ℝ) (b : ℝ) (additiveFastPower S μ : ℝ)
    hβ hν hb hdomR hκ
  calc
    |(additiveFastPower S μ : ℝ)| ≤ 2 * (Bβ + Bν) * ((b : ℝ) - (a : ℝ)) := hle
    _ = residualPowerRatio (additiveBRoomData S) * ((b : ℝ) - (a : ℝ)) := by
      rw [powerRatio_eq S]

private lemma fast_le_ratio_left (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (hdom : 3 * additiveRightCharge S μ ≤ additiveLeftCharge S μ) :
    |(additiveFastPower S μ : ℝ)| ≤
      residualPowerRatio (additiveBRoomData S) *
        ((additiveLeftCharge S μ : ℝ) - (additiveRightCharge S μ : ℝ)) := by
  let a : ℕ := additiveLeftCharge S μ
  let b : ℕ := additiveRightCharge S μ
  let Bβ : ℝ := ∑ i, |(S.leftPower i : ℝ)|
  let Bν : ℝ := ∑ j, |(S.rightPower j : ℝ)|
  have hβ : 0 ≤ Bβ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hν : 0 ≤ Bν := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have hdomR : (b : ℝ) ≤ (a : ℝ) / 3 := cast_le_div_three b a hdom
  have hκ0 : |(additiveFastPower S μ : ℝ)| ≤ Bβ * (a : ℝ) + Bν * (b : ℝ) :=
    abs_fastPower_le S μ
  have hκ : |(additiveFastPower S μ : ℝ)| ≤ Bν * (b : ℝ) + Bβ * (a : ℝ) := by
    simpa [add_comm] using hκ0
  have hle := dominated_power_le Bν Bβ (b : ℝ) (a : ℝ) (additiveFastPower S μ : ℝ)
    hν hβ ha hdomR hκ
  calc
    |(additiveFastPower S μ : ℝ)| ≤ 2 * (Bν + Bβ) * ((a : ℝ) - (b : ℝ)) := hle
    _ = residualPowerRatio (additiveBRoomData S) * ((a : ℝ) - (b : ℝ)) := by
      rw [powerRatio_eq S]
      ring

private lemma fast_le_abs_imbalance_right (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (hdom : 3 * additiveLeftCharge S μ ≤ additiveRightCharge S μ) :
    |(additiveFastPower S μ : ℝ)| ≤
      residualPowerRatio (additiveBRoomData S) * |(additiveImbalance S μ : ℝ)| := by
  have hle : additiveLeftCharge S μ ≤ additiveRightCharge S μ := by omega
  rw [abs_imbalance_right S μ hle]
  exact fast_le_ratio_right S μ hdom

private lemma fast_le_abs_imbalance_left (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (hdom : 3 * additiveRightCharge S μ ≤ additiveLeftCharge S μ) :
    |(additiveFastPower S μ : ℝ)| ≤
      residualPowerRatio (additiveBRoomData S) * |(additiveImbalance S μ : ℝ)| := by
  have hle : additiveRightCharge S μ ≤ additiveLeftCharge S μ := by omega
  rw [abs_imbalance_left S μ hle]
  exact fast_le_ratio_left S μ hdom

private lemma tail_constant_le (C₀ ε M : ℝ) (N : ℕ) (hε : 0 < ε) (hN : 0 < N)
    (hbound : 3 * C₀ * M / (2 * ε) ≤ (N : ℝ)) :
    C₀ * M * 3 / (2 * (N : ℝ)) ≤ ε := by
  have h2ε : 0 < 2 * ε := by positivity
  have h2N : 0 < 2 * (N : ℝ) := by positivity
  have hcross : 3 * C₀ * M ≤ (N : ℝ) * (2 * ε) := (div_le_iff₀ h2ε).mp hbound
  have hre : C₀ * M * 3 ≤ ε * (2 * (N : ℝ)) := by
    have h1 : C₀ * M * 3 = 3 * C₀ * M := by ring
    have h2 : ε * (2 * (N : ℝ)) = (N : ℝ) * (2 * ε) := by ring
    rw [h1, h2]
    exact hcross
  exact (div_le_iff₀ h2N).mpr hre

/-- A charge gap at least two thirds of the heavy charge, with the light charge at most `anchor`,
makes `C₀ exp(light / 4) / gap` smaller than `ε` once the heavy charge exceeds the stated `N`. -/
private lemma heavy_tail_bound (C₀ ε : ℝ) (heavy light anchor N : ℕ) (hC₀ : 0 < C₀) (hε : 0 < ε)
    (hlight : light ≤ anchor) (hheavy : N ≤ heavy) (hdom : 3 * light ≤ heavy)
    (hN : 3 * C₀ * Real.exp ((anchor : ℝ) / 4) / (2 * ε) ≤ (N : ℝ)) (hNpos : 0 < N) (Jv : ℝ)
    (hJ : Jv ≤ C₀ * Real.exp ((light : ℝ) / 4) / ((heavy : ℝ) - (light : ℝ))) : Jv ≤ ε := by
  have hgap : 2 * (heavy : ℝ) / 3 ≤ (heavy : ℝ) - (light : ℝ) := two_thirds_gap light heavy hdom
  have hlow : 2 * (N : ℝ) / 3 ≤ (heavy : ℝ) - (light : ℝ) :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hheavy) (by norm_num)) (by norm_num)).trans hgap
  have hlowpos : (0 : ℝ) < 2 * (N : ℝ) / 3 := by
    have : (0 : ℝ) < N := by exact_mod_cast hNpos
    positivity
  have hδ : 0 < (heavy : ℝ) - (light : ℝ) := lt_of_lt_of_le hlowpos hlow
  have hM : Real.exp ((light : ℝ) / 4) ≤ Real.exp ((anchor : ℝ) / 4) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlight) (by norm_num))
  have hinv : 1 / ((heavy : ℝ) - (light : ℝ)) ≤ 3 / (2 * (N : ℝ)) := by
    have h1 := one_div_le_one_div_of_le hlowpos hlow
    rw [one_div_div] at h1
    exact h1
  have htail : Jv ≤ C₀ * Real.exp ((anchor : ℝ) / 4) * (3 / (2 * (N : ℝ))) := by
    calc
      Jv ≤ C₀ * Real.exp ((light : ℝ) / 4) / ((heavy : ℝ) - (light : ℝ)) := hJ
      _ = C₀ * Real.exp ((light : ℝ) / 4) * (1 / ((heavy : ℝ) - (light : ℝ))) := by
        rw [div_eq_mul_inv, one_div]
      _ ≤ C₀ * Real.exp ((anchor : ℝ) / 4) * (1 / ((heavy : ℝ) - (light : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hC₀.le)
          ((one_div_nonneg).mpr hδ.le)
      _ ≤ C₀ * Real.exp ((anchor : ℝ) / 4) * (3 / (2 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg hC₀.le (Real.exp_pos _).le)
  have hsmall := tail_constant_le C₀ ε (Real.exp ((anchor : ℝ) / 4)) N hε hNpos hN
  calc
    Jv ≤ C₀ * Real.exp ((anchor : ℝ) / 4) * (3 / (2 * (N : ℝ))) := htail
    _ = C₀ * Real.exp ((anchor : ℝ) / 4) * 3 / (2 * (N : ℝ)) := by ring
    _ ≤ ε := hsmall

/- Proof sketch. Write `a := additiveLeftCharge S μ = Σ aᵢ mᵢ`, `b := additiveRightCharge S μ`,
`Δ = b - a`, `κ = additiveFastPower S μ`, `K := residualPowerRatio (additiveBRoomData S)`; all
weights are `≥ 1`, so `|m| ≤ a`, `|n| ≤ b`, and
`|κ| ≤ (Σ |βᵢ|) a + (Σ |νⱼ|) b`. The hypotheses of `hJ₄` hold with `lamL = 2b ≥ 2 max Δ 0`,
`lamR = 2a ≥ 2 max (-Δ) 0`. (1) Nonnegativity: `hJ₄` or `0`. (2) Left part `0`: `a = 0`, `Δ = b`;
if `Δ = 0` the value is `0`; otherwise `Δ ≥ 1`, `|κ| ≤ (Σ |νⱼ|) b ≤ K |Δ|` and the far rate is
`lamR = 0`, so `J ≤ C₀ / Δ ≤ C₀`. (3) Right part `0`: symmetric (`Δ = -a ≤ -1`, far rate `lamL = 0`).
(4) Rows: fix `m`, `ε`; let `A := additiveLeftCharge` of `Fin.append m 0` (`≥` the left charge of
every `μ` with left part `≤ m`). For `|n| ≥ N` with `N ≥ 3 A + 1` we get `b ≥ |n| ≥ 3 a + 1`, so
`Δ ≥ 2b/3 > 0`, `|κ| ≤ (Σ|β|) b/3 + (Σ|ν|) b ≤ K Δ`, and `J ≤ C₀ exp (2a/8) / Δ ≤
C₀ exp (A/4) · 3 / (2 N)`; choose `N` also `≥ 3 C₀ exp (A/4) / (2 ε)`. (5) Columns: symmetric. -/
/-- For the kernel constants of the fast indices (zero on balanced indices): they are
nonnegative, at most `C₀` on the pure sides, and, below any fixed left (right) index, at most any
given `ε` on the indices of large enough right (left) degree.
Source: `06-additive.tex:333–347,390–405`. -/
theorem residual_kernel_constants (S : AdditiveBSpec) (C₀ : ℝ) (hC₀ : 0 < C₀)
    (J₄ : ℤ → ℝ → ℝ → ℝ → ℝ)
    (hJ₄ : ∀ (Δ : ℤ) (κ lamL lamR : ℝ), Δ ≠ 0 →
      2 * max (Δ : ℝ) 0 ≤ lamL → 2 * max (-(Δ : ℝ)) 0 ≤ lamR →
      0 ≤ J₄ Δ κ lamL lamR ∧
      (|κ| ≤ residualPowerRatio (additiveBRoomData S) * |(Δ : ℝ)| →
        J₄ Δ κ lamL lamR ≤ C₀ * Real.exp ((if 0 < Δ then lamR else lamL) / 8) / |(Δ : ℝ)|)) :
    let J : AdditiveFastIndex S → ℝ := fun μ =>
      if additiveImbalance S μ ≠ 0 then
        J₄ (additiveImbalance S μ) (additiveFastPower S μ : ℝ) (2 * (additiveRightCharge S μ : ℝ))
          (2 * (additiveLeftCharge S μ : ℝ)) else 0
    (∀ μ, 0 ≤ J μ) ∧ (∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀) ∧
      (∀ μ, residualRightPart μ = 0 → J μ ≤ C₀) ∧
      (∀ (m : Fin S.left.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ, residualLeftPart μ ≤ m →
        N ≤ ∑ j, residualRightPart μ j → J μ ≤ ε) ∧
      (∀ (n : Fin S.right.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ, residualRightPart μ ≤ n →
        N ≤ ∑ i, residualLeftPart μ i → J μ ≤ ε) := by
  let J : AdditiveFastIndex S → ℝ := fun μ =>
    if additiveImbalance S μ ≠ 0 then
      J₄ (additiveImbalance S μ) (additiveFastPower S μ : ℝ) (2 * (additiveRightCharge S μ : ℝ))
        (2 * (additiveLeftCharge S μ : ℝ)) else 0
  change (∀ μ, 0 ≤ J μ) ∧ (∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀) ∧
    (∀ μ, residualRightPart μ = 0 → J μ ≤ C₀) ∧
    (∀ (m : Fin S.left.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ, residualLeftPart μ ≤ m →
      N ≤ ∑ j, residualRightPart μ j → J μ ≤ ε) ∧
    (∀ (n : Fin S.right.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ, residualRightPart μ ≤ n →
      N ≤ ∑ i, residualLeftPart μ i → J μ ≤ ε)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ
    by_cases hΔ : additiveImbalance S μ = 0
    · simp [J, hΔ]
    · dsimp only [J]
      rw [ite_eq_left hΔ]
      exact (hJ₄ (additiveImbalance S μ) (additiveFastPower S μ : ℝ)
        (2 * (additiveRightCharge S μ : ℝ)) (2 * (additiveLeftCharge S μ : ℝ)) hΔ
        (rates_of_charges S μ).1 (rates_of_charges S μ).2).1
  · intro μ hμ
    have ha : additiveLeftCharge S μ = 0 := leftCharge_of_part_zero S μ hμ
    by_cases hΔ : additiveImbalance S μ = 0
    · have hnot : ¬ additiveImbalance S μ ≠ 0 := fun h => h hΔ
      dsimp only [J]
      rw [ite_eq_right hnot]
      exact hC₀.le
    · have hbpos : 0 < additiveRightCharge S μ := by
        apply Nat.pos_of_ne_zero
        intro hb
        apply hΔ
        simp [additiveImbalance, ha, hb]
      have hpos : 0 < additiveImbalance S μ := by
        rw [additiveImbalance, ha]
        simp
        exact_mod_cast hbpos
      have hdom : 3 * additiveLeftCharge S μ ≤ additiveRightCharge S μ := by simp [ha]
      have hκ := fast_le_abs_imbalance_right S μ hdom
      have happ := hJ₄ (additiveImbalance S μ) (additiveFastPower S μ : ℝ)
        (2 * (additiveRightCharge S μ : ℝ)) (2 * (additiveLeftCharge S μ : ℝ)) hΔ
        (rates_of_charges S μ).1 (rates_of_charges S μ).2
      dsimp only [J]
      rw [ite_eq_left hΔ]
      have hraw := happ.2 hκ
      rw [ite_eq_left hpos] at hraw
      have hlam : (2 * (additiveLeftCharge S μ : ℝ)) / 8 = 0 := by simp [ha]
      rw [hlam, Real.exp_zero, mul_one] at hraw
      have habs := abs_imbalance_right S μ (by simp [ha])
      rw [habs] at hraw
      have hden : (additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ) =
          (additiveRightCharge S μ : ℝ) := by
        rw [ha]
        simp
      rw [hden] at hraw
      have hb1 : (1 : ℝ) ≤ additiveRightCharge S μ := by exact_mod_cast Nat.succ_le_of_lt hbpos
      calc
        J₄ (additiveImbalance S μ) (additiveFastPower S μ : ℝ)
            (2 * (additiveRightCharge S μ : ℝ)) (2 * (additiveLeftCharge S μ : ℝ)) ≤
          C₀ / (additiveRightCharge S μ : ℝ) := hraw
        _ ≤ C₀ / 1 := div_le_div_of_nonneg_left hC₀.le zero_lt_one hb1
        _ = C₀ := div_one _
  · intro μ hμ
    have hb : additiveRightCharge S μ = 0 := rightCharge_of_part_zero S μ hμ
    by_cases hΔ : additiveImbalance S μ = 0
    · have hnot : ¬ additiveImbalance S μ ≠ 0 := fun h => h hΔ
      dsimp only [J]
      rw [ite_eq_right hnot]
      exact hC₀.le
    · have hapos : 0 < additiveLeftCharge S μ := by
        apply Nat.pos_of_ne_zero
        intro ha
        apply hΔ
        simp [additiveImbalance, hb, ha]
      have hneg : additiveImbalance S μ < 0 := by
        rw [additiveImbalance, hb, Nat.cast_zero, zero_sub, neg_lt_zero]
        exact_mod_cast hapos
      have hnotpos : ¬ 0 < additiveImbalance S μ := not_lt_of_gt hneg
      have hdom : 3 * additiveRightCharge S μ ≤ additiveLeftCharge S μ := by simp [hb]
      have hκ := fast_le_abs_imbalance_left S μ hdom
      have happ := hJ₄ (additiveImbalance S μ) (additiveFastPower S μ : ℝ)
        (2 * (additiveRightCharge S μ : ℝ)) (2 * (additiveLeftCharge S μ : ℝ)) hΔ
        (rates_of_charges S μ).1 (rates_of_charges S μ).2
      dsimp only [J]
      rw [ite_eq_left hΔ]
      have hraw := happ.2 hκ
      rw [ite_eq_right hnotpos] at hraw
      have hlam : (2 * (additiveRightCharge S μ : ℝ)) / 8 = 0 := by simp [hb]
      rw [hlam, Real.exp_zero, mul_one] at hraw
      have habs := abs_imbalance_left S μ (by simp [hb])
      rw [habs] at hraw
      have hden : (additiveLeftCharge S μ : ℝ) - (additiveRightCharge S μ : ℝ) =
          (additiveLeftCharge S μ : ℝ) := by
        rw [hb]
        simp
      rw [hden] at hraw
      have ha1 : (1 : ℝ) ≤ additiveLeftCharge S μ := by exact_mod_cast Nat.succ_le_of_lt hapos
      calc
        J₄ (additiveImbalance S μ) (additiveFastPower S μ : ℝ)
            (2 * (additiveRightCharge S μ : ℝ)) (2 * (additiveLeftCharge S μ : ℝ)) ≤
          C₀ / (additiveLeftCharge S μ : ℝ) := hraw
        _ ≤ C₀ / 1 := div_le_div_of_nonneg_left hC₀.le zero_lt_one ha1
        _ = C₀ := div_one _
  · intro m ε hε
    let A : ℕ := additiveLeftCharge S (Fin.append m (0 : Fin S.right.count → ℕ))
    let N : ℕ := max (3 * A + 1) (Nat.ceil (3 * C₀ * Real.exp ((A : ℝ) / 4) / (2 * ε)))
    refine ⟨N, ?_⟩
    intro μ hm hdeg
    let a : ℕ := additiveLeftCharge S μ
    let b : ℕ := additiveRightCharge S μ
    have haA : a ≤ A := leftCharge_mono S μ m hm
    have hb : N ≤ b := hdeg.trans (rightDegree_le_charge S μ)
    have hNbig : 3 * A + 1 ≤ N := le_max_left _ _
    have hstep : 3 * a + 1 ≤ b := by
      have : 3 * a + 1 ≤ 3 * A + 1 := by omega
      exact this.trans (hNbig.trans hb)
    have hdom : 3 * a ≤ b := by omega
    have hNpos : 0 < N := by omega
    have hceil : 3 * C₀ * Real.exp ((A : ℝ) / 4) / (2 * ε) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hlt : a < b := by omega
    have hpos : 0 < additiveImbalance S μ := by
      rw [additiveImbalance, sub_pos]
      exact_mod_cast hlt
    have hΔne : additiveImbalance S μ ≠ 0 := ne_of_gt hpos
    have hκ := fast_le_abs_imbalance_right S μ hdom
    have happ := hJ₄ (additiveImbalance S μ) (additiveFastPower S μ : ℝ)
      (2 * (b : ℝ)) (2 * (a : ℝ)) hΔne (rates_of_charges S μ).1 (rates_of_charges S μ).2
    have hraw := happ.2 hκ
    rw [ite_eq_left hpos] at hraw
    have harg : (2 * (a : ℝ)) / 8 = (a : ℝ) / 4 := by ring
    rw [harg] at hraw
    have hdiff := abs_imbalance_right S μ (by omega : a ≤ b)
    rw [hdiff] at hraw
    dsimp only [J]
    rw [ite_eq_left hΔne]
    exact heavy_tail_bound C₀ ε b a A N hC₀ hε haA hb hdom hceil hNpos _ hraw
  · intro n ε hε
    let B : ℕ := additiveRightCharge S (Fin.append (0 : Fin S.left.count → ℕ) n)
    let N : ℕ := max (3 * B + 1) (Nat.ceil (3 * C₀ * Real.exp ((B : ℝ) / 4) / (2 * ε)))
    refine ⟨N, ?_⟩
    intro μ hn hdeg
    let a : ℕ := additiveLeftCharge S μ
    let b : ℕ := additiveRightCharge S μ
    have hbB : b ≤ B := rightCharge_mono S μ n hn
    have ha : N ≤ a := hdeg.trans (leftDegree_le_charge S μ)
    have hNbig : 3 * B + 1 ≤ N := le_max_left _ _
    have hstep : 3 * b + 1 ≤ a := by
      have : 3 * b + 1 ≤ 3 * B + 1 := by omega
      exact this.trans (hNbig.trans ha)
    have hdom : 3 * b ≤ a := by omega
    have hNpos : 0 < N := by omega
    have hceil : 3 * C₀ * Real.exp ((B : ℝ) / 4) / (2 * ε) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hlt : b < a := by omega
    have hneg : additiveImbalance S μ < 0 := by
      rw [additiveImbalance, sub_neg]
      exact_mod_cast hlt
    have hΔne : additiveImbalance S μ ≠ 0 := ne_of_lt hneg
    have hnotpos : ¬ 0 < additiveImbalance S μ := not_lt_of_gt hneg
    have hκ := fast_le_abs_imbalance_left S μ hdom
    have happ := hJ₄ (additiveImbalance S μ) (additiveFastPower S μ : ℝ)
      (2 * (b : ℝ)) (2 * (a : ℝ)) hΔne (rates_of_charges S μ).1 (rates_of_charges S μ).2
    have hraw := happ.2 hκ
    rw [ite_eq_right hnotpos] at hraw
    have harg : (2 * (b : ℝ)) / 8 = (b : ℝ) / 4 := by ring
    rw [harg] at hraw
    have hdiff := abs_imbalance_left S μ (by omega : b ≤ a)
    rw [hdiff] at hraw
    dsimp only [J]
    rw [ite_eq_left hΔne]
    exact heavy_tail_bound C₀ ε a b B N hC₀ hε hbB ha hdom hceil hNpos _ hraw

end Hilbert16.AdditiveB
