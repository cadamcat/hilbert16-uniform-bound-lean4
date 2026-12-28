import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.PrimitiveModels
/-! # Fast powers against imbalances in a fixed-side block -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Let `P := Σ_i |leftPower i| + Σ_j |rightPower j|`. For `μ = (m', n')`,
`|κ_μ| ≤ P (|m'| + |n'|)`. Left request `m`: `m' ≤ m`, so `|m'| ≤ |m|` and the left charge
`a(m') ≤ A := Σ_i weight_i * m i`; the right charge satisfies `|n'| ≤ b(n')` (weights are
positive naturals) and `b(n') = Δ_μ + a(m') ≤ |Δ_μ| + A`. With `|Δ_μ| ≥ 1` (an integer `≠ 0`):
`|κ_μ| ≤ P (|m| + |Δ_μ| + A) ≤ P (1 + |m| + A) |Δ_μ|`. The right request is symmetric. The
block is down-closed (`ν ≤ μ` gives `residualLeftPart ν ≤ residualLeftPart μ`), and
`r.index ν` lies in it (`residualLeftPart (Fin.append m ν) = m`). -/
/-- In the block of a fixed-side request, the fast power of an imbalanced index is at most a
fixed multiple of its imbalance; the block is closed under smaller indices and contains the
request's tail. Source: `06-additive.tex:247–281,357–415`. -/

private lemma block_left_charge_parts (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    additiveLeftCharge S μ = ∑ i, S.left.weight i * residualLeftPart μ i := by
  unfold additiveLeftCharge residualLeftPart
  rfl

private lemma block_right_charge_parts (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    additiveRightCharge S μ = ∑ j, S.right.weight j * residualRightPart μ j := by
  unfold additiveRightCharge residualRightPart
  rfl

private lemma block_left_charge_append (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) :
    additiveLeftCharge S (Fin.append m (0 : Fin S.right.count → ℕ)) =
      ∑ i, S.left.weight i * m i := by
  unfold additiveLeftCharge
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Fin.append_left]

private lemma block_right_charge_append (S : AdditiveBSpec) (n : Fin S.right.count → ℕ) :
    additiveRightCharge S (Fin.append (0 : Fin S.left.count → ℕ) n) =
      ∑ j, S.right.weight j * n j := by
  unfold additiveRightCharge
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Fin.append_right]

private lemma block_left_charge_mono (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (m : Fin S.left.count → ℕ) (hμ : residualLeftPart μ ≤ m) :
    additiveLeftCharge S μ ≤ additiveLeftCharge S (Fin.append m (0 : Fin S.right.count → ℕ)) := by
  rw [block_left_charge_parts, block_left_charge_append]
  refine Finset.sum_le_sum ?_
  intro i hi
  exact Nat.mul_le_mul_left _ (hμ i)

private lemma block_right_charge_mono (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (n : Fin S.right.count → ℕ) (hμ : residualRightPart μ ≤ n) :
    additiveRightCharge S μ ≤ additiveRightCharge S (Fin.append (0 : Fin S.left.count → ℕ) n) := by
  rw [block_right_charge_parts, block_right_charge_append]
  refine Finset.sum_le_sum ?_
  intro j hj
  exact Nat.mul_le_mul_left _ (hμ j)

private lemma block_left_coordinate_le_charge (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (i : Fin S.left.count) : residualLeftPart μ i ≤ additiveLeftCharge S μ := by
  rw [block_left_charge_parts]
  have hw : 1 ≤ S.left.weight i := Nat.succ_le_of_lt (S.left.positive i)
  calc
    residualLeftPart μ i = 1 * residualLeftPart μ i := (one_mul _).symm
    _ ≤ S.left.weight i * residualLeftPart μ i := Nat.mul_le_mul_right _ hw
    _ ≤ ∑ k, S.left.weight k * residualLeftPart μ k :=
      Finset.single_le_sum (f := fun k => S.left.weight k * residualLeftPart μ k)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma block_right_coordinate_le_charge (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (j : Fin S.right.count) : residualRightPart μ j ≤ additiveRightCharge S μ := by
  rw [block_right_charge_parts]
  have hw : 1 ≤ S.right.weight j := Nat.succ_le_of_lt (S.right.positive j)
  calc
    residualRightPart μ j = 1 * residualRightPart μ j := (one_mul _).symm
    _ ≤ S.right.weight j * residualRightPart μ j := Nat.mul_le_mul_right _ hw
    _ ≤ ∑ k, S.right.weight k * residualRightPart μ k :=
      Finset.single_le_sum (f := fun k => S.right.weight k * residualRightPart μ k)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ j)

private lemma block_abs_term (β : ℚ) (m : ℕ) :
    |(β * (m : ℚ) : ℝ)| = |(β : ℝ)| * (m : ℝ) := by
  have hcast : (β * (m : ℚ) : ℝ) = (β : ℝ) * (m : ℝ) := by
    push_cast
    rfl
  rw [hcast, abs_mul]
  have hm : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
  rw [hm]

private lemma block_abs_weighted_sum_le {n : ℕ} (β : Fin n → ℚ) (m : Fin n → ℕ) (A : ℕ)
    (hm : ∀ i, m i ≤ A) :
    |((∑ i, β i * (m i : ℚ)) : ℝ)| ≤ (∑ i, |(β i : ℝ)|) * (A : ℝ) := by
  calc
    |∑ i, (β i * (m i : ℚ) : ℝ)| ≤ ∑ i, |(β i * (m i : ℚ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |(β i : ℝ)| * (m i : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      exact block_abs_term (β i) (m i)
    _ ≤ ∑ i, |(β i : ℝ)| * (A : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm i)) (abs_nonneg _)
    _ = (∑ i, |(β i : ℝ)|) * (A : ℝ) := by rw [Finset.sum_mul]

private lemma block_abs_fast_power_le (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    |(additiveFastPower S μ : ℝ)| ≤
      (∑ i, |(S.leftPower i : ℝ)|) * (additiveLeftCharge S μ : ℝ) +
        (∑ j, |(S.rightPower j : ℝ)|) * (additiveRightCharge S μ : ℝ) := by
  have hL := block_abs_weighted_sum_le S.leftPower (residualLeftPart μ)
    (additiveLeftCharge S μ) (fun i => block_left_coordinate_le_charge S μ i)
  have hR := block_abs_weighted_sum_le S.rightPower (residualRightPart μ)
    (additiveRightCharge S μ) (fun j => block_right_coordinate_le_charge S μ j)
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
      intro i hi
      rw [Rat.cast_mul, residualLeftPart]
    · have hmap := map_sum (Rat.castHom ℝ)
        (fun j => S.rightPower j * (μ (Fin.natAdd S.left.count j) : ℚ)) Finset.univ
      simp only [Rat.coe_castHom] at hmap
      rw [hmap]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Rat.cast_mul, residualRightPart]
  calc
    |(additiveFastPower S μ : ℝ)| =
        |(∑ i, S.leftPower i * (residualLeftPart μ i : ℚ) : ℝ) +
          (∑ j, S.rightPower j * (residualRightPart μ j : ℚ) : ℝ)| := by rw [hsplit]
    _ ≤ |((∑ i, S.leftPower i * (residualLeftPart μ i : ℚ)) : ℝ)| +
          |((∑ j, S.rightPower j * (residualRightPart μ j : ℚ)) : ℝ)| := abs_add_le _ _
    _ ≤ (∑ i, |(S.leftPower i : ℝ)|) * (additiveLeftCharge S μ : ℝ) +
          (∑ j, |(S.rightPower j : ℝ)|) * (additiveRightCharge S μ : ℝ) := add_le_add hL hR

private lemma block_imbalance_real (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    (additiveImbalance S μ : ℝ) =
      (additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ) := by
  unfold additiveImbalance
  push_cast
  rfl

private lemma block_delta_abs_ge_one (Δ : ℤ) (hΔ : Δ ≠ 0) : (1 : ℝ) ≤ |(Δ : ℝ)| := by
  by_cases hp : 0 < Δ
  · have hI : (1 : ℤ) ≤ Δ := by omega
    have hR : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hI
    rw [abs_of_nonneg (le_trans (by norm_num) hR)]
    exact hR
  · have hI : Δ ≤ -1 := by omega
    have hR : (Δ : ℝ) ≤ -1 := by exact_mod_cast hI
    rw [abs_of_nonpos (le_trans hR (by norm_num))]
    linarith

private lemma block_fixed_left_ratio (S : AdditiveBSpec) (m : Fin S.left.count → ℕ)
    (μ : AdditiveFastIndex S) (hμ : residualLeftPart μ ≤ m)
    (hΔ : additiveImbalance S μ ≠ 0) :
    |(additiveFastPower S μ : ℝ)| ≤
      ((∑ i, |(S.leftPower i : ℝ)|) + ∑ j, |(S.rightPower j : ℝ)|) *
        (1 + (additiveLeftCharge S (Fin.append m (0 : Fin S.right.count → ℕ)) : ℝ)) *
        |(additiveImbalance S μ : ℝ)| := by
  let A := additiveLeftCharge S (Fin.append m (0 : Fin S.right.count → ℕ))
  let L : ℝ := ∑ i, |(S.leftPower i : ℝ)|
  let R : ℝ := ∑ j, |(S.rightPower j : ℝ)|
  let D : ℝ := |(additiveImbalance S μ : ℝ)|
  have ha : additiveLeftCharge S μ ≤ A := block_left_charge_mono S μ m hμ
  have haR : (additiveLeftCharge S μ : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr ha
  have hD : (1 : ℝ) ≤ D := block_delta_abs_ge_one _ hΔ
  have hΔreal := block_imbalance_real S μ
  have hbR : (additiveRightCharge S μ : ℝ) ≤ (A : ℝ) + D := by
    have hBA : (additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ) ≤ D := by
      dsimp [D]
      rw [← hΔreal]
      exact le_abs_self _
    linarith
  have hLnonneg : 0 ≤ L := by dsimp [L]; positivity
  have hRnonneg : 0 ≤ R := by dsimp [R]; positivity
  have hPnonneg : 0 ≤ L + R := add_nonneg hLnonneg hRnonneg
  have hsum : L * (additiveLeftCharge S μ : ℝ) + R * (additiveRightCharge S μ : ℝ) ≤
      (L + R) * ((A : ℝ) + D) := by
    have h1 := mul_le_mul_of_nonneg_left haR hLnonneg
    have h2 := mul_le_mul_of_nonneg_left hbR hRnonneg
    have hA : (A : ℝ) ≤ (A : ℝ) + D := le_add_of_nonneg_right (abs_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left hA hLnonneg
    dsimp [L, R] at *
    calc
      _ ≤ (∑ i, |(S.leftPower i : ℝ)|) * (A : ℝ) +
          (∑ j, |(S.rightPower j : ℝ)|) * ((A : ℝ) + D) := add_le_add h1 h2
      _ ≤ _ := by nlinarith [h3]
  have hA_D : (A : ℝ) + D ≤ (1 + (A : ℝ)) * D := by
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hD) (Nat.cast_nonneg A)
    nlinarith
  calc
    |(additiveFastPower S μ : ℝ)| ≤ L * (additiveLeftCharge S μ : ℝ) +
        R * (additiveRightCharge S μ : ℝ) := block_abs_fast_power_le S μ
    _ ≤ (L + R) * ((A : ℝ) + D) := hsum
    _ ≤ (L + R) * ((1 + (A : ℝ)) * D) := mul_le_mul_of_nonneg_left hA_D hPnonneg
    _ = (L + R) * (1 + (A : ℝ)) * D := by ring
    _ = _ := by simp [A, L, R, D]

private lemma block_fixed_right_ratio (S : AdditiveBSpec) (n : Fin S.right.count → ℕ)
    (μ : AdditiveFastIndex S) (hμ : residualRightPart μ ≤ n)
    (hΔ : additiveImbalance S μ ≠ 0) :
    |(additiveFastPower S μ : ℝ)| ≤
      ((∑ i, |(S.leftPower i : ℝ)|) + ∑ j, |(S.rightPower j : ℝ)|) *
        (1 + (additiveRightCharge S (Fin.append (0 : Fin S.left.count → ℕ) n) : ℝ)) *
        |(additiveImbalance S μ : ℝ)| := by
  let B := additiveRightCharge S (Fin.append (0 : Fin S.left.count → ℕ) n)
  let L : ℝ := ∑ i, |(S.leftPower i : ℝ)|
  let R : ℝ := ∑ j, |(S.rightPower j : ℝ)|
  let D : ℝ := |(additiveImbalance S μ : ℝ)|
  have hb : additiveRightCharge S μ ≤ B := block_right_charge_mono S μ n hμ
  have hbR : (additiveRightCharge S μ : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hb
  have hD : (1 : ℝ) ≤ D := block_delta_abs_ge_one _ hΔ
  have hΔreal := block_imbalance_real S μ
  have haR : (additiveLeftCharge S μ : ℝ) ≤ (B : ℝ) + D := by
    have hAB : (additiveLeftCharge S μ : ℝ) - (additiveRightCharge S μ : ℝ) ≤ D := by
      dsimp [D]
      rw [hΔreal]
      have hneg : (additiveLeftCharge S μ : ℝ) - (additiveRightCharge S μ : ℝ) =
          -((additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ)) := by ring
      rw [hneg]
      exact neg_le_abs _
    linarith
  have hLnonneg : 0 ≤ L := by dsimp [L]; positivity
  have hRnonneg : 0 ≤ R := by dsimp [R]; positivity
  have hPnonneg : 0 ≤ L + R := add_nonneg hLnonneg hRnonneg
  have hsum : L * (additiveLeftCharge S μ : ℝ) + R * (additiveRightCharge S μ : ℝ) ≤
      (L + R) * ((B : ℝ) + D) := by
    have h1 := mul_le_mul_of_nonneg_left haR hLnonneg
    have h2 := mul_le_mul_of_nonneg_left hbR hRnonneg
    have hB : (B : ℝ) ≤ (B : ℝ) + D := le_add_of_nonneg_right (abs_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left hB hRnonneg
    dsimp [L, R] at *
    calc
      _ ≤ (∑ i, |(S.leftPower i : ℝ)|) * ((B : ℝ) + D) +
          (∑ j, |(S.rightPower j : ℝ)|) * (B : ℝ) := add_le_add h1 h2
      _ ≤ _ := by nlinarith [h3]
  have hB_D : (B : ℝ) + D ≤ (1 + (B : ℝ)) * D := by
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hD) (Nat.cast_nonneg B)
    nlinarith
  calc
    |(additiveFastPower S μ : ℝ)| ≤ L * (additiveLeftCharge S μ : ℝ) +
        R * (additiveRightCharge S μ : ℝ) := block_abs_fast_power_le S μ
    _ ≤ (L + R) * ((B : ℝ) + D) := hsum
    _ ≤ (L + R) * ((1 + (B : ℝ)) * D) := mul_le_mul_of_nonneg_left hB_D hPnonneg
    _ = (L + R) * (1 + (B : ℝ)) * D := by ring
    _ = _ := by simp [B, L, R, D]

theorem residual_block_power_ratio {S : AdditiveBSpec} (r : AdditiveBTailRequest S) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ μ ∈ residualRequestBlock r, additiveImbalance S μ ≠ 0 →
        |(additiveFastPower S μ : ℝ)| ≤ K * |(additiveImbalance S μ : ℝ)|) ∧
      (∀ μ ν : AdditiveFastIndex S, ν ≤ μ → μ ∈ residualRequestBlock r →
        ν ∈ residualRequestBlock r) ∧
      ∀ ν, r.index ν ∈ residualRequestBlock r := by
  cases r with
  | left m =>
      let P : ℝ := (∑ i, |(S.leftPower i : ℝ)|) + ∑ j, |(S.rightPower j : ℝ)|
      let A : ℝ := additiveLeftCharge S (Fin.append m (0 : Fin S.right.count → ℕ))
      refine ⟨P * (1 + A), ?_, ?_, ?_, ?_⟩
      · dsimp [P, A]
        positivity
      · intro μ hμ hΔ
        change residualLeftPart μ ≤ m at hμ
        simpa [P, A, mul_assoc] using block_fixed_left_ratio S m μ hμ hΔ
      · intro μ ν hνμ hμ
        change residualLeftPart μ ≤ m at hμ
        change residualLeftPart ν ≤ m
        intro i
        exact (hνμ (Fin.castAdd S.right.count i)).trans (hμ i)
      · intro ν
        change Fin S.right.count → ℕ at ν
        change residualLeftPart (Fin.append m ν) ≤ m
        intro i
        rw [residualLeftPart, Fin.append_left]
  | right n =>
      let P : ℝ := (∑ i, |(S.leftPower i : ℝ)|) + ∑ j, |(S.rightPower j : ℝ)|
      let B : ℝ := additiveRightCharge S (Fin.append (0 : Fin S.left.count → ℕ) n)
      refine ⟨P * (1 + B), ?_, ?_, ?_, ?_⟩
      · dsimp [P, B]
        positivity
      · intro μ hμ hΔ
        change residualRightPart μ ≤ n at hμ
        simpa [P, B, mul_assoc] using block_fixed_right_ratio S n μ hμ hΔ
      · intro μ ν hνμ hμ
        change residualRightPart μ ≤ n at hμ
        change residualRightPart ν ≤ n
        intro j
        exact (hνμ (Fin.natAdd S.left.count j)).trans (hμ j)
      · intro ν
        change Fin S.left.count → ℕ at ν
        change residualRightPart (Fin.append ν n) ≤ n
        intro j
        rw [residualRightPart, Fin.append_right]

end Hilbert16.AdditiveB
