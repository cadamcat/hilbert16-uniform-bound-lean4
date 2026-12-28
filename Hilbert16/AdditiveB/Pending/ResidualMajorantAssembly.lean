import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.ResidualColumnSums
import Hilbert16.AdditiveB.Pending.ResidualKernel
import Hilbert16.AdditiveB.Pending.ResidualKernelConstants
import Hilbert16.AdditiveB.Pending.ResidualProfileRoom
import Hilbert16.AdditiveB.Pending.ResidualRowSums
import Hilbert16.AdditiveB.Pending.ResidualSideBounds
import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.PrimitiveModels
/-! # Assembly of the fixed-side majorants of the residual coefficients -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

/- Proof sketch. Constants as functions of the room data `D` (choose them with `choose` from
`fun D => residual_kernel_bound (residualPowerRatio D) _`): `C₀ D`, `θ₀ D`, `J₄ D`. Put
`c D := 2 * exp 1 * (D.left.count + D.right.count + 1)` (`= residualCauchyConstant S` for
`D = additiveBRoomData S`), `W D := Σᵢ D.left.weight i + Σⱼ D.right.weight j`,
`k D := D.left.count + D.right.count + 1`, `g D := lateralProfileGrowth D.slow`,
`β D := D.boundRatio` (`> 0`),
`cs D := min (1/64) (min (1 / (4 θ₀ D)) (1 / (128 g D)))`,
`ε D := min 1 (min (1 / (8 (c D) (C₀ D) (β D))) (cs D / (16 (C₀ D) (β D))))`,
`cf D := min (1/64) (ε D * exp (-(W D) / 8) / (c D * (4 k D + 4)))`.
For `S`: `θ := max (θ₀ D) 2`. Given `G`, `ρP ≤ cs D · min 1 ρ`, `ρη`, `C`:
`radius n := 2 (cs D) r + (r / 8) / (n + 1)` (`r = S.stateRadius`; `radius 0 ≤ r/2`, strictly
decreasing, `> 2 cs r`); `J μ := if Δ_μ ≠ 0 then J₄ D Δ_μ κ_μ (2 b_μ) (2 a_μ) else 0`;
`hroom := residual_profile_room` (`ρP · g < min ρ (1/4)`); `2 θ₀ ρP ≤ 1`.
`residual_kernel_constants` gives the facts on `J`; `hJ₄` (third clause, `θ₀ D ≤ G.threshold`)
gives `hJ` of `residual_side_bounds`, applied with `side := true` (rows, `cauchy_row`) and
`side := false` (columns). The `cauchy`s are bounded on blocks: `≤ 16 K (K+1) / r` for degree `≤ K`.
`y := cf D · ρ · exp (W D / 8)`; with `s := c y / ρ ≤ ε / (4k+4) ≤ 1/2`,
`(1 - s)⁻¹ ^ k' - 1 ≤ 2 k' s` (Bernoulli, `k' ≤ k`), which gives `hyc` and `hsmall` of
`residual_row_sums`/`residual_column_sums` and `2 C₀ bound φ ≤ cs r / 8` (`bound = β r`).
Majorant: `majorant m n := min (Mr m n) (Mc m n)` with
`Mr m n := ((b_row μ).1 + (b_row μ).2) * exp ((a_μ + b_μ) / 8)`, `μ = Fin.append m n`, `Mc` the same
with `b_col`. `majorizes`: `D (2 cs r) ⊆ D (radius _)`, then `residual_side_bounds` and the weight
bound `residualIndexWeight ≤ exp ((2 b + 2 a) / 16)` (excesses `< vertexRadius = 1/16`).
Sums: `(cf ρ)^{|n|} Mr m n ≤ exp (a(m)/8) y^{|n|} ((b_row μ).1 + (b_row μ).2)` (`b_μ ≤ W |n|`);
`Summable.of_nonneg_of_le` with the row sums; columns likewise. Pure sums: the second components
vanish on the pure sides (unfold `residualRecursiveBound`: balanced pure indices have zero
charge), `tsum_le_tsum` with the pure-row/column bounds `≤ 2 C₀ bound φ ≤ cs r / 8`. -/
private lemma residualPowerRatio_nonneg (D : AdditiveBRoomData) : 0 ≤ residualPowerRatio D := by
  dsimp [residualPowerRatio]
  positivity

private lemma exists_kernel_data (D : AdditiveBRoomData) :
    ∃ (C₀ θ₀ : ℝ) (J₄ : ℤ → ℝ → ℝ → ℝ → ℝ),
      0 < C₀ ∧ 1 < θ₀ ∧
      (∀ (Δ : ℤ) (κ lamL lamR : ℝ), Δ ≠ 0 →
        2 * max (Δ : ℝ) 0 ≤ lamL → 2 * max (-(Δ : ℝ)) 0 ≤ lamR →
        0 ≤ J₄ Δ κ lamL lamR ∧
        (|κ| ≤ residualPowerRatio D * |(Δ : ℝ)| →
          J₄ Δ κ lamL lamR ≤ C₀ * Real.exp ((if 0 < Δ then lamR else lamL) / 8) / |(Δ : ℝ)|) ∧
        ∀ G : AdditiveLateralGeometry, StandardGeometry G → θ₀ ≤ G.threshold →
          ResidualKernelBound G θ₀ Δ κ lamL lamR (J₄ Δ κ lamL lamR)) := by
  rcases residual_kernel_bound (residualPowerRatio D) (residualPowerRatio_nonneg D) with
    ⟨C₀, θ₀, hC₀, hθ₀, J₄, hJ₄⟩
  exact ⟨C₀, θ₀, J₄, hC₀, hθ₀, hJ₄⟩

private def kernelC₀ (D : AdditiveBRoomData) : ℝ :=
  Classical.choose (exists_kernel_data D)

private def kernelθ₀ (D : AdditiveBRoomData) : ℝ :=
  Classical.choose (Classical.choose_spec (exists_kernel_data D))

private def kernelJ₄ (D : AdditiveBRoomData) : ℤ → ℝ → ℝ → ℝ → ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_kernel_data D)))

private lemma kernel_data_spec (D : AdditiveBRoomData) :
    0 < kernelC₀ D ∧ 1 < kernelθ₀ D ∧
    ∀ (Δ : ℤ) (κ lamL lamR : ℝ), Δ ≠ 0 →
      2 * max (Δ : ℝ) 0 ≤ lamL → 2 * max (-(Δ : ℝ)) 0 ≤ lamR →
      0 ≤ kernelJ₄ D Δ κ lamL lamR ∧
      (|κ| ≤ residualPowerRatio D * |(Δ : ℝ)| →
        kernelJ₄ D Δ κ lamL lamR ≤
          kernelC₀ D * Real.exp ((if 0 < Δ then lamR else lamL) / 8) / |(Δ : ℝ)|) ∧
      ∀ G : AdditiveLateralGeometry, StandardGeometry G → kernelθ₀ D ≤ G.threshold →
        ResidualKernelBound G (kernelθ₀ D) Δ κ lamL lamR (kernelJ₄ D Δ κ lamL lamR) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_kernel_data D)))

private def room_c (D : AdditiveBRoomData) : ℝ :=
  2 * Real.exp 1 * ((D.left.count + D.right.count + 1 : ℕ) : ℝ)

private def room_W (D : AdditiveBRoomData) : ℝ :=
  (∑ i, (D.left.weight i : ℝ)) + ∑ j, (D.right.weight j : ℝ)

private def room_k (D : AdditiveBRoomData) : ℝ :=
  ((D.left.count + D.right.count + 1 : ℕ) : ℝ)

private def room_g (D : AdditiveBRoomData) : ℝ :=
  lateralProfileGrowth D.slow

private def room_β (D : AdditiveBRoomData) : ℝ :=
  if 0 < D.boundRatio then D.boundRatio else 1

private def room_cs (D : AdditiveBRoomData) : ℝ :=
  min (1 / 64) (min (1 / (4 * kernelθ₀ D)) (1 / (128 * room_g D)))

private def room_ε (D : AdditiveBRoomData) : ℝ :=
  min 1 (min (1 / (8 * room_c D * kernelC₀ D * room_β D))
             (room_cs D / (16 * kernelC₀ D * room_β D)))

private def room_cf (D : AdditiveBRoomData) : ℝ :=
  min (1 / 64) (room_ε D * Real.exp (-(room_W D) / 8) / (room_c D * (4 * room_k D + 4)))

private lemma room_c_pos (D : AdditiveBRoomData) : 0 < room_c D := by
  dsimp [room_c]
  positivity

private lemma room_β_pos (D : AdditiveBRoomData) : 0 < room_β D := by
  dsimp [room_β]
  split_ifs with h
  · exact h
  · exact Real.zero_lt_one

private lemma room_g_ge_one (D : AdditiveBRoomData) : 1 ≤ room_g D :=
  one_le_lateralProfileGrowth D.slow

private lemma room_cs_pos (D : AdditiveBRoomData) : 0 < room_cs D := by
  dsimp [room_cs]
  have hθ : 0 < 4 * kernelθ₀ D := by
    have := (kernel_data_spec D).2.1
    positivity
  have hg : 0 < 128 * room_g D := by
    have := room_g_ge_one D
    positivity
  refine lt_min (by norm_num) (lt_min ?_ ?_)
  · exact one_div_pos.mpr hθ
  · exact one_div_pos.mpr hg

private lemma room_cs_le_64 (D : AdditiveBRoomData) : room_cs D ≤ 1 / 64 :=
  min_le_left _ _

private lemma room_ε_pos (D : AdditiveBRoomData) : 0 < room_ε D := by
  dsimp [room_ε]
  have hc := room_c_pos D
  have hC₀ := (kernel_data_spec D).1
  have hβ := room_β_pos D
  have hcs := room_cs_pos D
  have h1 : 0 < 8 * room_c D * kernelC₀ D * room_β D := by positivity
  have h2 : 0 < 16 * kernelC₀ D * room_β D := by positivity
  refine lt_min Real.zero_lt_one (lt_min (one_div_pos.mpr h1) (div_pos hcs h2))

private lemma room_ε_le_one (D : AdditiveBRoomData) : room_ε D ≤ 1 :=
  min_le_left _ _

private lemma room_cf_pos (D : AdditiveBRoomData) : 0 < room_cf D := by
  dsimp [room_cf]
  have hε := room_ε_pos D
  have hW : 0 < Real.exp (-(room_W D) / 8) := Real.exp_pos _
  have hc := room_c_pos D
  have hk : 0 < 4 * room_k D + 4 := by
    dsimp [room_k]
    positivity
  have hden : 0 < room_c D * (4 * room_k D + 4) := mul_pos hc hk
  have hnum : 0 < room_ε D * Real.exp (-(room_W D) / 8) := mul_pos hε hW
  refine lt_min (by norm_num) (div_pos hnum hden)

private lemma room_cf_le_64 (D : AdditiveBRoomData) : room_cf D ≤ 1 / 64 :=
  min_le_left _ _

private lemma room_c_spec (S : AdditiveBSpec) :
    room_c (additiveBRoomData S) = residualCauchyConstant S := by
  dsimp [room_c, residualCauchyConstant, additiveBRoomData]

private lemma room_β_spec (S : AdditiveBSpec) :
    room_β (additiveBRoomData S) = S.field.bound / S.stateRadius := by
  dsimp [room_β, additiveBRoomData]
  have h : 0 < S.field.bound / S.stateRadius :=
    div_pos S.field.bound_positive S.stateRadius_positive
  split_ifs
  rfl

private lemma residualLeftExcess_le (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (w : ℂ) :
    residualLeftExcess G upper q R w ≤ 1 / 16 := by
  dsimp [residualLeftExcess]
  split_ifs with h
  · rw [Metric.mem_ball, dist_eq_norm] at h
    rw [← hG.2.2.2.2.1]
    exact h.1.le
  · norm_num

private lemma residualRightExcess_le (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (w : ℂ) :
    residualRightExcess G upper q R w ≤ 1 / 16 := by
  dsimp [residualRightExcess]
  split_ifs with h
  · rw [Metric.mem_ball, dist_eq_norm] at h
    rw [← hG.2.2.2.2.1]
    exact h.1.le
  · norm_num

private lemma residualIndexWeight_le (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (S : AdditiveBSpec) (upper : Bool) (q R : ℝ) (μ : AdditiveFastIndex S) (w : ℂ) :
    residualIndexWeight G S upper q R μ w ≤
      Real.exp (((additiveLeftCharge S μ : ℝ) + (additiveRightCharge S μ : ℝ)) / 8) := by
  dsimp [residualIndexWeight, residualWeight]
  apply Real.exp_le_exp.mpr
  have hL := residualLeftExcess_le G hG upper q R w
  have hR := residualRightExcess_le G hG upper q R w
  have ha : 0 ≤ (additiveLeftCharge S μ : ℝ) := Nat.cast_nonneg _
  have hb : 0 ≤ (additiveRightCharge S μ : ℝ) := Nat.cast_nonneg _
  have h1 : 2 * (additiveRightCharge S μ : ℝ) * residualLeftExcess G upper q R w ≤
      2 * (additiveRightCharge S μ : ℝ) * (1 / 16) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have h2 : 2 * (additiveLeftCharge S μ : ℝ) * residualRightExcess G upper q R w ≤
      2 * (additiveLeftCharge S μ : ℝ) * (1 / 16) :=
    mul_le_mul_of_nonneg_left hR (by linarith)
  linarith

private lemma additiveLeftCharge_eq_append (S : AdditiveBSpec) (m : Fin S.left.count → ℕ)
    (n : Fin S.right.count → ℕ) :
    additiveLeftCharge S (Fin.append m n) = ∑ i, S.left.weight i * m i := by
  dsimp [additiveLeftCharge]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Fin.append_left]

private lemma additiveRightCharge_eq_append (S : AdditiveBSpec) (m : Fin S.left.count → ℕ)
    (n : Fin S.right.count → ℕ) :
    additiveRightCharge S (Fin.append m n) = ∑ j, S.right.weight j * n j := by
  dsimp [additiveRightCharge]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Fin.append_right]

private lemma additiveRightCharge_le_W_mul (S : AdditiveBSpec) (m : Fin S.left.count → ℕ)
    (n : Fin S.right.count → ℕ) :
    (additiveRightCharge S (Fin.append m n) : ℝ) ≤
      room_W (additiveBRoomData S) * ((∑ j, n j : ℕ) : ℝ) := by
  rw [additiveRightCharge_eq_append]
  push_cast
  have hW (j : Fin S.right.count) : (S.right.weight j : ℝ) ≤ room_W (additiveBRoomData S) := by
    dsimp [room_W, additiveBRoomData]
    have h1 : 0 ≤ ∑ i : Fin S.left.count, (S.left.weight i : ℝ) :=
      Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
    have h2 : (S.right.weight j : ℝ) ≤ ∑ k : Fin S.right.count, (S.right.weight k : ℝ) :=
      Finset.single_le_sum (fun k _ => Nat.cast_nonneg _) (Finset.mem_univ j)
    linarith
  calc (∑ j, (S.right.weight j : ℝ) * (n j : ℝ))
      ≤ ∑ j, room_W (additiveBRoomData S) * (n j : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro j _
        exact mul_le_mul_of_nonneg_right (hW j) (Nat.cast_nonneg _)
    _ = room_W (additiveBRoomData S) * (∑ j, (n j : ℝ)) := by
        rw [← Finset.mul_sum]

private lemma additiveLeftCharge_le_W_mul (S : AdditiveBSpec) (m : Fin S.left.count → ℕ)
    (n : Fin S.right.count → ℕ) :
    (additiveLeftCharge S (Fin.append m n) : ℝ) ≤
      room_W (additiveBRoomData S) * ((∑ i, m i : ℕ) : ℝ) := by
  rw [additiveLeftCharge_eq_append]
  push_cast
  have hW (i : Fin S.left.count) : (S.left.weight i : ℝ) ≤ room_W (additiveBRoomData S) := by
    dsimp [room_W, additiveBRoomData]
    have h1 : (S.left.weight i : ℝ) ≤ ∑ k : Fin S.left.count, (S.left.weight k : ℝ) :=
      Finset.single_le_sum (fun k _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j : Fin S.right.count, (S.right.weight j : ℝ) :=
      Finset.sum_nonneg (fun j _ => Nat.cast_nonneg _)
    linarith
  calc (∑ i, (S.left.weight i : ℝ) * (m i : ℝ))
      ≤ ∑ i, room_W (additiveBRoomData S) * (m i : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact mul_le_mul_of_nonneg_right (hW i) (Nat.cast_nonneg _)
    _ = room_W (additiveBRoomData S) * (∑ i, (m i : ℝ)) := by
        rw [← Finset.mul_sum]

private lemma rates_of_charges (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    2 * max (additiveImbalance S μ : ℝ) 0 ≤ 2 * (additiveRightCharge S μ : ℝ) ∧
      2 * max (-(additiveImbalance S μ : ℝ)) 0 ≤ 2 * (additiveLeftCharge S μ : ℝ) := by
  have himbal : (additiveImbalance S μ : ℝ) =
      (additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ) := by
    dsimp [additiveImbalance]
    push_cast
    rfl
  rw [himbal]
  have ha : 0 ≤ (additiveLeftCharge S μ : ℝ) := Nat.cast_nonneg _
  have hb : 0 ≤ (additiveRightCharge S μ : ℝ) := Nat.cast_nonneg _
  constructor
  · by_cases h : (additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ) ≤ 0
    · rw [max_eq_right h]
      linarith
    · have hpos : 0 ≤ (additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ) := by linarith
      rw [max_eq_left hpos]
      linarith
  · by_cases h : -((additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ)) ≤ 0
    · rw [max_eq_right h]
      linarith
    · have hpos : 0 ≤ -((additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ)) := by linarith
      rw [max_eq_left hpos]
      linarith

private lemma residualRecursiveBound_snd_pure_row (S : AdditiveBSpec)
    (J cauchy : AdditiveFastIndex S → ℝ) (n : Fin S.right.count → ℕ) :
    (residualRecursiveBound S J cauchy (Fin.append 0 n)).2 = 0 := by
  classical
  rw [residualRecursiveBound, WellFounded.fix_eq]
  dsimp only
  have hcharge : additiveLeftCharge S (Fin.append 0 n) = 0 := by
    rw [additiveLeftCharge_eq_append]
    simp
  have hcond : ¬(additiveImbalance S (Fin.append 0 n) = 0 ∧
      0 < additiveLeftCharge S (Fin.append 0 n)) := by
    rintro ⟨-, hpos⟩
    rw [hcharge] at hpos
    exact lt_irrefl 0 hpos
  simp [hcond]

private lemma residualRecursiveBound_snd_pure_col (S : AdditiveBSpec)
    (J cauchy : AdditiveFastIndex S → ℝ) (m : Fin S.left.count → ℕ) :
    (residualRecursiveBound S J cauchy (Fin.append m 0)).2 = 0 := by
  classical
  rw [residualRecursiveBound, WellFounded.fix_eq]
  dsimp only
  have hcharge : additiveRightCharge S (Fin.append m 0) = 0 := by
    rw [additiveRightCharge_eq_append]
    simp
  have hcond : ¬(additiveImbalance S (Fin.append m 0) = 0 ∧
      0 < additiveLeftCharge S (Fin.append m 0)) := by
    rintro ⟨himbal, hpos⟩
    dsimp [additiveImbalance] at himbal
    rw [hcharge] at himbal
    have heq : (0 : ℤ) = (additiveLeftCharge S (Fin.append m 0) : ℤ) := sub_eq_zero.mp himbal
    have : additiveLeftCharge S (Fin.append m 0) = 0 := Nat.cast_injective heq.symm
    rw [this] at hpos
    exact lt_irrefl 0 hpos
  simp [hcond]

private theorem realFastPolynomial_coeff {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℝ) (m : Fin n →₀ ℕ) :
    (realFastPolynomial N c).coeff m = if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let S : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · simp only [hN, ↓reduceIte]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ hμ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · simp only [hN, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [S] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

private theorem realFastPolynomial_coeff_nonneg {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℝ)
    (hc : ∀ ν, 0 ≤ c ν) (m : Fin n →₀ ℕ) :
    0 ≤ (realFastPolynomial N c).coeff m := by
  rw [realFastPolynomial_coeff]
  split_ifs with h
  · exact hc _
  · exact le_rfl

private theorem coeff_mul_nonneg {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (hP : ∀ m, 0 ≤ P.coeff m) (hQ : ∀ m, 0 ≤ Q.coeff m) (m : Fin n →₀ ℕ) :
    0 ≤ (P * Q).coeff m := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (hP p.1) (hQ p.2)

private theorem coeff_pow_nonneg {n : ℕ} (T : MvPolynomial (Fin n) ℝ)
    (hT : ∀ m, 0 ≤ T.coeff m) (k : ℕ) (m : Fin n →₀ ℕ) :
    0 ≤ (T ^ k).coeff m := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg (T ^ k) T ih hT m

private theorem eval₂_last_monomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (ν : Fin (n + 1) →₀ ℕ) (c : ℝ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  have hcast (i : Fin n) : g (Fin.castSucc i) = MvPolynomial.X i := by
    dsimp [g]
    split_ifs with h
    · rfl
    · exact (h i.isLt).elim
  have hlast : g (Fin.last n) = P := by
    dsimp [g]
    split_ifs with h
    · exact (lt_irrefl n h).elim
    · rfl
  have hmon : MvPolynomial.monomial f c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [f, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_fintype ν (fun i k => g i ^ k) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hcast, hlast]
      ac_rfl
    _ = MvPolynomial.monomial f c * P ^ ν (Fin.last n) := by rw [← hmon]

private lemma residualCauchyConstant_nonneg (S : AdditiveBSpec) :
    0 ≤ residualCauchyConstant S := by
  dsimp [residualCauchyConstant]
  positivity

private lemma residualFieldMajorant_nonneg (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    0 ≤ residualFieldMajorant S α := by
  dsimp [residualFieldMajorant]
  split_ifs with h
  · exact le_rfl
  · have hb : 0 ≤ S.field.bound := S.field.bound_positive.le
    have hcc : 0 ≤ residualCauchyConstant S := residualCauchyConstant_nonneg S
    have hpr : 0 ≤ S.profileRadius := S.profileRadius_positive.le
    have hsr : 0 ≤ S.stateRadius := S.stateRadius_positive.le
    positivity

private theorem compPoly_coeff_nonneg (S : AdditiveBSpec) (N : ℕ) (β : AdditiveFastIndex S → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν) (m : Fin (S.left.count + S.right.count) →₀ ℕ) :
    0 ≤ ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial N β))
      (realFastPolynomial N (residualFieldMajorant S))).coeff m := by
  classical
  let n := S.left.count + S.right.count
  let I_N : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N)
  let e (v : Fin (n + 1) → Fin (N + 1)) : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  let g (P : MvPolynomial (Fin n) ℝ) : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  let term (w : Fin (n + 1) → ℕ) (P : MvPolynomial (Fin n) ℝ) : ℝ :=
    let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => w (Fin.castSucc i))
    if f ≤ m then residualFieldMajorant S w * (P ^ (w (Fin.last n))).coeff (m - f) else 0
  have h_eval (P : MvPolynomial (Fin n) ℝ) :
      ((MvPolynomial.eval₂Hom MvPolynomial.C (g P))
        (∑ v ∈ I_N, MvPolynomial.monomial (e v) (residualFieldMajorant S (fun i => (v i).val)))).coeff m =
      ∑ v ∈ I_N, term (fun i => (v i).val) P := by
    rw [map_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [eval₂_last_monomial P (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))]
    have he_coord (i : Fin (n + 1)) :
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) i = (v i).val := by
      simp [Finsupp.equivFunOnFinite]
    have he_cast' : (fun i : Fin n => (Finsupp.equivFunOnFinite.symm (fun i => (v i).val) : Fin (n + 1) →₀ ℕ) (Fin.castSucc i)) =
        fun i => (v (Fin.castSucc i)).val := funext fun i => he_coord (Fin.castSucc i)
    have he_last : (Finsupp.equivFunOnFinite.symm (fun i : Fin (n + 1) => (v i).val) : Fin (n + 1) →₀ ℕ) (Fin.last n) =
        (v (Fin.last n)).val := he_coord (Fin.last n)
    rw [he_cast', he_last]
    dsimp [term]
    rw [MvPolynomial.coeff_monomial_mul']
  change 0 ≤ ((MvPolynomial.eval₂Hom MvPolynomial.C (g (realFastPolynomial N β)))
      (∑ v ∈ I_N, MvPolynomial.monomial (e v) (residualFieldMajorant S (fun i => (v i).val)))).coeff m
  rw [h_eval (realFastPolynomial N β)]
  apply Finset.sum_nonneg
  intro v hv
  dsimp [term]
  split_ifs with hf
  · refine mul_nonneg (residualFieldMajorant_nonneg S _) ?_
    refine coeff_pow_nonneg _ ?_ _ _
    intro a
    exact realFastPolynomial_coeff_nonneg N β hβ a
  · exact le_rfl

private lemma residualCompositionMajorant_nonneg (S : AdditiveBSpec) (β : AdditiveFastIndex S → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν) (μ : AdditiveFastIndex S) :
    0 ≤ residualCompositionMajorant S β μ :=
  compPoly_coeff_nonneg S (additiveFastDegree μ) β hβ (Finsupp.equivFunOnFinite.symm μ)

private lemma residualRecursiveBound_nonneg (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (μ : AdditiveFastIndex S) :
    0 ≤ (residualRecursiveBound S J cauchy μ).1 ∧ 0 ≤ (residualRecursiveBound S J cauchy μ).2 := by
  classical
  induction μ using (wellFounded_lt (α := AdditiveFastIndex S)).induction with
  | h μ ih =>
    let β : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
    let βc : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
    have hβ : ∀ ν, 0 ≤ β ν := by
      intro ν
      dsimp [β]
      split_ifs with h
      · exact (ih ν h).1
      · exact le_rfl
    have hβc : ∀ ν, 0 ≤ βc ν := by
      intro ν
      dsimp [βc]
      split_ifs with h
      · exact (ih ν h).2
      · exact le_rfl
    have hcomp : 0 ≤ residualCompositionMajorant S β μ :=
      residualCompositionMajorant_nonneg S β hβ μ
    have hdrift : 0 ≤ residualDriftMajorant S β βc μ := by
      dsimp [residualDriftMajorant]
      refine coeff_mul_nonneg _ _ ?_ ?_ _
      · intro a; exact realFastPolynomial_coeff_nonneg _ β hβ a
      · intro a; exact realFastPolynomial_coeff_nonneg _ βc hβc a
    rw [residualRecursiveBound, WellFounded.fix_eq]
    dsimp only
    constructor
    · split_ifs with h
      · exact mul_nonneg (hJ μ) (add_nonneg hcomp (mul_nonneg (hc μ) hdrift))
      · exact le_rfl
    · split_ifs with h
      · exact hcomp
      · exact le_rfl

private lemma cauchy_nonneg_of_antitone {radius : ℕ → ℝ}
    (hrad : ∀ k, radius (k + 1) < radius k) (k : ℕ) :
    0 ≤ 2 * (radius (k - 1) - radius k)⁻¹ := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk))
    have hlt : radius k < radius (k - 1) := by
      have := hrad (k - 1)
      rwa [hk1] at this
    have hsub : 0 < radius (k - 1) - radius k := sub_pos.mpr hlt
    exact mul_nonneg (by norm_num) (inv_pos.mpr hsub).le

private lemma cauchy_le_range_sum {radius : ℕ → ℝ} (k K : ℕ) (hk : k ≤ K) :
    2 * (radius (k - 1) - radius k)⁻¹ ≤
      ∑ j ∈ Finset.range (K + 1), |2 * (radius (j - 1) - radius j)⁻¹| := by
  have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have h1 : 2 * (radius (k - 1) - radius k)⁻¹ ≤ |2 * (radius (k - 1) - radius k)⁻¹| := le_abs_self _
  have h2 : |2 * (radius (k - 1) - radius k)⁻¹| ≤
      ∑ j ∈ Finset.range (K + 1), |2 * (radius (j - 1) - radius j)⁻¹| :=
    Finset.single_le_sum (f := fun j => |2 * (radius (j - 1) - radius j)⁻¹|)
      (fun j _ => abs_nonneg _) hk_mem
  exact h1.trans h2

private lemma pow_mul_exp_le (r : ℝ) {W : ℝ} (hr : 0 ≤ r) {b : ℝ} {n : ℕ}
    (hb : b ≤ W * (n : ℝ)) :
    r ^ n * Real.exp (b / 8) ≤ (r * Real.exp (W / 8)) ^ n := by
  have h1 : b / 8 ≤ (W / 8) * (n : ℝ) := by linarith
  have h2 : Real.exp (b / 8) ≤ Real.exp ((W / 8) * (n : ℝ)) := Real.exp_le_exp.mpr h1
  have h3 : Real.exp ((W / 8) * (n : ℝ)) = (Real.exp (W / 8)) ^ n := by
    rw [mul_comm, Real.exp_nat_mul]
  rw [h3] at h2
  have h4 : r ^ n * Real.exp (b / 8) ≤ r ^ n * (Real.exp (W / 8)) ^ n :=
    mul_le_mul_of_nonneg_left h2 (pow_nonneg hr _)
  rw [← mul_pow] at h4
  exact h4

private lemma pow_add_one_le_of_mul_le {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : x * (K : ℝ) ≤ 1 / 2) :
    ∀ k ≤ K, (1 + x) ^ k ≤ 1 + 2 * (k : ℝ) * x := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk_le : k ≤ K := Nat.le_of_lt hk
    have ih_k := ih hk_le
    have h1x_pos : 0 ≤ 1 + x := by linarith
    calc (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := by rw [pow_succ]
      _ ≤ (1 + 2 * (k : ℝ) * x) * (1 + x) := mul_le_mul_of_nonneg_right ih_k h1x_pos
      _ = 1 + (2 * (k : ℝ) + 1) * x + 2 * (k : ℝ) * x ^ 2 := by ring
      _ ≤ 1 + 2 * ((k + 1 : ℕ) : ℝ) * x := by
        push_cast
        have : 2 * (k : ℝ) * x ^ 2 ≤ x := by
          by_cases hx0 : x = 0
          · rw [hx0]; simp
          · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
            have hk_lt : (k : ℝ) < (K : ℝ) := by
              exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
            have : 2 * (k : ℝ) * x ≤ 1 := by
              calc 2 * (k : ℝ) * x ≤ 2 * ((K : ℝ) * x) := by
                     nlinarith
                   _ = 2 * (x * (K : ℝ)) := by ring
                   _ ≤ 2 * (1 / 2) := by linarith
                   _ = 1 := by norm_num
            calc 2 * (k : ℝ) * x ^ 2 = (2 * (k : ℝ) * x) * x := by ring
              _ ≤ 1 * x := mul_le_mul_of_nonneg_right this hx
              _ = x := one_mul x
        linarith

private lemma inv_one_sub_pow_sub_one_le {s : ℝ} (hs : 0 ≤ s) {K : ℕ}
    (hK : s ≤ 1 / (4 * (K : ℝ) + 4)) (k : ℕ) (hk : k ≤ K) :
    (1 - s)⁻¹ ^ k - 1 ≤ 4 * (k : ℝ) * s := by
  have hK_pos : 0 < 4 * (K : ℝ) + 4 := by positivity
  have hs_le_half : s ≤ 1 / 2 := by
    have : (4 : ℝ) ≤ 4 * (K : ℝ) + 4 := by
      have : 0 ≤ 4 * (K : ℝ) := by positivity
      linarith
    have : 1 / (4 * (K : ℝ) + 4) ≤ 1 / 4 := by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsub_pos : 0 < 1 - s := by linarith
  have hsub_ge : 1 / 2 ≤ 1 - s := by linarith
  set x := (1 - s)⁻¹ - 1 with hx_def
  have hx_eq : x = s / (1 - s) := by
    have : (1 - s) ≠ 0 := ne_of_gt hsub_pos
    rw [hx_def]
    field_simp
    ring
  have hx_nonneg : 0 ≤ x := by
    rw [hx_eq]
    exact div_nonneg hs hsub_pos.le
  have hx_le_2s : x ≤ 2 * s := by
    rw [hx_eq]
    have : s / (1 - s) ≤ s / (1 / 2) := div_le_div_of_nonneg_left hs (by norm_num) hsub_ge
    linarith
  have hxK : x * (K : ℝ) ≤ 1 / 2 := by
    calc x * (K : ℝ) ≤ (2 * s) * (K : ℝ) := mul_le_mul_of_nonneg_right hx_le_2s (Nat.cast_nonneg _)
      _ = 2 * (K : ℝ) * s := by ring
      _ ≤ 2 * (K : ℝ) * (1 / (4 * (K : ℝ) + 4)) := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = (2 * (K : ℝ)) / (4 * (K : ℝ) + 4) := by ring
      _ ≤ 1 / 2 := by
        rw [div_le_iff₀ hK_pos]
        linarith
  have h1x : 1 + x = (1 - s)⁻¹ := by
    rw [hx_def]
    ring
  have hpow := pow_add_one_le_of_mul_le hx_nonneg hxK k hk
  rw [h1x] at hpow
  calc (1 - s)⁻¹ ^ k - 1 ≤ 2 * (k : ℝ) * x := by linarith
    _ ≤ 2 * (k : ℝ) * (2 * s) := mul_le_mul_of_nonneg_left hx_le_2s (by positivity)
    _ = 4 * (k : ℝ) * s := by ring

/-- Assembly of `exists_residual_majorants` from the weighted kernel bound, the side bounds by
the recursive majorant, and the fixed-side sums of the recursive majorant.
Source: `06-additive.tex:316–430`. -/
theorem exists_residual_majorants_of_parts :
    ∃ cs cf : AdditiveBRoomData → ℝ, (∀ D, 0 < cs D ∧ cs D ≤ 1 / 64) ∧
      (∀ D, 0 < cf D ∧ cf D ≤ 1 / 64) ∧ ∀ S : AdditiveBSpec, ∃ θ : ℝ, 1 < θ ∧
      ∀ G : AdditiveLateralGeometry, StandardGeometry G → θ ≤ G.threshold →
      ∀ profileRadius parameterRadius : ℝ, 0 < profileRadius →
        profileRadius ≤ cs (additiveBRoomData S) * min 1 S.profileRadius →
        0 < parameterRadius → parameterRadius ≤ S.parameterRadius →
      ∀ C : ResidualCoefficients S G profileRadius parameterRadius (S.stateRadius / 2),
        Nonempty (ResidualMajorants S G profileRadius parameterRadius
          (cs (additiveBRoomData S) * S.stateRadius) (cf (additiveBRoomData S) * S.profileRadius)
          C.transformCoefficient C.driftCoefficient) := by
  refine ⟨room_cs, room_cf, fun D => ⟨room_cs_pos D, room_cs_le_64 D⟩,
    fun D => ⟨room_cf_pos D, room_cf_le_64 D⟩, ?_⟩
  intro S
  let D := additiveBRoomData S
  let θ₀ := kernelθ₀ D
  let C₀ := kernelC₀ D
  let J₄ := kernelJ₄ D
  have hdata := kernel_data_spec D
  have hC₀_pos : 0 < C₀ := hdata.1
  have hC₀_nonneg : 0 ≤ C₀ := hC₀_pos.le
  have hθ₀_gt1 : 1 < θ₀ := hdata.2.1
  have hJ₄ := hdata.2.2
  refine ⟨max θ₀ 2, lt_max_of_lt_left hθ₀_gt1, ?_⟩
  intro G hG hθG profileRadius parameterRadius hρP hρP_le hρη hρη_le C
  have hθ₀_le : θ₀ ≤ G.threshold := (le_max_left θ₀ 2).trans hθG
  let cs := room_cs D
  let cf := room_cf D
  let r := S.stateRadius
  let ρ := S.profileRadius
  have hr_pos : 0 < r := S.stateRadius_positive
  have hρ_pos : 0 < ρ := S.profileRadius_positive
  have hcs_pos : 0 < cs := room_cs_pos D
  have hcf_pos : 0 < cf := room_cf_pos D
  have hcs_θ : cs ≤ 1 / (4 * θ₀) := (min_le_right _ _).trans (min_le_left _ _)
  have hcs_g : cs ≤ 1 / (128 * room_g D) := (min_le_right _ _).trans (min_le_right _ _)
  have hcs_le : cs ≤ 1 / 64 := room_cs_le_64 D
  have hγ : 2 * θ₀ * profileRadius ≤ 1 := by
    have h1 : profileRadius ≤ cs := by
      calc profileRadius ≤ cs * min 1 ρ := hρP_le
        _ ≤ cs * 1 := mul_le_mul_of_nonneg_left (min_le_left 1 ρ) hcs_pos.le
        _ = cs := mul_one cs
    have h2 : profileRadius ≤ 1 / (4 * θ₀) := h1.trans hcs_θ
    calc 2 * θ₀ * profileRadius ≤ 2 * θ₀ * (1 / (4 * θ₀)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / 2 := by
        have : θ₀ ≠ 0 := by positivity
        field_simp
        ring
      _ ≤ 1 := by norm_num
  have hroom : ResidualProfileRoom S G profileRadius parameterRadius (r / 2) := by
    refine residual_profile_room S G hG profileRadius parameterRadius (r / 2) hρP ?_
    dsimp [room_g] at hcs_g
    have hg_pos : 0 < lateralProfileGrowth S.slow := by
      have := room_g_ge_one D
      positivity
    have h1 : profileRadius * lateralProfileGrowth S.slow ≤
        (1 / 128) * min 1 ρ := by
      calc profileRadius * lateralProfileGrowth S.slow
          ≤ (cs * min 1 ρ) * lateralProfileGrowth S.slow :=
            mul_le_mul_of_nonneg_right hρP_le hg_pos.le
        _ = (cs * lateralProfileGrowth S.slow) * min 1 ρ := by ring
        _ ≤ (1 / (128 * lateralProfileGrowth S.slow) * lateralProfileGrowth S.slow) * min 1 ρ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcs_g hg_pos.le) (by positivity)
        _ = (1 / 128) * min 1 ρ := by
          have hne : lateralProfileGrowth S.slow ≠ 0 := ne_of_gt hg_pos
          congr 1
          field_simp
    have hlt1 : (1 / 128 : ℝ) * min 1 ρ < ρ := by
      calc (1 / 128 : ℝ) * min 1 ρ ≤ (1 / 128 : ℝ) * ρ :=
            mul_le_mul_of_nonneg_left (min_le_right 1 ρ) (by norm_num)
        _ < 1 * ρ := mul_lt_mul_of_pos_right (by norm_num) hρ_pos
        _ = ρ := one_mul ρ
    have hlt2 : (1 / 128 : ℝ) * min 1 ρ < 1 / 4 := by
      calc (1 / 128 : ℝ) * min 1 ρ ≤ (1 / 128 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left 1 ρ) (by norm_num)
        _ = 1 / 128 := mul_one _
        _ < 1 / 4 := by norm_num
    exact lt_of_le_of_lt h1 (lt_min hlt1 hlt2)
  let radius : ℕ → ℝ := fun n => 2 * cs * r + (r / 8) / ((n : ℝ) + 1)
  have hrad0 : radius 0 ≤ r / 2 := by
    have h1 : 2 * cs * r ≤ r / 32 := by
      calc 2 * cs * r ≤ 2 * (1 / 64) * r := by
            refine mul_le_mul_of_nonneg_right ?_ hr_pos.le
            linarith [hcs_le]
        _ = r / 32 := by ring
    have h2 : radius 0 = 2 * cs * r + r / 8 := by
      dsimp [radius]
      push_cast
      ring
    calc radius 0 = 2 * cs * r + r / 8 := h2
      _ ≤ r / 32 + r / 8 := by linarith [h1]
      _ = 5 * r / 32 := by ring
      _ ≤ r / 2 := by
        have : (5 : ℝ) / 32 ≤ 1 / 2 := by norm_num
        nlinarith
  have hrad : ∀ k, 0 < radius (k + 1) ∧ radius (k + 1) < radius k := by
    intro k
    have hcs_r : 0 < 2 * cs * r := by positivity
    have hpos : 0 < (r / 8) / ((↑(k + 1) : ℝ) + 1) := by positivity
    have hlt : (r / 8) / ((↑(k + 1) : ℝ) + 1) < (r / 8) / ((k : ℝ) + 1) := by
      refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
      push_cast
      linarith
    dsimp [radius]
    exact ⟨add_pos hcs_r hpos, by linarith [hlt]⟩
  let J : AdditiveFastIndex S → ℝ := fun μ =>
    if additiveImbalance S μ ≠ 0 then
      J₄ (additiveImbalance S μ) (additiveFastPower S μ : ℝ)
        (2 * (additiveRightCharge S μ : ℝ)) (2 * (additiveLeftCharge S μ : ℝ))
    else 0
  have hJ_consts := residual_kernel_constants S C₀ hC₀_pos J₄ (by
    intro Δ κ lamL lamR hΔ hlamL hlamR
    exact ⟨(hJ₄ Δ κ lamL lamR hΔ hlamL hlamR).1, (hJ₄ Δ κ lamL lamR hΔ hlamL hlamR).2.1⟩)
  have hJ0 : ∀ μ, 0 ≤ J μ := hJ_consts.1
  have hJpure_row : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀ := hJ_consts.2.1
  have hJpure_col : ∀ μ, residualRightPart μ = 0 → J μ ≤ C₀ := hJ_consts.2.2.1
  have hJrow : ∀ (m : Fin S.left.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ,
      residualLeftPart μ ≤ m → N ≤ ∑ j, residualRightPart μ j → J μ ≤ ε := hJ_consts.2.2.2.1
  have hJcol : ∀ (n : Fin S.right.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ,
      residualRightPart μ ≤ n → N ≤ ∑ i, residualLeftPart μ i → J μ ≤ ε := hJ_consts.2.2.2.2
  have hJ_bound : ∀ μ, additiveImbalance S μ ≠ 0 →
      ResidualKernelBound G θ₀ (additiveImbalance S μ) (additiveFastPower S μ : ℝ)
        (2 * (additiveRightCharge S μ : ℝ)) (2 * (additiveLeftCharge S μ : ℝ)) (J μ) := by
    intro μ hΔ
    dsimp [J]
    rw [ite_eq_left hΔ]
    exact (hJ₄ (additiveImbalance S μ) (additiveFastPower S μ : ℝ)
      (2 * (additiveRightCharge S μ : ℝ)) (2 * (additiveLeftCharge S μ : ℝ)) hΔ
      (rates_of_charges S μ).1 (rates_of_charges S μ).2).2.2 G hG hθ₀_le
  let deg_row : AdditiveFastIndex S → ℕ := fun μ => ∑ i, residualLeftPart μ i
  let cauchy_row : AdditiveFastIndex S → ℝ := fun μ =>
    2 * (radius (deg_row μ - 1) - radius (deg_row μ))⁻¹
  let b_row := residualRecursiveBound S J cauchy_row
  let deg_col : AdditiveFastIndex S → ℕ := fun μ => ∑ j, residualRightPart μ j
  let cauchy_col : AdditiveFastIndex S → ℝ := fun μ =>
    2 * (radius (deg_col μ - 1) - radius (deg_col μ))⁻¹
  let b_col := residualRecursiveBound S J cauchy_col
  have hside_row := residual_side_bounds S G hG θ₀ hθ₀_le profileRadius parameterRadius
    hρP hγ hρη hρη_le hroom C J hJ0 hJ_bound true radius hrad0 hrad
  have hside_col := residual_side_bounds S G hG θ₀ hθ₀_le profileRadius parameterRadius
    hρP hγ hρη hρη_le hroom C J hJ0 hJ_bound false radius hrad0 hrad
  have hc_row : ∀ μ, 0 ≤ cauchy_row μ := fun μ =>
    cauchy_nonneg_of_antitone (fun k => (hrad k).2) (deg_row μ)
  have hc_col : ∀ μ, 0 ≤ cauchy_col μ := fun μ =>
    cauchy_nonneg_of_antitone (fun k => (hrad k).2) (deg_col μ)
  have hcrow : ∀ m : Fin S.left.count → ℕ, ∃ C : ℝ, ∀ μ, residualLeftPart μ ≤ m →
      cauchy_row μ ≤ C := by
    intro m
    let K := ∑ i, m i
    refine ⟨∑ j ∈ Finset.range (K + 1), |2 * (radius (j - 1) - radius j)⁻¹|, ?_⟩
    intro μ hμ
    have hdeg : deg_row μ ≤ K := Finset.sum_le_sum (fun i _ => hμ i)
    exact cauchy_le_range_sum (deg_row μ) K hdeg
  have hccol : ∀ n : Fin S.right.count → ℕ, ∃ C : ℝ, ∀ μ, residualRightPart μ ≤ n →
      cauchy_col μ ≤ C := by
    intro n
    let K := ∑ j, n j
    refine ⟨∑ j ∈ Finset.range (K + 1), |2 * (radius (j - 1) - radius j)⁻¹|, ?_⟩
    intro μ hμ
    have hdeg : deg_col μ ≤ K := Finset.sum_le_sum (fun j _ => hμ j)
    exact cauchy_le_range_sum (deg_col μ) K hdeg
  let y := cf * ρ * Real.exp (room_W D / 8)
  have hy : 0 < y := by positivity
  have hc_eq : residualCauchyConstant S = room_c D := (room_c_spec S).symm
  have hβ_eq : S.field.bound / r = room_β D := (room_β_spec S).symm
  have hcf_div : cf ≤ room_ε D * Real.exp (-(room_W D) / 8) / (room_c D * (4 * room_k D + 4)) :=
    min_le_right _ _
  have hs_bound : residualCauchyConstant S * y / ρ ≤ room_ε D / (4 * room_k D + 4) := by
    dsimp [y]
    rw [hc_eq]
    have h1 : room_c D * (cf * ρ * Real.exp (room_W D / 8)) / ρ =
        room_c D * cf * Real.exp (room_W D / 8) := by
      have : ρ ≠ 0 := ne_of_gt hρ_pos
      field_simp
    rw [h1]
    have hc_pos := room_c_pos D
    have hW_pos : 0 < Real.exp (room_W D / 8) := Real.exp_pos _
    have hcf_le' : cf * Real.exp (room_W D / 8) ≤
        (room_ε D * Real.exp (-(room_W D) / 8) / (room_c D * (4 * room_k D + 4))) *
          Real.exp (room_W D / 8) :=
      mul_le_mul_of_nonneg_right hcf_div hW_pos.le
    have h_exp_mul : Real.exp (-(room_W D) / 8) * Real.exp (room_W D / 8) = 1 := by
      rw [← Real.exp_add]
      have : -(room_W D) / 8 + room_W D / 8 = 0 := by ring
      rw [this, Real.exp_zero]
    calc room_c D * cf * Real.exp (room_W D / 8)
        = room_c D * (cf * Real.exp (room_W D / 8)) := by ring
      _ ≤ room_c D * ((room_ε D * Real.exp (-(room_W D) / 8) /
            (room_c D * (4 * room_k D + 4))) * Real.exp (room_W D / 8)) :=
          mul_le_mul_of_nonneg_left hcf_le' hc_pos.le
      _ = room_ε D / (4 * room_k D + 4) := by
        have hne_c : room_c D ≠ 0 := ne_of_gt hc_pos
        have hk_pos : 0 < 4 * room_k D + 4 := by dsimp [room_k]; positivity
        have hne_k : 4 * room_k D + 4 ≠ 0 := ne_of_gt hk_pos
        have h_exp_mul' : Real.exp (-(room_W D) / 8) * Real.exp (room_W D / 8) = 1 := h_exp_mul
        have hdiv : room_c D * ((room_ε D * Real.exp (-(room_W D) / 8) /
              (room_c D * (4 * room_k D + 4))) * Real.exp (room_W D / 8)) =
            (room_c D * (room_ε D * (Real.exp (-(room_W D) / 8) * Real.exp (room_W D / 8)))) /
              (room_c D * (4 * room_k D + 4)) := by ring
        rw [hdiv, h_exp_mul']
        rw [mul_one]
        exact mul_div_mul_left (room_ε D) (4 * room_k D + 4) hne_c
  have hs_nonneg : 0 ≤ residualCauchyConstant S * y / ρ := by
    have : 0 ≤ residualCauchyConstant S := (room_c_pos D).le
    positivity
  let K := S.left.count + S.right.count + 1
  have hK_eq : (K : ℝ) = room_k D := rfl
  have hs_K : residualCauchyConstant S * y / ρ ≤ 1 / (4 * (K : ℝ) + 4) := by
    rw [hK_eq]
    calc residualCauchyConstant S * y / ρ ≤ room_ε D / (4 * room_k D + 4) := hs_bound
      _ ≤ 1 / (4 * room_k D + 4) := by
        refine div_le_div_of_nonneg_right (room_ε_le_one D) ?_
        dsimp [room_k]; positivity
  have hpow_sub_R : (1 - residualCauchyConstant S * y / ρ)⁻¹ ^ S.right.count - 1 ≤ room_ε D := by
    have hk_le : S.right.count ≤ K := by
      dsimp [K]
      omega
    have hinv := inv_one_sub_pow_sub_one_le hs_nonneg hs_K S.right.count hk_le
    calc (1 - residualCauchyConstant S * y / ρ)⁻¹ ^ S.right.count - 1
        ≤ 4 * (S.right.count : ℝ) * (residualCauchyConstant S * y / ρ) := hinv
      _ ≤ 4 * (K : ℝ) * (room_ε D / (4 * room_k D + 4)) := by
        refine mul_le_mul ?_ hs_bound hs_nonneg ?_
        · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk_le) (by norm_num)
        · positivity
      _ = ((4 * room_k D) / (4 * room_k D + 4)) * room_ε D := by
        rw [← hK_eq]
        ring
      _ ≤ 1 * room_ε D := by
        refine mul_le_mul_of_nonneg_right ?_ (room_ε_pos D).le
        rw [div_le_iff₀ (by dsimp [room_k]; positivity)]
        linarith
      _ = room_ε D := one_mul _
  have hpow_sub_L : (1 - residualCauchyConstant S * y / ρ)⁻¹ ^ S.left.count - 1 ≤ room_ε D := by
    have hk_le : S.left.count ≤ K := by
      dsimp [K]
      omega
    have hinv := inv_one_sub_pow_sub_one_le hs_nonneg hs_K S.left.count hk_le
    calc (1 - residualCauchyConstant S * y / ρ)⁻¹ ^ S.left.count - 1
        ≤ 4 * (S.left.count : ℝ) * (residualCauchyConstant S * y / ρ) := hinv
      _ ≤ 4 * (K : ℝ) * (room_ε D / (4 * room_k D + 4)) := by
        refine mul_le_mul ?_ hs_bound hs_nonneg ?_
        · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk_le) (by norm_num)
        · positivity
      _ = ((4 * room_k D) / (4 * room_k D + 4)) * room_ε D := by
        rw [← hK_eq]
        ring
      _ ≤ 1 * room_ε D := by
        refine mul_le_mul_of_nonneg_right ?_ (room_ε_pos D).le
        rw [div_le_iff₀ (by dsimp [room_k]; positivity)]
        linarith
      _ = room_ε D := one_mul _
  have hyc : 2 * residualCauchyConstant S * y ≤ ρ := by
    have h1 : 2 * residualCauchyConstant S * y / ρ ≤ 1 := by
      calc 2 * residualCauchyConstant S * y / ρ
          = 2 * (residualCauchyConstant S * y / ρ) := by ring
        _ ≤ 2 * (1 / (4 * (K : ℝ) + 4)) :=
            mul_le_mul_of_nonneg_left hs_K (by norm_num)
        _ ≤ 2 * (1 / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have : 0 ≤ 4 * (K : ℝ) := by positivity
          linarith
        _ = 1 / 2 := by norm_num
        _ ≤ 1 := by norm_num
    calc 2 * residualCauchyConstant S * y
        = (2 * residualCauchyConstant S * y / ρ) * ρ := by
          rw [div_mul_cancel₀ _ (ne_of_gt hρ_pos)]
      _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right h1 hρ_pos.le
      _ = ρ := one_mul ρ
  have hε_bound1 : room_ε D ≤ 1 / (8 * room_c D * C₀ * room_β D) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hε_bound2 : room_ε D ≤ cs / (16 * C₀ * room_β D) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hB_pos : 0 < S.field.bound := S.field.bound_positive
  have hC0 : 0 ≤ 8 * C₀ * S.field.bound := by
    have : 0 ≤ C₀ := hC₀_nonneg
    have : 0 ≤ S.field.bound := hB_pos.le
    positivity
  have hsmall_row : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / ρ)⁻¹ ^ S.right.count - 1) ≤
        r / residualCauchyConstant S := by
    calc 8 * C₀ * S.field.bound *
          ((1 - residualCauchyConstant S * y / ρ)⁻¹ ^ S.right.count - 1)
        ≤ 8 * C₀ * S.field.bound * room_ε D :=
          mul_le_mul_of_nonneg_left hpow_sub_R hC0
      _ ≤ 8 * C₀ * S.field.bound * (1 / (8 * room_c D * C₀ * room_β D)) :=
          mul_le_mul_of_nonneg_left hε_bound1 hC0
      _ = r / residualCauchyConstant S := by
        rw [← hc_eq, ← hβ_eq]
        have hne1 : C₀ ≠ 0 := ne_of_gt hC₀_pos
        have hne2 : residualCauchyConstant S ≠ 0 := ne_of_gt (room_c_pos D)
        have hne3 : S.field.bound ≠ 0 := ne_of_gt S.field.bound_positive
        have hne4 : r ≠ 0 := ne_of_gt hr_pos
        field_simp
  have hsmall_col : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / ρ)⁻¹ ^ S.left.count - 1) ≤
        r / residualCauchyConstant S := by
    calc 8 * C₀ * S.field.bound *
          ((1 - residualCauchyConstant S * y / ρ)⁻¹ ^ S.left.count - 1)
        ≤ 8 * C₀ * S.field.bound * room_ε D :=
          mul_le_mul_of_nonneg_left hpow_sub_L hC0
      _ ≤ 8 * C₀ * S.field.bound * (1 / (8 * room_c D * C₀ * room_β D)) :=
          mul_le_mul_of_nonneg_left hε_bound1 hC0
      _ = r / residualCauchyConstant S := by
        rw [← hc_eq, ← hβ_eq]
        have hne1 : C₀ ≠ 0 := ne_of_gt hC₀_pos
        have hne2 : residualCauchyConstant S ≠ 0 := ne_of_gt (room_c_pos D)
        have hne3 : S.field.bound ≠ 0 := ne_of_gt S.field.bound_positive
        have hne4 : r ≠ 0 := ne_of_gt hr_pos
        field_simp
  have hrow_sums := residual_row_sums S J cauchy_row hJ0 hc_row C₀ hC₀_nonneg
    hJpure_row hJrow hcrow y hy hyc hsmall_row
  have hcol_sums := residual_column_sums S J cauchy_col hJ0 hc_col C₀ hC₀_nonneg
    hJpure_col hJcol hccol y hy hyc hsmall_col
  let Mr : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ := fun m n =>
    let μ := Fin.append m n
    ((b_row μ).1 + (b_row μ).2) *
      Real.exp (((additiveLeftCharge S μ : ℝ) + (additiveRightCharge S μ : ℝ)) / 8)
  let Mc : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ := fun m n =>
    let μ := Fin.append m n
    ((b_col μ).1 + (b_col μ).2) *
      Real.exp (((additiveLeftCharge S μ : ℝ) + (additiveRightCharge S μ : ℝ)) / 8)
  let M : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ := fun m n =>
    min (Mr m n) (Mc m n)
  have hb_row_nonneg (μ : AdditiveFastIndex S) : 0 ≤ (b_row μ).1 ∧ 0 ≤ (b_row μ).2 :=
    residualRecursiveBound_nonneg S J cauchy_row hJ0 hc_row μ
  have hb_col_nonneg (μ : AdditiveFastIndex S) : 0 ≤ (b_col μ).1 ∧ 0 ≤ (b_col μ).2 :=
    residualRecursiveBound_nonneg S J cauchy_col hJ0 hc_col μ
  have hM_nonneg (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) : 0 ≤ M m n := by
    dsimp [M, Mr, Mc]
    refine le_min ?_ ?_
    · have h := hb_row_nonneg (Fin.append m n)
      exact mul_nonneg (add_nonneg h.1 h.2) (Real.exp_pos _).le
    · have h := hb_col_nonneg (Fin.append m n)
      exact mul_nonneg (add_nonneg h.1 h.2) (Real.exp_pos _).le
  have hdom_sub_row (μ : AdditiveFastIndex S) (upper : Bool) (q R : ℝ) :
      additiveBParameterDomain G S profileRadius parameterRadius (2 * (cs * r)) upper q R ⊆
        additiveBParameterDomain G S profileRadius parameterRadius (radius (deg_row μ)) upper q R := by
    refine additiveBParameterDomain_mono G S profileRadius parameterRadius (2 * (cs * r))
      (radius (deg_row μ)) ?_ upper q R
    dsimp [radius]
    have : 0 ≤ (r / 8) / ((deg_row μ : ℝ) + 1) := by positivity
    linarith
  have hdom_sub_col (μ : AdditiveFastIndex S) (upper : Bool) (q R : ℝ) :
      additiveBParameterDomain G S profileRadius parameterRadius (2 * (cs * r)) upper q R ⊆
        additiveBParameterDomain G S profileRadius parameterRadius (radius (deg_col μ)) upper q R := by
    refine additiveBParameterDomain_mono G S profileRadius parameterRadius (2 * (cs * r))
      (radius (deg_col μ)) ?_ upper q R
    dsimp [radius]
    have : 0 ≤ (r / 8) / ((deg_col μ : ℝ) + 1) := by positivity
    linarith
  have hmajorizes : ∀ upper q R m n x, G.threshold < q → 4 * q < R →
      x ∈ additiveBParameterDomain G S profileRadius parameterRadius (2 * (cs * r)) upper q R →
      ‖C.transformCoefficient upper q R (Fin.append m n) x‖ +
        ‖C.driftCoefficient upper q R (Fin.append m n) x‖ ≤ M m n := by
    intro upper q R m n x hq hR hx
    let μ := Fin.append m n
    have hx_row := hdom_sub_row μ upper q R hx
    have hx_col := hdom_sub_col μ upper q R hx
    have hr_bounds := hside_row upper q R μ x hq hR hx_row
    have hc_bounds := hside_col upper q R μ x hq hR hx_col
    have hwt := residualIndexWeight_le G hG S upper q R μ x.1.2.1
    have hMr : ‖C.transformCoefficient upper q R μ x‖ +
        ‖C.driftCoefficient upper q R μ x‖ ≤ Mr m n := by
      have h1 := add_le_add hr_bounds.1 hr_bounds.2
      have h_sum : ‖C.transformCoefficient upper q R μ x‖ +
          ‖C.driftCoefficient upper q R μ x‖ ≤
          ((b_row μ).1 + (b_row μ).2) * residualIndexWeight G S upper q R μ x.1.2.1 := by
        have : (b_row μ).1 * residualIndexWeight G S upper q R μ x.1.2.1 +
            (b_row μ).2 * residualIndexWeight G S upper q R μ x.1.2.1 =
            ((b_row μ).1 + (b_row μ).2) * residualIndexWeight G S upper q R μ x.1.2.1 := by ring
        exact h1.trans_eq this
      have h4 : ((b_row μ).1 + (b_row μ).2) * residualIndexWeight G S upper q R μ x.1.2.1 ≤
          Mr m n := by
        dsimp [Mr]
        exact mul_le_mul_of_nonneg_left hwt (add_nonneg (hb_row_nonneg μ).1 (hb_row_nonneg μ).2)
      exact h_sum.trans h4
    have hMc : ‖C.transformCoefficient upper q R μ x‖ +
        ‖C.driftCoefficient upper q R μ x‖ ≤ Mc m n := by
      have h1 := add_le_add hc_bounds.1 hc_bounds.2
      have h_sum : ‖C.transformCoefficient upper q R μ x‖ +
          ‖C.driftCoefficient upper q R μ x‖ ≤
          ((b_col μ).1 + (b_col μ).2) * residualIndexWeight G S upper q R μ x.1.2.1 := by
        have : (b_col μ).1 * residualIndexWeight G S upper q R μ x.1.2.1 +
            (b_col μ).2 * residualIndexWeight G S upper q R μ x.1.2.1 =
            ((b_col μ).1 + (b_col μ).2) * residualIndexWeight G S upper q R μ x.1.2.1 := by ring
        exact h1.trans_eq this
      have h4 : ((b_col μ).1 + (b_col μ).2) * residualIndexWeight G S upper q R μ x.1.2.1 ≤
          Mc m n := by
        dsimp [Mc]
        exact mul_le_mul_of_nonneg_left hwt (add_nonneg (hb_col_nonneg μ).1 (hb_col_nonneg μ).2)
      exact h_sum.trans h4
    dsimp [M]
    exact le_min hMr hMc
  have hrows_sum : ∀ m, Summable (fun n => (cf * ρ) ^ (∑ i, n i) * M m n) := by
    intro m
    have hbound (n : Fin S.right.count → ℕ) :
        (cf * ρ) ^ (∑ i, n i) * M m n ≤
          Real.exp ((additiveLeftCharge S (Fin.append m (0 : Fin S.right.count → ℕ)) : ℝ) / 8) *
            (y ^ (∑ j, n j) * (b_row (Fin.append m n)).1 +
             y ^ (∑ j, n j) * (b_row (Fin.append m n)).2) := by
      let μ := Fin.append m n
      have hM_le : M m n ≤ Mr m n := min_le_left _ _
      have hprod : (cf * ρ) ^ (∑ i, n i) * M m n ≤ (cf * ρ) ^ (∑ i, n i) * Mr m n :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
      have hcharge_L : (additiveLeftCharge S μ : ℝ) =
          (additiveLeftCharge S (Fin.append m (0 : Fin S.right.count → ℕ)) : ℝ) := by
        rw [additiveLeftCharge_eq_append, additiveLeftCharge_eq_append]
      have hcharge_R := additiveRightCharge_le_W_mul S m n
      have hexp_split : Real.exp (((additiveLeftCharge S μ : ℝ) + (additiveRightCharge S μ : ℝ)) / 8) =
          Real.exp ((additiveLeftCharge S μ : ℝ) / 8) *
          Real.exp ((additiveRightCharge S μ : ℝ) / 8) := by
        rw [add_div, Real.exp_add]
      have hpow_exp := pow_mul_exp_le (cf * ρ) (by positivity) hcharge_R
      calc (cf * ρ) ^ (∑ i, n i) * M m n ≤ (cf * ρ) ^ (∑ i, n i) * Mr m n := hprod
        _ = ((b_row μ).1 + (b_row μ).2) *
              Real.exp ((additiveLeftCharge S μ : ℝ) / 8) *
              ((cf * ρ) ^ (∑ i, n i) * Real.exp ((additiveRightCharge S μ : ℝ) / 8)) := by
          dsimp [Mr, μ]
          rw [hexp_split]
          ring
        _ ≤ ((b_row μ).1 + (b_row μ).2) *
              Real.exp ((additiveLeftCharge S μ : ℝ) / 8) *
              ((cf * ρ * Real.exp (room_W D / 8)) ^ (∑ i, n i)) := by
          refine mul_le_mul_of_nonneg_left hpow_exp ?_
          have h := hb_row_nonneg μ
          exact mul_nonneg (add_nonneg h.1 h.2) (Real.exp_pos _).le
        _ = Real.exp ((additiveLeftCharge S (Fin.append m 0) : ℝ) / 8) *
              (y ^ (∑ j, n j) * (b_row μ).1 + y ^ (∑ j, n j) * (b_row μ).2) := by
          rw [hcharge_L]
          dsimp [y]
          ring
    have hsum_add : Summable (fun n =>
        y ^ (∑ j, n j) * (b_row (Fin.append m n)).1 +
        y ^ (∑ j, n j) * (b_row (Fin.append m n)).2) :=
      Summable.add (hrow_sums.1 m).1 (hrow_sums.1 m).2
    have hsum_mul : Summable (fun n =>
        Real.exp ((additiveLeftCharge S (Fin.append m 0) : ℝ) / 8) *
          (y ^ (∑ j, n j) * (b_row (Fin.append m n)).1 +
           y ^ (∑ j, n j) * (b_row (Fin.append m n)).2)) :=
      Summable.mul_left _ hsum_add
    exact Summable.of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg (mul_nonneg hcf_pos.le hρ_pos.le) _) (hM_nonneg m n))
      hbound hsum_mul
  have hcols_sum : ∀ n, Summable (fun m => (cf * ρ) ^ (∑ i, m i) * M m n) := by
    intro n
    have hbound (m : Fin S.left.count → ℕ) :
        (cf * ρ) ^ (∑ i, m i) * M m n ≤
          Real.exp ((additiveRightCharge S (Fin.append (0 : Fin S.left.count → ℕ) n) : ℝ) / 8) *
            (y ^ (∑ i, m i) * (b_col (Fin.append m n)).1 +
             y ^ (∑ i, m i) * (b_col (Fin.append m n)).2) := by
      let μ := Fin.append m n
      have hM_le : M m n ≤ Mc m n := min_le_right _ _
      have hprod : (cf * ρ) ^ (∑ i, m i) * M m n ≤ (cf * ρ) ^ (∑ i, m i) * Mc m n :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
      have hcharge_R : (additiveRightCharge S μ : ℝ) =
          (additiveRightCharge S (Fin.append (0 : Fin S.left.count → ℕ) n) : ℝ) := by
        rw [additiveRightCharge_eq_append, additiveRightCharge_eq_append]
      have hcharge_L := additiveLeftCharge_le_W_mul S m n
      have hexp_split : Real.exp (((additiveLeftCharge S μ : ℝ) + (additiveRightCharge S μ : ℝ)) / 8) =
          Real.exp ((additiveLeftCharge S μ : ℝ) / 8) *
          Real.exp ((additiveRightCharge S μ : ℝ) / 8) := by
        rw [add_div, Real.exp_add]
      have hpow_exp := pow_mul_exp_le (cf * ρ) (by positivity) hcharge_L
      calc (cf * ρ) ^ (∑ i, m i) * M m n ≤ (cf * ρ) ^ (∑ i, m i) * Mc m n := hprod
        _ = ((b_col μ).1 + (b_col μ).2) *
              Real.exp ((additiveRightCharge S μ : ℝ) / 8) *
              ((cf * ρ) ^ (∑ i, m i) * Real.exp ((additiveLeftCharge S μ : ℝ) / 8)) := by
          dsimp [Mc, μ]
          rw [hexp_split]
          ring
        _ ≤ ((b_col μ).1 + (b_col μ).2) *
              Real.exp ((additiveRightCharge S μ : ℝ) / 8) *
              ((cf * ρ * Real.exp (room_W D / 8)) ^ (∑ i, m i)) := by
          refine mul_le_mul_of_nonneg_left hpow_exp ?_
          have h := hb_col_nonneg μ
          exact mul_nonneg (add_nonneg h.1 h.2) (Real.exp_pos _).le
        _ = Real.exp ((additiveRightCharge S (Fin.append 0 n) : ℝ) / 8) *
              (y ^ (∑ i, m i) * (b_col μ).1 + y ^ (∑ i, m i) * (b_col μ).2) := by
          rw [hcharge_R]
          dsimp [y]
          ring
    have hsum_add : Summable (fun m =>
        y ^ (∑ i, m i) * (b_col (Fin.append m n)).1 +
        y ^ (∑ i, m i) * (b_col (Fin.append m n)).2) :=
      Summable.add (hcol_sums.1 n).1 (hcol_sums.1 n).2
    have hsum_mul : Summable (fun m =>
        Real.exp ((additiveRightCharge S (Fin.append 0 n) : ℝ) / 8) *
          (y ^ (∑ i, m i) * (b_col (Fin.append m n)).1 +
           y ^ (∑ i, m i) * (b_col (Fin.append m n)).2)) :=
      Summable.mul_left _ hsum_add
    exact Summable.of_nonneg_of_le
      (fun m => mul_nonneg (pow_nonneg (mul_nonneg hcf_pos.le hρ_pos.le) _) (hM_nonneg m n))
      hbound hsum_mul
  have hright_pure : (∑' n, (cf * ρ) ^ (∑ i, n i) * M 0 n) ≤ (cs * r) / 8 := by
    have hbound (n : Fin S.right.count → ℕ) :
        (cf * ρ) ^ (∑ i, n i) * M 0 n ≤
          y ^ (∑ j, n j) * (b_row (Fin.append 0 n)).1 := by
      let μ := Fin.append (0 : Fin S.left.count → ℕ) n
      have hM_le : M 0 n ≤ Mr 0 n := min_le_left _ _
      have hprod : (cf * ρ) ^ (∑ i, n i) * M 0 n ≤ (cf * ρ) ^ (∑ i, n i) * Mr 0 n :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
      have hcharge_L : (additiveLeftCharge S μ : ℝ) = 0 := by
        rw [additiveLeftCharge_eq_append]
        simp
      have hsnd_zero := residualRecursiveBound_snd_pure_row S J cauchy_row n
      have hcharge_R := additiveRightCharge_le_W_mul S 0 n
      have hpow_exp := pow_mul_exp_le (cf * ρ) (by positivity) hcharge_R
      calc (cf * ρ) ^ (∑ i, n i) * M 0 n ≤ (cf * ρ) ^ (∑ i, n i) * Mr 0 n := hprod
        _ = (b_row μ).1 * ((cf * ρ) ^ (∑ i, n i) * Real.exp ((additiveRightCharge S μ : ℝ) / 8)) := by
          dsimp [Mr, μ]
          rw [hcharge_L, hsnd_zero]
          ring_nf
        _ ≤ (b_row μ).1 * ((cf * ρ * Real.exp (room_W D / 8)) ^ (∑ i, n i)) := by
          refine mul_le_mul_of_nonneg_left hpow_exp ?_
          exact (hb_row_nonneg μ).1
        _ = y ^ (∑ j, n j) * (b_row μ).1 := by
          dsimp [y]
          ring
    have htsum_le := Summable.tsum_le_tsum hbound (hrows_sum 0) (hrow_sums.1 0).1
    calc (∑' n, (cf * ρ) ^ (∑ i, n i) * M 0 n)
        ≤ ∑' n, y ^ (∑ j, n j) * (b_row (Fin.append 0 n)).1 := htsum_le
      _ ≤ 2 * C₀ * S.field.bound *
            ((1 - residualCauchyConstant S * y / ρ)⁻¹ ^ S.right.count - 1) := hrow_sums.2
      _ ≤ 2 * C₀ * S.field.bound * room_ε D :=
          mul_le_mul_of_nonneg_left hpow_sub_R (by positivity)
      _ ≤ 2 * C₀ * S.field.bound * (cs / (16 * C₀ * room_β D)) :=
          mul_le_mul_of_nonneg_left hε_bound2 (by positivity)
      _ = (cs * r) / 8 := by
        rw [← hβ_eq]
        have hne1 : C₀ ≠ 0 := ne_of_gt hC₀_pos
        have hne2 : S.field.bound ≠ 0 := ne_of_gt S.field.bound_positive
        have hne3 : r ≠ 0 := ne_of_gt hr_pos
        field_simp
        try ring
  have hleft_pure : (∑' m, (cf * ρ) ^ (∑ i, m i) * M m 0) ≤ (cs * r) / 8 := by
    have hbound (m : Fin S.left.count → ℕ) :
        (cf * ρ) ^ (∑ i, m i) * M m 0 ≤
          y ^ (∑ i, m i) * (b_col (Fin.append m 0)).1 := by
      let μ := Fin.append m (0 : Fin S.right.count → ℕ)
      have hM_le : M m 0 ≤ Mc m 0 := min_le_right _ _
      have hprod : (cf * ρ) ^ (∑ i, m i) * M m 0 ≤ (cf * ρ) ^ (∑ i, m i) * Mc m 0 :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
      have hcharge_R : (additiveRightCharge S μ : ℝ) = 0 := by
        rw [additiveRightCharge_eq_append]
        simp
      have hsnd_zero := residualRecursiveBound_snd_pure_col S J cauchy_col m
      have hcharge_L := additiveLeftCharge_le_W_mul S m 0
      have hpow_exp := pow_mul_exp_le (cf * ρ) (by positivity) hcharge_L
      calc (cf * ρ) ^ (∑ i, m i) * M m 0 ≤ (cf * ρ) ^ (∑ i, m i) * Mc m 0 := hprod
        _ = (b_col μ).1 * ((cf * ρ) ^ (∑ i, m i) * Real.exp ((additiveLeftCharge S μ : ℝ) / 8)) := by
          dsimp [Mc, μ]
          rw [hcharge_R, hsnd_zero]
          ring_nf
        _ ≤ (b_col μ).1 * ((cf * ρ * Real.exp (room_W D / 8)) ^ (∑ i, m i)) := by
          refine mul_le_mul_of_nonneg_left hpow_exp ?_
          exact (hb_col_nonneg μ).1
        _ = y ^ (∑ i, m i) * (b_col μ).1 := by
          dsimp [y]
          ring
    have htsum_le := Summable.tsum_le_tsum hbound (hcols_sum 0) (hcol_sums.1 0).1
    calc (∑' m, (cf * ρ) ^ (∑ i, m i) * M m 0)
        ≤ ∑' m, y ^ (∑ i, m i) * (b_col (Fin.append m 0)).1 := htsum_le
      _ ≤ 2 * C₀ * S.field.bound *
            ((1 - residualCauchyConstant S * y / ρ)⁻¹ ^ S.left.count - 1) := hcol_sums.2
      _ ≤ 2 * C₀ * S.field.bound * room_ε D :=
          mul_le_mul_of_nonneg_left hpow_sub_L (by positivity)
      _ ≤ 2 * C₀ * S.field.bound * (cs / (16 * C₀ * room_β D)) :=
          mul_le_mul_of_nonneg_left hε_bound2 (by positivity)
      _ = (cs * r) / 8 := by
        rw [← hβ_eq]
        have hne1 : C₀ ≠ 0 := ne_of_gt hC₀_pos
        have hne2 : S.field.bound ≠ 0 := ne_of_gt S.field.bound_positive
        have hne3 : r ≠ 0 := ne_of_gt hr_pos
        field_simp
        try ring
  exact ⟨⟨M, hM_nonneg, hmajorizes, hrows_sum, hcols_sum, hleft_pure, hright_pure⟩⟩

end Hilbert16.AdditiveB


