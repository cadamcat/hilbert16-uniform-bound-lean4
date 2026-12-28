import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # Coordinate expansions with quantitative multilinear bounds -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped BigOperators

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {n m : ℕ}

/-- A word selects one coordinate from each multilinear input slot. -/
def coordinateWord (k : Fin m → Fin n) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin m => Fin n → 𝕜) 𝕜 :=
  (ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin m) 𝕜).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (k i))

@[simp] theorem coordinateWord_apply (k : Fin m → Fin n) (x : Fin m → Fin n → 𝕜) :
    coordinateWord k x = ∏ i, x i (k i) := rfl

theorem coordinateWord_norm_le (k : Fin m → Fin n) :
    ‖coordinateWord (𝕜 := 𝕜) k‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro x
  simp only [coordinateWord_apply, norm_prod, one_mul]
  apply Finset.prod_le_prod₀ (fun i hi => norm_nonneg _)
  intro i hi
  exact norm_le_pi_norm (x i) (k i)

def coordinateCoefficient
    (p : ContinuousMultilinearMap 𝕜 (fun _ : Fin m => Fin n → 𝕜) 𝕜)
    (k : Fin m → Fin n) : 𝕜 := p (fun i => Pi.single (k i) 1)

theorem coordinateCoefficient_norm_le
    (p : ContinuousMultilinearMap 𝕜 (fun _ : Fin m => Fin n → 𝕜) 𝕜)
    (k : Fin m → Fin n) : ‖coordinateCoefficient p k‖ ≤ ‖p‖ := by
  simpa [coordinateCoefficient] using p.le_opNorm_mul_prod_of_le
    (m := fun i => Pi.single (k i) 1) (b := fun _ => (1 : ℝ))
      (by intro i; simp [Pi.norm_single])

/-- A diagonal coefficient multiplier in word coordinates. -/
def coordinateExpansion
    (p : ContinuousMultilinearMap 𝕜 (fun _ : Fin m => Fin n → 𝕜) 𝕜)
    (w : (Fin m → Fin n) → 𝕜) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin m => Fin n → 𝕜) 𝕜 :=
  ∑ k : Fin m → Fin n, (w k * coordinateCoefficient p k) • coordinateWord k

@[simp] theorem coordinateExpansion_apply
    (p : ContinuousMultilinearMap 𝕜 (fun _ : Fin m => Fin n → 𝕜) 𝕜)
    (w : (Fin m → Fin n) → 𝕜) (x : Fin m → Fin n → 𝕜) :
    coordinateExpansion p w x =
      ∑ k : Fin m → Fin n, w k * coordinateCoefficient p k * ∏ i, x i (k i) := by
  simp [coordinateExpansion, smul_eq_mul]

/-- Expansion at the coordinate basis is the original multilinear map. -/
theorem coordinateExpansion_one
    (p : ContinuousMultilinearMap 𝕜 (fun _ : Fin m => Fin n → 𝕜) 𝕜) :
    coordinateExpansion p (fun _ => 1) = p := by
  classical
  ext x
  rw [coordinateExpansion_apply]
  have hx : x = fun i => ∑ j : Fin n, x i j • Pi.single j (1 : 𝕜) := by
    funext i j
    simp [Pi.single_apply]
  conv_rhs => rw [hx]
  rw [p.map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [p.map_smul_univ]
  simp [coordinateCoefficient, smul_eq_mul, mul_comm]

/-- The only dimension loss is the number of coordinate words. -/
theorem coordinateExpansion_norm_le
    (p : ContinuousMultilinearMap 𝕜 (fun _ : Fin m => Fin n → 𝕜) 𝕜)
    (w : (Fin m → Fin n) → 𝕜) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ k, ‖w k‖ ≤ C) :
    ‖coordinateExpansion p w‖ ≤ C * (n : ℝ) ^ m * ‖p‖ := by
  classical
  calc
    ‖coordinateExpansion p w‖ ≤
        ∑ k : Fin m → Fin n, ‖(w k * coordinateCoefficient p k) • coordinateWord k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k : Fin m → Fin n, C * ‖p‖ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_smul, norm_mul]
      calc
        ‖w k‖ * ‖coordinateCoefficient p k‖ * ‖coordinateWord (𝕜 := 𝕜) k‖ ≤
            (C * ‖p‖) * 1 :=
          mul_le_mul
            (mul_le_mul (hw k) (coordinateCoefficient_norm_le p k) (norm_nonneg _) hC)
            (coordinateWord_norm_le k) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
        _ = C * ‖p‖ := mul_one _
    _ = C * (n : ℝ) ^ m * ‖p‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      ring

#print axioms coordinateExpansion_one
#print axioms coordinateExpansion_norm_le

end Hilbert16.TerminalModels
