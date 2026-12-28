import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Hilbert16.TerminalModels.EulerSeries
import Hilbert16.TerminalModels.MultilinearCoordinates
import Hilbert16.TerminalModels.SeriesMultipliers
/-! # Actual Euler derivatives of coordinate monomial expansions -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped BigOperators ENNReal

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {n m : ℕ}

def eulerDirection (r x : Fin n → 𝕜) : Fin n → 𝕜 := fun j => r j * x j

theorem coordinateWord_update_euler (k : Fin m → Fin n) (r x : Fin n → 𝕜)
    (i : Fin m) :
    coordinateWord k (Function.update (fun _ => x) i (eulerDirection r x)) =
      r (k i) * coordinateWord k (fun _ => x) := by
  classical
  have heq : coordinateWord k (Function.update (fun _ => x) i (eulerDirection r x)) =
      coordinateWord k (Function.update (fun _ => x) i (r (k i) • x)) := by
    simp only [coordinateWord_apply]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp [eulerDirection, smul_eq_mul]
    · simp [h]
  rw [heq, (coordinateWord (𝕜 := 𝕜) k).map_update_smul]
  simp [smul_eq_mul]

theorem coordinateWord_euler (k : Fin m → Fin n) (r x : Fin n → 𝕜) :
    (∑ i : Fin m, coordinateWord k (Function.update (fun _ => x) i (eulerDirection r x))) =
      (∑ i, r (k i)) * coordinateWord k (fun _ => x) := by
  simp_rw [coordinateWord_update_euler]
  rw [Finset.sum_mul]

theorem coordinateExpansion_euler
    (p : ContinuousMultilinearMap 𝕜 (fun _ : Fin m => Fin n → 𝕜) 𝕜)
    (w : (Fin m → Fin n) → 𝕜) (r x : Fin n → 𝕜) :
    (∑ i : Fin m, coordinateExpansion p w
      (Function.update (fun _ => x) i (eulerDirection r x))) =
      coordinateExpansion p (fun k => (∑ i, r (k i)) * w k) (fun _ => x) := by
  classical
  simp only [coordinateExpansion, sum_apply, ContinuousMultilinearMap.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.mul_sum, coordinateWord_euler]
  ring

def coordinateEulerSeries (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜)
    (w : ∀ m : ℕ, (Fin m → Fin n) → 𝕜) (r : Fin n → 𝕜) :
    FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜 :=
  coordinateSeries p (fun m k => (∑ i, r (k i)) * w m k)

theorem coordinateSeries_derivSeries_euler
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜)
    (w : ∀ m : ℕ, (Fin m → Fin n) → 𝕜) (r x : Fin n → 𝕜) (m : ℕ) :
    (coordinateSeries p w).derivSeries m (fun _ => x) (eulerDirection r x) =
      coordinateEulerSeries p w r (1 + m) (fun _ => x) := by
  rw [derivSeries_apply_update]
  exact coordinateExpansion_euler (p (1 + m)) (w (1 + m)) r x

variable [CompleteSpace 𝕜]

/-- The coefficient Euler operator is the actual Fréchet derivative of the
analytic sum on its entire convergence ball. -/
theorem coordinateSeries_hasSum_euler
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜)
    (w : ∀ m : ℕ, (Fin m → Fin n) → 𝕜) (r x : Fin n → 𝕜)
    (hx : ‖x‖ₑ < (coordinateSeries p w).radius) :
    HasSum (fun m => coordinateEulerSeries p w r m (fun _ => x))
      (fderiv 𝕜 (coordinateSeries p w).sum x (eulerDirection r x)) := by
  have hmap := derivative_series_hasSum_direction (coordinateSeries p w) x (eulerDirection r x) hx
  have hsucc : HasSum (fun m => coordinateEulerSeries p w r (m + 1) (fun _ => x))
      (fderiv 𝕜 (coordinateSeries p w).sum x (eulerDirection r x)) :=
    hmap.congr_fun (fun m => by
      rw [coordinateSeries_derivSeries_euler]
      exact (coordinateEulerSeries p w r).congr (Nat.add_comm m 1) (by intros; rfl))
  have hzero : coordinateEulerSeries p w r 0 (fun _ => x) = 0 := by
    simp [coordinateEulerSeries, coordinateSeries, coordinateExpansion]
  have hall := HasSum.zero_add (f := fun m => coordinateEulerSeries p w r m (fun _ => x)) hsucc
  rw [hzero, zero_add] at hall
  exact hall

theorem coordinateSeries_fderiv_euler
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜)
    (w : ∀ m : ℕ, (Fin m → Fin n) → 𝕜) (r x : Fin n → 𝕜)
    (hx : ‖x‖ₑ < (coordinateSeries p w).radius) :
    fderiv 𝕜 (coordinateSeries p w).sum x (eulerDirection r x) =
      (coordinateEulerSeries p w r).sum x :=
  (coordinateSeries_hasSum_euler p w r x hx).tsum_eq.symm

#print axioms coordinateExpansion_euler
#print axioms coordinateSeries_derivSeries_euler
#print axioms coordinateSeries_fderiv_euler

end Hilbert16.TerminalModels
