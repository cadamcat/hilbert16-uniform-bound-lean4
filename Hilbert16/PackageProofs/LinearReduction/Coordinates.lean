import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences
/-! # Coordinates adapted to a limiting direction -/

noncomputable section

namespace Hilbert16.PackageProofs.LinearReduction

open Set Filter
open scoped Topology

abbrev Coordinates (n : ℕ) := Fin n → ℝ

/-- Reindex a finite coordinate space without changing its entries. -/
def spaceCongr {a b : ℕ} (h : a = b) : Coordinates a ≃L[ℝ] Coordinates b :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin b => ℝ) (finCongr h)

@[simp] theorem spaceCongr_apply {a b : ℕ} (h : a = b) (x : Coordinates a) (i : Fin b) :
    spaceCongr h x i = x (Fin.cast h.symm i) := rfl

/-- Lift a coordinate change while fixing a new first coordinate. -/
def prependEquiv {a b : ℕ} (e : Coordinates a ≃L[ℝ] Coordinates b) :
    Coordinates (a + 1) ≃L[ℝ] Coordinates (b + 1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => Fin.cons (x 0) (e (Fin.tail x))
    invFun := fun y => Fin.cons (y 0) (e.symm (Fin.tail y))
    left_inv := by intro x; simp
    right_inv := by intro y; simp
    map_add' := by
      intro x y
      have ht : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
      simp only [ht, map_add]
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    map_smul' := by
      intro c x
      have ht : Fin.tail (c • x) = c • Fin.tail x := rfl
      simp only [ht, map_smul]
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp }

@[simp] theorem prependEquiv_apply {a b : ℕ} (e : Coordinates a ≃L[ℝ] Coordinates b)
    (x : Coordinates (a + 1)) : prependEquiv e x = Fin.cons (x 0) (e (Fin.tail x)) := rfl

/-- A nonzero limiting direction determines a leading coordinate and a
complement on which that direction vanishes. -/
def directionEquiv {n : ℕ} (v : Coordinates (n + 1)) (p : Fin (n + 1)) (hp : v p ≠ 0) :
    Coordinates (n + 1) ≃L[ℝ] Coordinates (n + 1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => Fin.cons (x p / v p)
      (fun i => x (p.succAbove i) - v (p.succAbove i) * (x p / v p))
    invFun := fun y => p.insertNth (v p * y 0)
      (fun i => y i.succ + v (p.succAbove i) * y 0)
    left_inv := by
      intro x
      apply Fin.insertNth_eq_iff.mpr
      constructor
      · simp only [Fin.cons_zero]; field_simp
      · ext i
        simp [Fin.removeNth]
    right_inv := by
      intro y
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hp]
    map_add' := by
      intro x y
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [add_div] <;> ring
    map_smul' := by
      intro c x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [mul_div_assoc] <;> ring }

@[simp] theorem directionEquiv_apply {n : ℕ} (v : Coordinates (n + 1))
    (p : Fin (n + 1)) (hp : v p ≠ 0) (x : Coordinates (n + 1)) :
    directionEquiv v p hp x = Fin.cons (x p / v p)
      (fun i => x (p.succAbove i) - v (p.succAbove i) * (x p / v p)) := rfl

@[simp] theorem directionEquiv_self {n : ℕ} (v : Coordinates (n + 1))
    (p : Fin (n + 1)) (hp : v p ≠ 0) :
    directionEquiv v p hp v = Fin.cons 1 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [directionEquiv_apply, hp]

end Hilbert16.PackageProofs.LinearReduction
