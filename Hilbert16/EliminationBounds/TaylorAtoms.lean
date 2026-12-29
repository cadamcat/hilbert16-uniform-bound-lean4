import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
noncomputable section

namespace Hilbert16.EliminationBounds

open Set Filter
open scoped ContDiff Topology

open Hilbert16.Blueprint
open Elimination

def coordinateVector {n : ℕ} (i : Fin n) : Space n :=
  Pi.single (M := fun _ : Fin n => ℝ) i 1

theorem differentiableAt_transverseCenter {n : ℕ} (slot : Fin n) (x : Space n) :
    DifferentiableAt ℝ (transverseCenter slot) x := by
  have hfun : transverseCenter slot = fun y i => if i = slot then 0 else y i := by
    funext y i
    by_cases h : i = slot <;> simp [transverseCenter, h]
  rw [hfun, differentiableAt_pi]
  intro i
  by_cases h : i = slot
  · subst i
    simp
  · simp [h]
    fun_prop

theorem ambientJet_congr_on {n : ℕ} {s : Set (Space n)} (hs : IsOpen s)
    (word : List (Fin n)) {f g : Space n → ℝ} (hfg : EqOn f g s) :
    EqOn (ambientJet word f) (ambientJet word g) s := by
  induction word generalizing f g with
  | nil => simpa [ambientJet] using hfg
  | cons i rest ih =>
      intro x hx
      have hrest : EqOn (ambientJet rest f) (ambientJet rest g) s := ih hfg
      have hEq : ambientJet rest f =ᶠ[𝓝 x] ambientJet rest g :=
        eventually_of_mem (hs.mem_nhds hx) fun y hy => hrest hy
      have hderiv := hEq.fderiv_eq (𝕜 := ℝ)
      simpa [ambientJet, coordinateVector] using
        congrArg (fun L : Space n →L[ℝ] ℝ => L (coordinateVector i)) hderiv

theorem dist_transverseCenter {n : ℕ} (slot : Fin n) (x : Space n) :
    dist x (transverseCenter slot x) = |x slot| := by
  rw [dist_eq_norm]
  have hsub : x - transverseCenter slot x = x slot • coordinateVector slot := by
    ext i
    by_cases hi : i = slot
    · subst i
      simp [transverseCenter, coordinateVector]
    · simp [transverseCenter, coordinateVector, hi]
  rw [hsub, norm_smul]
  simp [coordinateVector, Pi.norm_single, Real.norm_eq_abs]

end Hilbert16.EliminationBounds

namespace Hilbert16.Blueprint.Packages

open Filter
open Set
open scoped ContDiff Topology
open Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationBounds

end Hilbert16.Blueprint.Packages
