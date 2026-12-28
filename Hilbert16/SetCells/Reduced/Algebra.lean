import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.CommonCenter
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
/-!
# Products, inverses and powers of reduced functions

One dimension higher, reduced functions are closed under products (by
writings with a common center), inverses of nonvanishing functions,
rational powers of positive functions, and contain all coordinates.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ} (hB : ReducedAlgebra (R n))
include hB

theorem R_succ_mul {f g : Space (n + 1) → ℝ} (hf : R (n + 1) f) (hg : R (n + 1) g) :
    R (n + 1) (fun z => f z * g z) := by
  obtain ⟨k, D, hD, hcov, hCW⟩ := exists_common_center hB ![f, g]
    (fun i => by fin_cases i <;> simpa)
  refine R_succ_of_cover hD hcov (fun j => ?_)
  obtain ⟨CW⟩ := hCW j
  let h0 := (CW.W 0).congr (g := f) (fun z _ => by simp)
  let h1 := (CW.W 1).congr (g := g) (fun z _ => by simp)
  exact ⟨Writing.mul hB h0 h1 ((CW.hW 1).trans (CW.hW 0).symm)⟩

theorem R_succ_inv {f : Space (n + 1) → ℝ} (hf : R (n + 1) f) (hne : ∀ z, f z ≠ 0) :
    R (n + 1) (fun z => (f z)⁻¹) := by
  obtain ⟨k, C, hC, hcov, hW⟩ := hf
  exact R_succ_of_cover hC hcov (fun i => ⟨(hW i).some.inv hB (fun z _ => hne z)⟩)

theorem R_succ_rpow {f : Space (n + 1) → ℝ} (hf : R (n + 1) f) (hpos : ∀ z, 0 < f z) (t : ℚ) :
    R (n + 1) (fun z => f z ^ (t : ℝ)) := by
  obtain ⟨k, C, hC, hcov, hW⟩ := hf
  exact R_succ_of_cover hC hcov (fun i => ⟨(hW i).some.rpow hB (fun z _ => hpos z) t⟩)

theorem R_succ_coord (i : Fin (n + 1)) : R (n + 1) (fun z => z i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact R_succ_last hB
  · exact R_succ_lift hB (hB.coord j)

omit hB in
theorem R_succ_congr {f g : Space (n + 1) → ℝ} (hf : R (n + 1) f) (h : ∀ z, f z = g z) :
    R (n + 1) g := by
  have : f = g := funext h
  rwa [← this]

theorem R_succ_neg {f : Space (n + 1) → ℝ} (hf : R (n + 1) f) : R (n + 1) (fun z => -f z) :=
  R_succ_congr (R_succ_mul hB (R_succ_const hB (-1)) hf) (fun z => by ring)

end Hilbert16.SetCells.Reduced
