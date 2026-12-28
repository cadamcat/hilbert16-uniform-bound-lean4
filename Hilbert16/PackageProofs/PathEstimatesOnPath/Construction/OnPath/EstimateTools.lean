import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary.PathHorizontalPhase
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Uniform
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.UniformBounds
/-!
# Real and angular estimates far out on each selected path

The node and gap controls, valid sufficiently far out on each path, give
every field of the path estimates from a start depending on the path, with
constants, the modulus `E e^(-u/2)` and the exceptional moduli
`E_p exp(-e^u / 2)` common to all paths.
Source: 02-flags.tex:366–407,409–553,793–835.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]

theorem entering_ge (q : ℕ) (i : Fin m) : 1 / 2 ≤ entering V q i := by
  unfold entering FreePath.exceptional
  split
  · norm_num
  · rename_i x hx
    have hx0 := (V.path q).uncapped_positive i x hx
    have h1 := log_two_ge_half
    have h2 : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log (by norm_num) (by linarith)
    linarith

theorem logarithm_eq_vfun (q : ℕ) (sign : Bool) (j i : Fin m) (z : ℂ) :
    (V.determination q sign j).logarithm i z = vfun V q sign j i z.re z.im := by
  simp only [vfun]
  congr 1
  rw [mul_comm]; exact (Complex.re_add_im z).symm

theorem mem_seg_of_range {q : ℕ} {j : Fin m} {z : ℂ}
    (hz : z ∈ angularRange (V.path q) j V.width ((V.path q).anchor - B)) :
    startOf V q < z.re ∧ z.im ∈ segOf V q j z.re := ⟨hz.1, abs_lt.1 hz.2⟩

theorem exists_ge_list (l : List ℝ) : ∃ S, ∀ x ∈ l, x ≤ S := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨max a S, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (hS x hx).trans (le_max_right _ _)


end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
