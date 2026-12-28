import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.EstimateTools
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealFree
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
variable {N : ℕ}


variable (q : ℕ)
variable (S' : ℝ)
variable (KJ : ℝ)
variable (KG : ℝ)
variable (CL : ℝ)
variable (CE : ℝ)
variable (C : ℝ)
variable (PJ : ℕ)
variable (PG : ℕ)
variable (DE : ℕ → ℝ)
variable (hJ : 1 ≤ J)
variable (hKJ : 0 ≤ KJ)
variable (hKG : 0 ≤ KG)
variable (hCL : 0 ≤ CL)
variable (hDE : ∀ p : ℕ, ∀ y : ℝ, 0 ≤ y → (1 + y) ^ (p + 1) ≤ DE p * Real.exp (y / 2))
variable (hDE0 : ∀ p, 0 < DE p)
variable (hCE : CE = 2 * Real.log (2 + KJ) + (PJ + 1) * CL)
variable (hCE0 : 0 ≤ CE)
variable (hC1 : 1 ≤ C)
variable (hC0 : 0 ≤ C)
variable (hCEC : CE ≤ C)
variable (hCe0 : 0 ≤ ((PJ : ℝ) + 1) * (CL + 1))
variable (H1 : ∀ u, S' < u → ∀ i,
        1 ≤ pathLog V q i u ∧ JetsAt S KJ PJ (pathLog V q i) u)
variable (H2 : ∀ u, S' < u → ∀ i l, i < l →
        1 ≤ gapFun V q i l u ∧ JetsAt S KG PG (gapFun V q i l) u)
variable (H6 : ∀ u, S' < u → ∀ i (h : i.val + 1 < m),
        0 ≤ entering V q i ∧ 0 ≤ pathLog V q (succNode i h) u ∧
        Real.log (1 + gapFun V q i (succNode i h) u) ≤
          CL * entering V q i + CL * pathLog V q (succNode i h) u)
variable (H8 : ∀ u, S' < u → ∀ i, Real.exp u ≤ pathLog V q i u)
variable (H12 : ∀ j u, S' < u → 0 < (V.path q).rate j u)

variable (hS2 : 2 ≤ S)

include q S' KJ KG CL CE C PJ PG DE hJ hKJ hKG hCL hDE hDE0 hCE hCE0 hC1 hC0 hCEC hCe0 H1 H2 H6 H8 H12 hS2 in
theorem estimate_exceptional : ∀ (j : Fin m) (h : 0 < j.val) (power : ℕ) u, S' < u →
    Real.log (2 + (V.path q).rate ⟨j.val - 1, by omega⟩ u) ≤
      C * (V.path q).enteringExceptional j +
        ((fun p => expModulus (((PJ : ℝ) + 1) * (CL + 1) * DE p) (mul_nonneg hCe0 (hDE0 p).le) Real.exp Real.tendsto_exp_atTop) power).value u * (V.path q).scale j u /
          (1 + (V.path q).referenceLog j u) ^ power :=
  fun j hj p u hu => by
    set i : Fin m := ⟨j.val - 1, by omega⟩ with hi
    have h : i.val + 1 < m := by simp only [i]; omega
    have hsucc : succNode i h = j := Fin.ext (by simp only [succNode, i]; omega)
    have hent : (V.path q).enteringExceptional j = entering V q i := by
      unfold FreePath.enteringExceptional
      split
      · rfl
      · contradiction
    rw [hent]
    obtain ⟨e0, f0, hlog⟩ := H6 u hu i h
    rw [hsucc] at f0 hlog
    obtain ⟨hfi1, hjt⟩ := H1 u hu i
    have hΛ := hjt 1 le_rfl (by omega)
    rw [iteratedDeriv_one] at hΛ
    have hΛ0 : 0 < deriv (pathLog V q i) u := H12 i u hu
    have hg0 : 0 ≤ pathLog V q i u - pathLog V q j u := by
      have := (H2 u hu i j (by rw [← hsucc]; exact succNode_lt i h)).1
      simp only [gapFun] at this; linarith
    have hx := exc_arith (P := PJ) hKJ hfi1 f0 ((le_abs_self _).trans hΛ) hΛ0.le
      (by simpa [gapFun] using hlog) (entering_ge q i) hCL hg0
    have hy := exc_err (p := p) hCe0 (hDE p) f0 (H8 u hu j)
    show Real.log (2 + deriv (pathLog V q i) u) ≤ C * entering V q i +
      ((PJ : ℝ) + 1) * (CL + 1) * DE p * Real.exp (-(Real.exp u / 2)) *
        Real.exp (pathLog V q j u) / (1 + pathLog V q j u) ^ p
    have he0 : 0 ≤ entering V q i := e0
    have : CE * entering V q i ≤ C * entering V q i := mul_le_mul_of_nonneg_right hCEC he0
    simp only [hCE] at this
    linarith

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
