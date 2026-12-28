import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.EstimateTools
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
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
variable (KV : ℝ)
variable (KW : ℝ)
variable (DJ : ℝ)
variable (DV : ℝ)
variable (DW : ℝ)
variable (W : ℝ)
variable (Eerr : ℝ)
variable (PJ : ℕ)
variable (hW0 : 0 < W)
variable (hJ : 1 ≤ J)
variable (hS2 : 2 ≤ S)
variable (hKJ : 0 ≤ KJ)
variable (hKV : 0 ≤ KV)
variable (hKW : 0 ≤ KW)
variable (hDJ : ∀ y : ℝ, 0 ≤ y → (1 + y) ^ PJ ≤ DJ * Real.exp (y / 2))
variable (hEerr : Eerr = 4 * (KJ * DJ + KV * DV * (W ^ 2 + W) + KW * W * DW))
variable (hDJ0 : 0 < DJ)
variable (hDV0 : 0 < DV)
variable (hDW0 : 0 < DW)
variable (hEerr0 : 0 ≤ Eerr)
variable (H1 : ∀ u, S' < u → ∀ i,
        1 ≤ pathLog V q i u ∧ JetsAt S KJ PJ (pathLog V q i) u)
variable (H8 : ∀ u, S' < u → ∀ i, Real.exp u ≤ pathLog V q i u)
variable (H9 : ∀ u, S' < u → ∀ i, pathLog V q i u / 2 ≤ deriv (pathLog V q i) u)

include q S' KJ KV KW DJ DV DW W Eerr PJ hW0 hJ hS2 hKJ hKV hKW hDJ hEerr hDJ0 hDV0 hDW0 hEerr0 H1 H8 H9 in
theorem estimate_second_small : ∀ i u, S' < u →
    |deriv ((V.path q).rate i) u| ≤ (expModulus Eerr hEerr0 id tendsto_id).value u * ((V.path q).rate i u) ^ 2 :=
  fun i u hu => by
    obtain ⟨h1, hj⟩ := H1 u hu i
    have h2 := hj 2 (by norm_num) hS2
    have e : deriv ((V.path q).rate i) u = iteratedDeriv 2 (pathLog V q i) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
    rw [e]
    have hp := plog_le_mul_exp hDJ h1 (H8 u hu i)
    obtain ⟨-, -, a3⟩ := arith_node (w := 0) (W := W) hKJ h1 (H9 u hu i) hW0.le
      (by simp; linarith) (plog_nonneg h1 PJ) hp
    show |iteratedDeriv 2 (pathLog V q i) u| ≤
      Eerr * Real.exp (-(u / 2)) * deriv (pathLog V q i) u ^ 2
    refine h2.trans (a3.trans ?_)
    have hE : 4 * KJ * DJ ≤ Eerr := by
      have : 0 ≤ KV * DV * (W ^ 2 + W) + KW * W * DW := by positivity
      simp only [hEerr]; nlinarith
    have := Real.exp_pos (-(u / 2))
    calc 4 * KJ * DJ * Real.exp (-(u / 2)) * deriv (pathLog V q i) u ^ 2
        = (4 * KJ * DJ) * (Real.exp (-(u / 2)) * deriv (pathLog V q i) u ^ 2) := by ring
      _ ≤ Eerr * (Real.exp (-(u / 2)) * deriv (pathLog V q i) u ^ 2) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = _ := by ring

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
