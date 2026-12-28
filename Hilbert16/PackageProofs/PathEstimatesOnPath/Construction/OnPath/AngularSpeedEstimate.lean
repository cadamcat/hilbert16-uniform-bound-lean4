import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxDerived
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxValues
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
variable (PV : ℕ)
variable (hW0 : 0 < W)
variable (hJ : 1 ≤ J)
variable (hS2 : 2 ≤ S)
variable (hKJ : 0 ≤ KJ)
variable (hKV : 0 ≤ KV)
variable (hKW : 0 ≤ KW)
variable (hDV : ∀ y : ℝ, 0 ≤ y → (1 + y) ^ PV ≤ DV * Real.exp (y / 2))
variable (hEerr : Eerr = 4 * (KJ * DJ + KV * DV * (W ^ 2 + W) + KW * W * DW))
variable (hDJ0 : 0 < DJ)
variable (hDV0 : 0 < DV)
variable (hDW0 : 0 < DW)
variable (hEerr0 : 0 ≤ Eerr)
variable (hsubR : ∀ j, angularRange (V.path q) j V.width S' ⊆
        angularRange (V.path q) j V.width ((V.path q).anchor - B))
variable (H3 : ∀ u, S' < u → ∀ i, 1 ≤ pathLog V q i u ∧ ∀ sign j, j ≤ i →
        VJ S (KV * pathLog V q i u * plog PV (pathLog V q i u)) (vfun V q sign j i u)
          (segOf V q j u))
variable (H8 : ∀ u, S' < u → ∀ i, Real.exp u ≤ pathLog V q i u)
variable (H9 : ∀ u, S' < u → ∀ i, pathLog V q i u / 2 ≤ deriv (pathLog V q i) u)
variable (hsetup : ∀ {j i : Fin m} {z : ℂ}, j ≤ i →
        z ∈ angularRange (V.path q) j V.width S' →
        startOf V q < z.re ∧ z.im ∈ segOf V q j z.re ∧ 0 < (V.path q).rate j z.re ∧
          0 < deriv (pathLog V q i) z.re ∧
          |z.im| * deriv (pathLog V q i) z.re ≤ W ∧ S' < z.re)

include q S' KJ KV KW DJ DV DW W Eerr PV hW0 hJ hS2 hKJ hKV hKW hDV hEerr hDJ0 hDV0 hDW0 hEerr0 hsubR H3 H8 H9 hsetup in
theorem estimate_angular_speed : ∀ sign j i z, j ≤ i → z ∈ angularRange (V.path q) j V.width S' →
    |fderiv ℝ (fun w => (((V.determination q) sign j).logarithm i w).im) z Complex.I - (V.path q).rate i z.re| ≤
      (expModulus Eerr hEerr0 id tendsto_id).value z.re * (V.path q).rate i z.re :=
  fun sign j i z hj hz => by
    obtain ⟨hu, hw, hpos, hipos, hwΛ, hu'⟩ := hsetup hj hz
    have hzD := V.domain q (first_le V q) sign j (hsubR j hz)
    have hdiff : DifferentiableAt ℝ ((V.determination q sign j).logarithm i) z :=
      (((V.determination q sign j).logarithm_smooth i).differentiableOn (by simp) z hzD)
        |>.differentiableAt ((V.determination q sign j).domain_open.mem_nhds hzD)
    rw [fderiv_im_I hdiff]
    obtain ⟨h1, hv⟩ := H3 z.re hu' i
    have hT := taylor_consequences hS2 (vfun_smooth sign i hu) (hv sign j hj)
      (vfun_zero hu hpos i) (vfun_deriv_zero hJ hu hpos i) hw
    have hp := plog_le_mul_exp hDV h1 (H8 z.re hu' i)
    obtain ⟨-, a2, -⟩ := arith_node hKV h1 (H9 z.re hu' i) hW0.le hwΛ (plog_nonneg h1 PV) hp
    have him : |(deriv (vfun V q sign j i z.re) z.im).im - deriv (pathLog V q i) z.re| ≤
        ‖deriv (vfun V q sign j i z.re) z.im -
          Complex.I * ((deriv (pathLog V q i) z.re : ℝ) : ℂ)‖ := by
      have := Complex.abs_im_le_norm (deriv (vfun V q sign j i z.re) z.im -
        Complex.I * ((deriv (pathLog V q i) z.re : ℝ) : ℂ))
      simpa using this
    refine him.trans (hT.2.2.trans (a2.trans ?_))
    show _ ≤ Eerr * Real.exp (-(z.re / 2)) * deriv (pathLog V q i) z.re
    have hE : 4 * KV * DV * W ≤ Eerr := by
      have : 0 ≤ KJ * DJ + KV * DV * W ^ 2 + KW * W * DW := by positivity
      simp only [hEerr]; nlinarith
    have := Real.exp_pos (-(z.re / 2))
    calc 4 * KV * DV * Real.exp (-(z.re / 2)) * W * deriv (pathLog V q i) z.re
        = (4 * KV * DV * W) * (Real.exp (-(z.re / 2)) * deriv (pathLog V q i) z.re) := by
          ring
      _ ≤ Eerr * (Real.exp (-(z.re / 2)) * deriv (pathLog V q i) z.re) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = _ := by ring

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
