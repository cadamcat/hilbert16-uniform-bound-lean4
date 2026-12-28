import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxDerived
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxValues
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.EstimateTools
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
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
variable (PW : ℕ)
variable (hW0 : 0 < W)
variable (hJ : 1 ≤ J)
variable (hS2 : 2 ≤ S)
variable (hKJ : 0 ≤ KJ)
variable (hKV : 0 ≤ KV)
variable (hKW : 0 ≤ KW)
variable (hDW : ∀ y : ℝ, 0 ≤ y → (1 + y) ^ PW ≤ DW * Real.exp (y / 2))
variable (hEerr : Eerr = 4 * (KJ * DJ + KV * DV * (W ^ 2 + W) + KW * W * DW))
variable (hDJ0 : 0 < DJ)
variable (hDV0 : 0 < DV)
variable (hDW0 : 0 < DW)
variable (hEerr0 : 0 ≤ Eerr)
variable (H1 : ∀ u, S' < u → ∀ i,
        1 ≤ pathLog V q i u ∧ JetsAt S KJ PJ (pathLog V q i) u)
variable (H4 : ∀ u, S' < u → ∀ i l, i < l → 1 ≤ gapFun V q i l u ∧ ∀ sign j, j ≤ i →
        VJ S (KW * gapFun V q i l u * plog PW (gapFun V q i l u))
          (vgap V q sign j i l u) (segOf V q j u))
variable (H8 : ∀ u, S' < u → ∀ i, Real.exp u ≤ pathLog V q i u)
variable (H9 : ∀ u, S' < u → ∀ i, pathLog V q i u / 2 ≤ deriv (pathLog V q i) u)
variable (H10 : ∀ u, S' < u → ∀ i l, i < l →
        gapFun V q i l u / 2 ≤ deriv (gapFun V q i l) u)
variable (hsetup : ∀ {j i : Fin m} {z : ℂ}, j ≤ i →
        z ∈ angularRange (V.path q) j V.width S' →
        startOf V q < z.re ∧ z.im ∈ segOf V q j z.re ∧ 0 < (V.path q).rate j z.re ∧
          0 < deriv (pathLog V q i) z.re ∧
          |z.im| * deriv (pathLog V q i) z.re ≤ W ∧ S' < z.re)

include q S' KJ KV KW DJ DV DW W Eerr PJ PW hW0 hJ hS2 hKJ hKV hKW hDW hEerr hDJ0 hDV0 hDW0 hEerr0 H1 H4 H8 H9 H10 hsetup in
theorem estimate_angular_gap : ∀ sign j i l z, j ≤ i → i < l → z ∈ angularRange (V.path q) j V.width S' →
    |(((V.determination q) sign j).logarithm i z - ((V.determination q) sign j).logarithm l z).im -
      z.im * ((V.path q).rate i z.re - (V.path q).rate l z.re)| ≤
        (expModulus Eerr hEerr0 id tendsto_id).value z.re * |z.im| * ((V.path q).rate i z.re - (V.path q).rate l z.re) :=
  fun sign j i l z hj hil hz => by
    obtain ⟨hu, hw, hpos, hipos, hwΛ, hu'⟩ := hsetup hj hz
    rw [logarithm_eq_vfun, logarithm_eq_vfun]
    obtain ⟨hg1, hv⟩ := H4 z.re hu' i l hil
    have hd0 : ∀ n : Fin m, DifferentiableAt ℝ (vfun V q sign j n z.re) 0 := fun n =>
      ((vfun_smooth sign n hu).contDiffAt (isOpen_segOf q j z.re) (zero_mem_segOf hpos) 1)
        |>.differentiableAt (by norm_num)
    have h0 : vgap V q sign j i l z.re 0 = ((gapFun V q i l z.re : ℝ) : ℂ) := by
      simp only [vgap, gapFun]
      rw [vfun_zero hu hpos i, vfun_zero hu hpos l]; push_cast; ring
    have h0' : deriv (vgap V q sign j i l z.re) 0 = Complex.I *
        ((deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re : ℝ) : ℂ) := by
      show deriv (vfun V q sign j i z.re - vfun V q sign j l z.re) 0 = _
      rw [((hd0 i).hasDerivAt.sub (hd0 l).hasDerivAt).deriv, vfun_deriv_zero hJ hu hpos i,
        vfun_deriv_zero hJ hu hpos l]
      push_cast; ring
    have hT := taylor_consequences hS2 (vgap_smooth sign i l hu) (hv sign j hj) h0 h0' hw
    have hfi1 := (H1 z.re hu' i).1
    have hfl1 := (H1 z.re hu' l).1
    have hgfi : gapFun V q i l z.re ≤ pathLog V q i z.re := by
      simp only [gapFun]; linarith
    have hp : plog PW (gapFun V q i l z.re) ≤
        DW * Real.exp (-(z.re / 2)) * pathLog V q i z.re :=
      (plog_mono hg1 hgfi PW).trans (plog_le_mul_exp hDW hfi1 (H8 z.re hu' i))
    have hdg : gapFun V q i l z.re / 2 ≤
        deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re := by
      have := H10 z.re hu' i l hil
      rwa [deriv_gapFun] at this
    have a := arith_gap hKW hg1 (H9 z.re hu' i) (by linarith) hwΛ hdg (plog_nonneg hg1 PW)
      hp (by positivity)
    refine hT.2.1.trans (a.trans ?_)
    show _ ≤ Eerr * Real.exp (-(z.re / 2)) * |z.im| *
      (deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re)
    have hE : 4 * KW * W * DW ≤ Eerr := by
      have : 0 ≤ KJ * DJ + KV * DV * (W ^ 2 + W) := by positivity
      simp only [hEerr]; nlinarith
    have hdg0 : 0 ≤ deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re := by linarith
    have := Real.exp_pos (-(z.re / 2))
    have hw0 := abs_nonneg z.im
    calc 4 * KW * W * DW * Real.exp (-(z.re / 2)) * |z.im| *
          (deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re)
        = (4 * KW * W * DW) * (Real.exp (-(z.re / 2)) * |z.im| *
          (deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re)) := by ring
      _ ≤ Eerr * (Real.exp (-(z.re / 2)) * |z.im| *
          (deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re)) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = _ := by ring

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
