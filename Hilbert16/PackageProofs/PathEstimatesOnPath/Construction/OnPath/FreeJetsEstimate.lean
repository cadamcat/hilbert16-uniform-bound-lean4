import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.LineDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.EstimateTools
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Uniform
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
variable (KV : ℝ)
variable (DF : ℝ)
variable (W : ℝ)
variable (Q : ℝ)
variable (CF : ℝ)
variable (C : ℝ)
variable (PV : ℕ)
variable (hW0 : 0 < W)
variable (hJ : 1 ≤ J)
variable (hNS : N ≤ S)
variable (hKV : 0 ≤ KV)
variable (hDF1 : 1 ≤ DF)
variable (hDF : ∀ y : ℝ, 0 ≤ y → (1 + y) ^ (PV + 1) ≤ DF * Real.exp (y / 2))
variable (hQ : Q = Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S * ((1 + KV) ^ S * DF ^ S)))
variable (hCF : CF = Real.log Q + 1 + S / 2)
variable (hQ1 : 1 ≤ Q)
variable (hCF0 : 0 ≤ CF)
variable (hC1 : 1 ≤ C)
variable (hC0 : 0 ≤ C)
variable (hCFC : CF ≤ C)
variable (H3 : ∀ u, S' < u → ∀ i, 1 ≤ pathLog V q i u ∧ ∀ sign j, j ≤ i →
        VJ S (KV * pathLog V q i u * plog PV (pathLog V q i u)) (vfun V q sign j i u)
          (segOf V q j u))
variable (H14 : ∀ u, S' < u → ∀ i sign j, j ≤ i → ∀ w ∈ segOf V q j u,
        |(vfun V q sign j i u w).re - pathLog V q i u| ≤ 1)
variable (hsetup : ∀ {j i : Fin m} {z : ℂ}, j ≤ i →
        z ∈ angularRange (V.path q) j V.width S' →
        startOf V q < z.re ∧ z.im ∈ segOf V q j z.re ∧ 0 < (V.path q).rate j z.re ∧
          0 < deriv (pathLog V q i) z.re ∧
          |z.im| * deriv (pathLog V q i) z.re ≤ W ∧ S' < z.re)

include q S' KV DF W Q CF C PV hW0 hJ hNS hKV hDF1 hDF hQ hCF hQ1 hCF0 hC1 hC0 hCFC H3 H14 hsetup in
theorem estimate_free_jets : ∀ j l r z, j ≤ F.freeNode l → r ≤ N →
    z ∈ angularRange (V.path q) j V.width S' →
    ‖realJet r (fun u => Complex.exp ((V.path q).freeLog ((u : ℂ) + Complex.I * z.im) l)) z.re‖ ≤
      Real.exp (C * (V.path q).referenceLog (F.freeNode l) z.re) :=
  fun j l r z hj hr hz => by
    obtain ⟨hu, hw, hpos, hipos, hwΛ, hu'⟩ := hsetup hj hz
    set u := z.re
    set w := z.im
    have hdo := (V.path q).domain_open
    have hG : DifferentiableOn ℂ (fun z => Complex.exp ((V.path q).freeLog z l))
        (V.path q).domain := fun z hz =>
      (analyticAt_cexp.comp (analyticAt_pi_iff.1 ((V.path q).freeLog_analytic z hz) l))
        |>.differentiableAt.differentiableWithinAt
    have hzdom : (u : ℂ) + Complex.I * w ∈ (V.path q).domain :=
      V.path_domain q (first_le V q) j (mem_rangeOf hu hw)
    have e1 := iteratedDeriv_horizontal hdo hG w hzdom r
    have e2 := iteratedDeriv_vertical hdo hG u hzdom r
    have hU := isOpen_segOf (V := V) q j u
    have heq : EqOn (fun t : ℝ => Complex.exp ((V.path q).freeLog ((u : ℂ) + Complex.I * t) l))
        (fun t => Complex.exp (vfun V q true j (F.freeNode l) u t)) (segOf V q j u) := by
      intro t ht
      simp only [vfun]
      rw [logarithm_free (mem_rangeOf hu ht)]
    have e3 := heq.iteratedDeriv_of_isOpen hU r hw
    have hnorm : ‖realJet r (fun t : ℝ =>
        Complex.exp ((V.path q).freeLog ((t : ℂ) + Complex.I * w) l)) u‖ =
        ‖iteratedDeriv r (fun t => Complex.exp (vfun V q true j (F.freeNode l) u t)) w‖ := by
      rw [realJet_eq_iteratedDeriv, ← e3]
      try simp only at e1 e2
      rw [e1, e2, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    rw [hnorm]
    obtain ⟨h1, hv⟩ := H3 u hu' (F.freeNode l)
    set f := pathLog V q (F.freeNode l) u
    have hR : ∀ t ∈ segOf V q j u, (vfun V q true j (F.freeNode l) u t).re ≤ f + 1 := by
      intro t ht
      have := H14 u hu' (F.freeNode l) true j hj t ht
      have := le_abs_self ((vfun V q true j (F.freeNode l) u t).re - f)
      linarith
    have hM0 : 0 ≤ KV * f * plog PV f := by have := plog_nonneg h1 PV; positivity
    have hfa := free_arith (S := S) hKV hDF1 hDF h1
    rw [← hQ, ← hCF] at hfa
    have hbound : ‖iteratedDeriv r (fun t => Complex.exp (vfun V q true j (F.freeNode l) u t))
        w‖ ≤ Real.exp (f + 1) * ((S.factorial : ℝ) * 4 ^ S * (1 + KV * f * plog PV f) ^ S) := by
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · rw [iteratedDeriv_zero, Complex.norm_exp]
        have h5 : 1 ≤ (S.factorial : ℝ) * 4 ^ S * (1 + KV * f * plog PV f) ^ S := by
          have a2 : (1 : ℝ) ≤ S.factorial := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero S)
          have a3 : (1 : ℝ) ≤ 4 ^ S := one_le_pow₀ (by norm_num)
          have a4 : (1 : ℝ) ≤ (1 + KV * f * plog PV f) ^ S := one_le_pow₀ (by linarith)
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a2 a3) a4
        have := Real.exp_le_exp.2 (hR w hw)
        have := Real.exp_pos (f + 1)
        nlinarith
      · exact ((hv true j hj).cexp hU (vfun_smooth true _ hu) hM0 hR) w hw r hr0
          (hr.trans hNS)
    refine hbound.trans (hfa.trans (Real.exp_le_exp.2 ?_))
    show CF * f ≤ C * f
    exact mul_le_mul_of_nonneg_right hCFC (by linarith)

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
