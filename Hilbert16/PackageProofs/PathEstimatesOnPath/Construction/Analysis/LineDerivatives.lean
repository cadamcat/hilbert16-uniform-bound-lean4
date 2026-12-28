import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
/-!
# Pointwise bounds for iterated derivatives

Leibniz-type bounds for iterated derivatives of `exp ∘ H` and `H⁻¹` at one
point, in terms of the derivatives of `H` at that point; the transfer of
derivatives of holomorphic functions to horizontal and vertical real lines;
a second-order Taylor bound along a real segment; and connectedness of the
vertical regions `{s < Re z, |Im z| < w (Re z)}`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open Hilbert16.Blueprint
open scoped Topology

section Lines

private theorem iteratedDeriv_ofReal_restrict {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {u : ℝ} (hu : (u : ℂ) ∈ U)
    (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => F (t : ℂ)) u = iteratedDeriv n F (u : ℂ) := by
  induction n generalizing F U hU hF u hu with
  | zero => rfl
  | succ n ih =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hlineOpen : IsOpen ((fun t : ℝ => (t : ℂ)) ⁻¹' U) :=
        hU.preimage Complex.continuous_ofReal
      have hlineNhds : (fun t : ℝ => (t : ℂ)) ⁻¹' U ∈ 𝓝 u := hlineOpen.mem_nhds hu
      have hEq : (fun t : ℝ => deriv (fun y : ℝ => F (y : ℂ)) t) =ᶠ[𝓝 u]
          (fun t : ℝ => deriv F (t : ℂ)) := by
        filter_upwards [hlineNhds] with t ht
        exact ((hF (t : ℂ) ht).differentiableAt (hU.mem_nhds ht)).hasDerivAt.comp_ofReal.deriv
      calc
        iteratedDeriv n (deriv (fun t : ℝ => F (t : ℂ))) u =
            iteratedDeriv n (fun t : ℝ => deriv F (t : ℂ)) u := hEq.iteratedDeriv_eq n
        _ = iteratedDeriv n (deriv F) (u : ℂ) :=
          ih (F := deriv F) (U := U) hU (hF.deriv hU) hu

/-- Real derivatives along a horizontal line of a function holomorphic on an
open set are its complex derivatives. -/
theorem iteratedDeriv_horizontal {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (v : ℝ) {u : ℝ} (hu : (u : ℂ) + Complex.I * v ∈ U)
    (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => F ((t : ℂ) + Complex.I * v)) u =
      iteratedDeriv n F ((u : ℂ) + Complex.I * v) := by
  let c : ℂ := Complex.I * (v : ℂ)
  let G : ℂ → ℂ := fun z => F (z + c)
  let V : Set ℂ := {z | z + c ∈ U}
  have hV : IsOpen V := by
    change IsOpen ((fun z : ℂ => z + c) ⁻¹' U)
    exact hU.preimage (continuous_id.add continuous_const)
  have hG : DifferentiableOn ℂ G V := by
    intro z hz
    have hFz : DifferentiableAt ℂ F (z + c) :=
      (hF (z + c) hz).differentiableAt (hU.mem_nhds hz)
    exact (hFz.comp z (differentiableAt_id.add_const c)).differentiableWithinAt
  have huV : (u : ℂ) ∈ V := by
    simpa [V, c] using hu
  have hrestr := iteratedDeriv_ofReal_restrict hV hG huV n
  have hrestr' : iteratedDeriv n (fun t : ℝ => F ((t : ℂ) + Complex.I * v)) u =
      iteratedDeriv n G (u : ℂ) := by
    simpa [G, c] using hrestr
  have hshift : iteratedDeriv n G (u : ℂ) = iteratedDeriv n F ((u : ℂ) + c) := by
    simpa [G] using congrFun (iteratedDeriv_comp_add_const n F c) (u : ℂ)
  simpa [c] using hrestr'.trans hshift

private theorem iteratedDeriv_complex_affine {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (u : ℝ) {z : ℂ}
    (hz : (u : ℂ) + Complex.I * z ∈ U) (n : ℕ) :
    iteratedDeriv n (fun y : ℂ => F ((u : ℂ) + Complex.I * y)) z =
      Complex.I ^ n * iteratedDeriv n F ((u : ℂ) + Complex.I * z) := by
  induction n generalizing F U hU hF u z hz with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hlineOpen : IsOpen ((fun y : ℂ => (u : ℂ) + Complex.I * y) ⁻¹' U) :=
        hU.preimage (continuous_const.add (continuous_const.mul continuous_id))
      have hlineNhds : (fun y : ℂ => (u : ℂ) + Complex.I * y) ⁻¹' U ∈ 𝓝 z :=
        hlineOpen.mem_nhds hz
      have hEq : (fun y : ℂ => deriv (fun x : ℂ => F ((u : ℂ) + Complex.I * x)) y) =ᶠ[𝓝 z]
          (fun y : ℂ => Complex.I * deriv F ((u : ℂ) + Complex.I * y)) := by
        filter_upwards [hlineNhds] with y hy
        have hFderiv : HasDerivAt F (deriv F ((u : ℂ) + Complex.I * y))
            ((u : ℂ) + Complex.I * y) :=
          ((hF ((u : ℂ) + Complex.I * y) hy).differentiableAt (hU.mem_nhds hy)).hasDerivAt
        have hline : HasDerivAt (fun x : ℂ => (u : ℂ) + Complex.I * x) Complex.I y := by
          have hmul : HasDerivAt (fun x : ℂ => Complex.I * x) Complex.I y := by
            simpa using (hasDerivAt_id' y).const_mul Complex.I
          simpa using hmul.const_add (u : ℂ)
        calc
          deriv (fun x : ℂ => F ((u : ℂ) + Complex.I * x)) y =
              deriv F ((u : ℂ) + Complex.I * y) * Complex.I := by
            change deriv (F ∘ (fun x : ℂ => (u : ℂ) + Complex.I * x)) y = _
            exact (hFderiv.comp y hline).deriv
          _ = Complex.I * deriv F ((u : ℂ) + Complex.I * y) := mul_comm _ _
      calc
        iteratedDeriv n (deriv (fun x : ℂ => F ((u : ℂ) + Complex.I * x))) z =
            iteratedDeriv n (fun y : ℂ => Complex.I * deriv F ((u : ℂ) + Complex.I * y)) z :=
          hEq.iteratedDeriv_eq n
        _ = Complex.I * iteratedDeriv n (fun y : ℂ => deriv F ((u : ℂ) + Complex.I * y)) z := by
          rw [iteratedDeriv_const_mul_field]
        _ = Complex.I * (Complex.I ^ n * iteratedDeriv n (deriv F)
              ((u : ℂ) + Complex.I * z)) := by
          rw [ih (F := deriv F) (U := U) hU (hF.deriv hU) u hz]
        _ = Complex.I ^ (n + 1) * iteratedDeriv n (deriv F)
              ((u : ℂ) + Complex.I * z) := by
          rw [pow_succ]
          ring

/-- Real derivatives along a vertical line of a function holomorphic on an
open set are `I ^ n` times its complex derivatives. -/
theorem iteratedDeriv_vertical {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (u : ℝ) {v : ℝ} (hv : (u : ℂ) + Complex.I * v ∈ U)
    (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => F ((u : ℂ) + Complex.I * t)) v =
      Complex.I ^ n * iteratedDeriv n F ((u : ℂ) + Complex.I * v) := by
  let φ : ℂ → ℂ := fun z => (u : ℂ) + Complex.I * z
  let G : ℂ → ℂ := fun z => F (φ z)
  let V : Set ℂ := {z | φ z ∈ U}
  have hV : IsOpen V := by
    change IsOpen ((fun z : ℂ => (u : ℂ) + Complex.I * z) ⁻¹' U)
    exact hU.preimage (continuous_const.add (continuous_const.mul continuous_id))
  have hG : DifferentiableOn ℂ G V := by
    intro z hz
    have hFz : DifferentiableAt ℂ F (φ z) :=
      (hF (φ z) hz).differentiableAt (hU.mem_nhds hz)
    have hφz : DifferentiableAt ℂ φ z := by
      change DifferentiableAt ℂ (fun y : ℂ => (u : ℂ) + Complex.I * y) z
      fun_prop
    exact (hFz.comp z hφz).differentiableWithinAt
  have hvV : (v : ℂ) ∈ V := by
    simpa [V, φ] using hv
  calc
    iteratedDeriv n (fun t : ℝ => F ((u : ℂ) + Complex.I * t)) v =
        iteratedDeriv n G (v : ℂ) := by
      simpa [G, φ] using iteratedDeriv_ofReal_restrict hV hG hvV n
    _ = Complex.I ^ n * iteratedDeriv n F ((u : ℂ) + Complex.I * v) := by
      simpa [G, φ] using iteratedDeriv_complex_affine hU hF u (z := (v : ℂ)) hv n

/-- The real jets of a real function, viewed as complex valued. -/
theorem realJet_ofReal {f : ℝ → ℝ} (hf : ∀ n : ℕ, ContDiff ℝ n f) (r : ℕ) (u : ℝ) :
    realJet r (fun t => (f t : ℂ)) u = ((iteratedDeriv r f u : ℝ) : ℂ) := by
  have hiter : ∀ m : ℕ,
      iteratedDeriv m (fun t : ℝ => (f t : ℂ)) =
        (fun t => (((iteratedDeriv m f : ℝ → ℝ) t : ℝ) : ℂ)) := by
    intro m
    induction m with
    | zero =>
        funext t
        simp
    | succ m ih =>
        rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
        funext t
        exact ((hf (m + 1)).differentiable_iteratedDeriv' m t).hasDerivAt.ofReal_comp.deriv
  change deriv^[r] (fun t : ℝ => (f t : ℂ)) u = _
  rw [← iteratedDeriv_eq_iterate]
  exact congrFun (hiter r) u

theorem realJet_eq_iteratedDeriv (r : ℕ) (f : ℝ → ℂ) : realJet r f = iteratedDeriv r f := by
  unfold realJet
  rw [iteratedDeriv_eq_iterate]

end Lines


end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
