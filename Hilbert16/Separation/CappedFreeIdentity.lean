import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.CappedGap
import Hilbert16.Separation.CappedGapAlgebra
import Hilbert16.Separation.FreeGapPaths
import Hilbert16.Separation.FreeScaleTaylor
import Hilbert16.Separation.UncappedFreeTube
/-!
The exact capped free recursion identifies its original real reference and
rate, including the two weighted input speeds. Its complex exponential
inputs have the same relative normalization used in the cap remainder.
Source: §2, lines 307–320 and 426–447; §3, lines 959–977.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Restriction of the actual capped recursion identifies both its real
reference gap and its rate gap, with both input weights retained. -/
theorem capped_free_reference_and_rate (P : FreePath F) (t next child : Fin k)
    {x₀ η : ℝ} (hx₀ : 0 < x₀) (hη : 0 < η)
    (hrule : ∀ z ∈ P.domain, P.freeLog z t = P.freeLog z next +
      cappedGap ((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)))
        ((η : ℂ) * Complex.exp (P.freeLog z child)))
    {u : ℝ} (hu : P.start < u) :
    let x := exponentialGap x₀ P.anchor u
    let y := η * P.scale (F.freeNode child) u
    let g := cappedGap x y
    let θ := x / (x + y)
    P.referenceLog (F.freeNode t) u = P.referenceLog (F.freeNode next) u + g ∧
      P.rate (F.freeNode t) u = P.rate (F.freeNode next) u +
        g * (1 - θ) + g * θ * P.rate (F.freeNode child) u := by
  dsimp only
  have hreal (v : ℝ) (hv : P.start < v) :
      P.referenceLog (F.freeNode t) v = P.referenceLog (F.freeNode next) v +
        cappedGap (exponentialGap x₀ P.anchor v) (η * P.scale (F.freeNode child) v) := by
    have hxreal : (x₀ : ℂ) * Complex.exp ((v : ℂ) - (P.anchor : ℂ)) =
        ((exponentialGap x₀ P.anchor v : ℝ) : ℂ) := by
      simp only [exponentialGap, ← Complex.ofReal_sub, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul]
    have hyreal : (η : ℂ) * Complex.exp (P.freeLog v child) =
        ((η * P.scale (F.freeNode child) v : ℝ) : ℂ) := by
      rw [free_exp_eq_reference_on_real P child hv, Complex.ofReal_mul]
    have hcast : cappedGap ((exponentialGap x₀ P.anchor v : ℝ) : ℂ)
        ((η * P.scale (F.freeNode child) v : ℝ) : ℂ) =
        ((cappedGap (exponentialGap x₀ P.anchor v) (η * P.scale (F.freeNode child) v) : ℝ) : ℂ) := by
      simp only [cappedGap, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add]
    have h := hrule v (P.ray v hv)
    rw [hxreal, hyreal, hcast] at h
    have hre := congrArg Complex.re h
    simpa only [Complex.add_re, Complex.ofReal_re,
      ← P.free_agreement t v hv, ← P.free_agreement next v hv] using hre
  let x : ℝ → ℝ := exponentialGap x₀ P.anchor
  let y : ℝ → ℝ := fun v => η * P.scale (F.freeNode child) v
  have hx : HasDerivAt x (x u) u := hasDerivAt_exponentialGap x₀ P.anchor u
  have hy : HasDerivAt y (P.rate (F.freeNode child) u * y u) u :=
    hasDerivAt_capValue ((P.referenceLog_smooth (F.freeNode child)).differentiable (by simp) u).hasDerivAt
  have hsum : x u + y u ≠ 0 :=
    (add_pos (exponentialGap_pos hx₀ P.anchor u) (mul_pos hη (Real.exp_pos _))).ne'
  have hcap := hasDerivAt_cappedGap_weighted hx hy hsum
  have hnext := ((P.referenceLog_smooth (F.freeNode next)).differentiable (by simp) u).hasDerivAt
  have heq : P.referenceLog (F.freeNode t) =ᶠ[𝓝 u]
      (fun v => P.referenceLog (F.freeNode next) v + cappedGap (x v) (y v)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact hreal v hv
  refine ⟨hreal u hu, ?_⟩
  simpa only [FreePath.rate, add_assoc] using
    ((hnext.add hcap).congr_of_eventuallyEq heq).deriv

/-- Both weighted cap speeds are bounded by the actual parent free rate
on the original real ray. No numerical readiness or gap identity is supplied. -/
theorem capped_free_weighted_speeds_le_rate (geometry : AngularGeometry P)
    (t next child : Fin k) {x₀ η : ℝ} (hx₀ : 0 < x₀) (hη : 0 < η)
    (hrule : ∀ z ∈ P.domain, P.freeLog z t = P.freeLog z next +
      cappedGap ((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)))
        ((η : ℂ) * Complex.exp (P.freeLog z child)))
    {u : ℝ} (hu : geometry.commonStart < u) :
    let x := exponentialGap x₀ P.anchor u
    let y := η * P.scale (F.freeNode child) u
    let g := cappedGap x y
    let θ := x / (x + y)
    g * (1 - θ) ≤ P.rate (F.freeNode t) u ∧
      g * θ * P.rate (F.freeNode child) u ≤ P.rate (F.freeNode t) u := by
  let x := exponentialGap x₀ P.anchor u
  let y := η * P.scale (F.freeNode child) u
  let g := cappedGap x y
  let θ := x / (x + y)
  change g * (1 - θ) ≤ P.rate (F.freeNode t) u ∧
    g * θ * P.rate (F.freeNode child) u ≤ P.rate (F.freeNode t) u
  have hx : 0 < x := exponentialGap_pos hx₀ P.anchor u
  have hy : 0 < y := mul_pos hη (Real.exp_pos _)
  have hg : 0 ≤ g := (cappedGap_pos hx hy).le
  have hθ : 0 ≤ θ := (div_pos hx (add_pos hx hy)).le
  have hθone : θ ≤ 1 := (div_le_one (add_pos hx hy)).mpr (by linarith only [hy])
  have hroom : (geometry.room true (F.freeNode t)).start < u := by rwa [geometry.common_start]
  have hnext := geometry.rates_positive true (F.freeNode next) u
    (by rwa [geometry.common_start])
  have hchild := geometry.rates_positive true (F.freeNode child) u
    (by rwa [geometry.common_start])
  have hrate : P.rate (F.freeNode t) u = P.rate (F.freeNode next) u +
      g * (1 - θ) + g * θ * P.rate (F.freeNode child) u :=
    (capped_free_reference_and_rate P t next child hx₀ hη hrule (geometry.path_start.trans_lt hu)).2
  have hleft : 0 ≤ g * (1 - θ) := mul_nonneg hg (sub_nonneg.mpr hθone)
  have hright : 0 ≤ g * θ * P.rate (F.freeNode child) u := mul_nonneg (mul_nonneg hg hθ) hchild.le
  constructor <;> linarith only [hrate, hleft, hright, hnext]

/-- The original complex cap inputs factor into their real reference
values and exact relative perturbations. The fixed tuning cancels from
the child's relative increment. -/
theorem capped_free_inputs_relative (P : FreePath F) (child : Fin k) (x₀ η : ℝ) (z : ℂ) :
    let x := exponentialGap x₀ P.anchor z.re
    let y := η * P.scale (F.freeNode child) z.re
    let a := Complex.exp (Complex.I * (z.im : ℂ)) - 1
    let b := Complex.exp (P.freeLog z child) / ((P.scale (F.freeNode child) z.re : ℝ) : ℂ) - 1
    cappedGap ((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)))
        ((η : ℂ) * Complex.exp (P.freeLog z child)) =
      cappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) := by
  dsimp only
  have hexponent : z - (P.anchor : ℂ) =
      ((z.re - P.anchor : ℝ) : ℂ) + Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
  have hx : (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)) =
      ((exponentialGap x₀ P.anchor z.re : ℝ) : ℂ) *
        (1 + (Complex.exp (Complex.I * (z.im : ℂ)) - 1)) := by
    rw [hexponent, Complex.exp_add, ← Complex.ofReal_exp]
    dsimp only [exponentialGap]
    push_cast
    ring
  have hscale : ((P.scale (F.freeNode child) z.re : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos (P.referenceLog (F.freeNode child) z.re)).ne'
  have hy : (η : ℂ) * Complex.exp (P.freeLog z child) =
      ((η * P.scale (F.freeNode child) z.re : ℝ) : ℂ) *
        (1 + (Complex.exp (P.freeLog z child) / ((P.scale (F.freeNode child) z.re : ℝ) : ℂ) - 1)) := by
    push_cast
    field_simp [hscale]
    ring
  exact congrArg₂ cappedGap hx hy

end Hilbert16.Separation

#print axioms Hilbert16.Separation.capped_free_reference_and_rate
#print axioms Hilbert16.Separation.capped_free_weighted_speeds_le_rate
#print axioms Hilbert16.Separation.capped_free_inputs_relative
