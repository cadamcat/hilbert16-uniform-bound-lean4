import Hilbert16.Blueprint.FlagGeometry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Hilbert16.Separation.FreeScaleTaylor
import Hilbert16.Separation.UncappedFreeTube
import Hilbert16.Separation.FreeGapPaths
import Hilbert16.Separation.EntireCapDefs
/-!
On the real ray the entire capped free recursion gives the reference gap
`g = y (1 - e^{-r})` and the rate gap `g' = A + S Λ_child`, with
`x = x₀ e^{u - anchor}`, `y = η e^{f_child}`, `r = x / y`, `A = x e^{-r}`,
`S = y (1 - (1 + r) e^{-r})`: `x' = x`, `y' = y Λ_child`, `r' = r (1 - Λ_child)`.
Source: 02-flags.tex:305–320, 429–487.
-/

namespace Hilbert16.Separation

open Hilbert16.Blueprint

/- Proof sketch.
Follow `capped_free_reference_and_rate` (CappedFreeIdentity.lean:21).
(1) Real identity for every `v > P.start`: restrict `hrule` to `(v : ℂ) ∈ P.domain`
    (`P.ray`); the inputs are real (`hxreal`, `hyreal` as there, with
    `P.free_agreement`, `P.freeLog_real`), and `entireCappedGap` of real arguments is
    the real `y (1 - exp (-(x / y)))` (`Complex.ofReal_exp`, casts); take real parts.
(2) The identity holds on the open set `Ioi P.start ∋ u`, so derivatives agree at `u`
    (`Filter.EventuallyEq.deriv_eq` with `Ioi_mem_nhds hu`).
(3) `HasDerivAt` of `v ↦ η e^{f_child(v)} (1 - exp (-(x₀ e^{v - anchor} / (η e^{f_child v}))))`
    from `P.referenceLog_smooth` (differentiable), chain rule; simplify to
    `x e^{-r} + y (1 - (1 + r) e^{-r}) Λ_child` (`field_simp`, `ring`). -/
/-- The real reference and rate identities of the entire capped free recursion.
Source: 02-flags.tex:305–320, 429–487. -/
theorem entire_capped_free_reference_and_rate {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (t next child : Fin k)
    {x₀ η : ℝ} (hx₀ : 0 < x₀) (hη : 0 < η)
    (hrule : ∀ z ∈ P.domain, P.freeLog z t = P.freeLog z next +
      entireCappedGap ((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)))
        ((η : ℂ) * Complex.exp (P.freeLog z child)))
    {u : ℝ} (hu : P.start < u) :
    let x := exponentialGap x₀ P.anchor u
    let y := η * P.scale (F.freeNode child) u
    let r := x / y
    P.referenceLog (F.freeNode t) u =
        P.referenceLog (F.freeNode next) u + y * (1 - Real.exp (-r)) ∧
      P.rate (F.freeNode t) u = P.rate (F.freeNode next) u +
        (x * Real.exp (-r) + y * (1 - (1 + r) * Real.exp (-r)) * P.rate (F.freeNode child) u) := by
  dsimp only
  have hreal (v : ℝ) (hv : P.start < v) :
      P.referenceLog (F.freeNode t) v = P.referenceLog (F.freeNode next) v +
        (η * P.scale (F.freeNode child) v) *
          (1 - Real.exp (-(exponentialGap x₀ P.anchor v /
            (η * P.scale (F.freeNode child) v)))) := by
    have hxreal : (x₀ : ℂ) * Complex.exp ((v : ℂ) - (P.anchor : ℂ)) =
        ((exponentialGap x₀ P.anchor v : ℝ) : ℂ) := by
      simp only [exponentialGap, ← Complex.ofReal_sub, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul]
    have hyreal : (η : ℂ) * Complex.exp (P.freeLog v child) =
        ((η * P.scale (F.freeNode child) v : ℝ) : ℂ) := by
      rw [free_exp_eq_reference_on_real P child hv, Complex.ofReal_mul]
    have hcast : entireCappedGap ((exponentialGap x₀ P.anchor v : ℝ) : ℂ)
        ((η * P.scale (F.freeNode child) v : ℝ) : ℂ) =
        (((η * P.scale (F.freeNode child) v) *
          (1 - Real.exp (-(exponentialGap x₀ P.anchor v /
            (η * P.scale (F.freeNode child) v)))) : ℝ) : ℂ) := by
      simp only [entireCappedGap, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one]
    have h := hrule v (P.ray v hv)
    rw [hxreal, hyreal, hcast] at h
    have hre := congrArg Complex.re h
    simpa only [Complex.add_re, Complex.ofReal_re,
      ← P.free_agreement t v hv, ← P.free_agreement next v hv] using hre
  let x : ℝ → ℝ := exponentialGap x₀ P.anchor
  let y : ℝ → ℝ := fun v => η * P.scale (F.freeNode child) v
  have hx : HasDerivAt x (x u) u := hasDerivAt_exponentialGap x₀ P.anchor u
  have hy : HasDerivAt y (P.rate (F.freeNode child) u * y u) u :=
    hasDerivAt_capValue
      ((P.referenceLog_smooth (F.freeNode child)).differentiable (by simp) u).hasDerivAt
  have hy0 : y u ≠ 0 := (mul_pos hη (Real.exp_pos _)).ne'
  have hcap : HasDerivAt (fun v => y v * (1 - Real.exp (-(x v / y v))))
      (x u * Real.exp (-(x u / y u)) +
        y u * (1 - (1 + x u / y u) * Real.exp (-(x u / y u))) *
          P.rate (F.freeNode child) u) u := by
    convert hy.mul ((hasDerivAt_const u (1 : ℝ)).sub (hx.div hy hy0).neg.exp) using 1 <;>
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.div_apply] <;>
      field_simp [hy0] <;> ring
  have hnext :=
    ((P.referenceLog_smooth (F.freeNode next)).differentiable (by simp) u).hasDerivAt
  have heq : Filter.EventuallyEq (nhds u) (P.referenceLog (F.freeNode t))
      (fun v => P.referenceLog (F.freeNode next) v +
        y v * (1 - Real.exp (-(x v / y v)))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact hreal v hv
  refine ⟨hreal u hu, ?_⟩
  simpa only [FreePath.rate] using
    ((hnext.add hcap).congr_of_eventuallyEq heq).deriv

end Hilbert16.Separation
