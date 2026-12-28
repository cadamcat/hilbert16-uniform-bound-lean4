import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-!
# Cauchy estimates for independent complex jets on balls

A single independent jet step is the complex derivative of a one-dimensional
slice. Iterating the one-dimensional Cauchy estimate bounds every finite
independent jet on a ball by the supremum on that ball, spending one radius
share per derivative order.
Source: `04-calculus.tex:280–313`.
-/

noncomputable section

namespace Hilbert16.ExactZeroCharts

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d : ℕ}

/-- The unit direction of an independent slot. -/
def slotDirection (slot : ComplexDerivativeSlot d) : ComplexSpace d :=
  Pi.single slot.1 (if slot.2 then Complex.I else 1)

/-- A real Fréchet derivative agrees with the complex one at a
complex-differentiable point. -/
theorem fderiv_real_eq_complex_apply {g : ComplexSpace d → ℂ}
    {y v : ComplexSpace d} (hg : DifferentiableAt ℂ g y) :
    (fderiv ℝ g y) v = (fderiv ℂ g y) v := by
  have hrr : fderiv ℝ g y = (fderiv ℂ g y).restrictScalars ℝ :=
    hg.fderiv_restrictScalars ℝ
  rw [hrr]
  rfl

/-- A real Fréchet derivative along a fixed direction is the complex
derivative of the one-dimensional slice, at a complex-differentiable point. -/
theorem fderiv_slice_deriv {g : ComplexSpace d → ℂ}
    {x v : ComplexSpace d} (hg : DifferentiableAt ℂ g x) :
    (fderiv ℝ g x) v = deriv (fun w : ℂ => g (x + w • v)) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => w • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) x).add h1
    rw [zero_add] at h2
    exact h2
  have hline_diff : DifferentiableAt ℂ (fun w : ℂ => x + w • v) 0 :=
    hline.differentiableAt
  have e0 : (fun w : ℂ => x + w • v) (0 : ℂ) = x := by simp
  have hg0 : DifferentiableAt ℂ g ((fun w : ℂ => x + w • v) 0) := by
    rw [e0]; exact hg
  have hcomp := fderiv_comp_deriv (f := fun w : ℂ => x + w • v) (x := 0)
    hg0 hline_diff
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  rw [fderiv_real_eq_complex_apply hg]
  simpa only [Function.comp_def] using hcomp.symm

/-- One independent jet step is the complex slice derivative. -/
theorem complexIndependentJet_cons_slice {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {slot : ComplexDerivativeSlot d}
    {word : List (ComplexDerivativeSlot d)}
    (hf : DifferentiableAt ℂ (complexIndependentJet word f) x) :
    complexIndependentJet (slot :: word) f x =
      deriv (fun w : ℂ => complexIndependentJet word f
        (x + w • slotDirection slot)) 0 := by
  obtain ⟨j, im⟩ := slot
  simp only [complexIndependentJet, slotDirection]
  exact fderiv_slice_deriv hf

/-- Independent jets of an analytic function are analytic on open rooms. -/
theorem analyticOnNhd_complexIndependentJet {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (word : List (ComplexDerivativeSlot d)) :
    AnalyticOnNhd ℂ (complexIndependentJet word f) U := by
  induction word with
  | nil => simpa only [complexIndependentJet] using hf
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hdiff : ∀ y ∈ U, DifferentiableAt ℂ (complexIndependentJet word f) y :=
      fun y hy => (ih y hy).differentiableAt
    have hCval : ∀ y ∈ U, (fderiv ℂ (complexIndependentJet word f) y)
        (slotDirection (j, im)) =
        complexIndependentJet ((j, im) :: word) f y := by
      intro y hy
      simp only [complexIndependentJet, slotDirection]
      exact (fderiv_real_eq_complex_apply (hdiff y hy)).symm
    have hfull : AnalyticOnNhd ℂ (fderiv ℂ (complexIndependentJet word f)) U :=
      AnalyticOnNhd.fderiv ih
    have happ : AnalyticOnNhd ℂ
        (fun y => (fderiv ℂ (complexIndependentJet word f) y)
          (slotDirection (j, im))) U :=
      (ContinuousLinearMap.apply ℂ ℂ (slotDirection (j, im))).comp_analyticOnNhd
        hfull
    have heq : Set.EqOn
        (fun y => (fderiv ℂ (complexIndependentJet word f) y)
          (slotDirection (j, im)))
        (complexIndependentJet ((j, im) :: word) f) U :=
      fun y hy => hCval y hy
    exact AnalyticOnNhd.congr' happ
      (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self heq)

/-- A coordinate direction has unit norm. -/
theorem norm_slot_direction (slot : ComplexDerivativeSlot d) :
    ‖slotDirection slot‖ = 1 := by
  obtain ⟨j, im⟩ := slot
  simp only [slotDirection, Pi.norm_single]
  by_cases h : im <;> simp [h, Complex.norm_I]

/-- Cauchy estimate for independent jets on a ball: each order costs one
radius share. -/
theorem complexIndependentJet_bound_of_ball {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {R M : ℝ}
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (word : List (ComplexDerivativeSlot d)) {δ : ℝ} (hδ : 0 < δ)
    {y : ComplexSpace d} (hy : y ∈ Metric.ball x (R - word.length * δ)) :
    ‖complexIndependentJet word f y‖ ≤ M / δ ^ word.length := by
  induction word generalizing y with
  | nil =>
    simp only [complexIndependentJet, List.length_nil, Nat.cast_zero, zero_mul,
      sub_zero, pow_zero, div_one] at hy ⊢
    exact hbnd y hy
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hlen : ((((j, im) :: word).length : ℕ) : ℝ) = (word.length : ℝ) + 1 := by
      rw [List.length_cons]; push_cast; ring
    rw [hlen] at hy
    have hvn : ‖slotDirection (j, im)‖ = 1 := norm_slot_direction (j, im)
    have hjetana : AnalyticOnNhd ℂ (complexIndependentJet word f)
        (Metric.ball x R) :=
      analyticOnNhd_complexIndependentJet Metric.isOpen_ball hana word
    have hmem0 : dist y x < R - ((word.length : ℝ) + 1) * δ :=
      Metric.mem_ball.mp hy
    have hnn : (0 : ℝ) ≤ ((word.length : ℝ) + 1) * δ :=
      mul_nonneg (by positivity) hδ.le
    have hUmem : y ∈ Metric.ball x R := Metric.mem_ball.mpr (by linarith)
    have hdiffAtC : DifferentiableAt ℂ (complexIndependentJet word f) y :=
      (hjetana.differentiableOn).differentiableAt
        (Metric.isOpen_ball.mem_nhds hUmem)
    have hdiffR : DifferentiableAt ℂ (complexIndependentJet word f) y :=
      hdiffAtC
    have hstep : complexIndependentJet ((j, im) :: word) f y =
        deriv (fun w : ℂ => complexIndependentJet word f
          (y + w • slotDirection (j, im))) 0 :=
      complexIndependentJet_cons_slice hdiffR
    rw [hstep]
    have hSana : AnalyticOnNhd ℂ
        (fun t : ℂ => complexIndependentJet word f
          (y + t • slotDirection (j, im)))
        ((fun t : ℂ => y + t • slotDirection (j, im))
          ⁻¹' (Metric.ball x R)) := by
      intro t ht
      have hline : AnalyticAt ℂ
          (fun u : ℂ => y + u • slotDirection (j, im)) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hpt' : y + t • slotDirection (j, im) ∈ Metric.ball x R := ht
      have hcomp := AnalyticAt.comp (g := complexIndependentJet word f)
        (f := fun u : ℂ => y + u • slotDirection (j, im)) (x := t)
        (hjetana _ hpt') hline
      simpa only [Function.comp_def] using hcomp
    have hsub : Metric.closedBall (0 : ℂ) δ ⊆
        (fun t : ℂ => y + t • slotDirection (j, im))
          ⁻¹' (Metric.ball x R) := by
      intro t ht
      have htnorm : ‖t‖ ≤ δ := by
        have hmem := Metric.mem_closedBall.mp ht
        simpa [dist_eq_norm] using hmem
      have e : ((word.length : ℝ) + 1) * δ = (word.length : ℝ) * δ + δ := by
        ring
      show (fun t : ℂ => y + t • slotDirection (j, im)) t ∈ Metric.ball x R
      apply Metric.mem_ball.mpr
      have htri : dist (y + t • slotDirection (j, im)) x ≤
          dist y x + ‖t‖ * ‖slotDirection (j, im)‖ := by
        have e2 : (y + t • slotDirection (j, im)) - x =
            (y - x) + t • slotDirection (j, im) := by
          abel
        calc dist (y + t • slotDirection (j, im)) x
            = ‖(y + t • slotDirection (j, im)) - x‖ := dist_eq_norm _ _
          _ = ‖(y - x) + t • slotDirection (j, im)‖ := by rw [e2]
          _ ≤ ‖y - x‖ + ‖t • slotDirection (j, im)‖ := norm_add_le _ _
          _ = dist y x + ‖t‖ * ‖slotDirection (j, im)‖ := by
              rw [dist_eq_norm, norm_smul]
      rw [hvn] at htri
      have hle : ‖t‖ * 1 ≤ δ * 1 :=
        mul_le_mul_of_nonneg_right htnorm zero_le_one
      have hlδ : (0 : ℝ) ≤ (word.length : ℝ) * δ :=
        mul_nonneg (Nat.cast_nonneg _) hδ.le
      linarith
    have hdiffU : DifferentiableOn ℂ
        (fun t : ℂ => complexIndependentJet word f
          (y + t • slotDirection (j, im)))
        ((fun t : ℂ => y + t • slotDirection (j, im))
          ⁻¹' (Metric.ball x R)) :=
      hSana.differentiableOn
    have hdiffCl : DiffContOnCl ℂ
        (fun t : ℂ => complexIndependentJet word f
          (y + t • slotDirection (j, im)))
        (Metric.ball (0 : ℂ) δ) :=
      hdiffU.diffContOnCl_ball hsub
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) δ,
        ‖(fun t : ℂ => complexIndependentJet word f
          (y + t • slotDirection (j, im))) z‖ ≤
          M / δ ^ word.length := by
      intro z hz
      have hznorm : ‖z‖ = δ := by
        have hmem := Metric.mem_sphere.mp hz
        simpa [dist_eq_norm] using hmem
      have hzmem : y + z • slotDirection (j, im) ∈
          Metric.ball x (R - word.length * δ) := by
        apply Metric.mem_ball.mpr
        have htri : dist (y + z • slotDirection (j, im)) x ≤
            dist y x + ‖z‖ * ‖slotDirection (j, im)‖ := by
          have e2 : (y + z • slotDirection (j, im)) - x =
              (y - x) + z • slotDirection (j, im) := by
            abel
          calc dist (y + z • slotDirection (j, im)) x
              = ‖(y + z • slotDirection (j, im)) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + z • slotDirection (j, im)‖ := by rw [e2]
            _ ≤ ‖y - x‖ + ‖z • slotDirection (j, im)‖ := norm_add_le _ _
            _ = dist y x + ‖z‖ * ‖slotDirection (j, im)‖ := by
                rw [dist_eq_norm, norm_smul]
        rw [hvn, hznorm] at htri
        have e : ((word.length : ℝ) + 1) * δ = (word.length : ℝ) * δ + δ := by
          ring
        linarith
      exact ih hzmem
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      hδ hdiffCl hsphere
    have hpow : (M / δ ^ word.length) / δ = M / δ ^ (word.length + 1) := by
      rw [pow_succ, div_div]
    rw [hpow] at hcauchy
    rw [List.length_cons]
    exact hcauchy

#print axioms fderiv_slice_deriv
#print axioms fderiv_real_eq_complex_apply
#print axioms complexIndependentJet_cons_slice
#print axioms analyticOnNhd_complexIndependentJet
#print axioms norm_slot_direction
#print axioms complexIndependentJet_bound_of_ball

end Hilbert16.ExactZeroCharts
