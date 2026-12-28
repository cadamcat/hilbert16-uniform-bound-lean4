import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.RegularRoomSubdivision
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.TerminalModels.BoxDataChoice
/-! # Factor fields cut off outside their doubled ball

A bounded analytic factor field is only constrained on its domain. Cutting it
off outside the doubled factor ball and continuing it there by an affine
function of the state argument gives a bounded analytic field with the same
values on the doubled ball, a definable state derivative on the factor ball,
and a simple zero, of state derivative one, at a fixed state far from the ball.
-/

noncomputable section

namespace Hilbert16.RegularSubdivision

open Set Filter Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open scoped Topology
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

attribute [local instance] Classical.propDecidable

/-- The arguments `(o, Y, z)` of a factor field. -/
def rootArgs {k n : ℕ} (o : Space k) (Y : Space n) (z : ℝ) : Space (k + n + 1) :=
  Fin.append (Fin.append o Y) (fun _ : Fin 1 => z)

theorem rootArgs_last {k n : ℕ} (o : Space k) (Y : Space n) (z : ℝ) :
    rootArgs o Y z (Fin.last (k + n)) = z := by
  change Fin.append (Fin.append o Y) (fun _ : Fin 1 => z) (Fin.natAdd (k + n) 0) = z
  rw [Fin.append_right]

theorem rootArgs_add_smul {k n : ℕ} (o : Space k) (Y : Space n) (w t : ℝ) :
    rootArgs o Y w + t • rootArgs (0 : Space k) (0 : Space n) 1 = rootArgs o Y (w + t) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp [rootArgs, Fin.append_left]
    · simp [rootArgs, Fin.append_left, Fin.append_right]
  · simp [rootArgs, Fin.append_right]

/-- The derivative of a factor field in its state argument, written as a
directional derivative in the argument space. -/
def stateSlope {k n : ℕ} (E : BoundedAnalyticField (k + n + 1)) (o : Space k) (Y : Space n)
    (w : ℝ) : ℝ :=
  deriv (fun t : ℝ => E.realValue (rootArgs o Y w + t • rootArgs (0 : Space k) (0 : Space n) 1)) 0

theorem deriv_eq_stateSlope {k n : ℕ} (E : BoundedAnalyticField (k + n + 1)) (o : Space k)
    (Y : Space n) (w : ℝ) :
    deriv (fun z => E.realValue (rootArgs o Y z)) w = stateSlope E o Y w := by
  unfold stateSlope
  simp_rw [rootArgs_add_smul]
  have h := deriv_comp_const_add (fun z => E.realValue (rootArgs o Y z)) w 0
  simp only [add_zero] at h
  exact h.symm

/-- Directional derivatives of a bounded analytic field are definable on the
real points of a ball whose double lies in its domain. -/
theorem directional_definable_on_ball {r : ℕ} (E : BoundedAnalyticField r)
    (C : ComplexSpace r) {R : ℝ} (hR : 0 < R)
    (hroom : Metric.ball C (2 * R) ⊆ E.domain) (v : Space r) :
    GloballySubanalyticOn {y : Space r | complexify y ∈ Metric.ball C R}
      (fun y => deriv (fun t : ℝ => E.realValue (y + t • v)) 0) := by
  set S : Set (Space r) := {y | complexify y ∈ Metric.ball C R} with hSdef
  have hS : GloballySubanalytic S := globallySubanalytic_complexBall C hR
  have hf := Hilbert16.TerminalModels.realValue_definable_on_ball E C hR hroom
  have hind := globallySubanalyticOn_indicator hf
  have hdir := Hilbert16.Preparation.definable_directional_derivatives_proof r _ hind v
  refine (globallySubanalyticOn_mono hdir hS (subset_univ _)).congr ?_
  intro y hy
  apply Filter.EventuallyEq.deriv_eq
  have hcont : Continuous (fun t : ℝ => complexify (y + t • v)) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp
      ((continuous_apply j).comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hopen : IsOpen {t : ℝ | complexify (y + t • v) ∈ Metric.ball C R} :=
    Metric.isOpen_ball.preimage hcont
  have h0 : (0 : ℝ) ∈ {t : ℝ | complexify (y + t • v) ∈ Metric.ball C R} := by
    change complexify (y + (0 : ℝ) • v) ∈ Metric.ball C R
    rw [zero_smul, add_zero]
    exact hy
  filter_upwards [hopen.mem_nhds h0] with t ht
  exact Set.indicator_of_mem (s := S) (f := E.realValue) ht

/-- The field `E` on the doubled ball, continued outside by the affine
function `u ↦ u_last - T`. -/
def cutField {r : ℕ} (E : BoundedAnalyticField (r + 1)) (C : ComplexSpace (r + 1)) (R T : ℝ)
    (hroom : Metric.ball C (2 * R) ⊆ E.domain) : BoundedAnalyticField (r + 1) where
  domain := Metric.ball C (2 * R)
  domain_open := Metric.isOpen_ball
  value u := if u ∈ Metric.ball C (2 * R) then E.value u else u (Fin.last r) - T
  analytic u hu := (E.analytic u (hroom hu)).congr (by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
    exact (if_pos hv).symm)
  bound := E.bound
  bound_positive := E.bound_positive
  bounded u hu := by
    simp only [if_pos hu]
    exact E.bounded u (hroom hu)
  real_values x hx := by
    simp only [if_pos hx]
    exact E.real_values x (hroom hx)

theorem cutField_realValue_of_mem {r : ℕ} (E : BoundedAnalyticField (r + 1))
    (C : ComplexSpace (r + 1)) (R T : ℝ) (hroom : Metric.ball C (2 * R) ⊆ E.domain)
    {y : Space (r + 1)} (hy : complexify y ∈ Metric.ball C (2 * R)) :
    (cutField E C R T hroom).realValue y = E.realValue y := by
  change (if complexify y ∈ Metric.ball C (2 * R) then E.value (complexify y)
    else complexify y (Fin.last r) - T).re = (E.value (complexify y)).re
  rw [if_pos hy]

theorem cutField_realValue_of_not_mem {r : ℕ} (E : BoundedAnalyticField (r + 1))
    (C : ComplexSpace (r + 1)) (R T : ℝ) (hroom : Metric.ball C (2 * R) ⊆ E.domain)
    {y : Space (r + 1)} (hy : complexify y ∉ Metric.ball C (2 * R)) :
    (cutField E C R T hroom).realValue y = y (Fin.last r) - T := by
  change (if complexify y ∈ Metric.ball C (2 * R) then E.value (complexify y)
    else complexify y (Fin.last r) - T).re = _
  rw [if_neg hy]
  simp [complexify]

/-- Near a point of the doubled ball, the state section of the cut field is
the state section of the original field. -/
theorem cutField_eventuallyEq {k n : ℕ} (E : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) (R T : ℝ) (hroom : Metric.ball C (2 * R) ⊆ E.domain)
    (o : Space k) (Y : Space n) {w : ℝ}
    (hw : complexify (rootArgs o Y w) ∈ Metric.ball C (2 * R)) :
    (fun z => (cutField E C R T hroom).realValue (rootArgs o Y z)) =ᶠ[𝓝 w]
      (fun z => E.realValue (rootArgs o Y z)) := by
  have hcont : Continuous (fun z : ℝ => complexify (rootArgs o Y z)) := by
    refine continuous_pi fun j => Complex.continuous_ofReal.comp ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [rootArgs, Fin.append_left]
      exact continuous_const
    · simp only [rootArgs, Fin.append_right]
      exact continuous_id
  filter_upwards [(Metric.isOpen_ball.preimage hcont).mem_nhds hw] with z hz
  exact cutField_realValue_of_mem E C R T hroom hz

theorem cutField_stateSlope {k n : ℕ} (E : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) (R T : ℝ) (hroom : Metric.ball C (2 * R) ⊆ E.domain)
    (o : Space k) (Y : Space n) {w : ℝ}
    (hw : complexify (rootArgs o Y w) ∈ Metric.ball C (2 * R)) :
    stateSlope (cutField E C R T hroom) o Y w = deriv (fun z => E.realValue (rootArgs o Y z)) w := by
  rw [← deriv_eq_stateSlope]
  exact (cutField_eventuallyEq E C R T hroom o Y hw).deriv_eq

/-- Arguments whose state exceeds `‖C‖ + 2R` lie outside the doubled ball. -/
theorem rootArgs_not_mem_ball {k n : ℕ} (C : ComplexSpace (k + n + 1)) (R : ℝ)
    (o : Space k) (Y : Space n) {z : ℝ} (hz : ‖C‖ + 2 * R < z) :
    complexify (rootArgs o Y z) ∉ Metric.ball C (2 * R) := by
  intro h
  have hd := (dist_le_pi_dist (complexify (rootArgs o Y z)) C (Fin.last (k + n))).trans_lt h
  have hlast : complexify (rootArgs o Y z) (Fin.last (k + n)) = (z : ℂ) := by
    simp only [complexify, rootArgs_last]
  rw [hlast, dist_eq_norm] at hd
  have hC : ‖C (Fin.last (k + n))‖ ≤ ‖C‖ := norm_le_pi_norm C _
  have h1 : ‖(z : ℂ)‖ ≤ ‖(z : ℂ) - C (Fin.last (k + n))‖ + ‖C (Fin.last (k + n))‖ :=
    norm_le_norm_sub_add _ _
  have h2 : z ≤ ‖(z : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self z
  linarith

/-- The far state `‖C‖ + 2R + 1`. -/
def farState {r : ℕ} (C : ComplexSpace r) (R : ℝ) : ℝ := ‖C‖ + 2 * R + 1

/-- The cut field has a simple zero, of state derivative one, at the far state,
for all ordinary and profile arguments. -/
theorem cutField_far_root {k n : ℕ} (E : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) (R : ℝ)
    (hroom : Metric.ball C (2 * R) ⊆ E.domain) (o : Space k) (Y : Space n) :
    (cutField E C R (farState C R) hroom).realValue (rootArgs o Y (farState C R)) = 0 ∧
      deriv (fun z => (cutField E C R (farState C R) hroom).realValue (rootArgs o Y z))
        (farState C R) = 1 := by
  have hfar : ∀ z, ‖C‖ + 2 * R < z →
      (cutField E C R (farState C R) hroom).realValue (rootArgs o Y z) = z - farState C R := by
    intro z hz
    rw [cutField_realValue_of_not_mem E C R _ hroom (rootArgs_not_mem_ball C R o Y hz),
      rootArgs_last]
  have hT : ‖C‖ + 2 * R < farState C R := by
    unfold farState
    linarith
  refine ⟨by rw [hfar _ hT, sub_self], ?_⟩
  have hev : (fun z => (cutField E C R (farState C R) hroom).realValue (rootArgs o Y z)) =ᶠ[𝓝 (farState C R)]
      (fun z => z - farState C R) := by
    filter_upwards [Ioi_mem_nhds hT] with z hz
    exact hfar z hz
  rw [hev.deriv_eq]
  simp

end Hilbert16.RegularSubdivision
