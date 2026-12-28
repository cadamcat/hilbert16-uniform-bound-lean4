import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Inverse
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3ShiftOp
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.RealOps
/-!
# The orbit average of the un-straightened point as one bounded operation

For a straightening cell, the orbit average evaluated at the ordinary block
and the un-straightened slow amplitudes `Ψ(o, Y)` is complex analytic as long
as `o` lies in the half inverse ball and `Y` in the inverse ball: there
`‖Ψ(o, Y)‖ ≤ δ/2`, so the average point lies in the uniform ball of radius
`δ`. In rescaled coordinates `o = o₀ + (δ/2) u`, `Y = r₀ v` this is the unit
ball, and the real part of the average is one bounded analytic operation of
radius `1/2`; it is at least `2/3` there. The exponential of a multiple of
the straightening shift is a bounded analytic operation on the ball of the
shift.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric
open scoped Real

theorem cAppend_analyticC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m n : ℕ} {f : E → ComplexSpace m} {g : E → ComplexSpace n} {y : E}
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) y := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) idx
  · simp only [Fin.append_left]
    exact analyticAt_pi_iff.mp hf l
  · simp only [Fin.append_right]
    exact analyticAt_pi_iff.mp hg l

theorem complexify_zero {n : ℕ} : complexify (0 : Space n) = 0 := by
  funext i
  simp [complexify]

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- The rescaled inverse point. -/
def bPt (u : ComplexSpace (k + S0.card)) : ComplexSpace k × ComplexSpace S0.card :=
  (fun l => T.o0 l + ((T.δ / 2 : ℝ) : ℂ) * u (Fin.castAdd S0.card l),
    fun s => ((T.r0 : ℝ) : ℂ) * u (Fin.natAdd k s))

/-- The average at the un-straightened rescaled point. -/
def bF (u : ComplexSpace (k + S0.card)) : ℂ :=
  straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹)
    (Fin.append (bPt T u).1 (T.Ψ (bPt T u)))

theorem bPt_mem (u : ComplexSpace (k + S0.card)) (hu : u ∈ ball (0 : ComplexSpace (k + S0.card)) 1) :
    bPt T u ∈ ball T.o0 (T.δ / 2) ×ˢ ball (0 : ComplexSpace S0.card) T.r0 := by
  have hδ := T.δ_pos
  have hr := T.r0_pos
  rw [mem_ball, dist_zero_right] at hu
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, pi_norm_lt_iff (by linarith)]
    intro l
    have hl : ‖u (Fin.castAdd S0.card l)‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm u _) hu
    simp only [bPt, Pi.sub_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < T.δ / 2)]
    nlinarith [norm_nonneg (u (Fin.castAdd S0.card l))]
  · rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro s
    have hs : ‖u (Fin.natAdd k s)‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm u _) hu
    simp only [bPt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith [norm_nonneg (u (Fin.natAdd k s))]

theorem bPt_analytic (u : ComplexSpace (k + S0.card)) : AnalyticAt ℂ (bPt T) u := by
  refine AnalyticAt.prod (AnalyticAt.pi fun l => ?_) (AnalyticAt.pi fun s => ?_)
  · exact analyticAt_const.add (analyticAt_const.mul
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + S0.card) => ℂ)
        (Fin.castAdd S0.card l)).analyticAt u))
  · exact analyticAt_const.mul
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + S0.card) => ℂ)
        (Fin.natAdd k s)).analyticAt u)

/-- On the unit ball the average point lies in the uniform ball. -/
theorem bAvgPt_mem (u : ComplexSpace (k + S0.card)) (hu : u ∈ ball (0 : ComplexSpace (k + S0.card)) 1) :
    Fin.append (bPt T u).1 (T.Ψ (bPt T u)) ∈ T.bhatU := by
  have hδ := T.δ_pos
  have hw := bPt_mem T u hu
  have hΨ : ‖T.Ψ (bPt T u)‖ ≤ T.δ / 2 := (T.Ψ_inv _ hw).1
  have e0 : T.bhatU = ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ := rfl
  rw [e0]
  refine (append_mem_ball_iff _ _ _ _ hδ).mpr ⟨ball_subset_ball (by linarith) hw.1, ?_⟩
  rw [mem_ball, dist_zero_right]
  linarith

theorem bF_analytic : AnalyticOnNhd ℂ (bF T) (ball (0 : ComplexSpace (k + S0.card)) 1) := by
  intro u hu
  have hw := bPt_mem T u hu
  have hΨ : AnalyticAt ℂ T.Ψ (bPt T u) := T.Ψ_analytic _ hw
  have hin : AnalyticAt ℂ (fun u => Fin.append (bPt T u).1 (T.Ψ (bPt T u))) u :=
    cAppend_analyticC (analyticAt_fst.comp (bPt_analytic T u))
      (hΨ.comp (bPt_analytic T u))
  have hAv := T.bhatU_facts.1 _ (bAvgPt_mem T u hu)
  exact AnalyticAt.comp (f := fun u => Fin.append (bPt T u).1 (T.Ψ (bPt T u))) hAv hin

/-- The real part of the average at the un-straightened rescaled point, as
one bounded analytic operation. -/
def bOp : BoundedAnalyticOperation (k + S0.card) :=
  reOp (bF T) 0 (1 / 2) (by norm_num) (by
    rw [complexify_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    exact bF_analytic T)

theorem bOp_center : (bOp T).center = 0 := rfl

theorem bOp_radius : (bOp T).radius = 1 / 2 := rfl

theorem bOp_value (v : Space (k + S0.card)) : (bOp T).value v = (bF T (complexify v)).re := rfl

/-- The operation is at least `2/3` on its ball. -/
theorem bOp_value_ge (v : Space (k + S0.card)) (hv : v ∈ ball (0 : Space (k + S0.card)) (1 / 2)) :
    2 / 3 ≤ (bOp T).value v := by
  have hu : complexify v ∈ ball (0 : ComplexSpace (k + S0.card)) 1 := by
    rw [mem_ball, dist_zero_right, norm_complexify]
    rw [mem_ball, dist_zero_right] at hv
    linarith
  have h := T.bhatU_facts.2 _ (bAvgPt_mem T _ hu)
  have hre : |(bF T (complexify v)).re - 1| ≤ 1 / 3 := by
    have e : (bF T (complexify v) - 1).re = (bF T (complexify v)).re - 1 := by
      simp [Complex.sub_re]
    rw [← e]
    exact le_trans (Complex.abs_re_le_norm _) h
  rw [bOp_value]
  linarith [(abs_le.mp hre).1]

/-- The rescaled real argument of the operation. -/
def bArg (ord : Space k) (ys : Space S0.card) : Space (k + S0.card) :=
  Fin.append (fun l => (ord l - o0Real T l) / (T.δ / 2)) (fun s => ys s / T.r0)

theorem bPt_bArg (ord : Space k) (ys : Space S0.card) :
    bPt T (complexify (bArg T ord ys)) = (complexify ord, complexify ys) := by
  have hδ := T.δ_pos
  have hr := T.r0_pos
  have ho : ∀ l, T.o0 l = ((o0Real T l : ℝ) : ℂ) := fun l => by
    have := congrFun (complexify_o0Real T) l
    simp only [complexify] at this
    exact this.symm
  have hδc : ((T.δ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hrc : ((T.r0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine Prod.ext (funext fun l => ?_) (funext fun s => ?_)
  · simp only [bPt, bArg, complexify, Fin.append_left, ho]
    push_cast
    field_simp
    ring
  · simp only [bPt, bArg, complexify, Fin.append_right]
    push_cast
    field_simp

/-- The operation at the rescaled argument is the real average at the
un-straightened point. -/
theorem bOp_bArg (ord : Space k) (ys : Space S0.card) :
    (bOp T).value (bArg T ord ys) =
      (straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹)
        (Fin.append (complexify ord) (T.Ψ (complexify ord, complexify ys)))).re := by
  rw [bOp_value]
  simp only [bF, bPt_bArg]

/-- Inverse-ball membership of the point gives operation-ball membership of
the rescaled argument. -/
theorem bArg_mem (ord : Space k) (ys : Space S0.card)
    (h : (complexify ord, complexify ys) ∈ ball T.o0 (T.δ / 4) ×ˢ
      ball (0 : ComplexSpace S0.card) (T.r0 / 2)) :
    bArg T ord ys ∈ ball (0 : Space (k + S0.card)) (1 / 2) := by
  have hδ := T.δ_pos
  have hr := T.r0_pos
  obtain ⟨h1, h2⟩ := h
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff (by linarith)] at h1
  rw [mem_ball, dist_zero_right, pi_norm_lt_iff (by linarith)] at h2
  have ho : ∀ l, T.o0 l = ((o0Real T l : ℝ) : ℂ) := fun l => by
    have := congrFun (complexify_o0Real T) l
    simp only [complexify] at this
    exact this.symm
  rw [mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
  intro c
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · have hl := h1 l
    simp only [Pi.sub_apply, complexify, ho, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hl
    simp only [bArg, Fin.append_left, Real.norm_eq_abs, abs_div,
      abs_of_pos (by linarith : (0 : ℝ) < T.δ / 2)]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · have hs := h2 s
    simp only [complexify, Complex.norm_real, Real.norm_eq_abs] at hs
    simp only [bArg, Fin.append_right, Real.norm_eq_abs, abs_div, abs_of_pos hr]
    rw [div_lt_iff₀ hr]
    linarith

/-- The exponential of a multiple of the straightening shift, on the ball of
the shift. -/
def expShiftOp (β : ℝ) : BoundedAnalyticOperation (k + S0.card) where
  center := (shiftOp T).center
  radius := (shiftOp T).radius
  radius_positive := (shiftOp T).radius_positive
  value := fun y => Real.exp (β * (shiftOp T).value y)
  analytic := fun y hy => (analyticAt_const.mul ((shiftOp T).analytic y hy)).rexp

theorem expShiftOp_value (β : ℝ) (y : Space (k + S0.card)) :
    (expShiftOp T β).value y = Real.exp (β * (shiftOp T).value y) := rfl

theorem shiftOp_center : (shiftOp T).center = w0Real T := rfl

theorem shiftOp_radius : (shiftOp T).radius = T.δ / 2 := rfl

#print axioms bOp
#print axioms bOp_value_ge
#print axioms bOp_bArg
#print axioms bArg_mem

end Hilbert16.TerminalAnnuli
