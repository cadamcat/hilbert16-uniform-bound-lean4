import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3PathCalc
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
/-!
# The straightening shift is nearly constant in the state

Along the slow curve, the real part of the state shift has small derivative:
the shift is Lipschitz (from the bounded ball) with constant `L`, and the
curve moves only in the slow directions with speed at most `βmax·ε₀`, so the
scalar rate is at most `L·βmax·ε₀`. This makes the straightened state a
small perturbation of the logarithmic state, preserving chart regularity.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real

variable {k r : ℕ} {S0 : Finset (Fin r)}

/-- The Lipschitz constant of the state shift on its half ball. -/
def shiftLip (T : L3Setup k r S0) : ℝ := 4 * (2 * π * T.D) / T.δ

theorem shiftLip_nonneg (T : L3Setup k r S0) : 0 ≤ shiftLip T := by
  unfold shiftLip
  have hδ := T.δ_pos
  positivity

/-- The scalar rate of the shift along the slow curve is small with the
slow profiles. -/
theorem shiftDeriv_bound (T : L3Setup k r S0)
    (o : Space k) (χs : Space S0.card) (v : ℝ) (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀)
    (hwU : slowCurve o χs T.D T.Ws v ∈ ball (Fin.append T.o0 0) (T.δ / 2))
    (hprof : ∀ s : Fin S0.card,
      ‖slowCurve o χs T.D T.Ws v (Fin.natAdd k s)‖ ≤ ε₀) :
    ‖deriv (fun v => (stateShift T.F S0 T.D T.Ws
      (slowCurve o χs T.D T.Ws v)).re) v‖ ≤
      shiftLip T * (T.βmax * ε₀) := by
  have hδ := T.δ_pos
  set w := slowCurve o χs T.D T.Ws v with hwdef
  set S := stateShift T.F S0 T.D T.Ws with hSdef
  have hw0r : conjV (Fin.append T.o0 (0 : ComplexSpace S0.card)) =
      Fin.append T.o0 0 := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun s => ?_) i
    · simp only [conjV, Fin.append_left]
      exact congrFun T.o0_real l
    · simp [conjV, Fin.append_right]
  obtain ⟨hAn, _, _, _, _, _, _, hLip⟩ := stateShift_facts T.F S0 T.c T.ρ T.ρ_pos
    T.room T.sym (Fin.append T.o0 (0 : ComplexSpace S0.card)) hw0r T.center
    T.norm (fun i => by simp) T.D T.Ws
  have hwU' : w ∈ ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ :=
    ball_subset_ball (by linarith) hwU
  have hF : HasFDerivAt S (fderiv ℂ S w) w :=
    (hAn w hwU').differentiableAt.hasFDerivAt
  -- Lipschitz neighborhood inside the half ball
  obtain ⟨rr, hrr, hrsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hwU)
  have hsub : ball w rr ⊆ closedBall (Fin.append T.o0 (0 : ComplexSpace S0.card))
      (T.δ / 2) :=
    Subset.trans hrsub ball_subset_closedBall
  have hdist : ∀ x ∈ ball w rr, ∀ y ∈ ball w rr,
      dist (S x) (S y) ≤
        (4 * (2 * π * (T.D : ℝ)) / straightRadius T.F T.ρ) * dist x y := by
    intro x hx y hy
    have h := hLip x (hsub hx) y (hsub hy)
    simpa [dist_eq_norm] using h
  have hlip : LipschitzOnWith ⟨shiftLip T, shiftLip_nonneg T⟩ S (ball w rr) :=
    lipschitzOnWith_iff_dist_le_mul.mpr hdist
  have hDfnorm : ‖fderiv ℂ S w‖ ≤ shiftLip T :=
    hF.le_of_lipschitzOn (Metric.ball_mem_nhds w hrr) hlip
  -- the curve derivative and the composition
  have h1d : HasDerivAt (slowCurve o χs T.D T.Ws)
      (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) * w i) v :=
    slowCurve_hasDerivAt o χs T.D T.Ws v
  have hwF : HasFDerivAt (slowCurve o χs T.D T.Ws)
      (ContinuousLinearMap.toSpanSingleton ℝ
        (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) * w i)) v :=
    h1d.hasFDerivAt
  have hcompF : HasFDerivAt (stateShift T.F S0 T.D T.Ws ∘ slowCurve o χs T.D T.Ws)
      ((fderiv ℂ S w).restrictScalars ℝ |>.comp
        (ContinuousLinearMap.toSpanSingleton ℝ
          (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) * w i))) v :=
    HasFDerivAt.comp v (hF.restrictScalars (𝕜 := ℝ)) hwF
  have hreF : HasFDerivAt (fun v => (S (slowCurve o χs T.D T.Ws v)).re)
      (Complex.reCLM.comp ((fderiv ℂ S w).restrictScalars ℝ |>.comp
        (ContinuousLinearMap.toSpanSingleton ℝ
          (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) * w i)))) v :=
    HasFDerivAt.comp v Complex.reCLM.hasFDerivAt hcompF
  have hderiv : deriv (fun v => (S (slowCurve o χs T.D T.Ws v)).re) v =
      (Complex.reCLM.comp ((fderiv ℂ S w).restrictScalars ℝ |>.comp
        (ContinuousLinearMap.toSpanSingleton ℝ
          (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) * w i)))) 1 :=
    HasDerivAt.deriv (HasFDerivAt.hasDerivAt hreF)
  rw [hderiv]
  -- the curve direction is slow-small
  have htnorm : ‖fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) * w i‖ ≤
      T.βmax * ε₀ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg T.βmax_nonneg hε₀)).mpr fun i => ?_
    refine Fin.addCases (fun l => ?_) (fun s => ?_) i
    · have hz : (((slowWeights T.Ws (Fin.castAdd S0.card l) : ℤ) : ℂ) / (T.D : ℂ)) *
          w (Fin.castAdd S0.card l) = 0 := by
        simp [slowWeights, Fin.append_left]
      rw [hz, norm_zero]
      exact mul_nonneg T.βmax_nonneg hε₀
    · have hβ : ((T.Ws s : ℂ) / (T.D : ℂ)) =
          ((T.β ((S0.orderIsoOfFin rfl s).1) : ℝ) : ℂ) := by
        rw [T.β_slow s, slowBeta]
        push_cast
        ring
      calc ‖(((slowWeights T.Ws (Fin.natAdd k s) : ℤ) : ℂ) / T.D) *
            w (Fin.natAdd k s)‖
          = ‖(((T.Ws s : ℤ) : ℂ) / T.D)‖ * ‖w (Fin.natAdd k s)‖ := by
            simp [slowWeights, norm_mul]
        _ = |T.β ((S0.orderIsoOfFin rfl s).1)| * ‖w (Fin.natAdd k s)‖ := by
            rw [hβ, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ T.βmax * ε₀ :=
            mul_le_mul (T.β_le _) (hprof s) (norm_nonneg _) T.βmax_nonneg
  have hval : (Complex.reCLM.comp ((fderiv ℂ S w).restrictScalars ℝ |>.comp
      (ContinuousLinearMap.toSpanSingleton ℝ
        (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) * w i)))) 1 =
      Complex.reCLM ((fderiv ℂ S w)
        (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) * w i)) := by
    simp [ContinuousLinearMap.comp_apply]
  rw [hval]
  calc ‖Complex.reCLM ((fderiv ℂ S w)
          (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) * w i))‖
      ≤ ‖(fderiv ℂ S w)
        (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) * w i)‖ := by
        simpa using Complex.abs_re_le_norm _
    _ = ‖fderiv ℂ S w
        (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) * w i)‖ := rfl
    _ ≤ ‖fderiv ℂ S w‖ *
        ‖fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) * w i‖ :=
        (fderiv ℂ S w).le_opNorm _
    _ ≤ shiftLip T * (T.βmax * ε₀) :=
        mul_le_mul hDfnorm htnorm (norm_nonneg _)
          (le_trans (norm_nonneg _) hDfnorm)

#print axioms shiftDeriv_bound

/-- The shift along the slow curve is differentiable with explicit rate. -/
theorem shiftHasDerivAt (T : L3Setup k r S0)
    (o : Space k) (χs : Space S0.card) (v : ℝ)
    (hwU : slowCurve o χs T.D T.Ws v ∈ ball (Fin.append T.o0 0) (T.δ / 2)) :
    HasDerivAt (fun v => (stateShift T.F S0 T.D T.Ws
      (slowCurve o χs T.D T.Ws v)).re)
      ((Complex.reCLM.comp ((fderiv ℂ (stateShift T.F S0 T.D T.Ws)
        (slowCurve o χs T.D T.Ws v)).restrictScalars ℝ |>.comp
        (ContinuousLinearMap.toSpanSingleton ℝ
          (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) *
            slowCurve o χs T.D T.Ws v i)))) 1) v := by
  have hδ := T.δ_pos
  have hw0r : conjV (Fin.append T.o0 (0 : ComplexSpace S0.card)) =
      Fin.append T.o0 0 := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun s => ?_) i
    · simp only [conjV, Fin.append_left]
      exact congrFun T.o0_real l
    · simp [conjV, Fin.append_right]
  obtain ⟨hAn, _, _, _, _, _, _, _⟩ := stateShift_facts T.F S0 T.c T.ρ T.ρ_pos
    T.room T.sym (Fin.append T.o0 (0 : ComplexSpace S0.card)) hw0r T.center
    T.norm (fun i => by simp) T.D T.Ws
  have hwU' : slowCurve o χs T.D T.Ws v ∈
      ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ :=
    ball_subset_ball (by linarith) hwU
  have hF : HasFDerivAt (stateShift T.F S0 T.D T.Ws)
      (fderiv ℂ (stateShift T.F S0 T.D T.Ws) (slowCurve o χs T.D T.Ws v))
      (slowCurve o χs T.D T.Ws v) :=
    (hAn _ hwU').differentiableAt.hasFDerivAt
  have h1d : HasDerivAt (slowCurve o χs T.D T.Ws)
      (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) *
        slowCurve o χs T.D T.Ws v i) v :=
    slowCurve_hasDerivAt o χs T.D T.Ws v
  have hwF : HasFDerivAt (slowCurve o χs T.D T.Ws)
      (ContinuousLinearMap.toSpanSingleton ℝ
        (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) *
          slowCurve o χs T.D T.Ws v i)) v :=
    h1d.hasFDerivAt
  have hcompF : HasFDerivAt
      (stateShift T.F S0 T.D T.Ws ∘ slowCurve o χs T.D T.Ws)
      ((fderiv ℂ (stateShift T.F S0 T.D T.Ws)
        (slowCurve o χs T.D T.Ws v)).restrictScalars ℝ |>.comp
        (ContinuousLinearMap.toSpanSingleton ℝ
          (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) *
            slowCurve o χs T.D T.Ws v i))) v :=
    HasFDerivAt.comp v (hF.restrictScalars (𝕜 := ℝ)) hwF
  have hreF : HasFDerivAt (fun v => (stateShift T.F S0 T.D T.Ws
      (slowCurve o χs T.D T.Ws v)).re)
      (Complex.reCLM.comp ((fderiv ℂ (stateShift T.F S0 T.D T.Ws)
        (slowCurve o χs T.D T.Ws v)).restrictScalars ℝ |>.comp
        (ContinuousLinearMap.toSpanSingleton ℝ
          (fun i => (((slowWeights T.Ws i : ℤ) : ℂ) / T.D) *
            slowCurve o χs T.D T.Ws v i)))) v :=
    HasFDerivAt.comp v Complex.reCLM.hasFDerivAt hcompF
  exact HasFDerivAt.hasDerivAt hreF

#print axioms shiftHasDerivAt

end Hilbert16.TerminalAnnuli
