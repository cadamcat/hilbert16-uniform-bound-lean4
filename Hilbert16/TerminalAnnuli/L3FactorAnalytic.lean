import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
/-!
# Analyticity and bound of the straightened factor

On its domain the straightened factor is a composition of the analytic
inverse slow profile map, the analytic state shift, exponentials, the
factor and the reciprocal slow factor, hence analytic; its modulus is at most
four thirds of the factor bound.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real ComplexConjugate

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

theorem hw0r : conjV (Fin.append T.o0 (0 : ComplexSpace S0.card)) = Fin.append T.o0 0 := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · have := congrFun T.o0_real l; simpa [conjV] using this
  · simp [conjV]

theorem shift_analytic : AnalyticOnNhd ℂ (stateShift T.F S0 T.D T.Ws)
    (ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ) :=
  (stateShift_facts T.F S0 T.c T.ρ T.ρ_pos T.room T.sym _ T.hw0r
    T.center T.norm (fun i => by simp) T.D T.Ws).1

/-- The slow factor at points of the straightening ball. -/
theorem slow_facts (y : ComplexSpace (k + S0.card))
    (hy : y ∈ ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ) :
    slowArgs S0 y ∈ T.F.domain ∧ slowFactor T.F S0 y ≠ 0 ∧ ‖(slowFactor T.F S0 y)⁻¹‖ ≤ 4 / 3 := by
  have h1 := slowFactor_near_one T.F S0 T.c T.ρ T.ρ_pos T.room _ T.center T.norm y
    (by rw [mem_ball, dist_eq_norm] at hy; exact hy)
  obtain ⟨-, hb⟩ := inv_slowFactor_facts T.F S0 T.c T.ρ T.ρ_pos T.room _ T.center T.norm
  have hn : (3 : ℝ) / 4 ≤ ‖slowFactor T.F S0 y‖ := by
    have := norm_sub_norm_le (1 : ℂ) (slowFactor T.F S0 y)
    rw [norm_one, norm_sub_rev] at this
    linarith [h1.2]
  refine ⟨h1.1, fun h => by rw [h, norm_zero] at hn; linarith, (hb y hy).2⟩

theorem g1_analytic' (w : ComplexSpace (k + r + 1)) :
    AnalyticAt ℂ (fun w : ComplexSpace (k + r + 1) => (wo w, slowRestrict S0 (wy w))) w := by
  refine AnalyticAt.prod ?_ ?_
  · refine AnalyticAt.pi fun i => ?_
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + r + 1) => ℂ) _).analyticAt w
  · refine AnalyticAt.pi fun i => ?_
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + r + 1) => ℂ) _).analyticAt w

theorem coord_analytic' (w : ComplexSpace (k + r + 1)) (i : Fin (k + r + 1)) :
    AnalyticAt ℂ (fun w : ComplexSpace (k + r + 1) => w i) w :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + r + 1) => ℂ) i).analyticAt w

theorem Xs_analytic (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) :
    AnalyticAt ℂ (fun w => l3Xs S0 T.Ψ (wo w) (wy w)) w :=
  AnalyticAt.comp (g := T.Ψ) (f := fun w : ComplexSpace (k + r + 1) => (wo w, slowRestrict S0 (wy w)))
    (T.Ψ_analytic _ (T.point_facts w hw).1) (g1_analytic' (S0 := S0) w)

theorem A_analytic (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) :
    AnalyticAt ℂ (fun w => (Fin.append (wo w) (l3Xs S0 T.Ψ (wo w) (wy w)) :
      ComplexSpace (k + S0.card))) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [Fin.append_left, wo]; exact coord_analytic' w _
  · simp only [Fin.append_right]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S0.card => ℂ) l).analyticAt _).comp
      (T.Xs_analytic w hw)

theorem h_analytic (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) :
    AnalyticAt ℂ (fun w => l3h S0 T.F T.D T.Ws T.Ψ (wo w) (wy w)) w :=
  AnalyticAt.comp (g := stateShift T.F S0 T.D T.Ws)
    (f := fun w => (Fin.append (wo w) (l3Xs S0 T.Ψ (wo w) (wy w)) : ComplexSpace (k + S0.card)))
    (T.shift_analytic _ (T.point_facts w hw).2.2.1) (T.A_analytic w hw)

theorem X_analytic (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) :
    AnalyticAt ℂ (fun w => l3X S0 T.F T.D T.Ws T.β T.Ψ (wo w) (wy w)) w := by
  refine AnalyticAt.pi fun j => ?_
  by_cases hj : j ∈ S0
  · simp only [l3X, hj, dite_true]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S0.card => ℂ) _).analyticAt _).comp
      (T.Xs_analytic w hw)
  · simp only [l3X, hj, dite_false]
    exact (coord_analytic' w _).mul ((analyticAt_const.mul (T.h_analytic w hw)).cexp)

theorem args_analytic (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) :
    AnalyticAt ℂ (fun w => Fin.append (Fin.append (wo w) (l3X S0 T.F T.D T.Ws T.β T.Ψ (wo w) (wy w)))
      (fun _ : Fin 1 => (0 : ℂ))) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [Fin.append_left, wo]; exact coord_analytic' w _
    · simp only [Fin.append_left, Fin.append_right]
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) l).analyticAt _).comp
        (T.X_analytic w hw)
  · simp only [Fin.append_right]; exact analyticAt_const

/-- The straightened factor is analytic on its domain. -/
theorem l3Value_analytic : AnalyticOnNhd ℂ (l3Value S0 T.F T.D T.Ws T.β T.Ψ) T.dom := by
  intro w hw
  obtain ⟨-, -, hball, -, -, hdom⟩ := T.point_facts w hw
  obtain ⟨hsd, hne, -⟩ := T.slow_facts _ hball
  have hF := AnalyticAt.comp (g := T.F.value) (f := fun w => Fin.append (Fin.append (wo w)
      (l3X S0 T.F T.D T.Ws T.β T.Ψ (wo w) (wy w))) (fun _ : Fin 1 => (0 : ℂ)))
    (T.F.analytic _ hdom) (T.args_analytic w hw)
  have hS := AnalyticAt.comp (g := slowFactor T.F S0)
    (f := fun w => (Fin.append (wo w) (l3Xs S0 T.Ψ (wo w) (wy w)) : ComplexSpace (k + S0.card)))
    (slowFactor_analytic T.F S0 _ hsd) (T.A_analytic w hw)
  exact hF.mul (hS.inv hne)

/-- The straightened factor is bounded by four thirds of the factor bound. -/
theorem l3Value_bound (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) :
    ‖l3Value S0 T.F T.D T.Ws T.β T.Ψ w‖ ≤ T.F.bound * (4 / 3) := by
  obtain ⟨-, -, hball, -, -, hdom⟩ := T.point_facts w hw
  obtain ⟨-, -, hinv⟩ := T.slow_facts _ hball
  unfold l3Value
  rw [norm_mul]
  exact mul_le_mul (T.F.bounded _ hdom) hinv (norm_nonneg _) T.F.bound_positive.le

end L3Setup

#print axioms L3Setup.l3Value_analytic
#print axioms L3Setup.l3Value_bound

end Hilbert16.TerminalAnnuli
