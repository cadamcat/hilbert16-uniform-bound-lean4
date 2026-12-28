import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RealContractionMargin
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.ImplicitRoots.ComplexGraph
import Hilbert16.ImplicitRoots.ComplexJets
import Hilbert16.ImplicitRoots.Contraction
/-! # A fixed unknown radius near the regular limiting hit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} (P : OrdinaryImplicitProblem Tag F n q b root)

/-- The regular limiting Jacobian and the given ordinary neighborhood
fix a single unknown ball. Later refinement of the source ordinary box
does not shrink this ball. Source: `04-calculus.tex:675–687`. -/
theorem squareRealLimit_radius {U : Set (Space (n + q))}
    (openU : IsOpen U) (base : Fin.append b root ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧
      (∀ c ∈ V, ∀ x ∈ closedBall root r, Fin.append c x ∈ U ∧
        DifferentiableAt ℝ P.limitingEquation (Fin.append c x) ∧
        ‖(squareRealLinearization P).toContinuousLinearMap -
          fderiv ℝ (fun v => P.limitingEquation (Fin.append c v)) x‖ ≤
            1 / (8 * (‖(squareRealLinearization P).symm.toContinuousLinearMap‖ + 1))) ∧
      ∀ c ∈ V, ‖P.limitingEquation (Fin.append c root)‖ ≤
        r / (16 * (‖(squareRealLinearization P).symm.toContinuousLinearMap‖ + 1)) := by
  let J := squareRealLinearization P
  let ε := 1 / (8 * (‖J.symm.toContinuousLinearMap‖ + 1))
  have εpos : 0 < ε := by dsimp [ε]; positivity
  let center := Fin.append b root
  let insert : Space q →L[ℝ] Space (n + q) :=
    (appendL ℝ ℝ n q).comp (ContinuousLinearMap.inr ℝ _ _)
  let derivative := fun t => (fderiv ℝ P.limitingEquation t).comp insert
  have fiber (c : Space n) (x : Space q)
      (diff : DifferentiableAt ℝ P.limitingEquation (Fin.append c x)) :
      fderiv ℝ (fun v => P.limitingEquation (Fin.append c v)) x = derivative (Fin.append c x) := by
    have h : HasFDerivAt (fun v => Fin.append c v) insert x := by
      simpa only [insert, Function.comp_def, appendL_apply] using
        (appendL ℝ ℝ n q).hasFDerivAt.comp x (hasFDerivAt_prodMk_right c x)
    exact (diff.hasFDerivAt.comp x h).fderiv
  have actual : derivative center = J.toContinuousLinearMap :=
    (fiber b root P.limiting_analytic.differentiableAt).symm
  have continuousD : ContinuousAt derivative center := by
    have h := P.limiting_analytic.contDiffAt (n := (⊤ : ℕ∞))
    exact (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt.clm_comp continuousAt_const
  have derivativeSmall : ∀ᶠ t in 𝓝 center, ‖J.toContinuousLinearMap - derivative t‖ < ε := by
    have H := continuousD.eventually (Metric.ball_mem_nhds (derivative center) εpos)
    filter_upwards [H] with t ht
    simpa only [Metric.mem_ball, dist_eq_norm, actual, norm_sub_rev] using ht
  have analytic := P.limiting_analytic.eventually_analyticAt
  have near : ∀ᶠ t in 𝓝 center, t ∈ U := openU.mem_nhds base
  obtain ⟨ρ, ρpos, room⟩ := Metric.mem_nhds_iff.mp (near.and (analytic.and derivativeSmall))
  let r := ρ / 2
  have rpos : 0 < r := by dsimp [r]; linarith
  let δ := r / (16 * (‖J.symm.toContinuousLinearMap‖ + 1))
  have δpos : 0 < δ := by dsimp [δ]; positivity
  have appendContinuous : ContinuousAt (fun c => Fin.append c root) b := by
    have hc : Continuous (fun c : Space n => (c, root)) := continuous_id.prodMk continuous_const
    simpa only [Function.comp_def, appendL_apply] using
      ((appendL ℝ ℝ n q).continuous.comp hc).continuousAt
  have limitingContinuous : ContinuousAt P.limitingEquation (Fin.append b root) :=
    P.limiting_analytic.continuousAt
  have residual : ContinuousAt (fun c => P.limitingEquation (Fin.append c root)) b := by
    have h := limitingContinuous.comp_of_eq appendContinuous (show Fin.append b root = Fin.append b root from rfl)
    simpa only [Function.comp_def] using h
  have smallR : ∀ᶠ c in 𝓝 b, ‖P.limitingEquation (Fin.append c root)‖ < δ := by
    have H := residual.eventually (Metric.ball_mem_nhds (P.limitingEquation center) δpos)
    simpa only [center, P.limiting_zero, Metric.mem_ball, dist_zero_right] using H
  obtain ⟨ρ', ρ'pos, residualBound⟩ := Metric.mem_nhds_iff.mp smallR
  let V := ball b (min r ρ')
  refine ⟨r, rpos, V, isOpen_ball, mem_ball_self (lt_min rpos ρ'pos), ?_, ?_⟩
  · intro c hc x hx
    have closeC : ‖c - b‖ < r := by
      simpa only [Metric.mem_ball, dist_eq_norm] using ball_subset_ball (min_le_left r ρ') hc
    have closeX : ‖x - root‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hx
    have diff : Fin.append c x - center = Fin.append (c - b) (x - root) := by
      funext i
      exact Fin.addCases (fun j => by simp [center]) (fun j => by simp [center]) i
    have hdist : Fin.append c x ∈ ball center ρ := by
      rw [mem_ball, dist_eq_norm, diff]
      exact ((norm_fin_append_le _ _).trans (max_le closeC.le closeX)).trans_lt (by dsimp [r]; linarith)
    obtain ⟨hU, ha, hd⟩ := room hdist
    exact ⟨hU, ha.differentiableAt, by rw [fiber c x ha.differentiableAt]; exact hd.le⟩
  · intro c hc
    exact (residualBound (ball_subset_ball (min_le_right r ρ') hc)).le

#print axioms squareRealLimit_radius

end Hilbert16.CleanRoom
