import Hilbert16.TerminalModels.AnalyticStateFactor
import Hilbert16.TerminalModels.StateEuler
/-! # Analytic divided differences at independently moving states -/

noncomputable section

namespace Hilbert16.TerminalModels

open Filter
open scoped Topology

/-- The first coordinates of a state-increment argument. -/
def stateDifferenceBase (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.castSucc

/-- An analytic function has a joint analytic divided difference when both
the base point and its scalar state increment vary independently. Its value
at zero increment is the actual directional derivative.
Source: 10-terminal.tex:9–35,199–211; 11-counting.tex:447–473. -/
theorem analytic_state_difference {n : ℕ} (f : (Fin n → ℝ) → ℝ) (c v : (Fin n → ℝ))
    (hf : AnalyticAt ℝ f c) :
    ∃ u : (Fin (n + 1) → ℝ) → ℝ, AnalyticAt ℝ u 0 ∧
      (∀ᶠ x in 𝓝 0,
        f (c + stateDifferenceBase n x + x (Fin.last n) • v) -
          f (c + stateDifferenceBase n x) = x (Fin.last n) * u x) ∧
      u 0 = fderiv ℝ f c v := by
  let I := stateDifferenceBase n
  let P : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last n)
  let J : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) := I + P.smulRight v
  let g : (Fin (n + 1) → ℝ) → ℝ := fun x => f (c + J x) - f (c + I x)
  have hJ : AnalyticAt ℝ (fun x => c + J x) 0 := analyticAt_const.add (J.analyticAt 0)
  have hI : AnalyticAt ℝ (fun x => c + I x) 0 := analyticAt_const.add (I.analyticAt 0)
  have hg : AnalyticAt ℝ g 0 := by
    apply AnalyticAt.sub
    · have hfc : AnalyticAt ℝ f (c + J 0) := by simpa using hf
      exact AnalyticAt.comp (g := f) (f := fun x => c + J x) hfc hJ
    · have hfc : AnalyticAt ℝ f (c + I 0) := by simpa using hf
      exact AnalyticAt.comp (g := f) (f := fun x => c + I x) hfc hI
  have hzero : ∀ᶠ x in 𝓝 0, g (zeroState (Fin.last n) x) = 0 := by
    apply Filter.Eventually.of_forall
    intro x
    have hP : P (zeroState (Fin.last n) x) = 0 := by
      simp [P, zeroState]
    simp [g, J, ContinuousLinearMap.smulRight_apply, hP]
  obtain ⟨u, hu, hid, hu0⟩ := analytic_state_factor g (Fin.last n) hg hzero
  refine ⟨u, hu, ?_, ?_⟩
  · simpa only [g, J, add_apply,
      ContinuousLinearMap.smulRight_apply, P, ContinuousLinearMap.proj_apply,
      add_assoc] using hid
  · rw [hu0]
    have hdJ : HasFDerivAt (fun x : (Fin (n + 1) → ℝ) => c + J x) J 0 := by
      simpa using J.hasFDerivAt.const_add c
    have hdI : HasFDerivAt (fun x : (Fin (n + 1) → ℝ) => c + I x) I 0 := by
      simpa using I.hasFDerivAt.const_add c
    have hdfJ : HasFDerivAt (fun x => f (c + J x)) ((fderiv ℝ f c).comp J) 0 := by
      apply HasFDerivAt.comp 0 _ hdJ
      simpa only [map_zero, add_zero] using hf.differentiableAt.hasFDerivAt
    have hdfI : HasFDerivAt (fun x => f (c + I x)) ((fderiv ℝ f c).comp I) 0 := by
      apply HasFDerivAt.comp 0 _ hdI
      simpa only [map_zero, add_zero] using hf.differentiableAt.hasFDerivAt
    change (fderiv ℝ ((fun x => f (c + J x)) - (fun x => f (c + I x))) 0)
      (Pi.single (Fin.last n) 1) = _
    rw [(hdfJ.sub hdfI).fderiv]
    simp [J, P, ContinuousLinearMap.comp_apply]

#print axioms analytic_state_difference

end Hilbert16.TerminalModels
