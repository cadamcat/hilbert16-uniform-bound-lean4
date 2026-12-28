import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.TaylorDerivatives
/-!
# Derivatives of the actual reverse Taylor error

The transverse center is a linear contraction in the original independent
coordinates. Its derivative and the finite Taylor derivative cancel before
any remainder estimate is applied.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {D : ℕ} {f : Space D → ℝ} {x : Space D}

/-- The actual transverse center, as a continuous linear map. -/
def transverseCenterCLM (slot : Fin D) : Space D →L[ℝ] Space D :=
  ContinuousLinearMap.pi fun i => if i = slot then 0 else ContinuousLinearMap.proj i

/-- This linear map retains exactly the original center operation. -/
theorem transverseCenterCLM_apply (slot : Fin D) (x : Space D) :
    transverseCenterCLM slot x = transverseCenter slot x := by
  ext i
  by_cases hi : i = slot <;> simp [transverseCenterCLM, transverseCenter, hi]

/-- Centering loses no radius in the supremum norm. -/
theorem norm_transverseCenter_le (slot : Fin D) (x : Space D) :
    ‖transverseCenter slot x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro i
  by_cases hi : i = slot
  · subst hi
    simp [transverseCenter]
  · simpa [transverseCenter, hi] using norm_le_pi_norm x i

/-- The center's operator norm is at most one. -/
theorem norm_transverseCenterCLM_le (slot : Fin D) :
    ‖transverseCenterCLM slot‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul, transverseCenterCLM_apply] using norm_transverseCenter_le slot x

/-- The center deletes just the transverse component of an independent
coordinate direction. Source: `05-elimination.tex:270–282,307–312`. -/
theorem transverseCenterCLM_basis (slot i : Fin D) :
    transverseCenterCLM slot (Pi.single i 1) =
      Pi.single i 1 - (if i = slot then (1 : ℝ) else 0) • Pi.single slot 1 := by
  rw [transverseCenterCLM_apply]
  ext k
  by_cases hi : i = slot <;> by_cases hk : k = slot <;>
    simp [transverseCenter, hi, hk]

/-- A centered function is analytic whenever its actual center value has
an analytic germ. No global domain assumption is imposed. -/
theorem analyticAt_transverseCenter (slot : Fin D)
    (hc : AnalyticAt ℝ f (transverseCenter slot x)) :
    AnalyticAt ℝ (fun y => f (transverseCenter slot y)) x := by
  have h : AnalyticAt ℝ f (transverseCenterCLM slot x) := by
    simpa only [transverseCenterCLM_apply] using hc
  simpa only [Function.comp_def, transverseCenterCLM_apply] using
    h.comp ((transverseCenterCLM slot).analyticAt x)

/-- The exact independent derivative of the centered function retains the
center's missing transverse direction.
Source: `05-elimination.tex:270–282,307–312`. -/
theorem ambientJet_transverseCenter (slot i : Fin D)
    (hc : AnalyticAt ℝ f (transverseCenter slot x)) :
    ambientJet [i] (fun y => f (transverseCenter slot y)) x =
      ambientJet [i] f (transverseCenter slot x) -
        (if i = slot then (1 : ℝ) else 0) * ambientJet [slot] f (transverseCenter slot x) := by
  have h : DifferentiableAt ℝ f (transverseCenterCLM slot x) := by
    simpa only [transverseCenterCLM_apply] using hc.differentiableAt
  have hd := h.hasFDerivAt.comp x (transverseCenterCLM slot).hasFDerivAt
  have heq : (fun y => f (transverseCenter slot y)) = f ∘ transverseCenterCLM slot := by
    funext y
    simp only [Function.comp_def, transverseCenterCLM_apply]
  simp only [ambientJet, heq]
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, transverseCenterCLM_basis]
  simp only [transverseCenterCLM_apply, map_sub, map_smul, smul_eq_mul]

/-- The error compares the actual finite formula with its actual centered
value, both as functions of every original independent coordinate. -/
def reverseTaylorError (slot : Fin D) (J : ℕ) (f : Space D → ℝ) (x : Space D) : ℝ :=
  reverseTaylor slot J f x - f (transverseCenter slot x)

/-- The error is analytic at points where both original evaluations are
analytic. -/
theorem analyticAt_reverseTaylorError (slot : Fin D) (J : ℕ)
    (hf : AnalyticAt ℝ f x) (hc : AnalyticAt ℝ f (transverseCenter slot x)) :
    AnalyticAt ℝ (reverseTaylorError slot J f) x := by
  exact (analyticAt_reverseTaylor hf slot J).sub (analyticAt_transverseCenter slot hc)

/-- Differentiating the actual error preserves cancellation: the new
transverse term is itself an error at one smaller Taylor depth.
Source: `05-elimination.tex:270–282,307–314`. -/
theorem ambientJet_reverseTaylorError (slot i : Fin D) (n : ℕ)
    (hf : AnalyticAt ℝ f x) (hc : AnalyticAt ℝ f (transverseCenter slot x)) :
    ambientJet [i] (reverseTaylorError slot (n + 1) f) x =
      reverseTaylorError slot (n + 1) (ambientJet [i] f) x -
        (if i = slot then (1 : ℝ) else 0) *
          reverseTaylorError slot n (ambientJet [slot] f) x := by
  have ht := (analyticAt_reverseTaylor hf slot (n + 1)).differentiableAt
  have hc' := (analyticAt_transverseCenter slot hc).differentiableAt
  change fderiv ℝ (fun y => reverseTaylor slot (n + 1) f y -
    f (transverseCenter slot y)) x (Pi.single i 1) = _
  rw [fderiv_fun_sub ht hc']
  change ambientJet [i] (reverseTaylor slot (n + 1) f) x -
    ambientJet [i] (fun y => f (transverseCenter slot y)) x = _
  rw [ambientJet_reverseTaylor hf, ambientJet_transverseCenter slot i hc]
  dsimp only [reverseTaylorError]
  ring

#print axioms transverseCenterCLM_apply
#print axioms norm_transverseCenter_le
#print axioms norm_transverseCenterCLM_le
#print axioms transverseCenterCLM_basis
#print axioms analyticAt_transverseCenter
#print axioms ambientJet_transverseCenter
#print axioms analyticAt_reverseTaylorError
#print axioms ambientJet_reverseTaylorError

end Hilbert16.EliminationCharts
