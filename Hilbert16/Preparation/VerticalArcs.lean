import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.Statements
/-!
# Regular vertical analytic arcs

A vertical line restricted to a nonempty open connected definable
parameter set has a definable regular analytic parametrization.
-/

namespace Hilbert16.Preparation

open Set

/-- A vertical line over an open connected definable parameter set is a regular arc. -/
theorem isRegularAnalyticArc_vertical {I : Set ℝ}
    (hIo : IsOpen I) (hIc : IsPreconnected I) (hIn : I.Nonempty)
    (hId : GloballySubanalytic {x : Space 1 | x 0 ∈ I})
    (a : Space 1) :
    IsRegularAnalyticArc I (fun t : ℝ => (Fin.snoc a t : Space 2)) := by
  let γ : ℝ → Space 2 := fun t => Fin.snoc a t
  have hγ0 (t : ℝ) : γ t 0 = a 0 := by simp [γ]
  have hγ1 (t : ℝ) : γ t 1 = t := Fin.snoc_last _ _
  have hγa : AnalyticOnNhd ℝ γ I := by
    intro t _ht
    apply analyticAt_pi_iff.mpr
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [γ, Fin.snoc_last]
      exact analyticAt_id
    · simp only [γ, Fin.snoc_castSucc]
      exact analyticAt_const
  have hdom : GloballySubanalytic {z : Space 3 | z 0 ∈ I} := by
    simpa only [mem_ofPred_eq] using
      hId.coordinatePreimage (fun _ : Fin 1 => (0 : Fin 3))
  have hleft : GloballySubanalytic {z : Space 3 | z 1 = a 0} := by
    simpa only [MvPolynomial.eval_X, MvPolynomial.eval_C] using
      GloballySubanalytic.polynomial_eq
        (MvPolynomial.X (1 : Fin 3)) (MvPolynomial.C (a 0))
  have hright : GloballySubanalytic {z : Space 3 | z 2 = z 0} := by
    simpa only [MvPolynomial.eval_X] using
      GloballySubanalytic.polynomial_eq
        (MvPolynomial.X (2 : Fin 3)) (MvPolynomial.X (0 : Fin 3))
  change IsRegularAnalyticArc I γ
  refine ⟨hIo, hIc, hIn, hγa, ?_, ?_, ?_⟩
  · intro s _hs t _ht hst
    simpa only [hγ1] using congrFun hst 1
  · intro t ht hzero
    have hd : HasDerivAt (fun s => s) (deriv γ t 1) t := by
      simpa only [hγ1] using
        (hasDerivAt_pi.mp (hγa t ht).differentiableAt.hasDerivAt 1)
    have hone := hd.unique (hasDerivAt_id t)
    rw [hzero] at hone
    exact zero_ne_one hone
  · convert hdom.inter (hleft.inter hright) using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, hγ0, hγ1]

end Hilbert16.Preparation
