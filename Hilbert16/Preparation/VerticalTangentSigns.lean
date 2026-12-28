import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.Preparation.PolynomialSignPartitions
import Hilbert16.Preparation.Statements
import Hilbert16.Preparation.VerticalTangentStatement
/-!
# Tangent determinant signs on vertical analytic arcs

On a regular vertical analytic arc, the second coordinate derivative is
nonzero and has constant sign. The tangent determinant therefore has the
sign of the first vector-field coordinate times that derivative.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- A constant-sign first field coordinate controls the tangent sign on a vertical arc. -/
theorem vertical_arc_tangent_signs_proof : VerticalArcTangentSigns := by
  intro I γ hγ a hconstant V htest
  rcases hγ with ⟨hIo, hIc, _hIn, hγa, _hinj, hγne, _hdef⟩
  have hderiv0 (t : ℝ) (ht : t ∈ I) : deriv γ t 0 = 0 := by
    have hd0 :=
      hasDerivAt_pi.mp (hγa t ht).differentiableAt.hasDerivAt (0 : Fin 2)
    have heq : (fun s : ℝ => γ s 0) =ᶠ[𝓝 t] (fun _ => a) := by
      filter_upwards [hIo.mem_nhds ht] with s hs
      exact hconstant s hs
    exact (hd0.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const t a)
  have hne (t : ℝ) (ht : t ∈ I) : deriv γ t 1 ≠ 0 := by
    intro hz
    apply hγne t ht
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change deriv γ t 1 = 0
      exact hz
    · have hi : i.castSucc = (0 : Fin 2) := by
        rw [Fin.eq_zero i]
        rfl
      change deriv γ t i.castSucc = 0
      rw [hi]
      exact hderiv0 t ht
  have hγ1a : AnalyticOnNhd ℝ (fun t => γ t 1) I :=
    fun t ht => analyticAt_pi_iff.mp (hγa t ht) 1
  have hdeq (t : ℝ) (ht : t ∈ I) :
      deriv (fun s => γ s 1) t = deriv γ t 1 :=
    (hasDerivAt_pi.mp (hγa t ht).differentiableAt.hasDerivAt (1 : Fin 2)).deriv
  have hcont : ContinuousOn (fun t => deriv γ t 1) I :=
    hγ1a.deriv.continuousOn.congr (fun t ht => (hdeq t ht).symm)
  have hfactor : HasConstantSign (fun t => deriv γ t 1) I :=
    hasConstantSign_of_isPreconnected hIc hcont (Or.inr hne)
  have hdet (t : ℝ) (ht : t ∈ I) :
      V (γ t) 0 * deriv γ t 1 - V (γ t) 1 * deriv γ t 0 =
        V (γ t) 0 * deriv γ t 1 := by
    simp [hderiv0 t ht]
  have hprod : HasConstantSign
      (fun t => V (γ t) 0 * deriv γ t 1) I := by
    rcases htest with hneg | hzero | hpos
    · rcases hfactor with hfneg | hfzero | hfpos
      · right; right
        intro t ht
        exact mul_pos_of_neg_of_neg (hneg t ht) (hfneg t ht)
      · right; left
        intro t ht
        exact mul_eq_zero.mpr (Or.inr (hfzero t ht))
      · left
        intro t ht
        exact mul_neg_of_neg_of_pos (hneg t ht) (hfpos t ht)
    · right; left
      intro t ht
      exact mul_eq_zero.mpr (Or.inl (hzero t ht))
    · rcases hfactor with hfneg | hfzero | hfpos
      · left
        intro t ht
        exact mul_neg_of_pos_of_neg (hpos t ht) (hfneg t ht)
      · right; left
        intro t ht
        exact mul_eq_zero.mpr (Or.inr (hfzero t ht))
      · right; right
        intro t ht
        exact mul_pos (hpos t ht) (hfpos t ht)
  rcases hprod with hneg | hzero | hpos
  · left
    intro t ht
    exact lt_of_eq_of_lt (hdet t ht) (hneg t ht)
  · right; left
    intro t ht
    exact (hdet t ht).trans (hzero t ht)
  · right; right
    intro t ht
    exact lt_of_lt_of_eq (hpos t ht) (hdet t ht).symm

example : VerticalArcTangentSigns := vertical_arc_tangent_signs_proof

#print axioms vertical_arc_tangent_signs_proof

end Hilbert16.Preparation
