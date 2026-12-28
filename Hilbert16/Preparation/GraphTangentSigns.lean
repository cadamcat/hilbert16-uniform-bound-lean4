import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring
import Hilbert16.Preparation.PolynomialSignPartitions
import Hilbert16.Preparation.Statements
/-!
# Tangent determinant signs on analytic graph arcs

On a regular analytic arc contained in an analytic graph, the first
coordinate derivative never vanishes. The tangent determinant factors
as a graph test times this derivative, whose sign is constant on the
connected parameter set.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- A constant-sign graph test gives a constant-sign tangent determinant on a regular arc. -/
theorem IsRegularAnalyticArc.hasConstantSign_tangent_of_graph
    {I : Set ℝ} {γ : ℝ → Space 2} (hγ : IsRegularAnalyticArc I γ)
    (g : ℝ → ℝ) (hg : AnalyticOnNhd ℝ g ((fun t => γ t 0) '' I))
    (hgraph : ∀ t ∈ I, γ t 1 = g (γ t 0)) (V : Space 2 → Space 2)
    (htest : HasConstantSign
      (fun t => V (γ t) 0 * deriv g (γ t 0) - V (γ t) 1) I) :
    HasConstantSign (fun t =>
      V (γ t) 0 * deriv γ t 1 - V (γ t) 1 * deriv γ t 0) I := by
  rcases hγ with ⟨hIo, hIc, _hIn, hγa, _hinj, hγne, _hdef⟩
  have hrel (t : ℝ) (ht : t ∈ I) :
      deriv g (γ t 0) * deriv γ t 0 = deriv γ t 1 := by
    have hd0 := hasDerivAt_pi.mp (hγa t ht).differentiableAt.hasDerivAt (0 : Fin 2)
    have hd1 := hasDerivAt_pi.mp (hγa t ht).differentiableAt.hasDerivAt (1 : Fin 2)
    have hdg := (hg (γ t 0) ⟨t, ht, rfl⟩).differentiableAt.hasDerivAt.comp t hd0
    have heq : (fun s : ℝ => γ s 1) =ᶠ[𝓝 t] (g ∘ fun s => γ s 0) := by
      filter_upwards [hIo.mem_nhds ht] with s hs
      exact hgraph s hs
    exact (hdg.congr_of_eventuallyEq heq).unique hd1
  have hne (t : ℝ) (ht : t ∈ I) : deriv γ t 0 ≠ 0 := by
    intro hz
    apply hγne t ht
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change deriv γ t 1 = 0
      rw [← hrel t ht, hz, mul_zero]
    · have hi : i.castSucc = (0 : Fin 2) := by
        rw [Fin.eq_zero i]
        rfl
      change deriv γ t i.castSucc = 0
      rw [hi]
      exact hz
  have hγ0a : AnalyticOnNhd ℝ (fun t => γ t 0) I :=
    fun t ht => analyticAt_pi_iff.mp (hγa t ht) 0
  have hdeq (t : ℝ) (ht : t ∈ I) :
      deriv (fun s => γ s 0) t = deriv γ t 0 :=
    (hasDerivAt_pi.mp (hγa t ht).differentiableAt.hasDerivAt (0 : Fin 2)).deriv
  have hcont : ContinuousOn (fun t => deriv γ t 0) I :=
    hγ0a.deriv.continuousOn.congr (fun t ht => (hdeq t ht).symm)
  have hfactor : HasConstantSign (fun t => deriv γ t 0) I :=
    hasConstantSign_of_isPreconnected hIc hcont (Or.inr hne)
  have hdet (t : ℝ) (ht : t ∈ I) :
      V (γ t) 0 * deriv γ t 1 - V (γ t) 1 * deriv γ t 0 =
        (V (γ t) 0 * deriv g (γ t 0) - V (γ t) 1) * deriv γ t 0 := by
    rw [← hrel t ht]
    ring
  have hprod : HasConstantSign
      (fun t => (V (γ t) 0 * deriv g (γ t 0) - V (γ t) 1) * deriv γ t 0) I := by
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

end Hilbert16.Preparation
