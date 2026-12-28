import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–753`.

Let R=rho/(1+mass)>0. P.component_analytic gives analyticity on the closed disk2R, hence DiffContOnCl on the diskR. Apply the one-variable Cauchy estimate on its sphere, using hbound there. Divide by q!, whose complex norm is positive, and simplify R^(-q). Constants: rho is the fixed positive ratio radius; exact loss ((1+mass)/rho)^q, no hidden factorial beyond the normalized q!. -/
theorem mixedSmall_component_coefficient_bound {S : MixedSpec} (P : MixedSmallDiskControl S)
    (hpref : ∀ ν, 0 < mixedSmallComponentPrefactor S ν)
    (hbound : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l k,
      (mixedSlopeGroup T.cost 0 ν B).Nonempty → k < (mixedSlopeGroup T.cost 0 ν B).card - l →
      ∀ h : ℂ, ‖h‖ ≤ 2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) →
      ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤ mixedSmallComponentPrefactor S ν *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))) :
    ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l k,
      (mixedSlopeGroup T.cost 0 ν B).Nonempty → k < (mixedSlopeGroup T.cost 0 ν B).card - l → ∀ q : ℕ,
      ‖iteratedDeriv q (mixedSmallResidueComponent T.cost 0 ν B l k) 0 / (q.factorial : ℂ)‖ ≤
        mixedSmallComponentPrefactor S ν *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) *
            ((1 + (T.mass : ℝ)) / mixedSmallRatioRadius S) ^ q := by
  intro ν hν T B l k hgroup hkl q
  let R : ℝ := mixedSmallRatioRadius S / (1 + (T.mass : ℝ))
  let f : ℂ → ℂ := mixedSmallResidueComponent T.cost 0 ν B l k
  let C : ℝ := mixedSmallComponentPrefactor S ν *
    (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))
  have hden : 0 < 1 + (T.mass : ℝ) := by positivity
  have hR : 0 < R := by
    dsimp [R]
    positivity [P.radius_positive]
  have hdouble : 2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) = 2 * R := by
    dsimp [R]
    ring
  have hRle : R ≤ 2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) := by
    rw [hdouble]
    linarith
  have hanalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R) := by
    apply (P.component_analytic T ν B hgroup l k).mono
    exact Metric.closedBall_subset_closedBall (by rw [hdouble]; linarith)
  have hdiff : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) R) :=
    DiffContOnCl.mk_ball (hanalytic.differentiableOn.mono Metric.ball_subset_closedBall)
      hanalytic.continuousOn
  have hboundR : ∀ h : ℂ, ‖h‖ ≤ R → ‖f h‖ ≤ C := by
    intro h hh
    dsimp [f, C]
    exact hbound ν hν T B l k hgroup hkl h (hh.trans hRle)
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ C := by
    intro z hz
    exact hboundR z (by simpa using Metric.sphere_subset_closedBall hz)
  have hcauchy : ‖iteratedDeriv q f 0‖ ≤ (q.factorial : ℝ) * C / R ^ q :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q hR hdiff hsphere
  have hfac : 0 < (q.factorial : ℝ) := by exact_mod_cast q.factorial_pos
  have hRinv : R⁻¹ = (1 + (T.mass : ℝ)) / mixedSmallRatioRadius S := by
    dsimp [R]
    field_simp [ne_of_gt P.radius_positive, ne_of_gt hden]
  change ‖iteratedDeriv q f 0 / (q.factorial : ℂ)‖ ≤
    C * ((1 + (T.mass : ℝ)) / mixedSmallRatioRadius S) ^ q
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
  calc
    ‖iteratedDeriv q f 0‖ ≤ (q.factorial : ℝ) * C / R ^ q := hcauchy
    _ = C * (R⁻¹) ^ q * (q.factorial : ℝ) := by
      rw [div_eq_mul_inv, ← inv_pow]
      ring
    _ = C * ((1 + (T.mass : ℝ)) / mixedSmallRatioRadius S) ^ q *
        (q.factorial : ℝ) := by rw [hRinv]

end Hilbert16.MixedLayers
