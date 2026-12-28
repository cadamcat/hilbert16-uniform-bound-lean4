import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Hilbert16.TerminalModels.SeriesMultipliers
/-! # Euler differentiation of coordinate power series -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped BigOperators

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {n : ℕ}

def coSingletonEquiv (m : ℕ) :
    Fin (1 + m) ≃ {s : Finset (Fin (1 + m)) // s.card = m} :=
  Equiv.ofBijective (fun i : Fin (1 + m) =>
    (⟨{i}ᶜ, by simp [Finset.card_compl]⟩ :
      {s : Finset (Fin (1 + m)) // s.card = m})) (by
    constructor
    · intro i j h
      have hset : ({i}ᶜ : Finset (Fin (1 + m))) = {j}ᶜ := congrArg Subtype.val h
      have hcomp := congrArg (fun s : Finset (Fin (1 + m)) => sᶜ) hset
      simpa using hcomp
    · intro s
      have hcard : (s.valᶜ).card = 1 := by simp [Finset.card_compl, s.property]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      refine ⟨i, Subtype.ext ?_⟩
      apply compl_injective
      simpa using hi.symm)

/-- The derivative series replaces exactly one multilinear input by the
direction vector. -/
theorem derivSeries_apply_update
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (m : ℕ)
    (x v : Fin n → 𝕜) :
    p.derivSeries m (fun _ => x) v =
      ∑ i : Fin (1 + m), p (1 + m) (Function.update (fun _ => x) i v) := by
  classical
  simp only [FormalMultilinearSeries.derivSeries,
    ContinuousLinearMap.compFormalMultilinearSeries_apply,
    FormalMultilinearSeries.changeOriginSeries,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_coe, Function.comp_apply,
    map_sum, _root_.sum_apply, continuousMultilinearCurryFin1_apply, Matrix.zero_empty]
  simp_rw [Fin.snoc_zero, FormalMultilinearSeries.changeOriginSeriesTerm_apply]
  rw [← (coSingletonEquiv m).sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  funext j
  change ({i}ᶜ : Finset (Fin (1 + m))).piecewise (fun _ => x) (fun _ => v) j = _
  by_cases h : j = i
  · subst j; simp
  · simp [h]

variable [CompleteSpace 𝕜]

/-- Evaluation of the derivative series sums to the actual directional
Fréchet derivative. -/
theorem derivative_series_hasSum_direction
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (x v : Fin n → 𝕜)
    (hx : ‖x‖ₑ < p.radius) :
    HasSum (fun m => p.derivSeries m (fun _ => x) v) (fderiv 𝕜 p.sum x v) := by
  have hsum : HasSum (fun m => p.derivSeries m (fun _ => x)) (p.derivSeries.sum x) :=
    p.derivSeries.hasSum (by
      change edist x 0 < p.derivSeries.radius
      simpa only [edist_zero_right] using hx.trans_le p.radius_le_radius_derivSeries)
  have hmap := hsum.mapL (ContinuousLinearMap.apply 𝕜 𝕜 v)
  change HasSum (fun m => p.derivSeries m (fun _ => x) v) (p.derivSeries.sum x v) at hmap
  rw [← p.fderiv_sum hx] at hmap
  exact hmap

#print axioms derivSeries_apply_update
#print axioms derivative_series_hasSum_direction

end Hilbert16.TerminalModels
