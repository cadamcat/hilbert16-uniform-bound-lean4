import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.SolveRegular
/-! # Passage to the limit in a finite linear system

Apply continuity of the inverse at the ordinary limiting Jacobian
to the columns obtained by differentiating the equations.
Source: `04-calculus.tex:197–221,675–687`, `05-elimination.tex:319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {q l : ℕ}

theorem tendsto_linear_columns {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℕ → Space q →L[ℝ] V} {B : Space q →L[ℝ] V}
    (cols : ∀ i, Tendsto (fun t => A t (Pi.single i 1)) atTop (𝓝 (B (Pi.single i 1)))) :
    Tendsto A atTop (𝓝 B) := by
  let e : (Space q →L[ℝ] V) ≃L[ℝ] (Fin q → V) := ContinuousLinearEquiv.piRing (Fin q)
  have he : Tendsto (e ∘ A) atTop (𝓝 (e B)) := tendsto_pi_nhds.mpr cols
  simpa only [Function.comp_def, e.symm_apply_apply] using (e.symm.continuous.tendsto _).comp he

theorem tendsto_linear_action {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℕ → Space q →L[ℝ] V} {B : Space q →L[ℝ] V}
    {v : ℕ → Space q} {w : Space q} (ha : Tendsto A atTop (𝓝 B))
    (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun t => A t (v t)) atTop (𝓝 (B w)) := by
  have hc : Continuous (fun p : (Space q →L[ℝ] V) × Space q => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto _).comp (ha.prodMk_nhds hv)

theorem tendsto_linear_solution {A : ℕ → Space q →L[ℝ] Space q} {B : Space q →L[ℝ] Space q}
    {v y : ℕ → Space q} {w : Space q} (bij : Function.Bijective B)
    (cols : ∀ i j, Tendsto (fun t => A t (Pi.single j 1) i) atTop (𝓝 (B (Pi.single j 1) i)))
    (rhs : Tendsto v atTop (𝓝 w)) (eq : ∀ᶠ t in atTop, A t (y t) = v t) :
    Tendsto y atTop (𝓝 (B.inverse w)) := by
  have conv : Tendsto A atTop (𝓝 B) :=
    tendsto_linear_columns fun j => tendsto_pi_nhds.mpr fun i => cols i j
  have unit : B.IsInvertible :=
    ⟨(LinearEquiv.ofBijective B.toLinearMap bij).toContinuousLinearEquiv, rfl⟩
  have inv : Tendsto (fun t => (A t).inverse) atTop (𝓝 B.inverse) :=
    (unit.contDiffAt_map_inverse (n := 1)).continuousAt.tendsto.comp conv
  refine (tendsto_linear_action inv rhs).congr' ?_
  filter_upwards [conv.eventually unit.eventually_nhds, eq] with t ht he
  exact ht.inverse_apply_eq.mpr he.symm

#print axioms tendsto_linear_columns
#print axioms tendsto_linear_action
#print axioms tendsto_linear_solution

end Hilbert16.CleanRoom
