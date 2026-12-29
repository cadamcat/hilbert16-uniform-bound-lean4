import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.BranchRayJets
import Hilbert16.CleanRoom.Calculus.EntireFreePath
import Hilbert16.CleanRoom.Calculus.PartialDerivativeSmall
/-! # One real room for the far points of all explicit families

The strict contraction of a regular square holds, over one ordinary neighbourhood, at the far columns of
the tuned paths, explicit from their working starts, of every controlled family. The real room of the branch contains every input with the strict
contraction. It therefore contains the product of one ordinary ball with a free room that holds all these
far free points and all chosen real targets. The free room is fixed before any request.
Source: `04-calculus.tex:46–77,197–241,561–586,675–687,825–855`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

private theorem realFrame_le_one {d : ℕ} (i : Fin d) : ‖(realFrame d).vec i‖ ≤ 1 := by
  change ‖(Pi.single i (1 : ℝ) : Space d)‖ ≤ 1
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, norm_one]
  · rw [Pi.single_eq_of_ne h, norm_zero]
    exact zero_le_one

/-- Near the hit the limiting equation is the leading coefficient and has a bounded second derivative.
Source: `04-calculus.tex:197–221,561–586`. -/
theorem limitingEquation_near (P : OrdinaryImplicitProblem Tag F n q b u) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ v in 𝓝 (Fin.append b u),
      (∀ c, ((P.equation c).coefficient true 0).value (Blueprint.complexify v) = (P.limitingEquation v c : ℂ)) ∧
        ContDiffAt ℝ 2 P.limitingEquation v ∧
        ∀ word : Fin 2 → Fin q, ‖iteratedFDeriv ℝ 2 P.limitingEquation v
          (fun e => (realFrame (n + q)).vec (Fin.natAdd n (word e)))‖ ≤ M := by
  have continuous : ContinuousAt (fun v => ‖iteratedFDeriv ℝ 2 P.limitingEquation v‖) (Fin.append b u) :=
    ((P.limiting_analytic.contDiffAt (n := 2)).continuousAt_iteratedFDeriv le_rfl).norm
  refine ⟨‖iteratedFDeriv ℝ 2 P.limitingEquation (Fin.append b u)‖ + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_all.mpr fun c => leadingCoefficient_eventually P c,
    P.limiting_analytic.eventually_analyticAt, continuous.eventually (gt_mem_nhds (lt_add_one _))] with v eq an small
  refine ⟨eq, an.contDiffAt, fun word => ?_⟩
  refine ((iteratedFDeriv ℝ 2 P.limitingEquation v).le_opNorm _).trans (le_trans ?_ small.le)
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Fin.prod_univ_two]
  exact mul_le_one₀ (realFrame_le_one _) (norm_nonneg _) (realFrame_le_one _)

end Hilbert16.CleanRoom
