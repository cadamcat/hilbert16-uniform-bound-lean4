import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.ImplicitRoots.ImplicitBounds
import Hilbert16.ImplicitRoots.RealJets
/-! # Finite jets at the actual regular root -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.EliminationNumerics
open scoped Topology

/-- Bounds for the equation derivatives at the actual root control the
independent derivatives of the same regular branch. The proof uses a
local source neighbourhood of the root and the original inverse bound.
Source: `04-calculus.tex:675–687,943–967`; `05-elimination.tex:319–329`. -/
theorem prepared_real_root_point_jets {p q : ℕ} (P : RealRegularImplicitProblem p q)
    (B : RealOrdinaryBranch P) (order : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Space p), y ∈ P.sourceDomain →
      (∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j P.equation (Fin.append y (B.value y))‖ ≤ M) →
      ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j B.value y‖ ≤ C := by
  let K := 2 * ‖P.linearization.symm.toContinuousLinearMap‖
  let C := boundSeq (M + 1) K 1 1 order
  have K₀ : 0 ≤ K := by dsimp [K]; positivity
  have C₀ : 0 ≤ C := boundSeq_nonneg _ _ _ _ _
  refine ⟨C + 1, by linarith, fun y hy bounds => ?_⟩
  let G := independentGraph P B order
  have point (x : Space p) : G.point x = Fin.append x (B.value x) := point_eq_append _ _
  have continuousPoint : ContinuousAt (fun x => G.point x) y := by
    change ContinuousAt (fun x => G.A x + G.B (B.value x)) y
    exact G.A.continuous.continuousAt.add
      (G.B.continuous.continuousAt.comp (B.analytic _ hy).continuousAt)
  have rootRoom : G.point y ∈ P.ambient := by rw [point]; exact branch_mem_ambient P B hy
  have near (j : Fin (order + 1)) : ∀ᶠ x in 𝓝 y, 1 ≤ j.val →
      ‖iteratedFDeriv ℝ j.val P.equation (G.point x)‖ < M + 1 := by
    by_cases hj : 1 ≤ j.val
    · have hcont : ContinuousAt (fun x => ‖iteratedFDeriv ℝ j.val P.equation (G.point x)‖) y :=
        (((P.analytic _ rootRoom).contDiffAt (n := j.val)).continuousAt_iteratedFDeriv le_rfl).comp
          continuousPoint |>.norm
      have center : ‖iteratedFDeriv ℝ j.val P.equation (G.point y)‖ < M + 1 := by
        rw [point]
        exact (bounds j.val hj (Nat.lt_succ_iff.mp j.isLt)).trans_lt (lt_add_one _)
      exact (hcont.eventually (gt_mem_nhds center)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have inSource : ∀ᶠ x in 𝓝 y, x ∈ P.sourceDomain := P.source_open.mem_nhds hy
  have together := inSource.and (Filter.eventually_all.mpr near)
  obtain ⟨U, available, openU, hyU⟩ := mem_nhds_iff.mp together
  have sub : U ⊆ P.sourceDomain := fun _ h => (available h).1
  let H : ImplicitGraph (Space p) (Space q) (Space (p + q)) := {
    G with
    U := U
    U_open := openU
    v_smooth := G.v_smooth.mono sub
    maps := fun y hy => G.maps y (sub hy)
    zero := fun y hy => G.zero y (sub hy)
    jacobian_eq := fun y hy => G.jacobian_eq y (sub hy) }
  have ambientBounds (x : Space p) (hx : x ∈ H.U) (j : ℕ) (hj : 1 ≤ j) (le : j ≤ H.order) :
      ‖iteratedFDeriv ℝ j H.F (H.point x)‖ ≤ M + 1 :=
    ((available hx).2 ⟨j, Nat.lt_succ_of_le le⟩ hj).le
  intro j hj le
  have estimate := H.bounded (M := M + 1) (K := K) (by linarith) K₀
    (show ‖H.A‖ ≤ 1 from norm_srcIncl_le) (show ‖H.B‖ ≤ 1 from norm_unkIncl_le)
    (fun x hx => B.inverse_bound x (sub hx)) ambientBounds j hj le y hyU
  exact estimate.trans ((boundSeq_mono _ _ _ _ le).trans (le_add_of_nonneg_right zero_le_one))

#print axioms prepared_real_root_point_jets

end Hilbert16.CleanRoom.Route
