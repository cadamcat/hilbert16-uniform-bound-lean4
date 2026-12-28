import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.CleanRoom.TrialContraction
import Hilbert16.CleanRoom.TrialEquation
import Hilbert16.CleanRoom.TrialGraph
/-! # The unknown Jacobian at trials of a selected solve

The trial coordinates of a graph point recover the original independent
variables and the chosen unknown block. On the whole closed unknown ball
the regular-room estimate gives an inverse for the actual trial Jacobian,
bounded by twice the norm of the inverse linearization.
Source: `04-calculus.tex:675–687,943–953`, `05-elimination.tex:528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric ContinuousLinearMap
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem trial_invertible {q : ℕ} (J : Space q ≃L[ℝ] Space q) (D : Space q →L[ℝ] Space q)
    (close : ‖ContinuousLinearMap.id ℝ (Space q) - J.symm.toContinuousLinearMap.comp D‖ ≤ 1 / 2) :
    D.IsInvertible ∧ ‖D.inverse‖ ≤ 2 * ‖J.symm.toContinuousLinearMap‖ := by
  let M := (J.symm : Space q →L[ℝ] Space q) ∘L D
  have near : ‖1 - M‖ < 1 := close.trans_lt (by norm_num)
  have contracted : M.IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ (Space q) (Units.oneSub (1 - M) near), ?_⟩
    ext w
    simp [Units.val_oneSub]
  have same : D = (J : Space q →L[ℝ] Space q) ∘L M := by
    ext w
    simp [M]
  have inv : D.IsInvertible := same.symm ▸ isInvertible_equiv.comp contracted
  exact ⟨inv, trial_jacobian_inverse_bound J D inv (by rw [norm_sub_rev]; exact close)⟩

namespace StageHistory

variable {T Tag : Type} {m k n M K l q d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space l} {u : Space q}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

theorem graph_trial_values (y : Space (l + K)) (v : Space q) :
    H.endpoint.trialValues (l := l) (q := q) rfl (realOrdinaryGraphInput y v) = v := by
  funext j
  change realOrdinaryGraphInput y v (Fin.castAdd K (Fin.natAdd l j)) = v j
  simp only [realOrdinaryGraphInput, Fin.append_left, Fin.append_right]

theorem graph_trial_point (y : Space (l + K)) (u v : Space q) :
    H.endpoint.trialPoint (l := l) (q := q) rfl (realOrdinaryGraphInput y u) v =
      realOrdinaryGraphInput y v := by
  have retained : H.endpoint.retainedTrialValues (l := l) (q := q) rfl
      (realOrdinaryGraphInput y u) = y := by
    have eq := congrArg (H.endpoint.trialPackedInputs (l := l) (q := q) rfl).symm
      (H.trialPackedInputs_graphInput y u).symm
    rw [LinearIsometryEquiv.symm_apply_apply] at eq
    exact funext fun j => (congrFun eq (Fin.castAdd q j)).trans (Fin.append_left _ _ j)
  exact (H.endpoint.trialPackedInputs_rebuild (l := l) (q := q) rfl
    (realOrdinaryGraphInput y u) v).symm.trans
      ((congrArg (fun z => H.endpoint.trialPackedInputs (l := l) (q := q) rfl (Fin.append z v))
        retained).trans (H.trialPackedInputs_graphInput y v))

/-- At every admissible trial the component equations have the same
unknown derivative as the actual square system of the solve. -/
theorem graph_trial_inverse {idx : Fin q → Fin (d + 1)} {reg : Stage.Regular Y idx}
    (J : Stage.Solution Y idx H.ready reg) {y : Space (l + K)}
    (hy : y ∈ J.1.problem.sourceDomain) {v : Space q}
    (hv : v ∈ closedBall J.1.problem.root J.1.problem.radius) :
    let x := realOrdinaryGraphInput y v
    let D := fderiv ℝ (H.endpoint.equations idx rfl ∘ H.endpoint.trialPoint (l := l) rfl x)
      (H.endpoint.trialValues (l := l) rfl x)
    x ∈ (Y 0).core.realDomain ∧ D.IsInvertible ∧
      ‖D.inverse‖ ≤ 2 * ‖J.1.problem.linearization.symm.toContinuousLinearMap‖ := by
  have mem : realOrdinaryGraphInput y v ∈ (Y 0).core.realDomain :=
    J.1.context_room y hy v (Eq.mp (congrArg (fun z => v ∈ closedBall z J.1.problem.radius)
      J.1.root_eq) hv)
  have cont : Continuous (fun w : Space q => realOrdinaryGraphInput y w) := by
    simp_rw [← H.trialPackedInputs_graphInput]
    exact (H.endpoint.trialPackedInputs rfl).continuous.comp
      ((Fin.appendIsometry (α := ℝ) (l + K) q).continuous.comp (continuous_const.prodMk continuous_id))
  have eq : H.endpoint.equations idx rfl ∘ H.endpoint.trialPoint (l := l) rfl
      (realOrdinaryGraphInput y v) =ᶠ[𝓝 v] fun w => J.1.problem.equation (Fin.append y w) := by
    filter_upwards [cont.continuousAt.preimage_mem_nhds ((Y 0).core.realDomain_open.mem_nhds mem)]
      with w hw
    rw [Function.comp_apply, H.graph_trial_point, J.1.actual_equation]
    funext i
    rw [RealSquarePacketSystem.equation_append, Stage.equation_value Y idx H.ready reg i _ hw]
    rfl
  refine ⟨mem, ?_⟩
  erw [H.graph_trial_values, eq.fderiv_eq (𝕜 := ℝ)]
  exact trial_invertible J.1.problem.linearization _ (J.1.problem.derivative_close _ hy _ hv)

end StageHistory

#print axioms trial_invertible
#print axioms StageHistory.graph_trial_values
#print axioms StageHistory.graph_trial_point
#print axioms StageHistory.graph_trial_inverse

end Hilbert16.CleanRoom
