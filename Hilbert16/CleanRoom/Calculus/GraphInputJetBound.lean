import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFieldBounds
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.SolveSlotNear
import Hilbert16.ImplicitSymbols.Jets
/-! # Independent jets of the old input on the solved graph -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.ImplicitSymbols
open scoped Topology

/-- The old ordinary and free coordinates are unchanged coordinate reads.
Only the solved block needs a finite root-jet estimate.
Source: 04-calculus.tex:943–960,998–1008,1068–1076. -/
theorem graphInput_jet_bound {Lift : Type} {n k q : ℕ}
    (G : LiftedVectorFunction Lift (n + k) q) (rep : G.Representative)
    (word : List (ComplexDerivativeSlot (n + k))) (nonempty : 1 ≤ word.length)
    (y : ComplexSpace (n + k)) {C : ℝ} (paid : ‖complexVectorJet word (G.value rep) y‖ ≤ C) :
    ‖complexVectorJet word (G.graphInput rep) y‖ ≤ max 1 C := by
  have coordinate (j : Fin (n + k)) :
      ‖complexIndependentJet word (fun z : ComplexSpace (n + k) => z j) y‖ ≤ 1 := by
    let projection : ComplexSpace (n + k) →L[ℝ] ℂ := ContinuousLinearMap.proj j
    have bound : ‖projection‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa [projection] using norm_le_pi_norm z j
    exact (directional_of_iteratedFDeriv projection word projection.contDiff.contDiffOn
      isOpen_univ (mem_univ y)).trans ((norm_iteratedFDeriv_clm_le projection y nonempty).trans bound)
  rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_left 1 C))]
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [complexVectorJet, LiftedVectorFunction.graphInput, ordinaryGraphInput, Fin.append_left]
        using (coordinate (Fin.castAdd k j)).trans (le_max_left 1 C)
    · simpa only [complexVectorJet, LiftedVectorFunction.graphInput, ordinaryGraphInput,
        Fin.append_left, Fin.append_right] using
        (norm_le_pi_norm (complexVectorJet word (G.value rep) y) j).trans (paid.trans (le_max_right 1 C))
  · simpa only [complexVectorJet, LiftedVectorFunction.graphInput, ordinaryGraphInput, Fin.append_right]
      using (coordinate (Fin.natAdd n j)).trans (le_max_left 1 C)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

end Hilbert16.CleanRoom
