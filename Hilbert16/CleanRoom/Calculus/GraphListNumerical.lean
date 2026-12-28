import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
/-! # Common numerical source-loss thresholds on the pulled-back frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
  {A T : ControlledPacketTests F b W ι} {Y : Fin s → FrameAtom C}
  {start : ∀ e i, PacketEvaluation (Y e).core (T.test i)}

/-- Once the factors at each ordered pair of fixed graph sources are controlled, one
numerical constant and one finite rate and gap threshold serve all pairs. Each source and
each bound keeps its own baseline threshold. Source: `04-calculus.tex:59–77,407–429`. -/
theorem common_cross_losses (J : FrameEstimates T s Y start (fun _ _ _ _ => True))
    (events : ∀ e e' ε, 0 < ε → ∃ (K : ℝ) (H : RateThreshold m), CommonFar A H ∧
      ∀ (c : ℝ) (G : RateThreshold m), K ≤ c →
        (∀ v ∈ H.comparisons, v ∈ G.comparisons) →
        (∀ v ∈ (J.bounds e).threshold.comparisons, v ∈ G.comparisons) →
        (∀ v ∈ (J.bounds e').threshold.comparisons, v ∈ G.comparisons) →
        ∀ src : PacketSourceIndex (J.bounds e').toUniformPacketBounds,
          NumericalCrossLossAt (J.bounds e).toUniformPacketBounds (J.bounds e).fixedSourceLossData
            src G ε c (J.crossJoinWeight e e')) :
    ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧
      ∀ e e' (src : PacketSourceIndex (J.bounds e').toUniformPacketBounds),
        NumericalCrossLossAt (J.bounds e).toUniformPacketBounds (J.bounds e).fixedSourceLossData
          src ⟨(J.bounds e).threshold.comparisons ++ (J.bounds e').threshold.comparisons ++ H.comparisons⟩
          ε c (J.crossJoinWeight e e') := by
  classical
  intro ε positive
  choose K H common bounds using fun p : Fin s × Fin s => events p.1 p.2 ε positive
  let c := ∑ p, |K p|
  let far : RateThreshold m :=
    ⟨(Finset.univ : Finset (Fin s × Fin s)).toList.flatMap fun p => (H p).comparisons⟩
  have far_common : CommonFar A far := by
    intro v hv
    obtain ⟨p, _, hit⟩ := List.mem_flatMap.mp hv
    exact common p v hit
  refine ⟨c, far, Finset.sum_nonneg fun _ _ => abs_nonneg _, far_common, ?_⟩
  intro e e' src
  have large : K (e, e') ≤ c :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun p => |K p|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (e, e')))
  refine bounds (e, e') c _ large ?_ ?_ ?_ src
  · intro v hv
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(e, e'), Finset.mem_toList.mpr (Finset.mem_univ _), hv⟩)
  · exact fun _ hv => List.mem_append_left _ (List.mem_append_left _ hv)
  · exact fun _ hv => List.mem_append_left _ (List.mem_append_right _ hv)

#print axioms common_cross_losses

end Hilbert16.CleanRoom.JointGrowth
