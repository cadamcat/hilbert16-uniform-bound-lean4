import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.FramePolynomial.Pending.FiniteNumericalEvents
/-! # One numerical comparison cut for a frame's ordered pairs -/

set_option autoImplicit false

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.CleanRoom Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k u : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {T : ControlledPacketTests F b R ι} {Z : Fin u → FrameAtom C}
  {seed : ∀ e i, PacketEvaluation (Z e).core (T.test i)}

/-- Read all fixed source pairs at a common threshold. When the original
pair estimates have a numerical tail, the newly selected threshold
only adds numerical comparisons to the original common readiness.
Source: 03-separation.tex:91–105,174–204; 04-calculus.tex:59–77,407–429. -/
theorem framePairCut_with_numerical_tail
    {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin u),
      PacketEvaluation (Z e).core T → Prop} (B : FrameEstimates T u Z seed Good)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ (H : RateThreshold m) (c : ℝ), 0 ≤ c ∧
      (∀ e ∈ H.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1) ∧
      (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      (FrameRatePairLosses B → PaidByNumericalTail T B.commonThreshold H) ∧
      ∀ e e' (src : PacketSourceIndex (B.bounds e').toUniformPacketBounds),
        CrossLossAt (B.bounds e) src H ε c (B.crossJoinWeight e e') := by
  classical
  let allBounds := (List.finRange u).flatMap fun e => (B.bounds e).threshold.comparisons
  let cut (extra : RateThreshold m) : RateThreshold m :=
    ⟨B.commonThreshold.comparisons ++ allBounds ++ extra.comparisons⟩
  have common (H : RateThreshold m) (i : ι) (v : ℝ) (ready : (cut H).Ready (T.test i).path v) :
      B.commonThreshold.Ready (T.test i).path v :=
    fun d hd => ready d (List.mem_append_left _ (List.mem_append_left _ hd))
  have bound (e : Fin u) (d : RateExpression m × ℝ) (mem : d ∈ (B.bounds e).threshold.comparisons) :
      d ∈ allBounds := List.mem_flatMap.mpr ⟨e, List.mem_finRange e, mem⟩
  have uses (H : RateThreshold m) (e : Fin u) (d : RateExpression m × ℝ)
      (mem : d ∈ (B.bounds e).threshold.comparisons) : d ∈ (cut H).comparisons :=
    List.mem_append_left _ (List.mem_append_right _ (bound e d mem))
  have names (H : RateThreshold m)
      (h : ∀ e ∈ H.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1) :
      ∀ e ∈ (cut H).comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1 := by
    intro e he
    rcases List.mem_append.mp he with baselines | extra
    · rcases List.mem_append.mp baselines with shared | bounds
      · exact B.common_threshold_expressions e shared
      · obtain ⟨member, _, hm⟩ := List.mem_flatMap.mp bounds
        exact (B.bounds member).threshold_expressions e hm
    · exact h e extra
  by_cases numerical : FrameRatePairLosses B
  · obtain ⟨c, H, hc, hH, losses⟩ := numerical ε positive
    refine ⟨cut H, c, hc, names H hH.expressions, common H, fun _ => ?_, ?_⟩
    · refine ⟨H, hH, fun i v shared further => ?_⟩
      intro d hd
      rcases List.mem_append.mp hd with base | tail
      · rcases List.mem_append.mp base with same | others
        · exact shared d same
        · obtain ⟨e, _, he⟩ := List.mem_flatMap.mp others
          exact B.bounds_ready e i v shared d he
      · exact further d tail
    · intro e e' src
      have loss := losses e e' src
      have paid (v : ℝ) (ready : (cut H).Ready (T.test src.member).path v) :
          (⟨(B.bounds e).threshold.comparisons ++ (B.bounds e').threshold.comparisons ++ H.comparisons⟩ :
            RateThreshold m).Ready (T.test src.member).path v := by
        intro d hd
        rcases List.mem_append.mp hd with base | far
        · rcases List.mem_append.mp base with left | right
          · exact ready d (uses H e d left)
          · exact ready d (uses H e' d right)
        · exact ready d (List.mem_append_right _ far)
      exact ⟨fun h z hz ready => loss.1 h z hz (paid z.re ready),
        fun j h z hz ready => loss.2 j h z hz (paid z.re ready)⟩
  · obtain ⟨c, H, hH, losses⟩ := frameEventuallyInFamilyThreshold_finite
      (fun p : Fin u × Fin u => fun c H =>
        0 ≤ c ∧ ((∀ d ∈ (B.bounds p.1).threshold.comparisons, d ∈ H.comparisons) →
          (∀ d ∈ (B.bounds p.2).threshold.comparisons, d ∈ H.comparisons) →
          ∀ src : PacketSourceIndex (B.bounds p.2).toUniformPacketBounds,
            CrossLossAt (B.bounds p.1) src H ε c (B.crossJoinWeight p.1 p.2)))
      (fun p => B.cross_loss p.1 p.2 ε positive)
    let K := max 0 c
    have hc : 0 ≤ K := le_max_left _ _
    have prices := losses K (cut H) (le_max_right _ _) (fun d hd => List.mem_append_right _ hd)
    exact ⟨cut H, K, hc, names H hH, common H, fun h => (numerical h).elim,
      fun e e' src => (prices (e, e')).2 (uses H e) (uses H e') src⟩

#print axioms framePairCut_with_numerical_tail

end Hilbert16.FramePolynomial
