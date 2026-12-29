import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ModifiedTargets
import Hilbert16.CleanRoom.Calculus.RealLimitRadius
import Hilbert16.CleanRoom.Calculus.UniformOrdinaryJets
/-! # The real product room and its locally fixed determination -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (R : PacketRealImplicitRoom S)

/-- The substituted actual real graph has the old fixed mark on a
neighborhood of every admitted point. Source: `04-calculus.tex:675–687,905–922`. -/
theorem realBranch_oldLift_locally_fixed (B : RealOrdinaryBranch R.problem)
    {y : Space (n + k)} (hy : y ∈ R.problem.sourceDomain) :
    ∃ W : Set (Space (n + k)), IsOpen W ∧ y ∈ W ∧ W ⊆ R.problem.sourceDomain ∧
      ∀ z ∈ W, S.context.realLift (realOrdinaryGraphInput z (B.value z)) =
        S.context.realLift (realOrdinaryGraphInput y (B.value y)) := by
  let place := fun v : Space (n + k) × Space q => realOrdinaryGraphInput v.1 v.2
  have continuousPlace : Continuous place := by
    unfold place realOrdinaryGraphInput packetOrdinaryInput packetFreeInput
    fun_prop
  let graphInput := fun z => realOrdinaryGraphInput z (B.value z)
  have continuousInput : ContinuousAt graphInput y :=
    continuousPlace.continuousAt.comp (continuousAt_id.prodMk (B.analytic _ hy).continuousAt)
  obtain ⟨V, openV, hit, read⟩ := S.context.realLift_locally_fixed (graphInput y)
    (R.context_room y hy _ (R.root_room B hy))
  have near : ∀ᶠ z in 𝓝 y, z ∈ R.problem.sourceDomain ∧ graphInput z ∈ V :=
    Filter.Eventually.and (R.problem.source_open.mem_nhds hy) (continuousInput.eventually (openV.mem_nhds hit))
  obtain ⟨W, sub, openW, hitW⟩ := _root_.mem_nhds_iff.mp near
  exact ⟨W, openW, hitW, fun z hz => (sub hz).1, fun z hz => (read (graphInput z) (sub hz).2).2⟩

end Hilbert16.CleanRoom
