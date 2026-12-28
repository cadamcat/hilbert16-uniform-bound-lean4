import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RealGraphProduct
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
/-! # The real product room and its locally fixed determination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (R : PacketRealImplicitRoom S)

/-- Shrinking the ordinary factor into the regular limiting room preserves
the product admission and cofinality of the actual free targets.
Source: `04-calculus.tex:675–687,825–855,923–925`. -/
theorem realGraphProductRoom_inside (request : PacketRequest m (n + q) k (Fin.append b u))
    {L : Set (Space n)} (openL : IsOpen L) (baseL : b ∈ L) :
    ∃ (U : Set (Space n)) (W : Set (Space k)),
      IsOpen U ∧ b ∈ U ∧ U ⊆ L ∧ IsOpen W ∧
      (∀ y : Space (n + k), packetOrdinaryInput y ∈ U → packetFreeInput y ∈ W →
        y ∈ R.problem.sourceDomain) ∧
      ∀ Q : PacketRequest m (n + q) k (Fin.append b u), ∃ Q', Q.Refines Q' ∧
        ∀ T : PacketTargets S.context Q', ∀ᶠ a in atTop,
          packetOrdinaryInput (eraseGraphState (T.point a)) ∈ U ∧
          packetFreeInput (eraseGraphState (T.point a)) ∈ W := by
  obtain ⟨U, W, openU, baseU, openW, admitted, cofinal⟩ := realGraphProductRoom R request
  refine ⟨U ∩ L, W, openU.inter openL, ⟨baseU, baseL⟩, inter_subset_right,
    openW, fun y hy hw => admitted y hy.1 hw, ?_⟩
  intro Q
  obtain ⟨Q₀, refinement, payoff⟩ := cofinal Q
  let ordinary : Space (n + q) → Space n := fun x j => x (Fin.castAdd q j)
  let O := ordinary ⁻¹' L
  have openO : IsOpen O := openL.preimage (by unfold ordinary; fun_prop)
  have baseO : Fin.append b u ∈ O := by
    change ordinary (Fin.append b u) ∈ L
    simpa only [ordinary, Fin.append_left] using baseL
  obtain ⟨Q₁, smaller, room⟩ :=
    Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood Q₀ O openO baseO
  refine ⟨Q₁, refinement.trans smaller, fun T => ?_⟩
  filter_upwards [payoff (T.weaken smaller)] with a ha
  have selected : ordinary (packetOrdinaryInput (T.point a)) ∈ L :=
    room _ (T.ordinary_range a)
  have hordinary : packetOrdinaryInput (eraseGraphState (T.point a)) =
      ordinary (packetOrdinaryInput (T.point a)) := by
    funext j
    simp only [packetOrdinaryInput, eraseGraphState, ordinary, Fin.append_left]
  exact ⟨⟨ha.1, hordinary.symm ▸ selected⟩, ha.2⟩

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

#print axioms realGraphProductRoom_inside
#print axioms realBranch_oldLift_locally_fixed

end Hilbert16.CleanRoom
