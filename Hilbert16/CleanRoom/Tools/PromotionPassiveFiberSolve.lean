import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolveMonomials
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberSteps
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberTransport
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.RestrictionFreeSolve
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.EliminationCharts.ImplicitGraphScales
/-! # Fiber constancy through a matched regular graph

For nearby parameters on a retained fiber, use the solved root
of the first parameter as the trial root at the second. Both
trial points lie in the same actual comparison neighborhood.
The old equations remain zero, and the selected implicit root's
uniqueness gives the same root. Source: `04-calculus.tex:1125–1133`,
`05-elimination.tex:319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T TU TW : Type} {m n k MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10000000 in
/-- The selected new graph is constant on the retained fibers
locally along every admitted regime of its own chart. -/
theorem StageHistory.implicit_local_fibers (HU : StageHistory source YU BU)
    (HW : StageHistory source YW BW) (p : Retention HU.endpoint HW.endpoint)
    (before : p.LocalFibers) (passive : p.Passive)
    (idx : Fin q → Fin (dU+1)) (regU : Stage.Regular YU idx)
    (regW : Stage.Regular YW (p.slot ∘ idx))
    (okU : (Stage.solveWithRaws YU BU idx HU.ready regU).isSome)
    (okW : (Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).isSome)
    (sU sW : ℕ → ℕ) (strictU : StrictMono sU) (strictW : StrictMono sW)
    (alongU : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).scalar 0).core
      (fun a => eraseGraphState (BU.point (sU a))))
    (alongW : RegimeAt (((Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW).scalar 0).core
      (fun a => eraseGraphState (BW.point (sW a))))
    (out : Retention (HU.implicit idx regU okU sU strictU alongU).endpoint
      (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint)
    (insertion : p.sameInsertion out) (count : dU = dW) : out.LocalFibers := by
  let JW := (Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW
  let E' := (HU.implicit idx regU okU sU strictU alongU).endpoint
  let D' := (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint
  let σ : Fin NU ↪ Fin NW := out.ordinary
  let τ : Fin KU ↪o Fin KW := out.free
  have le : NU ≤ NW := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding σ
  have first (i : Fin NU) : (σ i).val = (NW-NU) + i.val := insertion.2.2.1.1 i
  have first' (i : Fin (NU+q)) : (p.ordinary i).val = (NW+q-(NU+q)) + i.val := passive.1 i
  have ordEq : (p.ordinary : Fin (NU+q) → Fin (NW+q)) = passiveSigma σ q :=
    passiveSigma_of_first σ p.ordinary le first first'
  have freeEq : (p.free : Fin KU ↪o Fin KW) = τ := (eq_of_heq insertion.2.1).symm
  have project : p.project (𝕜 := ℝ) = ⇑(select (passiveSigma σ q) τ) := by
    rw [p.project_select]
    change ⇑(select (p.ordinary : Fin (NU+q) → Fin (NW+q)) (p.free : Fin KU → Fin KW)) = _
    rw [ordEq,freeEq] <;> rfl
  have outProject : out.project (𝕜 := ℝ) = ⇑(select σ τ) := out.project_select
  have projectGraph (x : Space (NW+KW)) (z : Space q) :
      p.project (realOrdinaryGraphInput x z) = realOrdinaryGraphInput (out.project x) z := by
    rw [project,outProject,select_graphInput]
  intro W
  have previous := before.pullback (K := D'.field.core) JW.input
    (fun x hx => (JW.actual 0 hx).1)
    (fun x j => by
      change JW.input x (Fin.natAdd (NW+q) j) = x (Fin.natAdd NW j)
      simp [Stage.Solution.input,realOrdinaryGraphInput,packetFreeInput])
    (fun V => ⟨id,strictMono_id,HW.solved_ordinary_regime (p.slot ∘ idx) regW okW V⟩) W
  filter_upwards [previous] with a ha
  obtain ⟨U,op,hu,inside,fiber⟩ := ha
  let y := W.point a
  obtain ⟨ε,hε,smallRoom⟩ := Metric.isOpen_iff.mp op (JW.input y) hu
  have ydom : y ∈ (JW.scalar 0).core.realDomain := W.admissible a
  have cv := (JW.2.1.analytic y (JW.source_of_scalar ydom)).continuousAt
  have graphCont : ContinuousAt JW.input y := by
    apply continuousAt_pi.2
    intro j
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left j => simpa [JW,Stage.Solution.input,realOrdinaryGraphInput,packetOrdinaryInput] using
          (continuous_apply (Fin.castAdd KW j) : Continuous (fun x : Space (NW+KW) => x (Fin.castAdd KW j))).continuousAt (x := y)
      | right j => simpa [JW,Stage.Solution.input,realOrdinaryGraphInput,Function.comp_def] using (continuous_apply j).continuousAt.comp cv
    | right j => simpa [JW,Stage.Solution.input,realOrdinaryGraphInput,packetFreeInput] using
        (continuous_apply (Fin.natAdd NW j) : Continuous (fun x : Space (NW+KW) => x (Fin.natAdd NW j))).continuousAt (x := y)
  have insideNear : ∀ᶠ x in 𝓝 y, x ∈ D'.field.core.realDomain := D'.field.core.realDomain_open.mem_nhds ydom
  have ballNear : ∀ᶠ x in 𝓝 y, x ∈ ball y ε := ball_mem_nhds y hε
  have near : ∀ᶠ x in 𝓝 y, x ∈ D'.field.core.realDomain ∧ x ∈ ball y ε ∧ JW.input x ∈ ball (JW.input y) ε :=
    insideNear.and (ballNear.and (graphCont.tendsto.eventually (ball_mem_nhds _ hε)))
  obtain ⟨δ,hδ,ballInside⟩ := Metric.mem_nhds_iff.mp near
  let V := ball y δ
  have graphFiber (x : Space (NW+KW)) (hx : x ∈ V) (x' : Space (NW+KW)) (hx' : x' ∈ V)
      (same : out.selector x = out.selector x') :
      p.selector (JW.input x) = p.selector (JW.input x') := by
    let z := JW.2.1.value x
    let trial := realOrdinaryGraphInput x' z
    have readx := ballInside hx
    have readx' := ballInside hx'
    have trialNear : trial ∈ ball (JW.input y) ε := by
      apply mem_ball.mpr
      apply (dist_pi_lt_iff hε).mpr
      intro j
      induction j using Fin.addCases with
      | left j =>
        induction j using Fin.addCases with
        | left j => simpa [trial,JW,Stage.Solution.input,realOrdinaryGraphInput,packetOrdinaryInput] using
            (dist_le_pi_dist x' y (Fin.castAdd KW j)).trans_lt (mem_ball.mp readx'.2.1)
        | right j => simpa [trial,z,JW,Stage.Solution.input,realOrdinaryGraphInput] using
            (dist_le_pi_dist (JW.input x) (JW.input y) (Fin.castAdd KW (Fin.natAdd NW j))).trans_lt (mem_ball.mp readx.2.2)
      | right j => simpa [trial,JW,Stage.Solution.input,realOrdinaryGraphInput,packetFreeInput] using
          (dist_le_pi_dist x' y (Fin.natAdd NW j)).trans_lt (mem_ball.mp readx'.2.1)
    have pair : p.selector (JW.input x) = p.selector trial := by
      rw [p.selector_apply,p.selector_apply]
      change p.project (realOrdinaryGraphInput x z) = p.project (realOrdinaryGraphInput x' z)
      rw [projectGraph,projectGraph]
      exact congrArg (fun a => realOrdinaryGraphInput a z) (by simpa only [out.selector_apply] using same)
    have zeros (j : Fin q) : (YW (p.slot (idx j))).value trial = 0 :=
      (fiber.1 (idx j) _ (smallRoom readx.2.2) _ (smallRoom trialNear) pair).symm.trans (JW.equations_zero readx.1 j)
    have root : z ∈ closedBall u JW.1.problem.radius := JW.1.root_room JW.2.1 (JW.source_of_scalar readx.1)
    have erased : eraseGraphState trial = x' := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp [trial,eraseGraphState,realOrdinaryGraphInput,packetOrdinaryInput,packetFreeInput]
    have atRoot : Stage.graphState trial = z := by
      funext j; simp [trial,Stage.graphState,realOrdinaryGraphInput]
    have solved := JW.input_of_zero (z := trial) (by rw [erased]; exact JW.source_of_scalar readx'.1)
      (by rwa [atRoot]) (inside (smallRoom trialNear)) zeros
    rw [erased] at solved
    rw [solved]
    exact pair
  refine ⟨V,isOpen_ball,mem_ball_self hδ,fun x hx => (ballInside hx).1,?_⟩
  constructor
  · intro i x hx z hz pair
    have slot : out.slot i = p.slot i :=
      (out.slot_eq_cast count i).trans (p.slot_eq_cast count i).symm
    have xdom : x ∈ (JW.scalar (p.slot i)).core.realDomain := (D'.history.slot_domain (p.slot i)).symm ▸ (ballInside hx).1
    have zdom : z ∈ (JW.scalar (p.slot i)).core.realDomain := (D'.history.slot_domain (p.slot i)).symm ▸ (ballInside hz).1
    change (JW.scalar (out.slot i)).value x = (JW.scalar (out.slot i)).value z
    rw [slot,(JW.actual (p.slot i) xdom).2,(JW.actual (p.slot i) zdom).2]
    exact fiber.1 i _ (smallRoom (ballInside hx).2.2) _ (smallRoom (ballInside hz).2.2) (graphFiber x hx z hz pair)
  · intro i x hx z hz pair
    have nodes : out.node = p.node := eq_of_heq insertion.1
    change (JW.scalar 0).scale x (out.node i) = (JW.scalar 0).scale z (out.node i)
    have domX : x ∈ (JW.scalar 0).core.realDomain := (ballInside hx).1
    have domZ : z ∈ (JW.scalar 0).core.realDomain := (ballInside hz).1
    have scaleX := scalar_scale_eq JW 0 domX
    have scaleZ := scalar_scale_eq JW 0 domZ
    rw [nodes,scaleX,scaleZ]
    exact fiber.2 i _ (smallRoom (ballInside hx).2.2) _ (smallRoom (ballInside hz).2.2) (graphFiber x hx z hz pair)

#print axioms StageHistory.implicit_local_fibers

end Hilbert16.CleanRoom
