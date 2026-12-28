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
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SelectedRootLimit
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
/-! # Exact comparison of a pair of regular implicit steps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T TU TW : Type} {m n k MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

/-- The selected graph map has its ordinary limit at the original base
along any regime of its solved chart. -/
theorem StageHistory.implicit_ordinary_limit (H : StageHistory source YW BW)
    (idx : Fin q → Fin (dW+1)) (reg : Stage.Regular YW idx)
    (ok : (Stage.solveWithRaws YW BW idx H.ready reg).isSome)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws YW BW idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (BW.point (s a)))) :
    Tendsto (fun a => packetOrdinaryInput (((Stage.solveWithRaws YW BW idx H.ready reg).get ok).input
      (along.choose.point a))) atTop (𝓝 (Fin.append bW u)) := by
  let J := (Stage.solveWithRaws YW BW idx H.ready reg).get ok
  have inside (a : ℕ) : along.choose.point a ∈ J.1.problem.sourceDomain :=
    J.source_of_scalar (along.choose.admissible a)
  have free : ∀ a, packetFreeInput (along.choose.point a) = packetFreeInput ((reindex BW s strict).point a) := by
    intro a
    rw [along.choose_spec]
    funext j
    simp [eraseGraphState,packetFreeInput] <;> rfl
  have root := H.selected_root_tendsto idx reg ok (reindex BW s strict)
    (Eventually.of_forall inside) along.choose.ordinary_converges free
  refine tendsto_pi_nhds.mpr fun i => ?_
  induction i using Fin.addCases with
  | left i => simpa [J, Stage.Solution.input, realOrdinaryGraphInput, packetOrdinaryInput] using
      tendsto_pi_nhds.mp along.choose.ordinary_converges i
  | right i => simpa [J, Stage.Solution.input, realOrdinaryGraphInput, packetOrdinaryInput] using
      tendsto_pi_nhds.mp root i

/-- At a parameter where the lifted root lies in the old uniqueness ball
and the retained equations agree, the two graph input maps agree exactly. -/
theorem solve_graph_input_eq (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (p : Retention HU.endpoint HW.endpoint)
    (idx : Fin q → Fin (dU+1)) (regU : Stage.Regular YU idx)
    (regW : Stage.Regular YW (p.slot ∘ idx))
    (JU : Stage.Solution YU idx HU.ready regU)
    (JW : Stage.Solution YW (p.slot ∘ idx) HW.ready regW)
    (σ : Fin NU → Fin NW) (τ : Fin KU → Fin KW)
    (project : p.project (𝕜 := ℝ) = ⇑(select (passiveSigma σ q) τ))
    (y : Space (NW+KW)) (newInside : y ∈ (JW.scalar 0).core.realDomain)
    (oldInside : select σ τ y ∈ JU.1.problem.sourceDomain)
    (oldBall : JW.2.1.value y ∈ closedBall JU.1.problem.root JU.1.problem.radius)
    (agrees : p.matchesAt (JW.input y)) :
    p.project (JW.input y) = JU.input (select σ τ y) := by
  have graph : p.project (JW.input y) = realOrdinaryGraphInput (select σ τ y) (JW.2.1.value y) := by
    rw [project, Stage.Solution.input, select_graphInput]
  have eq : JU.1.problem.equation (Fin.append (select σ τ y) (JW.2.1.value y)) = 0 := by
    rw [JU.1.actual_equation]
    funext i
    rw [(Stage.system YU idx HU.ready regU).equation_append]
    have closed : JW.2.1.value y ∈ closedBall u JU.1.problem.radius := by
      simpa only [JU.1.root_eq] using oldBall
    have domain : realOrdinaryGraphInput (select σ τ y) (JW.2.1.value y) ∈ (YU 0).core.realDomain :=
      JU.1.context_room _ oldInside _ closed
    rw [Stage.equation_value YU idx HU.ready regU i _ domain, ← graph]
    exact (agrees.2 (idx i)).symm.trans (JW.equations_zero newInside i)
  have root := JU.2.1.unique _ oldInside _ oldBall eq
  rw [graph, root]
  rfl

/-- The comparison holds in neighborhoods of parameters whose graph
inputs tend in the ordinary block to the old base, on the clock of the
retained free inputs. This also applies to inputs pulled back through a
later suffix, once their ordinary convergence is established. -/
theorem solve_step_local (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (p : Retention HU.endpoint HW.endpoint) {sub : ℕ → ℕ} (same : p.SameStage sub)
    (idx : Fin q → Fin (dU+1)) (regU : Stage.Regular YU idx)
    (regW : Stage.Regular YW (p.slot ∘ idx))
    (JU : Stage.Solution YU idx HU.ready regU)
    (JW : Stage.Solution YW (p.slot ∘ idx) HW.ready regW)
    (σ : Fin NU → Fin NW) (τ : Fin KU → Fin KW)
    (project : p.project (𝕜 := ℝ) = ⇑(select (passiveSigma σ q) τ))
    (y : ℕ → Space (NW+KW)) (s : ℕ → ℕ) (strict : StrictMono s)
    (newRoom : ∀ a, y a ∈ (JW.scalar 0).core.realDomain)
    (oldRoom : ∀ᶠ a in atTop, select σ τ (y a) ∈ JU.1.problem.sourceDomain)
    (free : ∀ a, packetFreeInput (JW.input (y a)) = packetFreeInput (BW.point (s a)))
    (ordinary : Tendsto (fun a => packetOrdinaryInput (JW.input (y a))) atTop (𝓝 (Fin.append bW u))) :
    ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (y a), p.project (JW.input x) = JU.input (select σ τ x) := by
  have root : Tendsto (fun a => JW.2.1.value (y a)) atTop (𝓝 u) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa [Stage.Solution.input, realOrdinaryGraphInput, packetOrdinaryInput] using
      tendsto_pi_nhds.mp ordinary (Fin.natAdd NW i)
  obtain ⟨r, hr, room⟩ := same.room
  have nearRoot := root.eventually (ball_mem_nhds u JU.1.problem.radius_positive)
  filter_upwards [oldRoom, strict.tendsto_atTop.eventually room,
    ordinary.eventually (ball_mem_nhds _ hr), nearRoot] with a oldInside common ord small
  have comparison := common (JW.input (y a)) (mem_ball.mp ord) (free a)
  have cv : ContinuousAt JW.2.1.value (y a) :=
    (JW.2.1.analytic _ (JW.source_of_scalar (newRoom a))).continuousAt
  have graphCont : ContinuousAt JW.input (y a) := by
    apply continuousAt_pi.2
    intro j
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left j =>
        simpa [Stage.Solution.input, realOrdinaryGraphInput, packetOrdinaryInput] using
          (continuous_apply (Fin.castAdd KW j) : Continuous (fun x : Space (NW+KW) => x (Fin.castAdd KW j))).continuousAt (x := y a)
      | right j =>
        simpa [Stage.Solution.input, realOrdinaryGraphInput, Function.comp_def] using
          (continuous_apply j).continuousAt.comp cv
    | right j =>
      simpa [Stage.Solution.input, realOrdinaryGraphInput, packetFreeInput] using
        (continuous_apply (Fin.natAdd NW j) : Continuous (fun x : Space (NW+KW) => x (Fin.natAdd NW j))).continuousAt (x := y a)
  have newInside := (JW.scalar 0).core.realDomain_open.mem_nhds (newRoom a)
  have oldInside' := (select σ τ).continuous.tendsto (y a) |>.eventually
    (JU.1.problem.source_open.mem_nhds oldInside)
  have rootInside := cv.tendsto.eventually (isOpen_ball.mem_nhds small)
  filter_upwards [newInside, oldInside', rootInside, graphCont.tendsto.eventually comparison]
    with x hx ho hb he
  exact solve_graph_input_eq HU HW p idx regU regW JU JW σ τ project x hx ho
    (JU.1.root_eq.symm ▸ (ball_subset_closedBall hb)) he

/-- The selected-coordinate map of a retention is the corresponding
linear selection of ordinary and free coordinates. -/
theorem Retention.project_select {X Y : Endpoint source} (p : Retention X Y) :
    p.project (𝕜 := ℝ) = ⇑(select p.ordinary p.free) := by
  funext x j
  induction j using Fin.addCases <;> simp [Retention.project]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual two implicit histories commute locally at the enlarged
solved chart's anchors. The two retained insertions are unchanged,
and the passive block is still first. -/
theorem StageHistory.implicit_step_local (HU : StageHistory source YU BU)
    (HW : StageHistory source YW BW) (p : Retention HU.endpoint HW.endpoint)
    {sub : ℕ → ℕ} (same : p.SameStage sub)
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
    {sub' : ℕ → ℕ} (after : out.SameStage sub')
    (σ : Fin NU → Fin NW) (τ : Fin KU → Fin KW)
    (project : p.project (𝕜 := ℝ) = ⇑(select (passiveSigma σ q) τ))
    (outProject : out.project (𝕜 := ℝ) = ⇑(select σ τ)) :
    ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (alongW.choose.point a),
      p.project (((Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW).input x) =
        ((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).input (out.project x) := by
  let JU := (Stage.solveWithRaws YU BU idx HU.ready regU).get okU
  let JW := (Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW
  rw [outProject]
  apply solve_step_local HU HW p same idx regU regW JU JW σ τ project
    alongW.choose.point sW strictW alongW.choose.admissible
  · filter_upwards [after.2.1] with a ha
    apply JU.source_of_scalar
    change out.project (alongW.choose.point a) = alongU.choose.point (sub' a) at ha
    rw [outProject] at ha
    rw [ha]
    exact alongU.choose.admissible _
  · intro a
    rw [alongW.choose_spec]
    funext j
    simp [JW, Stage.Solution.input, realOrdinaryGraphInput, packetFreeInput, eraseGraphState]
  · exact HW.implicit_ordinary_limit (p.slot ∘ idx) regW okW sW strictW alongW

/-- A fixed first passive block commutes with adjoining a final block
of unknowns. -/
theorem passiveSigma_of_first {a A q : ℕ} (σ : Fin a → Fin A)
    (τ : Fin (a+q) → Fin (A+q)) (le : a ≤ A)
    (first : ∀ i, (σ i).val = (A-a) + i.val)
    (first' : ∀ i, (τ i).val = (A+q-(a+q)) + i.val) :
    τ = passiveSigma σ q := by
  funext j
  apply Fin.ext
  induction j using Fin.addCases with
  | left j =>
    have old := first j
    have new := first' (Fin.castAdd q j)
    simp only [passiveSigma, Fin.addCases_left, Fin.val_castAdd] at new ⊢
    omega
  | right j =>
    have new := first' (Fin.natAdd a j)
    simp only [passiveSigma, Fin.addCases_right, Fin.val_natAdd] at new ⊢
    omega

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projections needed by the local solve comparison follow from
the unchanged insertion and the common first passive block. -/
theorem StageHistory.implicit_step_retained (HU : StageHistory source YU BU)
    (HW : StageHistory source YW BW) (p : Retention HU.endpoint HW.endpoint)
    {sub : ℕ → ℕ} (same : p.SameStage sub) (passive : p.Passive)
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
    {sub' : ℕ → ℕ} (after : out.SameStage sub') (insertion : p.sameInsertion out) :
    ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (alongW.choose.point a),
      p.project (((Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW).input x) =
        ((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).input (out.project x) := by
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
  exact HU.implicit_step_local HW p same idx regU regW okU okW sU sW strictU strictW
    alongU alongW out after σ τ project out.project_select

/-- The induction step for prefix maps. One-step comparison at the
pulled-back final anchors and comparison of the remaining suffix give
comparison of their composite, without a cancellation of maps. -/
theorem Retention.local_maps_prepend {U V U' V' X I : Endpoint source}
    (g : Retention U V) (g' : Retention U' V') (q : Retention X I)
    (oldStep : U.Earlier U') (newStep : V.Earlier V')
    (oldTail : U'.Earlier X) (newTail : V'.Earlier I)
    (tailMaps : ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (I.anchors.point a),
      g'.project (V'.inputAt I newTail x) = U'.inputAt X oldTail (q.project x))
    (stepMaps : ∀ᶠ a in atTop, ∀ᶠ y in 𝓝 (V'.inputAt I newTail (I.anchors.point a)),
      g.project (V.inputAt V' newStep y) = U.inputAt U' oldStep (g'.project y)) :
    ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (I.anchors.point a),
      g.project (V.inputAt I (newStep.trans newTail) x) =
        U.inputAt X (oldStep.trans oldTail) (q.project x) := by
  filter_upwards [tailMaps,stepMaps] with a tail step
  have cont := (newTail.analytic_input (I.anchors.point a) (I.anchors.admissible a)).continuousAt
  filter_upwards [tail,cont.tendsto.eventually step] with x ht hs
  rw [Endpoint.inputAt_trans newStep newTail, Endpoint.inputAt_trans oldStep oldTail,
    Function.comp_apply,Function.comp_apply,hs,ht]

#print axioms Retention.local_maps_prepend

#print axioms StageHistory.implicit_step_retained

#print axioms StageHistory.implicit_step_local

#print axioms solve_step_local

#print axioms StageHistory.implicit_ordinary_limit
#print axioms solve_graph_input_eq

end Hilbert16.CleanRoom
