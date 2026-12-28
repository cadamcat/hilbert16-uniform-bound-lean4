import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SelectedRootLimit
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolveMonomials
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionMatchesFree
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
/-! # Relative comparisons through selected implicit graphs -/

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

/-- Along every actual regime of the solved chart, the computed root
converges to the regular ordinary root at the base. -/
theorem StageHistory.solved_root_regime (H : StageHistory source YW BW)
    (idx : Fin q → Fin (dW+1)) (reg : Stage.Regular YW idx)
    (ok : (Stage.solveWithRaws YW BW idx H.ready reg).isSome)
    (W : PacketRegimeWitness (((Stage.solveWithRaws YW BW idx H.ready reg).get ok).scalar 0).core) :
    Tendsto (fun a => ((Stage.solveWithRaws YW BW idx H.ready reg).get ok).2.1.value (W.point a))
      atTop (𝓝 u) := by
  let J := (Stage.solveWithRaws YW BW idx H.ready reg).get ok
  have dom (a : ℕ) : W.point a ∈ J.1.problem.sourceDomain := J.source_of_scalar (W.admissible a)
  have center : u ∈ closedBall u J.1.problem.radius := mem_closedBall_self J.1.problem.radius_positive.le
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨φ,_,ht⟩ := strictMono_subseq_of_tendsto_atTop hns
  let t := ns ∘ φ
  have lim : Tendsto (fun a j => realOrdinaryGraphInput (W.point (t a)) u (Fin.castAdd KW j))
      atTop (𝓝 (Fin.append bW u)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    induction j using Fin.addCases with
    | left j =>
      simpa [realOrdinaryGraphInput,packetOrdinaryInput,t,Function.comp_def] using
        (tendsto_pi_nhds.mp W.ordinary_converges j).comp ht.tendsto_atTop
    | right j => simp [realOrdinaryGraphInput]
  obtain ⟨s,hs,V,hV⟩ := regimeAt_of_free (reindex W t ht) (YW 0).core
    (fun a => realOrdinaryGraphInput (W.point (t a)) u)
    (fun a => J.1.context_room _ (dom _) u center) lim
    (fun a j => by simp [realOrdinaryGraphInput,packetFreeInput,reindex])
  refine ⟨φ ∘ s,?_⟩
  have small : Tendsto (fun a j => W.point (t (s a)) (Fin.castAdd KW j)) atTop (𝓝 bW) :=
    W.ordinary_converges.comp (ht.comp hs).tendsto_atTop
  exact H.selected_root_tendsto idx reg ok V (y := fun a => W.point (t (s a)))
    (Eventually.of_forall fun a => dom _) small (fun a => by
      rw [hV]
      funext j
      simp [realOrdinaryGraphInput,packetFreeInput])

/-- The selected graph inputs, read on any regime of the solved chart,
have their ordinary parts converging to the enlarged ordinary base. -/
theorem StageHistory.solved_ordinary_regime (H : StageHistory source YW BW)
    (idx : Fin q → Fin (dW+1)) (reg : Stage.Regular YW idx)
    (ok : (Stage.solveWithRaws YW BW idx H.ready reg).isSome)
    (W : PacketRegimeWitness (((Stage.solveWithRaws YW BW idx H.ready reg).get ok).scalar 0).core) :
    Tendsto (fun a => packetOrdinaryInput (((Stage.solveWithRaws YW BW idx H.ready reg).get ok).input
      (W.point a))) atTop (𝓝 (Fin.append bW u)) := by
  have root := H.solved_root_regime idx reg ok W
  refine tendsto_pi_nhds.mpr fun i => ?_
  induction i using Fin.addCases with
  | left i => simpa [Stage.Solution.input,realOrdinaryGraphInput,packetOrdinaryInput] using
      tendsto_pi_nhds.mp W.ordinary_converges i
  | right i => simpa [Stage.Solution.input,realOrdinaryGraphInput,packetOrdinaryInput] using
      tendsto_pi_nhds.mp root i

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A pair of solved graphs commutes on every admitted regime when
the old equations agree along the graph inputs. Their common regular
root is identified by the uniqueness property of the selected branch. -/
theorem StageHistory.implicit_compare_along (HU : StageHistory source YU BU)
    (HW : StageHistory source YW BW) (p : Retention HU.endpoint HW.endpoint)
    (before : p.MatchesAlongFree)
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
    (σ : Fin NU → Fin NW) (τ : Fin KU → Fin KW)
    (project : p.project (𝕜 := ℝ) = ⇑(select (passiveSigma σ q) τ))
    (outProject : out.project (𝕜 := ℝ) = ⇑(select σ τ))
    (nodes : out.node = p.node) (names : out.slot = p.slot) :
    out.MatchesAlongFree ∧
      ∀ W : PacketRegimeWitness (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint.field.core,
        ∀ᶠ a in atTop, out.FreeAdmitted (W.point a) →
          ∀ᶠ x in 𝓝 (W.point a),
            p.project (((Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW).input x) =
              ((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).input (out.project x) := by
  let JU := (Stage.solveWithRaws YU BU idx HU.ready regU).get okU
  let JW := (Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW
  let E' := (HU.implicit idx regU okU sU strictU alongU).endpoint
  let D' := (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint
  have compare (W : PacketRegimeWitness D'.field.core) :
      ∀ᶠ a in atTop, out.FreeAdmitted (W.point a) →
        ∀ᶠ x in 𝓝 (W.point a), x ∈ D'.field.core.realDomain ∧
          out.project x ∈ E'.field.core.realDomain ∧
          D'.input x = E'.input (out.project x) ∧ out.matchesAt x ∧
          p.project (JW.input x) = JU.input (out.project x) := by
    have old := before.pullback_free (K := D'.field.core) JW.input
      (fun x hx => (JW.actual 0 hx).1)
      (fun x j => by
        change JW.input x (Fin.natAdd (NW+q) j) = x (Fin.natAdd NW j)
        simp [JW,Stage.Solution.input,realOrdinaryGraphInput,packetFreeInput])
      (fun V => ⟨id,strictMono_id,HW.solved_ordinary_regime (p.slot ∘ idx) regW okW V⟩) W
    have root := HW.solved_root_regime (p.slot ∘ idx) regW okW W
    filter_upwards [old,out.project_admitted_free W,root.eventually (ball_mem_nhds u JU.1.problem.radius_positive)] with a cmp inside small free
    have oldInside := inside free
    have admBefore : p.FreeAdmitted (JW.input (W.point a)) := by
      have graph : p.project (JW.input (W.point a)) =
          realOrdinaryGraphInput (out.project (W.point a)) (JW.2.1.value (W.point a)) := by
        rw [project,outProject,Stage.Solution.input,select_graphInput]
      have read : HU.endpoint.field.freeInput (p.project (JW.input (W.point a))) =
          HU.endpoint.field.freeInput (JU.input (out.project (W.point a))) := by
        rw [graph]
        funext j
        change realOrdinaryGraphInput (out.project (W.point a)) (JW.2.1.value (W.point a))
          (Fin.natAdd (NU+q) j) = JU.input (out.project (W.point a)) (Fin.natAdd (NU+q) j)
        simp only [Stage.Solution.input,realOrdinaryGraphInput,Fin.append_right]
        exact Fin.append_right _ _ (show Fin KU from j)
      unfold Retention.FreeAdmitted
      rw [read]
      exact ((YU 0).core.real_domain_product _ |>.mp (JU.actual 0 oldInside).1).2
    have cv : ContinuousAt JW.2.1.value (W.point a) :=
      (JW.2.1.analytic _ (JW.source_of_scalar (W.admissible a))).continuousAt
    have graphCont : ContinuousAt JW.input (W.point a) := by
      apply continuousAt_pi.2
      intro j
      induction j using Fin.addCases with
      | left j =>
        induction j using Fin.addCases with
        | left j =>
          simpa [Stage.Solution.input,realOrdinaryGraphInput,packetOrdinaryInput] using
            (continuous_apply (Fin.castAdd KW j) : Continuous (fun x : Space (NW+KW) => x (Fin.castAdd KW j))).continuousAt (x := W.point a)
        | right j =>
          simpa [Stage.Solution.input,realOrdinaryGraphInput,Function.comp_def] using
            (continuous_apply j).continuousAt.comp cv
      | right j =>
        simpa [Stage.Solution.input,realOrdinaryGraphInput,packetFreeInput] using
          (continuous_apply (Fin.natAdd NW j) : Continuous (fun x : Space (NW+KW) => x (Fin.natAdd NW j))).continuousAt (x := W.point a)
    have projected : Continuous (out.project (𝕜 := ℝ)) := by
      rw [outProject]
      exact ContinuousLinearMap.continuous _
    filter_upwards [D'.field.core.realDomain_open.mem_nhds (W.admissible a),
      projected.tendsto (W.point a) |>.eventually (E'.field.core.realDomain_open.mem_nhds oldInside),
      cv.tendsto.eventually (isOpen_ball.mem_nhds small),
      graphCont.tendsto.eventually (cmp admBefore)] with x hx hy hb eq
    have maps : p.project (JW.input x) = JU.input (out.project x) := by
      rw [outProject]
      exact solve_graph_input_eq HU HW p idx regU regW JU JW σ τ project x hx
        (outProject ▸ JU.source_of_scalar hy) (JU.1.root_eq.symm ▸ ball_subset_closedBall hb) eq.2.2.2
    refine ⟨hx,hy,?_,⟨?_,?_⟩,maps⟩
    · change HW.endpoint.input (JW.input x) = HU.endpoint.input (JU.input (out.project x))
      exact eq.2.2.1.trans (congrArg HU.endpoint.input maps)
    · intro j
      change (JW.scalar 0).scale x (out.node j) = (JU.scalar 0).scale (out.project x) j
      rw [nodes,scalar_scale_eq JW 0 hx,scalar_scale_eq JU 0 hy]
      exact (eq.2.2.2.1 j).trans (congrArg (fun y => HU.endpoint.field.scale y j) maps)
    · intro i
      have here : x ∈ (JW.scalar (p.slot i)).core.realDomain :=
        (D'.history.slot_domain (p.slot i)).symm ▸ hx
      have there : out.project x ∈ (JU.scalar i).core.realDomain :=
        (E'.history.slot_domain i).symm ▸ hy
      change (JW.scalar (out.slot i)).value x = (JU.scalar i).value (out.project x)
      rw [names]
      exact ((JW.actual (p.slot i) here).2.trans (eq.2.2.2.2 i)).trans
        ((congrArg (YU i).value maps).trans (JU.actual i there).2.symm)
  refine ⟨fun W => (compare W).mono fun a h adm => (h adm).mono ?_,
    fun W => (compare W).mono fun a h adm => (h adm).mono fun x hx => hx.2.2.2.2⟩
  exact fun x hx => ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projections for matched implicit steps are determined by the
common first passive block and the unchanged retained free inputs. -/
theorem StageHistory.implicit_compare_retained_along_names (HU : StageHistory source YU BU)
    (HW : StageHistory source YW BW) (p : Retention HU.endpoint HW.endpoint)
    (before : p.MatchesAlongFree) (passive : p.Passive)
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
    (insertion : p.sameInsertion out) (names : out.slot = p.slot) :
    out.MatchesAlongFree ∧
      ∀ W : PacketRegimeWitness (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint.field.core,
        ∀ᶠ a in atTop, out.FreeAdmitted (W.point a) →
          ∀ᶠ x in 𝓝 (W.point a),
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
  exact HU.implicit_compare_along HW p before idx regU regW okU okW sU sW strictU strictW
    alongU alongW out σ τ project out.project_select (eq_of_heq insertion.1) names

/-- At equal actual counts the two ordered assignments agree at every position. -/
theorem StageHistory.implicit_compare_retained_along (HU : StageHistory source YU BU)
    (HW : StageHistory source YW BW) (p : Retention HU.endpoint HW.endpoint)
    (before : p.MatchesAlongFree) (passive : p.Passive)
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
    (insertion : p.sameInsertion out) (count : dU = dW) :
    out.MatchesAlongFree ∧
      ∀ W : PacketRegimeWitness (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint.field.core,
        ∀ᶠ a in atTop, out.FreeAdmitted (W.point a) →
          ∀ᶠ x in 𝓝 (W.point a),
            p.project (((Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW).input x) =
              ((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).input (out.project x) :=
  HU.implicit_compare_retained_along_names HW p before passive idx regU regW okU okW sU sW strictU strictW
    alongU alongW out insertion (RelEmbedding.ext fun i =>
      (out.slot_eq_cast count i).trans (p.slot_eq_cast count i).symm)

#print axioms StageHistory.implicit_compare_retained_along_names
#print axioms StageHistory.implicit_compare_retained_along
#print axioms StageHistory.implicit_compare_along

#print axioms StageHistory.solved_root_regime
#print axioms StageHistory.solved_ordinary_regime

end Hilbert16.CleanRoom
