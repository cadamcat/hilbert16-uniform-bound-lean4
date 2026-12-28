import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionFreeSolve
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestCorrectionBox
import Hilbert16.CleanRoom.Tools.SolvedStageReadings
/-! # The matched square after the additional quiet names

Source: `04-calculus.tex:1018–1049,1068–1076`, `05-elimination.tex:870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The clock of a solved stage reads the clock of the previous stage
along the chosen subsequence. -/
private theorem implicit_index {TY : Type} {M K N d q : ℕ} {G : FlagSignature M K} {c : Space N}
    {u : Space q} {Y : Fin (d+1) → RealPacketField TY G (N+q) (Fin.append c u)}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
    (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) (a : ℕ) :
    (H.implicit idx reg ok s strict along).endpoint.index a = H.endpoint.index (s a) := by
  simp only [Endpoint.index, StageHistory.endpoint, StageHistory.index, StageHistory.implicit,
    StageChain.index, StageChain.placement, Function.comp_apply]

variable {TU TW : Type} {MU KU NU MW KW NW dU dW q : ℕ}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected regular solve preserves the common real readings and
both signed arrays at every retained name on its actual solved room. -/
theorem solved_stage_on_named_prefix {HU : StageHistory source YU BU}
    {HW : StageHistory source YW BW} (p : Retention HU.endpoint HW.endpoint)
    (libraries : PureSelectedGraphArrays source) {sub t : ℕ → ℕ} (same : p.SameStage sub)
    (before : p.MatchesAlongFree) (pass : p.Passive) (bg : p.BackgroundSeries)
    (idx : Fin q → Fin (dU+1)) (regU : Stage.Regular YU idx) (regW : Stage.Regular YW (p.slot ∘ idx))
    (okU : (Stage.solveWithRaws YU BU idx HU.ready regU).isSome)
    (okW : (Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).isSome)
    (sU sW : ℕ → ℕ) (strictU : StrictMono sU) (strictW : StrictMono sW)
    (alongU : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).scalar 0).core
      (fun a => eraseGraphState (BU.point (sU a))))
    (alongW : RegimeAt (((Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW).scalar 0).core
      (fun a => eraseGraphState (BW.point (sW a))))
    (out : Retention (HU.implicit idx regU okU sU strictU alongU).endpoint
      (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint)
    (insertion : p.sameInsertion out) (names : out.slot = p.slot) (strict : StrictMono t)
    (clock : ∀ a, sub (sW a) = sU (t a))
    (hit : ∀ a, out.project (alongW.choose.point a) = alongU.choose.point (t a)) :
    out.SameStage t ∧ out.MatchesAlongFree ∧ out.BackgroundSeries := by
  have cmp := (HU.implicit_compare_retained_along_names HW p before pass idx regU regW okU okW sU sW
    strictU strictW alongU alongW out insertion names).1
  have admitted : ∀ᶠ a in atTop, out.FreeAdmitted (alongW.choose.point a) := Eventually.of_forall fun a => by
    unfold FreeAdmitted
    rw [hit a]
    exact (((HU.implicit idx regU okU sU strictU alongU).endpoint.field.core.real_domain_product _).mp
      (alongU.choose.admissible _)).2
  have box := cmp.boxAt alongW.choose admitted
  obtain ⟨arrays,background⟩ := p.solved_series_of_pureSelectedGraphArrays_names libraries same pass idx regU regW
    okU okW sU sW strictU strictW alongU alongW out insertion bg names
  refine ⟨⟨strict,Eventually.of_forall hit,?_,box,arrays⟩,cmp,background⟩
  filter_upwards [strictW.tendsto_atTop.eventually same.2.2.1] with a e
  exact (implicit_index HW (p.slot ∘ idx) regW okW sW strictW alongW a).trans
    (e.trans ((congrArg HU.endpoint.index (clock a)).trans
      (implicit_index HU idx regU okU sU strictU alongU (t a)).symm))

#print axioms solved_stage_on_named_prefix

end Hilbert16.CleanRoom.Retention
