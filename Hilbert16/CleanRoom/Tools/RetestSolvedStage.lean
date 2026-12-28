import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionFreeSolve
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.CleanRoom.Tools.RetestAppendChronology
import Hilbert16.CleanRoom.Tools.RetestAppendReceipts
import Hilbert16.CleanRoom.Tools.RetestCorrectionChronology
import Hilbert16.CleanRoom.Tools.RetestRegularSquare
import Hilbert16.CleanRoom.Tools.SolvedStageReadings
/-! # The matched geometry and clock of an implicit square -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T TU TW : Type} {m n k MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

/-- The path of a solved stage appends the solve to the path of the
previous stage. -/
private theorem implicit_path {TY : Type} {M K N d l : ℕ} {G : FlagSignature M K} {c : Space N}
    {r : Space l} {Y : Fin (d+1) → RealPacketField TY G (N+l) (Fin.append c r)}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
    (idx : Fin l → Fin (d+1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    (H.implicit idx reg ok s strict along).endpoint.path =
      Position.append H.endpoint H.endpoint.path (.solve c r idx)
        ((Stage.solveWithRaws Y B idx H.ready reg).get ok).input s := by
  simp only [Endpoint.path, StageHistory.endpoint, StageHistory.path, StageHistory.implicit,
    StageChain.path]
  rfl

/-- The clock of a solved stage reads the clock of the previous stage
along the chosen subsequence. -/
private theorem implicit_index {TY : Type} {M K N d l : ℕ} {G : FlagSignature M K} {c : Space N}
    {r : Space l} {Y : Fin (d+1) → RealPacketField TY G (N+l) (Fin.append c r)}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
    (idx : Fin l → Fin (d+1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    (H.implicit idx reg ok s strict along).endpoint.index = H.endpoint.index ∘ s := by
  funext a
  simp only [Endpoint.index, StageHistory.endpoint, StageHistory.index, StageHistory.implicit,
    StageChain.index, StageChain.placement, Function.comp_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The suffix embedding before the square restricts to the
independent ordinary block that survives the square. -/
theorem Retention.split_unknowns {HU : StageHistory source YU BU}
    {HW : StageHistory source YW BW} (p : Retention HU.endpoint HW.endpoint) (pass : p.Passive) :
    ∃ sigma : Fin NU ↪ Fin NW,
      (p.ordinary : Fin (NU+q) → Fin (NW+q)) = passiveSigma sigma q ∧
      (∀ j, bW (sigma j) = bU j) ∧
      (∀ j, (sigma j).val = (NW-NU)+j.val) := by
  have embed : Fin (NU+q) ↪ Fin (NW+q) := p.ordinary
  have le : NU+q ≤ NW+q := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding embed
  have dim : NU ≤ NW := by omega
  have shift : ∀ i : Fin (NU+q), (p.ordinary i).val = (NW+q-(NU+q)) + i.val := pass.1
  let sigma : Fin NU ↪ Fin NW := ⟨fun i => ⟨(p.ordinary (Fin.castAdd q i)).val,by rw [shift]; simp only [Fin.val_castAdd]; omega⟩,
    fun i j eq => Fin.castAdd_injective _ _ (p.ordinary.injective (Fin.ext (congrArg (fun a : Fin NW => a.val) eq)))⟩
  have first : ∀ j, (sigma j).val = (NW-NU)+j.val := by
    intro j
    change (p.ordinary (Fin.castAdd q j)).val = _
    rw [shift]
    simp only [Fin.val_castAdd]
    omega
  have eq := passiveSigma_of_first sigma p.ordinary dim first shift
  have point : ∀ j, bW (sigma j) = bU j := by
    intro j
    have read := p.base (Fin.castAdd q j)
    change (Fin.append bW u) (p.ordinary (Fin.castAdd q j)) = (Fin.append bU u) (Fin.castAdd q j) at read
    rw [show p.ordinary (Fin.castAdd q j) = Fin.castAdd q (sigma j) from by simpa only [passiveSigma,Fin.addCases_left] using congrFun eq (Fin.castAdd q j)] at read
    simpa only [Fin.append_left] using read
  exact ⟨sigma,eq,point,first⟩

/-- A new selected graph retains the series of every old solved slot
when the two formal implicit substitutions commute with the retained
ordinary and exponent embeddings. -/
def RetainedImplicitSeries (source : RootCertificate P A) : Prop :=
  ∀ {TU TW : Type} {MU KU NU MW KW NW dU dW q : ℕ}
    {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
    {bU : Space NU} {bW : Space NW} {u : Space q}
    {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
    {YW : Fin (dW+1) → RealPacketField TW GW (NW+q) (Fin.append bW u)}
    {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (p : Retention HU.endpoint HW.endpoint) (sub : ℕ → ℕ), p.chronological sub →
    (∀ (idx : Fin q → Fin (dU+1)) (regU : Stage.Regular YU idx)
      (regW : Stage.Regular YW (p.slot ∘ idx))
      (okU : (Stage.solveWithRaws YU BU idx HU.ready regU).isSome)
      (okW : (Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).isSome)
      (sU sW : ℕ → ℕ) (strictU : StrictMono sU) (strictW : StrictMono sW)
      (alongU : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).scalar 0).core
        (fun a => eraseGraphState (BU.point (sU a))))
      (alongW : RegimeAt (((Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW).scalar 0).core
        (fun a => eraseGraphState (BW.point (sW a))))
      (out : Retention (HU.implicit idx regU okU sU strictU alongU).endpoint
        (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint),
      p.sameInsertion out → ∀ i, out.arrays i)

set_option backward.isDefEq.respectTransparency false in
/-- The two solved positions agree along every admitted regime. -/
theorem Retention.solved_matchesAlongFree {HU : StageHistory source YU BU}
    {HW : StageHistory source YW BW} (p : Retention HU.endpoint HW.endpoint)
    {sub : ℕ → ℕ} (chron : p.chronological sub)
    {g : Retention HU.endpoint.first HW.endpoint.first} {u₀ : ℕ → ℕ}
    (prim : g.Primitive u₀) (ins : p.sameInsertion g)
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
    (insertion : p.sameInsertion out) : out.MatchesAlongFree :=
  (HU.implicit_compare_retained_along HW p (chron.matchesAlongFree prim ins) chron.2.1 idx regU regW
    okU okW sU sW strictU strictW alongU alongW out insertion chron.count).1

set_option backward.isDefEq.respectTransparency false in
/-- A matched regular square with retained formal series gives the
actual chronological comparison on the extra selected implicit clock. -/
theorem Retention.solved_chronology {HU : StageHistory source YU BU}
    {HW : StageHistory source YW BW} (p : Retention HU.endpoint HW.endpoint)
    (series : RetainedImplicitSeries source) {sub tail : ℕ → ℕ} (chron : p.chronological sub)
    (primitive : ∃ (g : Retention HU.endpoint.first HW.endpoint.first) (u : ℕ → ℕ),
      g.Primitive u ∧ p.sameInsertion g)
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
    (insertion : p.sameInsertion out) (regularTail : StrictMono tail)
    (action : p.step (.solve bU u idx) (.solve bW u (p.slot ∘ idx)))
    (clock : ∀ a, sub (sW a) = sU (tail a))
    (hit : ∀ a, out.project (alongW.choose.point a) = alongU.choose.point (tail a)) :
    out.chronological tail := by
  obtain ⟨g,u₀,prim,ins⟩ := primitive
  have cmp : out.MatchesAlongFree := p.solved_matchesAlongFree chron prim ins idx regU regW okU okW
    sU sW strictU strictW alongU alongW out insertion
  have arrays : ∀ i, out.arrays i := series HU HW p sub chron idx regU regW okU okW sU sW
    strictU strictW alongU alongW out insertion
  exact chron.append_pair prim ins insertion cmp arrays regularTail hit action
    ((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).input
    ((Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW).input
    strictW clock (implicit_path HU idx regU okU sU strictU alongU)
    (implicit_path HW (p.slot ∘ idx) regW okW sW strictW alongW)
    (implicit_index HU idx regU okU sU strictU alongU)
    (implicit_index HW (p.slot ∘ idx) regW okW sW strictW alongW)
    (HU.implicit_earlier idx regU okU sU strictU alongU).first_eq_RestrictionAncestorFields
    (HW.implicit_earlier (p.slot ∘ idx) regW okW sW strictW alongW).first_eq_RestrictionAncestorFields

#print axioms Retention.split_unknowns
#print axioms Retention.solved_matchesAlongFree
#print axioms Retention.solved_chronology

end Hilbert16.CleanRoom
