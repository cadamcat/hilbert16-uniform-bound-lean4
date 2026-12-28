import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveMonomials
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.FreshStageSolve
import Hilbert16.CleanRoom.Tools.RestrictionFreeSolve
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.Tools.StageCommonAlongSteps
import Hilbert16.LocalElimination.TestLaws
/-! # Exact relative graph comparison along a common admitted regime -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Tag Tag' : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
  {Y : Fin (d+1) → RealPacketField Tag G (N+q) (Fin.append c u)}
  {Z : Fin (d+1) → RealPacketField Tag' G (N+q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected graph and all solved scalar values agree along any
common admitted output regime. The newly calculated root approaches
the regular base and so satisfies the old uniqueness test there. -/
theorem solve_common_along (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (common : Stage.CommonAlong Y Z)
    (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx) (reg' : Stage.Regular Z idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
    (ok' : (Stage.solveWithRaws Z B' idx H'.ready reg').isSome) :
    let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
    let J' := (Stage.solveWithRaws Z B' idx H'.ready reg').get ok'
    Stage.CommonAlong J.scalar J'.scalar ∧
      ∀ W : PacketRegimeWitness (J'.scalar 0).core, ∀ᶠ a in atTop,
        W.point a ∈ (J.scalar 0).core.realDomain → J.input (W.point a) = J'.input (W.point a) := by
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  let J' := (Stage.solveWithRaws Z B' idx H'.ready reg').get ok'
  have all (W : PacketRegimeWitness (J'.scalar 0).core) : ∀ᶠ a in atTop,
      W.point a ∈ (J.scalar 0).core.realDomain →
      ((∀ i, (J.scalar i).value (W.point a) = (J'.scalar i).value (W.point a)) ∧
      (J.scalar 0).scale (W.point a) = (J'.scalar 0).scale (W.point a)) ∧
      J.input (W.point a) = J'.input (W.point a) := by
    apply eventually_of_subseq
    intro φ hφ
    let W' := reindex W φ hφ
    have ordinary := H'.solved_ordinary_regime idx reg' ok' W'
    obtain ⟨s,hs,V,read⟩ := regimeAt_of_free W' (Z 0).core (J'.input ∘ W'.point)
      (fun a => (J'.actual 0 (W'.admissible a)).1) ordinary (fun a j => by
        simp [Stage.Solution.input,realOrdinaryGraphInput,packetFreeInput])
    let y (a : ℕ) := W.point (φ (s a))
    have root := (H'.solved_root_regime idx reg' ok' W').comp hs.tendsto_atTop
    refine ⟨s,?_⟩
    filter_upwards [common V,root.eventually (ball_mem_nhds u J.1.problem.radius_positive)] with a cmp small hx
    have hy : y a ∈ (J'.scalar 0).core.realDomain := W.admissible _
    have sourceRoom := J.source_of_scalar hx
    have onClosed : J'.2.1.value (y a) ∈ closedBall u J.1.problem.radius := ball_subset_closedBall small
    have oldInside : J'.input (y a) ∈ (Y 0).core.realDomain := J.1.context_room _ sourceRoom _ onClosed
    rw [read] at cmp
    have same := cmp oldInside
    have rootEq : J.input (y a) = J'.input (y a) :=
      H.common_graph_input_eq H' idx reg reg' J J' _ sourceRoom hy
        (J.1.root_eq.symm ▸ onClosed) same.1
    refine ⟨⟨fun i => ?_,?_⟩,rootEq⟩
    · have hx' : y a ∈ (J.scalar i).core.realDomain := ((Stage.Solution.scalar_ready J).2.2.2 i).symm.subset hx
      have hy' : y a ∈ (J'.scalar i).core.realDomain := ((Stage.Solution.scalar_ready J').2.2.2 i).symm.subset hy
      rw [(J.actual i hx').2,(J'.actual i hy').2,rootEq]
      exact same.1 i
    · rw [scalar_scale_eq J 0 hx,scalar_scale_eq J' 0 hy]
      change (Y 0).scale (J.input (y a)) = (Z 0).scale (J'.input (y a))
      rw [rootEq]
      exact same.2
  exact ⟨fun W => (all W).mono fun _ h adm => (h adm).1,
    fun W => (all W).mono fun _ h adm => (h adm).2⟩

#print axioms solve_common_along

end StageHistory
end Hilbert16.CleanRoom
