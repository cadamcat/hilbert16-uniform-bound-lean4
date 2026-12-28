import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.FreshStageRegularity
import Hilbert16.CleanRoom.Tools.RestrictionFreeSolve
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # An actual regular solve on a fresh corresponding field list -/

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

/-- The same limiting ordinary square and its invertible derivative
certify the regularity of the fresh equations. -/
theorem regular_on_common_regime (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (common : Stage.CommonAlong Y Z) (W : PacketRegimeWitness (Y 0).core)
    {s : ℕ → ℕ} (hs : StrictMono s) (points : B'.point = W.point ∘ s)
    (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx) : Stage.Regular Z idx := by
  obtain ⟨L,an,coeff,zero,regular⟩ := reg
  exact ⟨L,an,fun i sign => (coeff i sign).trans
    (H.common_along_zero_coeff H' common W hs points (idx i) sign),zero,regular⟩

set_option maxHeartbeats 6000000 in
/-- Apply the actual graph calculation to the fresh regular equations.
The selected independent outputs are exactly the erasures of the
prescribed selected graph inputs. -/
theorem solve_on_common_regime (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (calculus : Packages.FormulaPacketClosure source)
    (common : Stage.CommonAlong Y Z) (W : PacketRegimeWitness (Y 0).core)
    {s : ℕ → ℕ} (hs : StrictMono s) (points : B'.point = W.point ∘ s)
    (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx) :
    ∃ (reg' : Stage.Regular Z idx) (ok' : (Stage.solveWithRaws Z B' idx H'.ready reg').isSome)
      (v : ℕ → ℕ) (hv : StrictMono v),
      RegimeAt (((Stage.solveWithRaws Z B' idx H'.ready reg').get ok').scalar 0).core
        (fun a => eraseGraphState (B'.point (v a))) := by
  let reg' := H.regular_on_common_regime H' common W hs points idx reg
  obtain ⟨_,ok',v,hv,along⟩ := calculus.2.1 H' idx reg'
  exact ⟨reg',ok',v,hv,along⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the common admitted inputs the new regular root is the old
one whenever it lies in the old uniqueness ball. The actual system
and its branch receipts identify the full graph input. -/
theorem common_graph_input_eq (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx) (reg' : Stage.Regular Z idx)
    (J : Stage.Solution Y idx H.ready reg) (J' : Stage.Solution Z idx H'.ready reg')
    (y : Space (N+K)) (inside : y ∈ J.1.problem.sourceDomain)
    (inside' : y ∈ (J'.scalar 0).core.realDomain)
    (small : J'.2.1.value y ∈ closedBall J.1.problem.root J.1.problem.radius)
    (agrees : ∀ i, (Y i).value (J'.input y) = (Z i).value (J'.input y)) : J.input y = J'.input y := by
  have eq : J.1.problem.equation (Fin.append y (J'.2.1.value y)) = 0 := by
    rw [J.1.actual_equation]
    funext i
    rw [(Stage.system Y idx H.ready reg).equation_append]
    have closed : J'.2.1.value y ∈ closedBall u J.1.problem.radius := by simpa only [J.1.root_eq] using small
    have domain : realOrdinaryGraphInput y (J'.2.1.value y) ∈ (Y 0).core.realDomain :=
      J.1.context_room _ inside _ closed
    rw [Stage.equation_value Y idx H.ready reg i _ domain]
    change (Y (idx i)).value (J'.input y) = 0
    exact (agrees _).trans (J'.equations_zero inside' i)
  have root := J.2.1.unique y inside _ small eq
  change realOrdinaryGraphInput y (J.2.1.value y) = realOrdinaryGraphInput y (J'.2.1.value y)
  rw [root]

#print axioms regular_on_common_regime
#print axioms solve_on_common_regime
#print axioms common_graph_input_eq

end StageHistory
end Hilbert16.CleanRoom
