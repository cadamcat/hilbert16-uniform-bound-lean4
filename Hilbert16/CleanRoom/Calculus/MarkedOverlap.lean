import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
/-! # Overlaps of servings whose marks agree

Two graph representatives with one lift at one input have one germ there, by the overlap
property of the lifted sheet. So the overlap clause of two servings reduces to the marking:
when jet-equivalent members at a common ready band target carry the same lift, they have
the same old determination and the same local sheet.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}

/-- Jet-equivalent tests have the same complex input at the common point.
Source: `04-calculus.tex:223–231,927–939`. -/
theorem TestsJetEquivalent.input_eq {R R' : PacketRequest m n k b} {r : ℕ}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} {z : ℂ}
    (jets : TestsJetEquivalent r T U z) : T.input z = U.input z := by
  simp only [PacketTest.input, jets.1, jets.2.1]

/-- Two representatives of a lifted sheet with one lift at one input have the same germ there.
Source: `04-calculus.tex:218–221,915–921`. -/
theorem LiftedVectorFunction.germ_eq_of_lift {Lift : Type} {d p : ℕ}
    {G : LiftedVectorFunction Lift d p} {lift : Lift} {y : ComplexSpace d}
    (r s : VectorRepresentativeAt G lift y) :
    G.value r.representative =ᶠ[𝓝 y] G.value s.representative := by
  filter_upwards [(G.domain_open _).mem_nhds r.contains, (G.domain_open _).mem_nhds s.contains]
    with w hr hs
  exact G.overlap _ _ (r.same_lift.trans s.same_lift.symm) ⟨hr, hs⟩

/-- The overlap clause of two servings holds as soon as the marking gives jet-equivalent
members at a common ready band target the same lift. The old determination is then common,
and the two representatives belong to one lifted sheet at one input.
Source: `04-calculus.tex:223–231,927–939`. -/
theorem ComparisonOverlap.of_marks_eq (graph : LiftedImplicitGraph system room branch)
    (identify : ℕ) {W W' : PacketRequest m n k b} {ι ι' : Type}
    {A : ControlledPacketTests F b W ι} {A' : ControlledPacketTests F b W' ι'}
    {far far' : RateThreshold m} {marks : ι → Bool → Fin m → graph.Lift}
    {marks' : ι' → Bool → Fin m → graph.Lift}
    (same : ∀ i i' sign (j : Fin m) z, z ∈ usablePacketBand (A.test i) sign j →
      z ∈ usablePacketBand (A'.test i') sign j →
      ChartTarget system.context.freeDomain A far i z →
      ChartTarget system.context.freeDomain A' far' i' z →
      TestsJetEquivalent identify (A.test i) (A'.test i') z → marks i sign j = marks' i' sign j) :
    ComparisonOverlap graph identify A A' far far' marks marks' := by
  intro i i' sign j z hz hz' target target' jets
  have mark := same i i' sign j z hz hz' target target' jets
  refine ⟨congrArg graph.primitiveLift mark, fun rep rep' => ?_⟩
  have input := TestsJetEquivalent.input_eq jets
  have contains : (A.test i).input z ∈ (graph.atDepth sign j.castSucc).domain rep'.representative := by
    rw [input]
    exact rep'.contains
  let moved : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (marks i sign j)
      ((A.test i).input z) := ⟨rep'.representative, contains, rep'.same_lift.trans mark.symm⟩
  exact LiftedVectorFunction.germ_eq_of_lift rep moved

#print axioms TestsJetEquivalent.input_eq
#print axioms LiftedVectorFunction.germ_eq_of_lift
#print axioms ComparisonOverlap.of_marks_eq

end Hilbert16.CleanRoom
