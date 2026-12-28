import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.RegularFirstBandRealGerm
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The exact first-band sheet through an admitted real root -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)

/-- At an admitted real point the exact complex first-band root gives a
tested sheet of each sign on an open room with fixed old representatives.
Its regularity and uniqueness hold on the same old equation room.
Source: `04-calculus.tex:93–109,233–241,905–925`. -/
theorem firstBandRealTestedSheet (sign : Bool) {y : Space (n + k)} (source : y ∈ R.problem.sourceDomain) :
    ∃ sheet : TestedSheet P sign S.context.firstBand (complexifyLinear (n + k) y),
      sheet.lift = S.context.realLift (realOrdinaryGraphInput y (B.value y)) ∧
      sheet.graph (complexifyLinear (n + k) y) = complexifyLinear q (B.value y) ∧
      ∀ᶠ t in 𝓝 y, sheet.graph (complexifyLinear (n + k) t) = complexifyLinear q (B.value t) := by
  classical
  let cy := complexifyLinear (n + k) y
  let cx := complexifyLinear q (B.value y)
  let band := S.context.firstBand
  let mark := S.context.realLift (realOrdinaryGraphInput y (B.value y))
  let K := originalComparisonEquation P sign band mark
  let raw := fun i : Fin q => (P.equation i).raw sign ⟨band.castSucc, 0⟩
  let place := fun w : ComplexSpace (n + k) × ComplexSpace q => ordinaryGraphInput w.1 w.2
  have placeContinuous : Continuous place := (ordinaryGraphEquiv n k q).continuous
  obtain ⟨c, analytic, center, zero, unique, real, reps, regular⟩ :=
    regularFirstBandRealRootGerm R B sign source
  have atCenter (i : Fin q) : Nonempty (RepresentativeAt (raw i) mark (place (cy, cx))) := by
    have h := reps.self_of_nhds i
    rw [center] at h
    exact h
  let rep (i : Fin q) := (atCenter i).some
  have nearRep (i : Fin q) : ∀ᶠ w in 𝓝 (cy, cx), place w ∈ (raw i).domain (rep i).representative :=
    placeContinuous.continuousAt.eventually (((raw i).domain_open _).mem_nhds (rep i).contains)
  have near : ∀ᶠ w in 𝓝 (cy, cx),
      (∀ i, place w ∈ (raw i).domain (rep i).representative) ∧
      (K w = 0 ↔ c w.1 = w.2) ∧ Function.Bijective (fderiv ℝ (fun x => K (w.1, x)) w.2) :=
    (eventually_all.mpr nearRep).and (unique.and regular)
  obtain ⟨ambient, ambientPaid, ambientOpen, ambientCenter⟩ := _root_.mem_nhds_iff.mp near
  let graphPoint := fun t => (t, c t)
  have graphContinuous : ContinuousAt graphPoint cy := continuousAt_id.prodMk analytic.continuousAt
  have atRoot : graphPoint cy ∈ ambient := by
    change (cy, c cy) ∈ ambient
    rw [center]
    exact ambientCenter
  have graphNear := graphContinuous.eventually (ambientOpen.mem_nhds atRoot)
  have domainNear : ∀ᶠ z in 𝓝 cy, graphPoint z ∈ ambient ∧ K (z, c z) = 0 ∧ AnalyticAt ℂ c z :=
    graphNear.and (zero.and analytic.eventually_analyticAt)
  obtain ⟨domain, paid, domainOpen, contains⟩ := _root_.mem_nhds_iff.mp domainNear
  have read (w : ComplexSpace (n + k) × ComplexSpace q) (hw : w ∈ ambient) (i : Fin q) :
      K w i = (raw i).value (rep i).representative (place w) :=
    originalComparisonEquation_value i ⟨(rep i).representative, (ambientPaid hw).1 i, (rep i).same_lift⟩
  refine ⟨{
    lift := mark
    domain := domain
    domain_open := domainOpen
    contains := contains
    graph := c
    graph_smooth := fun z hz => (((paid hz).2.2.restrictScalars (𝕜 := ℝ)).contDiffAt).contDiffWithinAt
    root_holomorphic := fun _ _ hz => (paid hz).2.2
    equationRepresentative := fun i => (rep i).representative
    equation_lift := fun i => (rep i).same_lift
    ambient := ambient
    ambient_open := ambientOpen
    graph_room := fun _ hz => (paid hz).1
    equation_room := fun _ _ hw i => (ambientPaid hw).1 i
    exact_equation := ?_
    graph_regular := ?_
    unique := ?_
    retained_independence := ?_
  }, rfl, center, real⟩
  · intro z hz i
    change (raw i).value (rep i).representative (place (graphPoint z)) = 0
    rw [← read _ (paid hz).1 i]
    exact congrFun (paid hz).2.1 i
  · intro z hz
    have gluing : (fun x => fun i => (raw i).value (rep i).representative (place (z, x))) =ᶠ[𝓝 (c z)]
        (fun x => K (z, x)) := by
      have slice : IsOpen {x | (z, x) ∈ ambient} := ambientOpen.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [slice.mem_nhds (paid hz).1] with x hx
      exact funext fun i => (read (z, x) hx i).symm
    change Function.Bijective (fderiv ℝ _ (c z))
    rw [gluing.fderiv_eq]
    exact (ambientPaid (paid hz).1).2.2
  · intro z x _ hx exactZero
    have Kzero : K (z, x) = 0 := funext fun i => (read (z, x) hx i).trans (exactZero i)
    exact ((ambientPaid hx).2.1.mp Kzero).symm
  · intro v w _ _ ordinary free
    have same : v = w := by
      funext i
      refine Fin.addCases ordinary (fun l => free l ?_) i
      change S.context.firstBand.val ≤ (F.freeNode l).val
      rw [S.context.firstBand_zero]
      exact Nat.zero_le _
    exact congrArg c same

#print axioms firstBandRealTestedSheet

end Hilbert16.CleanRoom
