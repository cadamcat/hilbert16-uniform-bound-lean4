import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.LocalPaidTrial
import Hilbert16.CleanRoom.Calculus.LocalTrialFromResidual
import Hilbert16.ImplicitRoots.ComplexTubeRoots
/-! # The contracted sheet at an actual comparison point -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}
  {W : PacketRequest m n k b}

/-- A tube chart with one retained old tag is a sheet chart of that tag: on the open tube the
pointwise reading with a fixed tag gives the germ of every old band raw.
Source: `04-calculus.tex:825–855,908–925`. -/
theorem LocalTubeChart.tubeSheetChart {sign : Bool} {band : Fin m}
    {E : ComplexTubeEquation (n + k) q} (chart : LocalTubeChart P sign band E) :
    TubeSheetChart (system := system) sign band E chart.lift := by
  refine ⟨fun y x inside => ⟨chart.lift, rfl, fun _ => rfl, fun i => ?_⟩,
    chart.first_domain, chart.retained_room⟩
  obtain ⟨r, _⟩ := chart.represented y x inside i
  refine ⟨r, ?_⟩
  have placement : Continuous
      (fun w : ComplexSpace (n + k) × ComplexSpace q => ordinaryGraphInput w.1 w.2) := by
    change Continuous (ordinaryGraphEquiv n k q)
    exact (ordinaryGraphEquiv n k q).continuous
  have near : ∀ᶠ w in 𝓝 (y, x), ordinaryGraphInput w.1 w.2 ∈
      ((P.equation i).raw sign ⟨band.castSucc, 0⟩).domain r.representative :=
    placement.continuousAt.eventually
      ((((P.equation i).raw sign ⟨band.castSucc, 0⟩).domain_open _).mem_nhds r.contains)
  filter_upwards [E.tube_open.mem_nhds inside, near] with w inTube onRaw
  exact chart.toLocallyLiftedTubeEquations.representative_value i r.representative r.same_lift
    inTube onRaw

/-- A strict residual bound on the actual higher-order center constructs the tested sheet
and its comparison certificate. The small independent neighborhood keeps the old equation,
determination, whole broad fiber and limiting Jacobian. Source: `04-calculus.tex:825–939`. -/
theorem tubeRootAt_of_broadTrial (test : PacketTest F n b W) (sign : Bool) (band : Fin m) (z : ℂ)
    {E : ComplexTubeEquation (n + k) q} (old : LocalTubeChart P sign band E)
    (source : test.input z ∈ E.sourceDomain)
    {N broad : ℕ} (order : 0 < N) (nonreal : z.im ≠ 0)
    (smooth : ContDiffAt ℝ N (fun t => branch.value (packetRealSourcePath test t)) z.re)
    (J : ComplexSpace q ≃L[ℂ] ComplexSpace q)
    (jacobian : E.linearization = J.restrictScalars ℝ)
    (realJacobian : ∀ v : Space q, J (fun j => (v j : ℂ)) = fun j => (room.problem.linearization v j : ℂ))
    {broadRadius C radius slope : ℝ} (radiusPos : 0 < radius) (slopePos : 0 < slope)
    (radiusBound : radius ≤ C) (slopeBound : slope ≤ C)
    (radiusFits : 2 * ‖E.linearization.symm.toContinuousLinearMap‖ * slope ≤ radius)
    (broadRoom : ∀ x, ‖x - branchTaylor branch.value test (broad - 1) z‖ ≤
      broadRadius * |z.im| ^ broad → (test.input z, x) ∈ E.tube)
    (nested : ‖branchTaylor branch.value test (N - 1) z - branchTaylor branch.value test (broad - 1) z‖ +
      radius * |z.im| ^ N ≤ broadRadius * |z.im| ^ broad)
    (residual : ‖E.equation (test.input z, branchTaylor branch.value test (N - 1) z)‖ <
      slope * |z.im| ^ N) :
    ∃ sheet : TestedSheet P sign band (test.input z), sheet.lift = old.lift ∧
      TubeRootAt branch test sign band z old.lift N broad broadRadius C sheet.graph := by
  let center := branchTaylor branch.value test (N - 1) z
  let low := branchTaylor branch.value test (broad - 1) z
  have payment (x : ComplexSpace q) (hx : x ∈ closedBall center (radius * |z.im| ^ N)) :
      (test.input z, x) ∈ E.tube := by
    apply broadRoom
    have near : ‖x - center‖ ≤ radius * |z.im| ^ N := by
      simpa only [mem_closedBall, dist_eq_norm] using hx
    have triangle : ‖x - low‖ ≤ ‖x - center‖ + ‖center - low‖ := by
      simpa only [dist_eq_norm] using dist_triangle x center low
    change ‖x - low‖ ≤ broadRadius * |z.im| ^ broad
    exact triangle.trans ((add_le_add near le_rfl).trans (by simpa only [add_comm, center, low] using nested))
  obtain ⟨L, trial, paid, point, narrow, sameEq, sameTube, linear, first,
      reference_eq, anchor_eq, height_eq, size, loss⟩ :=
    localTrial_from_residual E source order (fun t => branch.value (packetRealSourcePath test t))
      z.re z.im smooth nonreal radiusPos slopePos radiusFits payment residual
  have localSource : test.input z ∈ L.sourceDomain := point ▸ L.source_contains
  let chart : LocalTubeChart P sign band L := {
    toLocallyLiftedTubeEquations := {
      lift := old.lift
      represented := by
        intro y x inside l
        rw [sameEq]
        exact old.represented y x (sameTube ▸ inside) l }
    first_domain := by
      intro atFirst y hy
      rw [first]
      exact ⟨old.first_domain atFirst (narrow hy), hy⟩
    retained_room := by
      intro y y' hy hy' ordinary free x hx
      rw [sameTube] at hx
      rw [sameTube, sameEq]
      exact old.retained_room y y' (narrow hy) (narrow hy') ordinary free x hx }
  obtain ⟨root⟩ := Packages.complex_comparison_tube_roots_proof L trial paid
  obtain ⟨sheet, marked, read, _⟩ := local_complex_tube_tested_sheet root chart localSource
  exact ⟨sheet, marked, L, J, trial, paid, root, LocalTubeChart.tubeSheetChart chart, localSource,
    fun x hx => sameTube.symm ▸ broadRoom x hx, linear.trans jacobian, realJacobian,
    congrFun reference_eq _, congrFun anchor_eq _, congrFun height_eq _, size.symm ▸ radiusBound,
    loss.symm ▸ slopeBound, Eventually.of_forall (congrFun read.symm)⟩

#print axioms LocalTubeChart.tubeSheetChart
#print axioms tubeRootAt_of_broadTrial

end Hilbert16.CleanRoom
