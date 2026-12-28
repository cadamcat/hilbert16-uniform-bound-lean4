import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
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
import Hilbert16.CleanRoom.Calculus.TubeTrialAt
import Hilbert16.ImplicitRoots.ComplexTubeRoots
/-! # The contracted sheet of a branch function

The contracted sheet at a comparison point and its certificate read the real branch only as a function along the test,
and the real linearization only through the limiting Jacobian. So they exist for any branch function with that Taylor
data and any real linearization of the limiting Jacobian, in particular for the real branch of a core square beyond
the room of the system. For the branch of a room of the system the certificate is the comparison certificate.
Source: `04-calculus.tex:816–817,825–939,943–947`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {W : PacketRequest m n k b}

variable (system) in
/-- The certificate of a contracted root at one target, for a branch function and a real linearization. The tube
equation reads the old band equations at the old mark itself.
Source: `04-calculus.tex:816–817,825–913,943–947`. -/
def TubeRootWith (branch : Space (n + k) → Space q) (linearization : Space q ≃L[ℝ] Space q)
    (test : PacketTest F n b W) (sign : Bool) (band : Fin m) (z : ℂ) (oldMark : Tag) (N broadOrder : ℕ)
    (broadRadius C : ℝ) (value : ComplexSpace (n + k) → ComplexSpace q) : Prop :=
  ∃ (equation : ComplexTubeEquation (n + k) q)
    (jacobian : ComplexSpace q ≃L[ℂ] ComplexSpace q) (trial : ComplexTubeTrial equation N)
    (residual : ComplexTrialResidualBound trial) (root : ComplexTubeRoot trial),
    TubeSheetChart (system := system) sign band equation oldMark ∧
    test.input z ∈ equation.sourceDomain ∧
    (∀ x, ‖x - branchTaylor branch test (broadOrder - 1) z‖ ≤
      broadRadius * |z.im| ^ broadOrder → (test.input z, x) ∈ equation.tube) ∧
    equation.linearization = jacobian.restrictScalars ℝ ∧
    (∀ v : Space q, jacobian (fun j => (v j : ℂ)) = fun j => (linearization v j : ℂ)) ∧
    trial.reference (test.input z) = (fun t => branch (packetRealSourcePath test t)) ∧
    trial.anchor (test.input z) = z.re ∧ trial.height (test.input z) = z.im ∧
    trial.constant ≤ C ∧ residual.constant ≤ C ∧
    root.value =ᶠ[𝓝 (test.input z)] value ∧
    (∃ chart : LocalTubeChart P sign band equation, chart.lift = oldMark) ∧
    ∀ x, ‖x - branchTaylor branch test (N - 1) z‖ ≤ |z.im| ^ broadOrder → (test.input z, x) ∈ equation.tube

/-- For the branch of a room of the system the certificate gives the comparison certificate. -/
theorem tubeRootAt_of_with {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}
    {test : PacketTest F n b W} {sign : Bool} {band : Fin m} {z : ℂ} {oldMark : Tag} {N broadOrder : ℕ}
    {broadRadius C : ℝ} {value : ComplexSpace (n + k) → ComplexSpace q}
    (h : TubeRootWith system branch.value room.problem.linearization test sign band z oldMark N broadOrder broadRadius C
      value) : TubeRootAt branch test sign band z oldMark N broadOrder broadRadius C value := by
  obtain ⟨E, jacobian, trial, residual, root, chart, source, ball_, linear, real, reference, anchor, height, radius,
    small, germ, -, -⟩ := h
  exact ⟨E, jacobian, trial, residual, root, chart, source, ball_, linear, real, reference, anchor, height, radius,
    small, germ⟩

/-- The contracted root lies near the working Taylor centre. Source: `04-calculus.tex:857–906`. -/
theorem TubeRootWith.close {branch : Space (n + k) → Space q} {linearization : Space q ≃L[ℝ] Space q}
    {test : PacketTest F n b W} {sign : Bool} {band : Fin m} {z : ℂ} {mark : Tag} {N broad : ℕ} {broadRadius C : ℝ}
    {value : ComplexSpace (n + k) → ComplexSpace q}
    (h : TubeRootWith system branch linearization test sign band z mark N broad broadRadius C value) :
    ‖value (test.input z) - branchTaylor branch test (N - 1) z‖ ≤ C * |z.im| ^ N := by
  obtain ⟨E, _, trial, _, root, _, source, _, _, _, reference, anchor, height, radius, _, germ, -, -⟩ := h
  have inside := root.inside _ source
  have centre : trial.center (test.input z) = branchTaylor branch test (N - 1) z := by
    funext l
    simp only [ComplexTubeTrial.center, reference, anchor, height]
    rfl
  rw [centre, height, germ.eq_of_nhds] at inside
  exact inside.trans (mul_le_mul_of_nonneg_right radius (by positivity))

/-- A strict residual bound on the higher-order center of a branch function constructs the tested sheet
and its comparison certificate. The small independent neighborhood keeps the old equation,
determination, whole broad fiber and limiting Jacobian. Source: `04-calculus.tex:825–939`. -/
theorem tubeRootWith_of_broadTrial (branch : Space (n + k) → Space q)
    (linearization : Space q ≃L[ℝ] Space q) (test : PacketTest F n b W) (sign : Bool) (band : Fin m) (z : ℂ)
    {E : ComplexTubeEquation (n + k) q} (old : LocalTubeChart P sign band E)
    (source : test.input z ∈ E.sourceDomain)
    {N broad : ℕ} (order : 0 < N) (nonreal : z.im ≠ 0)
    (smooth : ContDiffAt ℝ N (fun t => branch (packetRealSourcePath test t)) z.re)
    (J : ComplexSpace q ≃L[ℂ] ComplexSpace q)
    (jacobian : E.linearization = J.restrictScalars ℝ)
    (realJacobian : ∀ v : Space q, J (fun j => (v j : ℂ)) = fun j => (linearization v j : ℂ))
    {broadRadius C radius slope : ℝ} (radiusPos : 0 < radius) (slopePos : 0 < slope)
    (radiusBound : radius ≤ C) (slopeBound : slope ≤ C)
    (radiusFits : 2 * ‖E.linearization.symm.toContinuousLinearMap‖ * slope ≤ radius)
    (broadRoom : ∀ x, ‖x - branchTaylor branch test (broad - 1) z‖ ≤
      broadRadius * |z.im| ^ broad → (test.input z, x) ∈ E.tube)
    (wide : ‖branchTaylor branch test (N - 1) z - branchTaylor branch test (broad - 1) z‖ + |z.im| ^ broad ≤
      broadRadius * |z.im| ^ broad)
    (nested : ‖branchTaylor branch test (N - 1) z - branchTaylor branch test (broad - 1) z‖ +
      radius * |z.im| ^ N ≤ broadRadius * |z.im| ^ broad)
    (residual : ‖E.equation (test.input z, branchTaylor branch test (N - 1) z)‖ <
      slope * |z.im| ^ N) :
    ∃ sheet : TestedSheet P sign band (test.input z), sheet.lift = old.lift ∧
      TubeRootWith system branch linearization test sign band z old.lift N broad broadRadius C sheet.graph := by
  let center := branchTaylor branch test (N - 1) z
  let low := branchTaylor branch test (broad - 1) z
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
    localTrial_from_residual E source order (fun t => branch (packetRealSourcePath test t))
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
    loss.symm ▸ slopeBound, Eventually.of_forall (congrFun read.symm), ⟨chart, rfl⟩, fun x hx => sameTube.symm ▸ broadRoom x (by
      have triangle : ‖x - low‖ ≤ ‖x - center‖ + ‖center - low‖ := by
        simpa only [dist_eq_norm] using dist_triangle x center low
      exact triangle.trans ((add_le_add hx le_rfl).trans (by simpa only [add_comm, center, low] using wide)))⟩

#print axioms tubeRootAt_of_with
#print axioms TubeRootWith.close
#print axioms tubeRootWith_of_broadTrial

end Hilbert16.CleanRoom
