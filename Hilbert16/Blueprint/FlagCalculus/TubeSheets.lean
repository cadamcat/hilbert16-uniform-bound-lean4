import Mathlib.Analysis.Calculus.FDeriv.Congr
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.SameGerm
import Hilbert16.Blueprint.FlagCalculus.TrialResiduals
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Independent comparison-tube roots as tested local sheets

An actual lifted equation certificate identifies each numerical equation
with its raw packet representative. Retained-coordinate invariance on the
chosen room then supplies the intrinsic sheet's independence field.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {root : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b root} {sign : Bool} {band : Fin m}

/-- The numerical equation is the actual selected lifted equation in
independent coordinates. Its local room is constant in discarded inputs;
these identities contain no assumption about a yet-constructed root.
Source: 04-calculus.tex:847–855,908–925,998–1004. -/
structure LiftedTubeEquations (P : OrdinaryImplicitProblem Tag F n q b root)
    (sign : Bool) (band : Fin m) (E : ComplexTubeEquation (n + k) q) where
  lift : Tag
  representative : ∀ i,
    ((P.equation i).raw sign ⟨band.castSucc, 0⟩).Representative
  common_lift : ∀ i,
    ((P.equation i).raw sign ⟨band.castSucc, 0⟩).tag (representative i) = lift
  equation_room : ∀ y x, (y, x) ∈ E.tube → ∀ i,
    ordinaryGraphInput y x ∈
      ((P.equation i).raw sign ⟨band.castSucc, 0⟩).domain (representative i)
  actual_equation : ∀ y x, (y, x) ∈ E.tube → ∀ i,
    E.equation (y, x) i =
      ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value (representative i)
        (ordinaryGraphInput y x)
  first_domain : band.val = 0 → E.sourceDomain ⊆ E.firstDomain
  retained_room : ∀ y z, y ∈ E.sourceDomain → z ∈ E.sourceDomain →
    (∀ i : Fin n, y (Fin.castAdd k i) = z (Fin.castAdd k i)) →
    (∀ i : Fin k, band ≤ F.freeNode i → y (Fin.natAdd n i) = z (Fin.natAdd n i)) →
    ∀ x, (y, x) ∈ E.tube → (z, x) ∈ E.tube ∧ E.equation (z, x) = E.equation (y, x)

/-- The actual equation identity holds on a full neighborhood of the
unknown input, so its real Jacobian is exactly the raw Jacobian. -/
theorem LiftedTubeEquations.derivative_eq {E : ComplexTubeEquation (n + k) q}
    (L : LiftedTubeEquations P sign band E) {y : ComplexSpace (n + k)} {x : ComplexSpace q}
    (hroom : (y, x) ∈ E.tube) :
    fderiv ℝ (fun v => fun i =>
      ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value (L.representative i)
        (ordinaryGraphInput y v)) x = fderiv ℝ (fun v => E.equation (y, v)) x := by
  have hopen : IsOpen {v : ComplexSpace q | (y, v) ∈ E.tube} :=
    E.tube_open.preimage (continuous_const.prodMk continuous_id)
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hopen.mem_nhds hroom] with v hv
  funext i
  exact (L.actual_equation y v hv i).symm

/-- Construct the shared actual TestedSheet without another package.
All equation, regularity, uniqueness and holomorphy fields are consequences
of the numerical root and the actual lifted-equation certificate.
Source: 04-calculus.tex:908–925,998–1004. -/
def complexTubeTestedSheet {N : ℕ} {E : ComplexTubeEquation (n + k) q}
    {T : ComplexTubeTrial E N} (B : ComplexTubeRoot T)
    (L : LiftedTubeEquations P sign band E) {y : ComplexSpace (n + k)}
    (hy : y ∈ E.sourceDomain) : TestedSheet P sign band y where
  lift := L.lift
  domain := E.sourceDomain
  domain_open := E.source_open
  contains := hy
  graph := B.value
  graph_smooth := B.smooth
  root_holomorphic := fun h => B.holomorphic.mono (L.first_domain h)
  equationRepresentative := L.representative
  equation_lift := L.common_lift
  ambient := E.tube
  ambient_open := E.tube_open
  graph_room := B.room
  equation_room := L.equation_room
  exact_equation := by
    intro z hz i
    rw [← L.actual_equation z (B.value z) (B.room z hz) i, B.equation z hz]
    rfl
  graph_regular := by
    intro z hz
    rw [L.derivative_eq (B.room z hz), B.actual_jacobian z hz]
    exact (B.jacobian z).bijective
  unique := by
    intro z x hz hx hzero
    apply B.unique z hz x hx
    funext i
    rw [L.actual_equation z x hx i]
    exact hzero i
  retained_independence := by
    intro z w hz hw hord hfree
    obtain ⟨hroom, heq⟩ := L.retained_room z w hz hw hord hfree (B.value z) (B.room z hz)
    apply B.unique w hw (B.value z) hroom
    rw [heq, B.equation z hz]

/-- Arbitrarily increased working orders yield the same intrinsic tested
sheet on a common old tube, with exactly the same selected primitive lift.
Source: 04-calculus.tex:927–939. -/
theorem complex_tube_tested_sheets_same_germ {N M : ℕ} {E : ComplexTubeEquation (n + k) q}
    {T : ComplexTubeTrial E N} {U : ComplexTubeTrial E M}
    (B : ComplexTubeRoot T) (D : ComplexTubeRoot U)
    (L : LiftedTubeEquations P sign band E) {y : ComplexSpace (n + k)}
    (hy : y ∈ E.sourceDomain) :
    (complexTubeTestedSheet B L hy).SameGerm (complexTubeTestedSheet D L hy) := by
  exact ⟨rfl, B.same_germ D hy⟩

/-- For the actual composite real reference, the numerical trial center
is precisely the shared packet test's Taylor center. -/
theorem ComplexTubeTrial.center_on_packet_test {N : ℕ}
    {E : ComplexTubeEquation (n + k) q} (T : ComplexTubeTrial E N)
    (branch : Space (n + k) → Space q) {R : PacketRequest m n k b}
    (U : PacketTest F n b R) (z : ℂ)
    (href : ∀ u, T.reference (U.input z) u = branch (Fin.append (U.ordinary.real_reference u)
      (fun j => (Complex.exp (U.path.freeLog u j)).re)))
    (ha : T.anchor (U.input z) = z.re) (hh : T.height (U.input z) = z.im) :
    T.center (U.input z) = branchTaylor branch U (N - 1) z := by
  funext i
  simp only [ComplexTubeTrial.center, branchTaylor, href, ha, hh]

/-- The constructed sheet has exactly the shared InComparisonTube
accuracy, at the actual packet-test input and actual real-branch jets.
Source: 04-calculus.tex:831–855,900–906,927–939. -/
theorem complex_tube_packet_trial_accuracy {N : ℕ} {E : ComplexTubeEquation (n + k) q}
    {T : ComplexTubeTrial E N} (B : ComplexTubeRoot T)
    (L : LiftedTubeEquations P sign band E) (branch : Space (n + k) → Space q)
    {R : PacketRequest m n k b} (U : PacketTest F n b R) (z : ℂ)
    (hy : U.input z ∈ E.sourceDomain)
    (href : ∀ u, T.reference (U.input z) u = branch (Fin.append (U.ordinary.real_reference u)
      (fun j => (Complex.exp (U.path.freeLog u j)).re)))
    (ha : T.anchor (U.input z) = z.re) (hh : T.height (U.input z) = z.im) :
    InComparisonTube branch U sign band z (complexTubeTestedSheet B L hy) N T.constant := by
  change ‖B.value (U.input z) - branchTaylor branch U (N - 1) z‖ ≤ T.constant * |z.im| ^ N
  rw [← T.center_on_packet_test branch U z href ha hh]
  simpa only [hh] using B.inside (U.input z) hy

#print axioms LiftedTubeEquations.derivative_eq
#print axioms complexTubeTestedSheet
#print axioms complex_tube_tested_sheets_same_germ
#print axioms ComplexTubeTrial.center_on_packet_test
#print axioms complex_tube_packet_trial_accuracy

end Hilbert16.Blueprint
