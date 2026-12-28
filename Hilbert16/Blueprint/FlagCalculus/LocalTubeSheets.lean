import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Local sheets of a glued old equation

The old convex tube may cross several raw representative domains. Near an
actual root, finitely many representative neighborhoods suffice for the
intrinsic local sheet and all its independent derivatives.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {sign : Bool} {band : Fin m} {E : ComplexTubeEquation (n + k) q}

/-- The glued equation retains the original discarded-input invariance.
The first-band source is contained in its genuine holomorphic room.
These conditions are on the old equation before a new root is selected.
Source: 04-calculus.tex:908–925,998–1004. -/
structure LocalTubeChart (P : OrdinaryImplicitProblem Tag F n q b root)
    (sign : Bool) (band : Fin m) (E : ComplexTubeEquation (n + k) q)
    extends LocallyLiftedTubeEquations P sign band E where
  first_domain : band.val = 0 → E.sourceDomain ⊆ E.firstDomain
  retained_room : ∀ y z, y ∈ E.sourceDomain → z ∈ E.sourceDomain →
    (∀ i : Fin n, y (Fin.castAdd k i) = z (Fin.castAdd k i)) →
    (∀ i : Fin k, band ≤ F.freeNode i → y (Fin.natAdd n i) = z (Fin.natAdd n i)) →
    ∀ x, (y, x) ∈ E.tube → (z, x) ∈ E.tube ∧ E.equation (z, x) = E.equation (y, x)

/-- A chosen actual representative agrees with the glued equation wherever
both are defined, by the common retained tag and raw overlap.
Source: 04-calculus.tex:825–855,908–925. -/
theorem LocallyLiftedTubeEquations.representative_value
    (L : LocallyLiftedTubeEquations P sign band E) (i : Fin q)
    (r : ((P.equation i).raw sign ⟨band.castSucc, 0⟩).Representative)
    (hlift : ((P.equation i).raw sign ⟨band.castSucc, 0⟩).tag r = L.lift)
    {y : ComplexSpace (n + k)} {x : ComplexSpace q}
    (hroom : (y, x) ∈ E.tube)
    (hr : ordinaryGraphInput y x ∈ ((P.equation i).raw sign ⟨band.castSucc, 0⟩).domain r) :
    E.equation (y, x) i =
      ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value r (ordinaryGraphInput y x) := by
  obtain ⟨s, hs⟩ := L.represented y x hroom i
  exact hs.trans (((P.equation i).raw sign ⟨band.castSucc, 0⟩).overlap _ _
    (s.same_lift.trans hlift.symm) ⟨s.contains, hr⟩)

/-- The actual numerical root supplies the shared local sheet even when
the broad tube requires several raw representatives. Only the local sheet
uses a finite common representative neighborhood; convex-tube uniqueness
continues to use the entire original glued equation.
Source: 04-calculus.tex:908–939,998–1004. -/
theorem local_complex_tube_tested_sheet {N : ℕ} {T : ComplexTubeTrial E N}
    (B : ComplexTubeRoot T) (L : LocalTubeChart P sign band E)
    {point : ComplexSpace (n + k)} (hp : point ∈ E.sourceDomain) :
    ∃ S : TestedSheet P sign band point,
      S.lift = L.lift ∧ S.graph = B.value ∧ S.domain ⊆ E.sourceDomain := by
  classical
  choose r hr using fun i => L.represented point (B.value point) (B.room point hp) i
  let ambient : Set (ComplexSpace (n + k) × ComplexSpace q) :=
    {w | w ∈ E.tube ∧ ∀ i, ordinaryGraphInput w.1 w.2 ∈
      ((P.equation i).raw sign ⟨band.castSucc, 0⟩).domain (r i).representative}
  have hc : Continuous (fun w : ComplexSpace (n + k) × ComplexSpace q =>
      ordinaryGraphInput w.1 w.2) := by
    unfold ordinaryGraphInput
    fun_prop
  have ho : IsOpen ambient := by
    have h := E.tube_open.inter (isOpen_iInter_of_finite fun i =>
      (((P.equation i).raw sign ⟨band.castSucc, 0⟩).domain_open (r i).representative).preimage hc)
    have heq : ambient = E.tube ∩ ⋂ i,
        (fun w : ComplexSpace (n + k) × ComplexSpace q => ordinaryGraphInput w.1 w.2) ⁻¹'
          ((P.equation i).raw sign ⟨band.castSucc, 0⟩).domain (r i).representative := by
      ext w
      simp [ambient]
    rw [heq]
    exact h
  have hpoint : (point, B.value point) ∈ ambient :=
    ⟨B.room point hp, fun i => (r i).contains⟩
  have hbc := B.smooth.continuousOn.continuousAt (E.source_open.mem_nhds hp)
  have hevent : ∀ᶠ y in 𝓝 point, y ∈ E.sourceDomain ∧ (y, B.value y) ∈ ambient := by
    filter_upwards [E.source_open.mem_nhds hp,
      (continuousAt_id.prodMk hbc).eventually (ho.mem_nhds hpoint)] with y hy hroom
    exact ⟨hy, hroom⟩
  obtain ⟨U, hU, hUopen, hUp⟩ := mem_nhds_iff.mp hevent
  have hsource : U ⊆ E.sourceDomain := fun y hy => (hU hy).1
  have hgraph : ∀ y ∈ U, (y, B.value y) ∈ ambient := fun y hy => (hU hy).2
  have hactual : ∀ y x, (y, x) ∈ ambient → ∀ i,
      E.equation (y, x) i =
        ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value (r i).representative
          (ordinaryGraphInput y x) := by
    intro y x hx i
    exact L.toLocallyLiftedTubeEquations.representative_value i (r i).representative
      (r i).same_lift hx.1 (hx.2 i)
  refine ⟨{
    lift := L.lift
    domain := U
    domain_open := hUopen
    contains := hUp
    graph := B.value
    graph_smooth := B.smooth.mono hsource
    root_holomorphic := fun h => B.holomorphic.mono (hsource.trans (L.first_domain h))
    equationRepresentative := fun i => (r i).representative
    equation_lift := fun i => (r i).same_lift
    ambient := ambient
    ambient_open := ho
    graph_room := hgraph
    equation_room := fun _ _ hx => hx.2
    exact_equation := ?_
    graph_regular := ?_
    unique := ?_
    retained_independence := ?_
  }, rfl, rfl, hsource⟩
  · intro y hy i
    rw [← hactual y (B.value y) (hgraph y hy) i, B.equation y (hsource hy)]
    rfl
  · intro y hy
    have hder : fderiv ℝ (fun x => fun i =>
        ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value (r i).representative
          (ordinaryGraphInput y x)) (B.value y) =
        fderiv ℝ (fun x => E.equation (y, x)) (B.value y) := by
      apply Filter.EventuallyEq.fderiv_eq
      have hopen : IsOpen {x : ComplexSpace q | (y, x) ∈ ambient} :=
        ho.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hopen.mem_nhds (hgraph y hy)] with x hx
      funext i
      exact (hactual y x hx i).symm
    rw [hder, B.actual_jacobian y (hsource hy)]
    exact (B.jacobian y).bijective
  · intro y x hy hx hz
    apply B.unique y (hsource hy) x hx.1
    funext i
    rw [hactual y x hx i]
    exact hz i
  · intro y z hy hz hord hfree
    obtain ⟨hroom, heq⟩ := L.retained_room y z (hsource hy) (hsource hz) hord hfree
      (B.value y) (B.room y (hsource hy))
    apply B.unique z (hsource hz) (B.value y) hroom
    rw [heq, B.equation y (hsource hy)]

#print axioms LocallyLiftedTubeEquations.representative_value
#print axioms local_complex_tube_tested_sheet

end Hilbert16.Blueprint
