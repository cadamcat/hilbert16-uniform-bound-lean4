import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AnchoredOverlap
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphSeedLater
/-! # Old equation comparison at an actual seed root -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {equation : ComplexTubeEquation (n + k) q} {y : ComplexSpace (n + k)}
  {sign : Bool} {band : Fin m} {oldMark : Tag}

/-- On the common solved input, each old equation has the same local germ at the
tube's and the seed's respective old marks. Source: `04-calculus.tex:223–241,
663–694,839–869,927–939`. -/
def OldEquationsAgreeAt (P : OrdinaryImplicitProblem Tag F n q b u)
    (sign : Bool) (band : Fin m) (tube seed : Tag) (x : ComplexSpace ((n + q) + k)) : Prop :=
  ∀ i, ∀ (r : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) tube x)
    (s : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) seed x),
    ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value r.representative =ᶠ[𝓝 x]
      ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value s.representative

/-- Use the actual old mark read by the prepared tube at the seed root.
The old trial comparison at that mark pays the equation-germ part of seed admission.
Source: `04-calculus.tex:223–241,839–855,889–939`. -/
theorem seedTubeOldGerms_of_old_equations
    (read : TubeSheetChart (system := S) sign band equation oldMark)
    (tested : TestedSheet P sign band y) (inside : (y, tested.graph y) ∈ equation.tube)
    (primitive : S.context.primitiveLift tested.lift = S.context.primitiveLift oldMark)
    (coherent : OldEquationsAgreeAt P sign band (read.1 y (tested.graph y) inside).choose tested.lift
      (ordinaryGraphInput y (tested.graph y))) :
    SeedTubeOldGerms S equation oldMark tested := by
  let chosen := read.1 y (tested.graph y) inside
  obtain ⟨same, _, reads⟩ := chosen.choose_spec
  refine ⟨chosen.choose, same, primitive.trans same.symm, fun i => ?_⟩
  obtain ⟨r, germ⟩ := reads i
  let s : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) tested.lift
      (ordinaryGraphInput y (tested.graph y)) :=
    ⟨tested.equationRepresentative i, tested.equation_room y _ (tested.graph_room y tested.contains) i,
      tested.equation_lift i⟩
  exact ⟨r, germ, coherent i r s⟩

section Trials

variable {W W' : PacketRequest m (n + q) k (Fin.append b u)} {ι ι' : Type}
  {A : ControlledPacketTests F (Fin.append b u) W ι}
  {A' : ControlledPacketTests F (Fin.append b u) W' ι'}

/-- Reads of every old equation on one prepared trial family. Each member keeps its
selected datum's working request and reads the common tests at that request.
Source: `04-calculus.tex:46–77,223–241,839–869`. -/
structure PreparedEquationTrials (D : ∀ i, PacketData (P.equation i))
    (A : ControlledPacketTests F (Fin.append b u) W ι) where
  request : Fin q → PacketRequest m (n + q) k (Fin.append b u)
  fits : ∀ e, ((D e).plan (request e)).working.Refines W
  order : ∀ e, ((D e).plan (request e)).working.taylorOrder = W.taylorOrder
  evaluation : ∀ e i, PacketEvaluation (P.equation e) ((A.weaken (fits e) (order e)).test i)
  covers : ∀ e, (A.weaken (fits e) (order e)).Covers ((D e).plan (request e)).comparisons

/-- The two prepared old trial families supply one finite threshold each for all
equation germs at their common anchored input. The datums stay fixed throughout.
Source: `04-calculus.tex:46–77,223–241,663–694,839–869,927–939`. -/
theorem oldEquationsAgreeAt_of_anchored_trials {D : ∀ i, PacketData (P.equation i)}
    (left : PreparedEquationTrials D A) (right : PreparedEquationTrials D A') :
    ∃ (H H' : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' sign band z (tube seed : Tag) (x : ComplexSpace ((n + q) + k)),
        (A.test i).input z = x → (A'.test i').input z = x →
        H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
        (∀ e,
          let T := (A.weaken (left.fits e) (left.order e)).test i
          let T' := (A'.weaken (right.fits e) (right.order e)).test i'
          let E := left.evaluation e i
          let E' := right.evaluation e i'
          (D e).coherenceOrder ≤ ((D e).plan (left.request e)).working.jetOrder ∧
          (D e).coherenceOrder ≤ ((D e).plan (right.request e)).working.jetOrder ∧
          ((z.re : ℂ) ∈ T.ordinary.domain) ∧ ((z.re : ℂ) ∈ T'.ordinary.domain) ∧
          TestsJetEquivalent (D e).coherenceOrder T T' z ∧
          ((P.equation e).primitiveLift (E.lift sign band) =
            (P.equation e).primitiveLift ((P.equation e).realLift (packetRealSourcePath T z.re))) ∧
          ((P.equation e).primitiveLift (E'.lift sign band) =
            (P.equation e).primitiveLift ((P.equation e).realLift (packetRealSourcePath T' z.re))) ∧
          z ∈ E.domain sign ⟨band.castSucc, 0⟩ ∧ z ∈ E'.domain sign ⟨band.castSucc, 0⟩ ∧
          E.lift sign band = tube ∧ E'.lift sign band = seed) →
        OldEquationsAgreeAt P sign band tube seed x := by
  choose limits limits' comparisons using fun e : Fin q =>
    zeroPrefix_germ_on_anchored_overlap (D e) (left.request e) (right.request e) _ _
      (left.evaluation e) (right.evaluation e) (left.covers e) (right.covers e)
  let merge (L : Fin q → RateThreshold m) : RateThreshold m :=
    ⟨(List.ofFn fun e => (L e).comparisons).flatten⟩
  have contains (L : Fin q → RateThreshold m) e v (mem : v ∈ (L e).comparisons) :
      v ∈ (merge L).comparisons :=
    List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨e, rfl⟩, mem⟩
  refine ⟨merge limits, merge limits', ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨_, list, member⟩ := List.mem_flatten.mp hv
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp list
    exact (comparisons e).1 v member
  · intro v hv
    obtain ⟨_, list, member⟩ := List.mem_flatten.mp hv
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp list
    exact (comparisons e).2.1 v member
  · intro i i' sign band z tube seed x input input' ready ready' trial e r s
    obtain ⟨order, order', real, real', jets, anchor, anchor', inside, inside', mark, mark'⟩ := trial e
    let T := (A.weaken (left.fits e) (left.order e)).test i
    let T' := (A'.weaken (right.fits e) (right.order e)).test i'
    have xLeft : T.input z = x := input
    have xRight : T'.input z = x := input'
    let r' : RepresentativeAt ((P.equation e).raw sign ⟨band.castSucc, 0⟩)
        ((left.evaluation e i).lift sign band) (T.input z) :=
      ⟨r.representative, xLeft.symm ▸ r.contains, r.same_lift.trans mark.symm⟩
    let s' : RepresentativeAt ((P.equation e).raw sign ⟨band.castSucc, 0⟩)
        ((right.evaluation e i').lift sign band) (T'.input z) :=
      ⟨s.representative, xRight.symm ▸ s.contains, s.same_lift.trans mark'.symm⟩
    have read : ((P.equation e).raw sign ⟨band.castSucc, 0⟩).value r.representative
        =ᶠ[𝓝 (T.input z)] ((P.equation e).raw sign ⟨band.castSucc, 0⟩).value s.representative :=
      (comparisons e).2.2 i i' sign band z order order' real real' jets anchor anchor' inside inside'
        (fun v hv => ready v (contains limits e v hv))
        (fun v hv => ready' v (contains limits' e v hv)) r' s'
    rw [xLeft] at read
    exact read

end Trials

#print axioms OldEquationsAgreeAt
#print axioms seedTubeOldGerms_of_old_equations
#print axioms oldEquationsAgreeAt_of_anchored_trials

end Hilbert16.CleanRoom
