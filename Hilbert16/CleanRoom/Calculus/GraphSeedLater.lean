import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphSeedTube
/-! # The old equation germs of an admitted seed in a comparison tube -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q N : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {graph : LiftedImplicitGraph S room branch} {equation : ComplexTubeEquation (n + k) q}
  {trial : ComplexTubeTrial equation N} {y : ComplexSpace (n + k)}
  {sign : Bool} {band : Fin m} {tag : graph.Lift}

/-- At the actual seed root, the tube reads the same old equation germs as the
tested sheet. The tube and seed keep the same old primitive determination.
Source: `04-calculus.tex:95–109,223–241,839–855,889–939`. -/
def SeedTubeOldGerms (S : RealSquarePacketSystem P) (equation : ComplexTubeEquation (n + k) q)
    (oldMark : Tag) (seed : TestedSheet P sign band y) : Prop :=
  ∃ tubeMark : Tag, S.context.primitiveLift tubeMark = S.context.primitiveLift oldMark ∧
    S.context.primitiveLift seed.lift = S.context.primitiveLift tubeMark ∧
    ∀ i, ∃ r : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) tubeMark
        (ordinaryGraphInput y (seed.graph y)),
      ((fun w => equation.equation w i) =ᶠ[𝓝 (y, seed.graph y)] fun w =>
        ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value r.representative (ordinaryGraphInput w.1 w.2)) ∧
      (((P.equation i).raw sign ⟨band.castSucc, 0⟩).value r.representative
        =ᶠ[𝓝 (ordinaryGraphInput y (seed.graph y))]
        ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value (seed.equationRepresentative i))

/-- The selected tube must contain the admitted seed and read its old equation germs.
These conditions concern the given tube, determined before fitting a seed response.
Source: `04-calculus.tex:223–241,825–855,905–939`. -/
def SeedTubeAdmission (equation : ComplexTubeEquation (n + k) q) (oldMark : Tag)
    (seed : VectorRepresentativeAt (graph.atDepth sign band.castSucc) tag y) : Prop :=
  (y, seed.value) ∈ equation.tube ∧
    ∃ tested : TestedSheet P sign band y,
      S.context.primitiveLift tested.lift = S.context.primitiveLift (graph.erase tag) ∧
      tested.graph =ᶠ[𝓝 y] (graph.atDepth sign band.castSucc).value seed.representative ∧
      SeedTubeOldGerms S equation oldMark tested

private theorem continuous_ordinaryGraphInput :
    Continuous (fun w : ComplexSpace (n + k) × ComplexSpace q => ordinaryGraphInput w.1 w.2) := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left j =>
      have coord : Continuous (fun w : ComplexSpace (n + k) × ComplexSpace q => w.1 (Fin.castAdd k j)) :=
        (continuous_apply (Fin.castAdd k j)).comp continuous_fst
      simpa only [ordinaryGraphInput, Fin.append_left] using coord
    | right j =>
      have coord : Continuous (fun w : ComplexSpace (n + k) × ComplexSpace q => w.2 j) :=
        (continuous_apply j).comp continuous_snd
      simpa only [ordinaryGraphInput, Fin.append_left, Fin.append_right] using coord
  | right j =>
    have coord : Continuous (fun w : ComplexSpace (n + k) × ComplexSpace q => w.1 (Fin.natAdd n j)) :=
      (continuous_apply (Fin.natAdd n j)).comp continuous_fst
    simpa only [ordinaryGraphInput, Fin.append_right] using coord

/-- Old ambient germ agreement gives the equation on the local seed graph. Contraction
uniqueness then identifies the seed with the served graph throughout a neighborhood.
Source: `04-calculus.tex:839–855,905–939`. -/
theorem seed_germ_of_tube_admission (root : ComplexTubeRoot trial) (source : y ∈ equation.sourceDomain)
    {oldMark : Tag} (seed : VectorRepresentativeAt (graph.atDepth sign band.castSucc) tag y)
    (admission : SeedTubeAdmission equation oldMark seed) :
    (graph.atDepth sign band.castSucc).value seed.representative =ᶠ[𝓝 y] root.value := by
  obtain ⟨inside, tested, _, seedGerm, _, _, _, reads⟩ := admission
  have continuous : ContinuousAt tested.graph y :=
    (tested.graph_smooth.continuousOn y tested.contains).continuousAt
      (tested.domain_open.mem_nhds tested.contains)
  have pair : ContinuousAt (fun x => (x, tested.graph x)) y := continuousAt_id.prodMk continuous
  have curve : ContinuousAt (fun x => ordinaryGraphInput x (tested.graph x)) y :=
    continuous_ordinaryGraphInput.continuousAt.comp pair
  have testedInside : (y, tested.graph y) ∈ equation.tube := by
    rw [seedGerm.eq_of_nhds]
    exact inside
  refine seedGerm.symm.trans (seed_germ_of_same_tube root source continuous testedInside ?_)
  have coordinate (i : Fin q) : ∀ᶠ x in 𝓝 y, equation.equation (x, tested.graph x) i = 0 := by
    obtain ⟨r, tubeGerm, oldGerm⟩ := reads i
    filter_upwards [tubeGerm.comp_tendsto pair, oldGerm.comp_tendsto curve,
      tested.domain_open.mem_nhds tested.contains] with x tube old valid
    exact tube.trans (old.trans (tested.exact_equation x valid i))
  exact (Filter.eventually_all.mpr coordinate).mono fun _ eq => funext eq

#print axioms SeedTubeOldGerms
#print axioms SeedTubeAdmission
#print axioms seed_germ_of_tube_admission

end Hilbert16.CleanRoom
