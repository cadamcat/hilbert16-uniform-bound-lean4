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
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
/-! # Agreement of a seed sheet with a contracted comparison root -/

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

/-- A local sheet in the open comparison tube gives the contracted root germ if it solves
the same old equation there. Source: `04-calculus.tex:905–939`. -/
theorem seed_germ_of_same_tube (root : ComplexTubeRoot trial) (source : y ∈ equation.sourceDomain)
    {value : ComplexSpace (n + k) → ComplexSpace q} (continuous : ContinuousAt value y)
    (inside : (y, value y) ∈ equation.tube)
    (zeros : ∀ᶠ x in 𝓝 y, equation.equation (x, value x) = 0) :
    value =ᶠ[𝓝 y] root.value := by
  have graphContinuous : ContinuousAt (fun x => (x, value x)) y := continuousAt_id.prodMk continuous
  filter_upwards [equation.source_open.mem_nhds source,
    graphContinuous.eventually (equation.tube_open.mem_nhds inside), zeros] with x hx room zero
  exact root.unique x hx _ room zero

/-- In the first band the tested sheet reads precisely the old erased tag. A seed sheet
at that same old determination in the comparison tube therefore has the contracted germ.
Source: `04-calculus.tex:95–109,839–855,905–939`. -/
theorem seed_firstBand_germ_of_same_tube (root : ComplexTubeRoot trial)
    (source : y ∈ equation.sourceDomain) (sign : Bool) {oldMark : Tag} {lift : graph.Lift}
    (read : TubeSheetChart (system := S) sign S.context.firstBand equation oldMark)
    (seed : VectorRepresentativeAt (graph.atDepth sign S.context.firstBand.castSucc) lift y)
    (mark : graph.erase lift = oldMark) (inside : (y, seed.value) ∈ equation.tube) :
    (graph.atDepth sign S.context.firstBand.castSucc).value seed.representative =ᶠ[𝓝 y] root.value := by
  obtain ⟨tested, _, first, germ⟩ :=
    graph.sheet sign S.context.firstBand seed.representative y seed.contains
  have testedMark : tested.lift = oldMark :=
    (first rfl).trans ((congrArg graph.erase seed.same_lift).trans mark)
  have contiguous : ContinuousAt tested.graph y :=
    (tested.graph_smooth.continuousOn y tested.contains).continuousAt
      (tested.domain_open.mem_nhds tested.contains)
  have testedInside : (y, tested.graph y) ∈ equation.tube := by
    rw [germ.eq_of_nhds]
    exact inside
  refine germ.symm.trans (seed_germ_of_same_tube root source contiguous testedInside ?_)
  have graphContinuous : ContinuousAt (fun x => (x, tested.graph x)) y :=
    continuousAt_id.prodMk contiguous
  filter_upwards [tested.domain_open.mem_nhds tested.contains,
    graphContinuous.eventually (equation.tube_open.mem_nhds testedInside)] with x hx tube
  obtain ⟨t, _, firstTag, eq⟩ := read.1 x (tested.graph x) tube
  funext i
  obtain ⟨r, germ⟩ := eq i
  have oldInside := tested.equation_room x (tested.graph x) (tested.graph_room x hx) i
  have same := ((P.equation i).raw sign ⟨S.context.firstBand.castSucc, 0⟩).overlap
    r.representative (tested.equationRepresentative i)
    (r.same_lift.trans ((firstTag rfl).trans (testedMark.symm.trans (tested.equation_lift i).symm)))
    ⟨r.contains, oldInside⟩
  exact germ.eq_of_nhds.trans (same.trans (tested.exact_equation x hx i))

#print axioms seed_germ_of_same_tube
#print axioms seed_firstBand_germ_of_same_tube

end Hilbert16.CleanRoom
