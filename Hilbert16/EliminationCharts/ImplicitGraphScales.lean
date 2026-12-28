import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Actual current scales on an implicit graph

The first graph germ agrees with the original real implicit root at the
selected determination. Graph-pulled logarithms therefore recover the old
current scales at the actual reconstructed input.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Complexifying the real graph input preserves its exact slot order. -/
theorem ordinaryGraphInput_ofReal {n k q : ℕ} (y : Space (n + k)) (x : Space q) :
    ordinaryGraphInput (fun j => (y j : ℂ)) (fun j => (x j : ℂ)) =
      fun j => (realOrdinaryGraphInput y x j : ℂ) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [ordinaryGraphInput, realOrdinaryGraphInput, packetOrdinaryInput]
  · simp [ordinaryGraphInput, realOrdinaryGraphInput, packetFreeInput]

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem}

/-- Every first-band graph representative at the actual real lift has
the value of the original real implicit branch.
Source: `04-calculus.tex:663–694,998–1004`. -/
theorem implicit_first_graph_value (G : LiftedImplicitGraph S R B) (sign : Bool)
    (band : Fin m) (hband : band = S.context.firstBand)
    {y : Space (n + k)} (hy : y ∈ G.realDomain)
    (r : VectorRepresentativeAt (G.atDepth sign band.castSucc) (G.realLift y)
      (fun j => (y j : ℂ))) : r.value = fun j => (B.value y j : ℂ) := by
  have I := G.firstToCentral sign
  rw [← hband] at I
  obtain ⟨s, hrs, _⟩ := I.sample r
  obtain ⟨c, hc⟩ := G.real_central y hy.1 hy.2
  have hsc : s.value = c.value := G.central.overlap s.representative c.representative
    (s.same_lift.trans c.same_lift.symm) ⟨s.contains, c.contains⟩
  exact hrs.trans (hsc.trans hc)

/-- A pulled scalar sample has the original value at the actual real
graph input whenever both selected determinations are retained. -/
theorem implicit_first_pullback_value (G : LiftedImplicitGraph S R B) (sign : Bool)
    (band : Fin m) (hband : band = S.context.firstBand)
    {y : Space (n + k)} (hy : y ∈ G.realDomain)
    (f : LiftedFunction Tag ((n + q) + k)) {lift : G.Lift} {oldLift : Tag}
    (hlift : lift = G.realLift y) (hold : G.erase lift = oldLift)
    (r : RepresentativeAt ((G.atDepth sign band.castSucc).pullback G.erase f) lift
      (fun j => (y j : ℂ)))
    (s : RepresentativeAt f oldLift (fun j => (realOrdinaryGraphInput y (B.value y) j : ℂ))) :
    r.value = s.value := by
  let g : VectorRepresentativeAt (G.atDepth sign band.castSucc) (G.realLift y)
      (fun j => (y j : ℂ)) :=
    ⟨r.representative.graph, r.contains.1, r.same_lift.trans hlift⟩
  have hvalue := implicit_first_graph_value G sign band hband hy g
  have hinput : (G.atDepth sign band.castSucc).graphInput r.representative.graph
      (fun j => (y j : ℂ)) = fun j => (realOrdinaryGraphInput y (B.value y) j : ℂ) := by
    change ordinaryGraphInput (fun j => (y j : ℂ)) g.value = _
    rw [hvalue, ordinaryGraphInput_ofReal]
  have hdomain := r.contains.2
  change (G.atDepth sign band.castSucc).graphInput r.representative.graph
    (fun j => (y j : ℂ)) ∈ f.domain r.representative.scalar at hdomain
  rw [hinput] at hdomain
  have htag : f.tag r.representative.scalar = f.tag s.representative :=
    r.representative.same_lift.trans
      (((congrArg G.erase r.same_lift).trans hold).trans s.same_lift.symm)
  change f.value r.representative.scalar
    ((G.atDepth sign band.castSucc).graphInput r.representative.graph (fun j => (y j : ℂ))) = _
  rw [hinput]
  exact f.overlap _ _ htag ⟨hdomain, s.contains⟩

variable {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
  {L : OldImplicitTailLibrary S tails basis} {G : LiftedImplicitGraph S R B}
  {A : ImplicitTailAtlases L G}

/-- The full graph context retains the actual old logarithm value, at
the original reconstructed real input and selected primitive lift.
Source: `04-calculus.tex:141–158,998–1004,1068–1073`. -/
theorem implicit_context_realLogarithm_value (C : ImplicitGraphPacketAtlases A)
    {y : Space (n + k)} (hy : y ∈ C.context.realDomain) (i : Fin m) :
    (C.context.realLogarithm y hy i).value =
      (S.context.realLogarithm (realOrdinaryGraphInput y (B.value y))
        (R.context_room y (G.source_room y (C.real_subset hy).1 (C.real_subset hy).2)
          (B.value y) (R.root_room B (G.source_room y (C.real_subset hy).1 (C.real_subset hy).2))) i).value := by
  have hG := C.real_subset hy
  have hsource := G.source_room y hG.1 hG.2
  have hroom := R.context_room y hsource (B.value y) (R.root_room B hsource)
  let r := C.context.realLogarithm y hy i
  obtain ⟨W, t, _hW, hyW, _hsourceW, htargetW, htag, heq⟩ :=
    (C.logarithm_to true C.context.firstBand i).represented r.representative
      (fun j => (y j : ℂ)) r.contains
  let tAt : RepresentativeAt
      ((G.atDepth true C.context.firstBand.castSucc).pullback G.erase
        (S.context.logarithm true C.context.firstBand i)) (C.context.realLift y)
      (fun j => (y j : ℂ)) :=
    ⟨t, htargetW hyW, htag.trans r.same_lift⟩
  obtain ⟨s, hs⟩ : ∃ s : RepresentativeAt (S.context.logarithm true C.context.firstBand i)
      (S.context.realLift (realOrdinaryGraphInput y (B.value y)))
      (fun j => (realOrdinaryGraphInput y (B.value y) j : ℂ)),
      s.value = (S.context.realLogarithm _ hroom i).value := by
    rw [C.firstBand]
    exact ⟨S.context.realLogarithm _ hroom i, rfl⟩
  have hlift : C.context.realLift y = G.realLift y := congrFun C.lift y
  have hold : G.erase (C.context.realLift y) =
      S.context.realLift (realOrdinaryGraphInput y (B.value y)) :=
    (congrArg G.erase hlift).trans (G.real_lift y hG.1 hG.2)
  exact (heq hyW).trans ((implicit_first_pullback_value G true C.context.firstBand C.firstBand
    hG _ hlift hold tAt s).trans hs)

/-- Equal selected logarithm atlases and lifts identify actual real scales
on a common domain, even when their scalar expression packets differ. -/
theorem realScaleFunction_eq_of_shared_logarithms {Tag' : Type} {m' n' k' : ℕ}
    {F' : FlagSignature m' k'} {b' : Space n'} (C D : PacketCore Tag' F' n' b')
    (hlog : D.logarithm = C.logarithm) (hband : D.firstBand = C.firstBand)
    (hlift : D.realLift = C.realLift) {y : Space (n' + k')}
    (hC : y ∈ C.realDomain) (hD : y ∈ D.realDomain) :
    D.realScaleFunction y = C.realScaleFunction y := by
  funext i
  rw [D.realScale_identity y hD i, C.realScale_identity y hC i]
  obtain ⟨s, hs⟩ : ∃ s : RepresentativeAt (C.logarithm true C.firstBand i) (C.realLift y)
      (fun j => (y j : ℂ)), s.value = (D.realLogarithm y hD i).value := by
    rw [← hlog, ← hband, ← hlift]
    exact ⟨D.realLogarithm y hD i, rfl⟩
  have heq : s.value = (C.realLogarithm y hC i).value :=
    (C.logarithm true C.firstBand i).overlap s.representative
      (C.realLogarithm y hC i).representative
      (s.same_lift.trans (C.realLogarithm y hC i).same_lift.symm)
      ⟨s.contains, (C.realLogarithm y hC i).contains⟩
  rw [← hs, heq]

/-- Each actual solved-coordinate packet retains every old current scale
at the actual full graph input.
Source: `04-calculus.tex:141–158,998–1004,1068–1073`. -/
theorem implicit_realField_scale {C : ImplicitGraphPacketAtlases A}
    (D : ImplicitGraphPacketData C) (j : Fin q) {y : Space (n + k)}
    (hy : y ∈ (D.realField j).core.realDomain) (i : Fin m) :
    (D.realField j).scale y i = S.context.realScaleFunction (realOrdinaryGraphInput y (B.value y)) i := by
  classical
  change y ∈ (C.coordinate j).realDomain at hy
  have hc : y ∈ C.context.realDomain := by rwa [C.coordinate_domain j] at hy
  have hG := C.real_subset hc
  have hsource := G.source_room y hG.1 hG.2
  have hroom := R.context_room y hsource (B.value y) (R.root_room B hsource)
  have hsc := realScaleFunction_eq_of_shared_logarithms C.context (C.coordinate j)
    (C.coordinate_logarithm j) (C.coordinate_firstBand j) (C.coordinate_lift j) hc hy
  change (if hx : y ∈ (C.coordinate j).realDomain then
    Real.exp ((C.coordinate j).realLogarithm y hx i).value.re else 1) = _
  rw [dite_eq_left hy, ← (C.coordinate j).realScale_identity y hy i, hsc,
    C.context.realScale_identity y hc i, implicit_context_realLogarithm_value C hc i]
  exact (S.context.realScale_identity _ hroom i).symm

end Hilbert16.EliminationCharts

#print axioms Hilbert16.EliminationCharts.ordinaryGraphInput_ofReal
#print axioms Hilbert16.EliminationCharts.implicit_first_graph_value
#print axioms Hilbert16.EliminationCharts.implicit_first_pullback_value
#print axioms Hilbert16.EliminationCharts.implicit_context_realLogarithm_value
#print axioms Hilbert16.EliminationCharts.realScaleFunction_eq_of_shared_logarithms
#print axioms Hilbert16.EliminationCharts.implicit_realField_scale
