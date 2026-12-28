import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.AdmittedGraphSamples
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Quantitative data target for the fixed implicit graph atlases

Full packet data retain availability, actual real targets, differentiated
transitions, supported sources and safe columns. The finite solved tuple
and real packet fields below use exactly the original real implicit root.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem} {tails : AmbientCoefficientTails S}
  {basis : OldImplicitTailBasis S} {L : OldImplicitTailLibrary S tails basis}
  {G : LiftedImplicitGraph S R B} {A : ImplicitTailAtlases L G}

/-- Quantitative output for the same fixed atlases, including later
selected requests and a common fixed coherence order. This record is
the target of the differentiated source and availability construction.
Source: 04-calculus.tex:101–158,223–241,943–996,1077–1105. -/
structure ImplicitGraphPacketData (C : ImplicitGraphPacketAtlases A) where
  contextData : PacketData C.context
  contextPlanned : PlannedPacketEstimates contextData
  contextPaths : PacketPathSupply C.context contextData
  contextComplex : PacketComplexPathSupply C.context contextData
  coordinateData : ∀ i, PacketData (C.coordinate i)
  coordinatePlanned : ∀ i, PlannedPacketEstimates (coordinateData i)
  coordinatePaths : ∀ i, PacketPathSupply (C.coordinate i) (coordinateData i)
  coordinateComplex : ∀ i, PacketComplexPathSupply (C.coordinate i) (coordinateData i)
  coordinateBackgrounds : ∀ i, BackgroundTailData (C.coordinate i)
  coordinateEvaluationMap : ∀ i, PreparedPacketEvaluationMap C.context (C.coordinate i)
  /-- Differentiated histories of the selected context's background atlases.
  Source: `04-calculus.tex:101–127,141–158,1068–1087`. -/
  contextBackgrounds : BackgroundTailData C.context
  coherence : SheetCoherence P B.value
  order : ℕ
  context_order : contextData.coherenceOrder ≤ order
  coordinate_order : ∀ i, (coordinateData i).coherenceOrder ≤ order
  sheet_order : coherence.order ≤ order

namespace ImplicitGraphPacketData

variable {C : ImplicitGraphPacketAtlases A} (D : ImplicitGraphPacketData C)

/-- The full new solved tuple feeds the existing arithmetic and analytic
packet calculus directly, with the exact common current backgrounds. -/
def tuple : PacketTuple C.context q where
  core := C.coordinate
  data := D.coordinateData
  path_supply := D.coordinatePaths
  backgroundAtlas := C.coordinate_backgroundAtlas
  background := C.coordinate_background
  logarithm := C.coordinate_logarithm
  lift := C.coordinate_lift
  free_domain := C.coordinate_free

/-- Solved coordinates retain simultaneous evaluations from the actual
new context. The constructor supplies these maps on the same selected
source histories. Source: 04-calculus.tex:223–241,1006–1105. -/
def sourceTuple : SourcePacketTuple C.context q where
  toPacketTuple := D.tuple
  evaluationMap := D.coordinateEvaluationMap

/-- Each solved coordinate is the actual original real root as a full
real packet field, rather than only a numerical function on a room. -/
def realField (i : Fin q) : Elimination.RealPacketField G.Lift F n b where
  core := C.coordinate i
  data := D.coordinateData i
  path_supply := D.coordinatePaths i
  value := fun y => B.value y i
  analytic := by
    intro y hy
    rw [C.coordinate_domain i] at hy
    have hG := C.real_subset hy
    exact ((ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ).analyticAt _).comp
      (B.analytic y (G.source_room y hG.1 hG.2))
  actual := by
    intro y hy
    have hc : y ∈ C.context.realDomain := by rwa [C.coordinate_domain i] at hy
    exact ((C.coordinate i).realFunction_identity y hy).trans (C.coordinate_real i y hc)

/-- Reusing the solved tuple retains its actual preselected old formulas. -/
def tuplePlanned (i : Fin q) : PlannedPacketEstimates (D.tuple.data i) :=
  D.coordinatePlanned i

/-- The exact real coordinate field keeps the same finite plan matching
when it is used as an input to a subsequent chart. -/
def realFieldPlanned (i : Fin q) : PlannedPacketEstimates (D.realField i).data :=
  D.coordinatePlanned i

/-- Solved coordinates retain actual complex-point continuation when
they become inputs to a later packet or implicit chart. -/
def tupleComplex (i : Fin q) : PacketComplexPathSupply (D.tuple.core i) (D.tuple.data i) :=
  D.coordinateComplex i

def realFieldComplex (i : Fin q) : PacketComplexPathSupply (D.realField i).core (D.realField i).data :=
  D.coordinateComplex i

/-- Every admitted solved-coordinate representative has all original
independent graph jets, including the terminal ordinary level. -/
theorem admitted_coordinate_jet (i : Fin q) (sign : Bool) (p : Fin (m + 1))
    (lift : G.Lift) (y : ComplexSpace (n + k)) (a : AdmittedImplicitGraphSample G sign p lift y) :
    ∃ rep : RepresentativeAt ((C.coordinate i).raw sign ⟨p, 0⟩) lift y,
      ∀ word, complexIndependentJet word (((C.coordinate i).raw sign ⟨p, 0⟩).value rep.representative) y =
        complexIndependentJet word
          (fun z => (G.atDepth sign p).value a.representative.representative z i) y := by
  obtain ⟨rep, heq⟩ := C.admitted_coordinate i sign p lift y a
  exact ⟨rep, fun word => (complexIndependentJet_eventuallyEq heq word).self_of_nhds⟩

end ImplicitGraphPacketData

#print axioms ImplicitGraphPacketData.tuple
#print axioms ImplicitGraphPacketData.sourceTuple
#print axioms ImplicitGraphPacketData.realField
#print axioms ImplicitGraphPacketData.tuplePlanned
#print axioms ImplicitGraphPacketData.realFieldPlanned
#print axioms ImplicitGraphPacketData.tupleComplex
#print axioms ImplicitGraphPacketData.realFieldComplex
#print axioms ImplicitGraphPacketData.admitted_coordinate_jet

end Hilbert16.Blueprint
