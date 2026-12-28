import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.AdmittedGraphSamples
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndexStart
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OwningResidualConstruction.OwningResidualConstruction
import Hilbert16.Blueprint.FlagCalculus.OwningRoomsData
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.PacketComplexTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TubeCoherence
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ContinuedReads
import Hilbert16.CleanRoom.Calculus.GraphSampleGerms
import Hilbert16.CleanRoom.Calculus.GraphTailSlot
import Hilbert16.CleanRoom.Calculus.InverseGraph
import Hilbert16.CleanRoom.Calculus.OwningOperandCoverage
import Hilbert16.CleanRoom.Calculus.RequestedMainRaw
import Hilbert16.CleanRoom.Calculus.SelectedOldOperands
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # The differentiated trees of old raws on one selected graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {problem : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem problem}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}
  {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}

/-- Follow the finite raw Taylor rule at each successive prefix. Its
entry is the actual old formula for the next coefficient tail.
Source: `04-calculus.tex:1012–1048,1068–1105`. -/
def implicitTailAtPrefix (library : OldImplicitTailLibrary system tails basis)
    (first : {i : library.Index // library.start i = 0}) :
    ∀ (depth : ℕ) (fits : depth ≤ m), Space depth →
      {i : library.Index // library.start i = ⟨depth, Nat.lt_succ_of_le fits⟩}
  | 0, _, _ => ⟨first.val, first.property⟩
  | a + 1, fits, α => by
    let band : Fin m := ⟨a, fits⟩
    let lower := implicitTailAtPrefix library first a (Nat.le_of_succ_le fits) (α ∘ Fin.castSucc)
    have start : library.start lower.val = band.castSucc := lower.property
    exact ⟨library.childIndex lower.val band start (α (Fin.last a)),
      library.childIndex_start lower.val band start (α (Fin.last a))⟩

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {d size : ℕ} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : StageHistory origin Y B}
  {indices : Fin q → Fin (d + 1)} {reg : Stage.Regular Y indices}

/-- Each basis entry is the exact old operand chosen by the formula
list. The old primitive observations come from that very operand.
Source: `04-calculus.tex:95–109,1068–1105`. -/
def RawBasisMatches (old : SelectedOldOperands H size)
    (basis : OldImplicitTailBasis (Stage.system Y indices H.ready reg))
    (entry : Fin size → basis.Index) : Prop :=
  (∀ i, HEq (basis.atlas (entry i)) (old.field i).core.toPacketAtlas.asLaterTail) ∧
  (∀ i, basis.PrimitiveLift (entry i) = (old.field i).core.PrimitiveLift) ∧
  ∀ i lift, HEq (basis.primitiveLift (entry i) lift) ((old.field i).core.primitiveLift lift)

/-- The selected old tail supplies every independent jet of its
composition with the actual graph on this determination.
Source: `04-calculus.tex:1012–1048,1068–1105`. -/
theorem RawGermOnGraph.jets {Lift : Type} {levels : LiftedVectorFunction Lift (n + k) q}
    {erase : Lift → Tag} {f : LiftedFunction Tag ((n + q) + k)}
    {g : LiftedFunction Lift (n + k)} {lift : Lift} {y : ComplexSpace (n + k)}
    {rep : VectorRepresentativeAt levels lift y} {result : RepresentativeAt g lift y}
    (h : RawGermOnGraph erase f g rep result) :
    ∃ raw : RepresentativeAt f (erase lift) (ordinaryGraphInput y rep.value),
      ∀ word, complexIndependentJet word (g.value result.representative) y =
        complexIndependentJet word
          (fun y' => f.value raw.representative
            (ordinaryGraphInput y' (levels.value rep.representative y'))) y := by
  obtain ⟨raw, germ⟩ := h
  exact ⟨raw, fun word => (complexIndependentJet_eventuallyEq germ word).self_of_nhds⟩

/-- On the selected graph each requested old operand has its original
coefficient tails. The new atlas reads them on its paid forward bands
and owning sides, at the exact graph inputs of the retained tests.
For each output path, read the sample in the interval of its own evaluation.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,95–109`, `04-calculus.tex:971–1105`. -/
def RawPullbackOnGraph (H : StageHistory origin Y B)
    (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular Y indices)
    {room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg)}
    {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch)
    (old : SelectedOldOperands H size) : Prop :=
  ∃ (comparisons : SheetComparisonTubeConstruction (Stage.problem Y indices H.ready reg) branch.value)
    (trials : PacketComplexTrialConstruction (Stage.system Y indices H.ready reg) room branch comparisons)
    (owning : FiniteOwningRoomConstruction (Stage.system Y indices H.ready reg) room branch comparisons trials)
    (_residuals : OwningResidualConstruction owning)
    (tails : AmbientCoefficientTails (Stage.system Y indices H.ready reg))
    (basis : OldImplicitTailBasis (Stage.system Y indices H.ready reg))
    (entry : Fin size → basis.Index)
    (starts : ∀ i, basis.start (entry i) = 0)
    (library : OldImplicitTailLibrary (Stage.system Y indices H.ready reg) tails basis)
    (atlas : ImplicitTailAtlases library graph)
    (packet : ImplicitGraphPacketAtlases atlas)
    (Z : Fin size → PacketCore graph.Lift F n b),
    OwningPairsCarryOperands graph owning library (fun i depth α =>
      let first : {j : library.Index // library.start j = 0} :=
        ⟨library.basisIndex (entry i), (library.basis_start _).trans (starts i)⟩
      implicitTailAtPrefix library first depth.val (Nat.le_of_lt_succ depth.isLt) α) ∧
    RawBasisMatches (indices := indices) (reg := reg) old basis entry ∧
    ComplexDatumLaw packet.context ∧ (∀ j, ComplexDatumLaw (packet.coordinate j)) ∧
    ∀ i, ∃ law : ComplexDatumLaw (Z i),
      Stage.graphSlot packet (old.field i) (Z i) ∧
      ∀ (depth : Fin (m + 1)) (α : Space depth.val) sign,
        let label : PacketLabel m := ⟨depth, α⟩
        let first : {j : library.Index // library.start j = 0} :=
          ⟨library.basisIndex (entry i), (library.basis_start _).trans (starts i)⟩
        let tail := (implicitTailAtPrefix library first depth.val (Nat.le_of_lt_succ depth.isLt) α).val
        let f := (library.atlas tail).raw sign ⟨library.start tail, 0⟩
        let g := (Z i).raw sign label
        (∀ lift y (sample : AdmittedImplicitGraphSample graph sign depth lift y)
          (result : RepresentativeAt g lift y),
          RawGermOnGraph graph.erase f g sample.representative result) ∧
        ∀ (path : SelectedPacketPath law) z,
          RequestedMainRawAt (path.state.family.test ()) sign label z →
          (path.state.family.test ()).InWindow (path.state.evaluation ()).coverageThreshold z.re →
          let lift := ((path.state.evaluation ()).raw sign label).lift
          let y := (path.state.family.test ()).input z
          ∃ (rep : VectorRepresentativeAt (graph.atDepth sign depth) lift y)
            (result : RepresentativeAt g lift y),
            RawGermOnGraph graph.erase f g rep result

/-- Choose one inverse graph with its forward and terminal owning
rooms before any finite request of old expressions is made.
Source: `04-calculus.tex:210–241,905–939,971–1105`. -/
def PulledBackRawsOnGraphRound3 (H : StageHistory origin Y B)
    (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular Y indices) : Prop :=
  ∃ (room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg))
    (branch : RealOrdinaryBranch room.problem)
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch),
    FixedComparisonGraph (H := H) graph ∧ Stage.OwningCoverage graph ∧
    ∀ (size : ℕ) (old : SelectedOldOperands H size), RawPullbackOnGraph H indices reg graph old

#print axioms implicitTailAtPrefix
#print axioms RawGermOnGraph.jets
#print axioms RawPullbackOnGraph
#print axioms PulledBackRawsOnGraphRound3

end Hilbert16.CleanRoom
