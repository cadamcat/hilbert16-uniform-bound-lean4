import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! Relative tests of an already expanded primitive expression.
The original root test has its own selected presentation; an
expanded primitive has the occurrence tree of its computed test.
Source: `04-calculus.tex:1107–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The outstanding library requirement is the relative primitive
comparison after an earlier expansion. It refers to the actual
computed test, not to an independently chosen presentation. -/
def ExpandedPrimitiveNearLibrary (source : RootCertificate P A) : Prop :=
  ∀ (pos : P.Positive) (S : FlagSaturation (packetOrdinaryFlag P.core A))
    (free : Fin k ↪o Fin S.freeCount)
    (eligible : FloorPlan.eligible S free) (ok : (Refinement.retest source S free).isSome),
    let D := (StageHistory.start (Origin.expanded (source := source) pos S free eligible ok)).endpoint
    ∀ (W : FlagSaturation (packetOrdinaryFlag D.field.core D.anchors))
      (g : Fin D.k ↪o Fin W.freeCount), FloorPlan.eligible W g → RelativePrimitiveNearTest D W g

/-- An implicit step adds its own position to the chronology. -/
private theorem implicit_path_ne_nil {M K : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
    {Tag : Type} {N d q : ℕ} {c : Space N} {u : Space q}
    {Y : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c u)} {B : PacketRegimeWitness (Y 0).core}
    (H : StageChain source free Y B) (idx : Fin q → Fin (d + 1)) (ready : Stage.Ready Y)
    (reg : Stage.Regular Y idx) (ok : (Stage.solveWithRaws Y B idx ready reg).isSome) (s : ℕ → ℕ)
    (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    (StageChain.implicit H idx ready reg ok s strict along).path ≠ [] := by
  intro empty
  simp only [StageChain.path] at empty
  simp [Position.append] at empty

/-- At the original root the eligible relative test is already
supplied. All other empty histories start from an expanded origin. -/
theorem relativePrimitiveNearLibrary_of_expanded (recorded : RecordedRetests source)
    (expanded : ExpandedPrimitiveNearLibrary source) :
    RelativePrimitiveNearLibrary source := by
  intro D Q g empty allowed
  rcases D with ⟨Tag,M,K,N,d,G,c,Y,B,⟨oldFree,H⟩⟩
  cases H with
  | start O same =>
    subst oldFree
    cases O with
    | initial pos record => exact FloorPlan.relativeNear_eligible_atRoot pos record recorded Q g allowed
    | expanded pos S free eligible ok => exact expanded pos S free eligible ok Q g allowed
  | absorb H ready f adm ok pos can =>
    change Position.append H.endpoint H.path (.absorb f) id
      (fun a => a + (Stage.store_tail _ _ f ok ready can).choose) = [] at empty
    simp [Position.append] at empty
  | move H M ok points =>
    change Position.append H.endpoint H.path M.instruction (M.input K) id = [] at empty
    simp [Position.append] at empty
  | implicit H idx ready reg ok s strict along =>
    exact (implicit_path_ne_nil H idx ready reg ok s strict along empty).elim
  | adjust H offset small fixed ok =>
    change Position.append H.endpoint H.path .adjust id id = [] at empty
    simp [Position.append] at empty
  | narrow H U W cut points =>
    change Position.append H.endpoint H.path (.narrow U W) id id = [] at empty
    simp [Position.append] at empty
  | subsequence H s strict =>
    change Position.append H.endpoint H.path .select id s = [] at empty
    simp [Position.append] at empty

/-- The selected relative primitive tests with one fixed ordinary
neighborhood suffice for every permitted active floor insertion. -/
theorem InductionCases.insertFloor_of_expandedNearLibrary (recorded : RecordedRetests source)
    (expanded : ExpandedPrimitiveNearLibrary source) : InductionCases.InsertFloor source :=
  InductionCases.insertFloor_of_relativeNearLibrary (relativePrimitiveNearLibrary_of_expanded recorded expanded)

#print axioms relativePrimitiveNearLibrary_of_expanded
#print axioms InductionCases.insertFloor_of_expandedNearLibrary

end Hilbert16.CleanRoom
