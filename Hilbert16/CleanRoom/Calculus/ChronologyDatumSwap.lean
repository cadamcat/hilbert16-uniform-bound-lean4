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
import Hilbert16.CleanRoom.Calculus.HistoryDatumSwap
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
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The chronological prefix maps under replacement of installed data -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {free : Fin k₀ ↪o Fin k}
  (datum : PacketData P.core) (paths : PacketPathSupply P.core datum)

/-- The projections of an origin depend on its actual retest and
anchors. Source: `04-calculus.tex:1107–1125`, `05-elimination.tex:35–48`. -/
theorem Origin.replaceRootDatum_observations {X : RealPacketField Tag F n b}
    {V : PacketRegimeWitness X.core} (O : Origin origin X V) :
    let next := O.replaceRootDatum origin datum paths
    next.input = O.input ∧ next.oldNode = O.oldNode ∧ next.index = O.index := by
  cases O <;> exact ⟨rfl, rfl, rfl⟩

/-- The calculated input, sampling map and condition that the free
coordinates stay fixed are preserved at every chronological step.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:48–58,254–269`. -/
theorem StageChain.replaceRootDatum_observations (C : StageChain origin free Y B) :
    let next := C.replaceRootDatum origin datum paths
    next.input = C.input ∧ next.placement = C.placement ∧ (next.fixedFree ↔ C.fixedFree) := by
  induction C with
  | start O same =>
    obtain ⟨input, node, clock⟩ := O.replaceRootDatum_observations datum paths
    exact ⟨input, Prod.ext node clock, Iff.rfl⟩
  | absorb _ ready f admissible ok pos can ih =>
    refine ⟨ih.1, ?_, ih.2.2⟩
    exact congrArg (fun p : (Fin m₀ ↪o Fin m) × (ℕ → ℕ) =>
      (p.1, fun a => p.2 (a + (Stage.store_tail _ _ f ok ready can).choose))) ih.2.1
  | move _ move ok points ih =>
    exact ⟨congrArg (fun f => f ∘ move.input k) ih.1, ih.2.1, ih.2.2⟩
  | implicit _ indices ready reg ok seq strict along ih =>
    refine ⟨congrArg (fun f => f ∘ ((Stage.solveWithRaws _ _ indices ready reg).get ok).input) ih.1, ?_, ih.2.2⟩
    exact congrArg (fun p : (Fin m₀ ↪o Fin m) × (ℕ → ℕ) => (p.1, p.2 ∘ seq)) ih.2.1
  | adjust _ offset small fixed ok ih =>
    exact ⟨ih.1, ih.2.1, and_congr_left' ih.2.2⟩
  | narrow _ U W h points ih => exact ih
  | subsequence _ seq strict ih =>
    refine ⟨ih.1, ?_, ih.2.2⟩
    exact congrArg (fun p : (Fin m₀ ↪o Fin m) × (ℕ → ℕ) => (p.1, p.2 ∘ seq)) ih.2.1

/-- An endpoint retains its calculated fields and anchors, with its
history indexed by the rebuilt root certificate.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:48–58`. -/
def Endpoint.replaceRootDatum (E : Endpoint origin) : Endpoint (rootCertificate_replaceInstalledDatum origin datum paths) :=
  (E.history.replaceRootDatum origin datum paths).endpoint

/-- Every old chronological instruction retains its input map and its
actual clock. Source: `05-elimination.tex:48–58,254–269`. -/
def Position.replaceRootDatum {N : ℕ} (p : Position origin N) :
    Position (rootCertificate_replaceInstalledDatum origin datum paths) N :=
  ⟨p.before.replaceRootDatum datum paths, p.instruction, p.input, p.index⟩

private theorem Position.append_replaceRootDatum {N : ℕ} (E : Endpoint origin)
    (positions : List (Position origin (E.n + E.k))) (i : Instruction)
    (input : Space N → Space (E.n + E.k)) (index : ℕ → ℕ) :
    (Position.append E positions i input index).map (Position.replaceRootDatum datum paths) =
      Position.append (E.replaceRootDatum datum paths)
        (positions.map (Position.replaceRootDatum datum paths)) i input index := by
  induction positions with
  | nil => rfl
  | cons p rest ih =>
    let next : Position (rootCertificate_replaceInstalledDatum origin datum paths) N :=
      ⟨p.before.replaceRootDatum datum paths, p.instruction, p.input ∘ input, p.index ∘ index⟩
    exact congrArg (List.cons next) ih

private theorem StageChain.replaceRootDatum_append {N : ℕ} (C : StageChain origin free Y B)
    (prior : (C.replaceRootDatum origin datum paths).path = C.path.map (Position.replaceRootDatum datum paths))
    (i : Instruction) (input : Space N → Space (n + k)) (index : ℕ → ℕ) :
    Position.append (C.replaceRootDatum origin datum paths).endpoint
      (C.replaceRootDatum origin datum paths).path i input index =
      (Position.append C.endpoint C.path i input index).map (Position.replaceRootDatum datum paths) := by
  rw [prior]
  exact (Position.append_replaceRootDatum datum paths C.endpoint C.path i input index).symm

theorem StageChain.path_replaceRootDatum (C : StageChain origin free Y B) :
    (C.replaceRootDatum origin datum paths).path = C.path.map (Position.replaceRootDatum datum paths) := by
  induction C with
  | start O same => rfl
  | absorb prior ready f admissible ok pos can ih =>
    exact prior.replaceRootDatum_append datum paths ih (.absorb f) id
      (fun a => a + (Stage.store_tail _ _ f ok ready can).choose)
  | move prior move ok points ih =>
    exact prior.replaceRootDatum_append datum paths ih move.instruction (move.input k) id
  | implicit prior indices ready reg ok seq strict along ih =>
    exact prior.replaceRootDatum_append datum paths ih (.solve _ _ indices)
      ((Stage.solveWithRaws _ _ indices ready reg).get ok).input seq
  | adjust prior offset small fixed ok ih =>
    exact prior.replaceRootDatum_append datum paths ih .adjust id id
  | narrow prior U W h points ih =>
    exact prior.replaceRootDatum_append datum paths ih (.narrow U W) id id
  | subsequence prior seq strict ih =>
    exact prior.replaceRootDatum_append datum paths ih .select id seq

theorem Endpoint.first_replaceRootDatum (E : Endpoint origin) :
    (E.replaceRootDatum datum paths).first = E.first.replaceRootDatum datum paths := by
  have path : (E.replaceRootDatum datum paths).path = E.path.map (Position.replaceRootDatum datum paths) :=
    E.history.chain.path_replaceRootDatum datum paths
  unfold Endpoint.first
  rw [path]
  cases E.path <;> rfl

#print axioms StageChain.replaceRootDatum_observations
#print axioms StageChain.path_replaceRootDatum
#print axioms Endpoint.first_replaceRootDatum

end Hilbert16.CleanRoom
