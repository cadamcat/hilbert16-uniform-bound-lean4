import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FrameMaps.FiniteMapDomainPreparation
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.FinitePayloadLibraryData
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PayloadCommonProduction
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadPacketOfData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortFrameSelectionDomains
import Hilbert16.RawPackets.AtomicFramePacketConstruction
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicResidualPacketLibraries
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameLiteralPolynomial
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FramePolynomialConstruction
/-! # Real residual compilation from one retained payload library

Source: 03-separation.tex:91–112; 04-calculus.tex:245–313,407–429;
11-counting.tex:838–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.LocalElimination
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers
open Hilbert16.FrameMaps Hilbert16.FramePolynomial
open Hilbert16.TerminalModels.TerminalRecipe
variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- Retain every choice of the complete residual library while forming its
real residuals from exactly those payloads, packet data and paths. The raw
source uses the same library entries, and the original regimes are retained.
The real fields use the availability stored in their exact packet data; the
separately supplied polynomial path witnesses remain with those operations.
Source: 03-separation.tex:91–112; 04-calculus.tex:245–313,407–429;
11-counting.tex:838–879. -/
def AtomicResidualRawCompilation (D : TerminalFrameAtomicPacketData A) : Prop :=
  ∃ c : D.libraryIndex, (D.libraryPacket c).core = D.context.core ∧
  ∃ (r : ℕ) (enum : Fin r ≃ {i : Fin A.count // (D.atomic_source i).isRight})
    (prepare₁ : PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point →
      PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point)
    (refines₁ : ∀ R : PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point,
      R.Refines (prepare₁ R)),
    PreparationDomainPullbacks D.context.core prepare₁ ∧
    prepare₁ = frameFiniteMapLibraryPreparation r D.prepare (fun _ => D.context.core)
      (fun x => (D.atomic (enum x).val).core)
      (fun x => ((D.atomic_source (enum x).val).getRight (enum x).property).val)
      (fun _ => D.library.growthBound c) ∧
    (∀ R, (D.prepare R).Refines (prepare₁ R)) ∧
    ∃ L₁ : FrameLibraryData D.context.data D.base prepare₁ refines₁
      (Sum.elim D.libraryPacket (fun x => (D.leaf (enum x).val).atom)),
      L₁.contextSource = D.library.contextSource ∧
      L₁.contextGrowthBound = D.library.contextGrowthBound ∧
      L₁.plannedSeeds = D.library.plannedSeeds ∧
      (∀ i, L₁.growthBound (Sum.inl i) = D.library.growthBound i ∧
        (L₁.recipe (Sum.inl i)).sourceCount = (D.library.recipe i).sourceCount ∧
        HEq (L₁.recipe (Sum.inl i)).source (D.library.recipe i).source) ∧
      ∃ index : Fin A.count → D.libraryIndex ⊕ Fin r,
        (∀ i, (Sum.elim D.libraryPacket (fun x => (D.leaf (enum x).val).atom)
          (index i)).core = (D.atomic i).core) ∧
        ∃ (Z : Fin T.equationCount → ItemDomainLists D.scaleCount D.ordinaryCount D.point)
          (prepare₂ : PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point →
            PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point)
          (refines₂ : ∀ R : PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point,
            R.Refines (prepare₂ R)),
          PreparationDomainPullbacks D.context.core prepare₂ ∧
          prepare₂ = frameFinitePolynomialLibraryPreparation (frameLiteralTuple D.leaf)
            T.equationCount prepare₁ (fun j => (A.polynomial j).complex)
            (fun i => L₁.growthBound (index i)) L₁.contextGrowthBound ∧
          (∀ R, (prepare₁ R).Refines (prepare₂ R)) ∧
          ∃ L₂ : FrameLibraryData D.context.data D.base prepare₂ refines₂
            (Sum.elim (Sum.elim D.libraryPacket (fun x => (D.leaf (enum x).val).atom))
              (fun j => framePolyPayloadAtom (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j))),
            L₂.contextSource = L₁.contextSource ∧
            L₂.contextGrowthBound = L₁.contextGrowthBound ∧
            L₂.plannedSeeds = L₁.plannedSeeds ∧
            (∀ i, L₂.growthBound (Sum.inl i) = L₁.growthBound i ∧
              (L₂.recipe (Sum.inl i)).sourceCount = (L₁.recipe i).sourceCount ∧
              HEq (L₂.recipe (Sum.inl i)).source (L₁.recipe i).source) ∧
            (∀ j, L₂.growthBound (Sum.inr j) = framePolyGrowthBound
              (frameLiteralTuple D.leaf) (A.polynomial j).complex
              (fun i => L₁.growthBound (index i)) L₁.contextGrowthBound) ∧
            (∀ maps, LiteralFrameLibrary maps D.library →
              (∀ x : Fin r, maps ((D.atomic_source (enum x).val).getRight (enum x).property).val) →
              LiteralFrameLibrary maps L₂) ∧
            ∃ (data : ∀ j : Fin T.equationCount, PacketData
                (Hilbert16.FramePolynomial.framePolyPayloadCore
                  (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j)))
              (paths : ∀ j, PacketPathSupply
                (Hilbert16.FramePolynomial.framePolyPayloadCore
                  (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j)) (data j)),
            (∀ j, (data j).regime = framePolyPayloadRegime D.context.data
              (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j)) ∧
            (∀ j (K N : PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point)
              (U : Set (ComplexSpace D.ordinaryCount)),
              let Q := fun R => frameContextSourceRequest D.context.core
                (frameJointRequest (frameLiteralTuple D.leaf) (A.polynomial j).complex
                  (fun i => L₁.growthBound (index i)) L₁.contextGrowthBound R)
              PacketRequest.NewBaseItemDomain D.context.core ItemDomainLists.empty
                (prepare₁ (Q K)) (prepare₁ (Q N)) U →
              PacketRequest.NewBaseItemDomain D.context.core (Z j) K N U ∧
                closure (frameContextSourceRequest
                  (framePolyPayloadCore (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j))
                  N).ordinary.larger ⊆ U) ∧
            ∃ C : FrameAtomicRawCompilation D,
              (∀ j, C.polynomial j = framePolyPayloadPacketOfData
                (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j) (data j) (paths j)) ∧
              (∀ j, (C.residual j).field.core = framePolyPayloadCore
                  (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j) ∧
                HEq (C.residual j).field.data (data j) ∧
                HEq (C.residual j).field.path_supply (data j).pathSupply ∧
                HEq (C.residual j).field.data.regime (framePolyPayloadRegime D.context.data
                  (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j))) ∧
              ∃ hcore : ∀ j, (Sum.elim
                  (Sum.elim D.libraryPacket (fun x => (D.leaf (enum x).val).atom))
                  (fun j => framePolyPayloadAtom (frameLiteralTuple D.leaf)
                    (A.polynomial j).complex (Z j)) (Sum.inr j)).core = (C.residual j).field.core,
                C.source = ContextPacketSource.library D.hstates D.base prepare₂ refines₂
                  (Sum.elim (Sum.elim D.libraryPacket (fun x => (D.leaf (enum x).val).atom))
                    (fun j => framePolyPayloadAtom (frameLiteralTuple D.leaf)
                      (A.polynomial j).complex (Z j))) L₂ Sum.inr hcore

/-- Form the real residuals from the jointly chosen polynomial operations
and use their actual entries in the retained library as the raw source.
Source: 04-calculus.tex:245–313,407–429; 11-counting.tex:838–879. -/
theorem atomicResidualRawCompilation_of_packetLibrary (D : TerminalFrameAtomicPacketData A)
    (h : AtomicResidualPacketLibrary D) : AtomicResidualRawCompilation D := by
  classical
  obtain ⟨c, hc, r, enum, prepare₁, refines₁, hdomains₁, hliteral₁, href₁,
    L₁, hcontext₁, hgrowth₁, hseeds₁, hold₁, index, hindex, Z, prepare₂, refines₂,
    hdomains₂, hliteral₂, href₂, L₂, hcontext₂, hgrowth₂, hseeds₂, hold₂, hnew₂, hrecipes,
    data, paths, hregime, hguards⟩ := h
  let poly := fun j : Fin T.equationCount => framePolyPayloadPacketOfData
    (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j) (data j) (paths j)
  let built := fun j => (exists_frameLiteralPolynomial_recipe D.coordinates D.context
    D.context_flag D.leaf (A.polynomial j).complex
      (RealPacketPolynomial.isReal (A.polynomial j)) (poly j)).some
  have hcore : ∀ j, (built j).val.field.core = (poly j).core := by
    intro j
    rw [(built j).property]
    rfl
  let C : FrameAtomicRawCompilation D := {
    polynomial := poly
    residual := fun j => (built j).val
    residual_field := fun j => (built j).property
    source := .library D.hstates D.base prepare₂ refines₂
      (Sum.elim (Sum.elim D.libraryPacket (fun x => (D.leaf (enum x).val).atom))
        (fun j => framePolyPayloadAtom (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j)))
      L₂ Sum.inr (fun j => (hcore j).symm)
  }
  refine ⟨c, hc, r, enum, prepare₁, refines₁, hdomains₁, hliteral₁, href₁,
    L₁, hcontext₁, hgrowth₁, hseeds₁, hold₁, index, hindex, Z, prepare₂, refines₂,
    hdomains₂, hliteral₂, href₂, L₂, hcontext₂, hgrowth₂, hseeds₂, hold₂, hnew₂, hrecipes,
    data, paths, hregime, hguards, C, (fun _ => rfl), ?_,
    (fun j => (hcore j).symm), rfl⟩
  intro j
  change (built j).val.field.core = _ ∧ _
  rw [(built j).property]
  exact ⟨rfl, HEq.rfl, HEq.rfl, heq_of_eq (hregime j)⟩

/-- Construct the actual atomic datum once and compile the real residuals
from its complete library, retaining the original construction throughout.
Source: 03-separation.tex:91–112; 04-calculus.tex:245–313,407–429;
11-counting.tex:838–879. -/
theorem atomicResidualRawCompilation_exists (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ D : TerminalFrameAtomicPacketData A,
      AtomicFramePacketConstruction H D ∧ AtomicResidualRawCompilation D := by
  obtain ⟨D, construction⟩ := atomicFramePackets_with_construction_exists H sourceLibraries hlarge
  exact ⟨D, construction, atomicResidualRawCompilation_of_packetLibrary D
    (atomicResidualPacketLibrary_exists H D construction)⟩

/-- Compile the residuals on the context selected with the forward free room. -/
theorem atomicResidualRawCompilation_with_forward_exists (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ D : TerminalFrameAtomicPacketData A,
      RootForwardFreeRoom D.context.core ∧
      AtomicFramePacketConstruction H D ∧ AtomicResidualRawCompilation D := by
  obtain ⟨D, forward, construction⟩ :=
    atomicFramePackets_with_forward_construction_exists H parentRoom parentForward sourceLibraries hlarge
  exact ⟨D, forward, construction, atomicResidualRawCompilation_of_packetLibrary D
    (atomicResidualPacketLibrary_exists H D construction)⟩

/-- Compile the residuals on the context that provides the registered anchors
and availability growth. The construction and its receipt refer to the same
chart and the same datum installed in the atomic packets.
Source: 03-separation.tex:91–112,1211–1287; 11-counting.tex:864–871. -/
theorem atomicResidualRawCompilation_with_registeredForward_exists (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ D : TerminalFrameAtomicPacketData A,
      RootForwardFreeRoom D.context.core ∧ AtomicResidualRawCompilation D ∧
      ∃ X : AtomicFrameContext H,
        X.RegisteredForward ∧ AtomicFramePacketConstructionAt H D X := by
  obtain ⟨D, forward, X, registered, construction⟩ :=
    atomicFramePackets_with_registeredForward_construction_exists H parentRoom parentForward
      sourceLibraries hlarge
  exact ⟨D, forward, atomicResidualRawCompilation_of_packetLibrary D
    (atomicResidualPacketLibrary_exists H D ⟨X, construction⟩), X, registered, construction⟩

#print axioms atomicResidualRawCompilation_with_forward_exists
#print axioms atomicResidualRawCompilation_with_registeredForward_exists

end Hilbert16.RawPackets
