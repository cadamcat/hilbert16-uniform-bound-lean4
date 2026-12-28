import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.FiniteMapDomainPreparation
import Hilbert16.FrameMaps.Pending.LibraryCoverDomains
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.FinitePayloadLibraryData
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PayloadCommonProduction
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadPacketOfData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortPacketPreparationDomains
/-! # Complete residual data and their linked frame library

Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:46–77,95–127,245–313;
11-counting.tex:838–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers
open Hilbert16.FrameMaps Hilbert16.FramePolynomial
open Hilbert16.TerminalModels.TerminalRecipe
variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- Choose the actual residual payloads, complete data and paths together
with their one joined library. The same guards and cores are used throughout;
their regimes retain the original reference construction, and no endpoint fit
on a previously or independently selected payload is assumed.
Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:46–77,95–127,245–313;
11-counting.tex:838–879. -/
def AtomicResidualPacketLibrary (D : TerminalFrameAtomicPacketData A) : Prop :=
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
            ∀ j (K N : PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point)
              (U : Set (ComplexSpace D.ordinaryCount)),
              let Q := fun R => frameContextSourceRequest D.context.core
                (frameJointRequest (frameLiteralTuple D.leaf) (A.polynomial j).complex
                  (fun i => L₁.growthBound (index i)) L₁.contextGrowthBound R)
              PacketRequest.NewBaseItemDomain D.context.core ItemDomainLists.empty
                (prepare₁ (Q K)) (prepare₁ (Q N)) U →
              PacketRequest.NewBaseItemDomain D.context.core (Z j) K N U ∧
                closure (frameContextSourceRequest
                  (framePolyPayloadCore (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j))
                  N).ordinary.larger ⊆ U

end Hilbert16.RawPackets
