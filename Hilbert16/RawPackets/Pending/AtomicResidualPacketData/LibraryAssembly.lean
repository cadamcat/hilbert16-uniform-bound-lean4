import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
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
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.FinitePayloadLibraryData
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PayloadCommonProduction
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.CanonicalPreparationDomains
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicResidualPacketLibraries
/-! # Library assembly from jointly selected residual data

Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:245–313;
11-counting.tex:838–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers
open Hilbert16.FrameMaps Hilbert16.FramePolynomial

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- Extend the same atomic cover by residual cores whose guards and complete
data have been selected together. The data supplies the paths, and the guard
capture supplies the closed source room. The final library retains these
exact payloads and both literal preparations.
Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:245–313;
11-counting.tex:838–879. -/
theorem atomicResidualPacketLibrary_of_cover_and_data
    (D : TerminalFrameAtomicPacketData A)
    (c : D.libraryIndex) (hc : (D.libraryPacket c).core = D.context.core)
    (r : ℕ) (enum : Fin r ≃ {i : Fin A.count // (D.atomic_source i).isRight})
    (prepare₁ : PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point →
      PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point)
    (refines₁ : ∀ R : PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point,
      R.Refines (prepare₁ R))
    (hdomains₁ : PreparationDomainPullbacks D.context.core prepare₁)
    (hliteral₁ : prepare₁ = frameFiniteMapLibraryPreparation r D.prepare
      (fun _ => D.context.core) (fun x => (D.atomic (enum x).val).core)
      (fun x => ((D.atomic_source (enum x).val).getRight (enum x).property).val)
      (fun _ => D.library.growthBound c))
    (href₁ : ∀ R, (D.prepare R).Refines (prepare₁ R))
    (L₁ : FrameLibraryData D.context.data D.base prepare₁ refines₁
      (Sum.elim D.libraryPacket (fun x => (D.leaf (enum x).val).atom)))
    (hcontext₁ : L₁.contextSource = D.library.contextSource)
    (hgrowth₁ : L₁.contextGrowthBound = D.library.contextGrowthBound)
    (hseeds₁ : L₁.plannedSeeds = D.library.plannedSeeds)
    (hold₁ : ∀ i, L₁.growthBound (Sum.inl i) = D.library.growthBound i ∧
      (L₁.recipe (Sum.inl i)).sourceCount = (D.library.recipe i).sourceCount ∧
      HEq (L₁.recipe (Sum.inl i)).source (D.library.recipe i).source)
    (hrecipes₁ : ∀ maps, LiteralFrameLibrary maps D.library →
      (∀ x : Fin r, maps ((D.atomic_source (enum x).val).getRight (enum x).property).val) →
      LiteralFrameLibrary maps L₁)
    (index : Fin A.count → D.libraryIndex ⊕ Fin r)
    (hindex : ∀ i, (Sum.elim D.libraryPacket
      (fun x => (D.leaf (enum x).val).atom) (index i)).core = (D.atomic i).core)
    (complete : ∃ (Z : Fin T.equationCount →
        ItemDomainLists D.scaleCount D.ordinaryCount D.point)
      (data : ∀ j : Fin T.equationCount, PacketData
        (framePolyPayloadCore (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j))),
      (∀ j, (data j).regime = framePolyPayloadRegime D.context.data
        (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j)) ∧
      ∀ j (K N : PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point)
        (U : Set (ComplexSpace D.ordinaryCount)),
        let Q := fun R => frameContextSourceRequest D.context.core
          (frameJointRequest (frameLiteralTuple D.leaf) (A.polynomial j).complex
            (fun i => L₁.growthBound (index i)) L₁.contextGrowthBound R)
        PacketRequest.NewBaseItemDomain D.context.core ItemDomainLists.empty
          (prepare₁ (Q K)) (prepare₁ (Q N)) U →
        PacketRequest.NewBaseItemDomain D.context.core (Z j) K N U) :
    AtomicResidualPacketLibrary D := by
  obtain ⟨Z, data, hregime, hcapture⟩ := complete
  have hindex' : ∀ i, (Sum.elim D.libraryPacket
      (fun x => (D.leaf (enum x).val).atom) (index i)).core =
      (frameLiteralTuple D.leaf).core i := hindex
  obtain ⟨prepare₂, refines₂, hdomains₂, hliteral₂, href₂,
      L₂, hcontext₂, hgrowth₂, hseeds₂, hold₂, hnew₂, hrecipes₂⟩ :=
    frameLibrary_extend_polynomialPayloads_and_recipes T.equationCount L₁ hdomains₁
      (frameLiteralTuple D.leaf) index hindex'
      (fun j => (A.polynomial j).complex) Z
  refine ⟨c, hc, r, enum, prepare₁, refines₁, hdomains₁, hliteral₁, href₁,
    L₁, hcontext₁, hgrowth₁, hseeds₁, hold₁, index, hindex,
    Z, prepare₂, refines₂, hdomains₂, hliteral₂, href₂,
    L₂, hcontext₂, hgrowth₂, hseeds₂, hold₂, hnew₂,
    (fun maps source actual => hrecipes₂ maps (hrecipes₁ maps source actual)), data, (fun j => (data j).pathSupply), hregime, ?_⟩
  intro j K N U Q hU
  have hbase : PacketRequest.NewBaseItemDomain D.context.core (Z j) K N U :=
    hcapture j K N U hU
  exact ⟨hbase, framePolyPayloadCore_sourceCut_pays
    (frameLiteralTuple D.leaf) (A.polynomial j).complex (Z j) K N U hbase⟩

end Hilbert16.RawPackets
