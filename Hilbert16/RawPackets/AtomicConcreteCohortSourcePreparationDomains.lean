import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicConcreteCohortFrameContextSources
import Hilbert16.RawPackets.AtomicConcreteCohortFrameSelectionDomains
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicMapPreparationSources
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Preparation domains of the actual indexed atomic sources

Source: 03-separation.tex:91–112; 04-calculus.tex:90–158,245–354,623–652;
11-counting.tex:838–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.LocalElimination
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers
open Hilbert16.TerminalModels.TerminalRecipe

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

private theorem exists_atomicMappedSourceCertificate {H : AtomicFrameChart A}
    {X : AtomicFrameContext H} (P : AtomicFrameCohort X)
    {e : TerminalAtom T.call} (Y : AtomicFrameCohortAtom P e)
    (h : ∃ Z : AtomicMapAtom X.toMapContext e,
      Z.toCohortAtom P = Y ∧ AtomicMapPreparation.Source H X.toMapContext e Z) :
    ∃ M : ScaledEvaluationMap X.field.core Y.field.core, AtomicMappedSourceCertificate P Y M := by
  obtain ⟨Z, rfl, hZ⟩ := h
  exact ⟨Z.map, hZ.domainPullbacks, Z, rfl, HEq.rfl, hZ⟩

/-- Select the context and all atoms once, retaining each large atom's
actual original packet and its exact library source index. Context and atom
recipes belong to those same fields, before any preparation is selected.
Source: `11-counting.tex:838–879`; `04-calculus.tex:90–158,245–354,623–652`. -/
abbrev AtomicFrameCohortSourceSelection
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (RoomLaw : AtomicFrameContext H → Prop) : Prop :=
    ∃ X : AtomicFrameContext H, RoomLaw X ∧
      (∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        OrdinaryRoomFits X.packet.core
          (PacketRequest.empty (X.packet.data.plan R).working.ordinary)
          { (X.packet.data.plan R).working with ordinaryDomainRequirements := [] }) ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∃ Y : ∀ i : Fin A.count, AtomicFrameCohortAtom P (A.atom i),
          ∃ source : ∀ i : Fin A.count,
            {c : Option P.Index //
              (Option.elim c (FrameAtom.context X.packet.core) P.member).core = (Y i).field.core} ⊕
            ScaledEvaluationMap X.field.core (Y i).field.core,
            Nonempty (FiniteFieldRecipe X.field) ∧
            (∀ i : Fin A.count, Nonempty (FiniteFieldRecipe (Y i).field)) ∧
            (∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
              ∃ ib : P.Index, ∃ hcore : (P.member ib).core = (Y i).field.core,
                A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
                  (Y i).field = (sources.original ib).field ∧
                  source i = Sum.inl ⟨some ib, hcore⟩) ∧
            (∀ i (M : ScaledEvaluationMap X.field.core (Y i).field.core),
              source i = Sum.inr M → AtomicMappedSourceCertificate P (Y i) M) ∧
            (∀ i, (∃ M, source i = Sum.inr M) ↔
              ¬ ∃ j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) ∧
            AtomicPreparationSelection sources Y ∧
            ∀ i, Hilbert16.FramePolynomial.ChartRoomAssembly.RetainedCohortOperand P (Y i).field.core

theorem atomicFrameCohortSelection_with_sourcePreparationDomains_of_selection
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (RoomLaw : AtomicFrameContext H → Prop)
    (select : AtomicFrameCohortMappedSelection H RoomLaw) :
    AtomicFrameCohortSourceSelection H RoomLaw := by
  classical
  obtain ⟨X, room, hown, hcut, hrebase, ⟨hXsource⟩, P, sources, hrooms, hjoint, Y, hsource, hrecipes⟩ :=
    select
  have hchoice : ∀ i : Fin A.count,
      ∃ source : {c : Option P.Index //
          (Option.elim c (FrameAtom.context X.packet.core) P.member).core = (Y i).field.core} ⊕
          ScaledEvaluationMap X.field.core (Y i).field.core,
        (∀ j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ ib : P.Index, ∃ hcore : (P.member ib).core = (Y i).field.core,
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              (Y i).field = (sources.original ib).field ∧
              source = Sum.inl ⟨some ib, hcore⟩) ∧
        (∀ M : ScaledEvaluationMap X.field.core (Y i).field.core,
          source = Sum.inr M → AtomicMappedSourceCertificate P (Y i) M) ∧
        ((∃ M, source = Sum.inr M) ↔
          ¬ ∃ j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) := by
    intro i
    by_cases hlargei : ∃ j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary
    · obtain ⟨j, word, hi, hni⟩ := hlargei
      obtain ⟨ib, hcall, hfield⟩ := (hsource i).1.2 j word hi hni
      have hcore : (P.member ib).core = (Y i).field.core := by
        rw [hfield]
        exact (P.member_core ib).trans (sources.original_core ib).symm
      refine ⟨Sum.inl ⟨some ib, hcore⟩,
        (fun _ _ _ _ => ⟨ib, hcore, hcall, hfield, rfl⟩), ?_, ?_⟩
      · intro M hM
        cases hM
      · constructor
        · rintro ⟨M, hM⟩
          cases hM
        · intro hnot
          exact (hnot ⟨j, word, hi, hni⟩).elim
    · have hmapped : ∃ Z : AtomicMapAtom X.toMapContext (A.atom i),
          Z.toCohortAtom P = Y i ∧ AtomicMapPreparation.Source H X.toMapContext (A.atom i) Z := by
        rcases (hsource i).2 with hlarge | hmapped
        · exact (hlargei hlarge.2).elim
        · exact hmapped
      obtain ⟨M, hM⟩ := exists_atomicMappedSourceCertificate P (Y i) hmapped
      refine ⟨Sum.inr M, ?_, ?_, ?_⟩
      · intro j word hi hni
        exact (hlargei ⟨j, word, hi, hni⟩).elim
      · intro N hN
        have heq : M = N := Sum.inr.inj hN
        subst N
        exact hM
      · exact ⟨fun _ => hlargei, fun _ => ⟨M, rfl⟩⟩
  choose source hretain hmaps hcoverage using hchoice
  let hXrecipe : FiniteFieldRecipe X.field := .primitive hXsource
  have hYrecipe : ∀ i : Fin A.count, Nonempty (FiniteFieldRecipe (Y i).toAtomicFrameAtom.field) := by
    intro i
    rcases (hsource i).1.1 with hprimitive | hordinary | hpolynomial
    · obtain ⟨ib, _, hfield⟩ := hprimitive
      rw [hfield]
      exact ⟨.primitive (sources.original ib).toPrimitiveConstruction⟩
    · obtain ⟨U, Gc, g, hg, hordinary⟩ := hordinary
      exact ⟨.functionSource hXrecipe hordinary⟩
    · obtain ⟨s, leaf, p, ⟨hrecipe⟩, hleaf⟩ := hpolynomial
      have hleafRecipe : ∀ j, Nonempty (FiniteFieldRecipe (leaf j).field) := by
        intro j
        rcases hleaf j with hordinary | hmonomial
        · obtain ⟨U, Gc, g, hg, hordinary⟩ := hordinary
          exact ⟨.functionSource hXrecipe hordinary⟩
        · obtain ⟨γ, N, C, hC⟩ := hmonomial
          rw [← hC]
          exact ⟨.monomial C⟩
      exact ⟨.realPolynomial hrecipe (fun j => (hleafRecipe j).some)⟩
  exact ⟨X, room, hown, hcut, hrebase, ⟨hXsource⟩, P, sources, hrooms, hjoint, Y, source,
    ⟨hXrecipe⟩, hYrecipe, hretain, hmaps, hcoverage, hsource, hrecipes⟩

theorem atomicFrameCohortSelection_with_sourcePreparationDomains_and_ownRoomFits_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      (∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        OrdinaryRoomFits X.packet.core
          (PacketRequest.empty (X.packet.data.plan R).working.ordinary)
          { (X.packet.data.plan R).working with ordinaryDomainRequirements := [] }) ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∃ Y : ∀ i : Fin A.count, AtomicFrameCohortAtom P (A.atom i),
          ∃ source : ∀ i : Fin A.count,
            {c : Option P.Index //
              (Option.elim c (FrameAtom.context X.packet.core) P.member).core = (Y i).field.core} ⊕
            ScaledEvaluationMap X.field.core (Y i).field.core,
            Nonempty (FiniteFieldRecipe X.field) ∧
            (∀ i : Fin A.count, Nonempty (FiniteFieldRecipe (Y i).field)) ∧
            (∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
              ∃ ib : P.Index, ∃ hcore : (P.member ib).core = (Y i).field.core,
                A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
                  (Y i).field = (sources.original ib).field ∧
                  source i = Sum.inl ⟨some ib, hcore⟩) ∧
            (∀ i (M : ScaledEvaluationMap X.field.core (Y i).field.core),
              source i = Sum.inr M → AtomicMappedSourceCertificate P (Y i) M) ∧
            (∀ i, (∃ M, source i = Sum.inr M) ↔
              ¬ ∃ j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) ∧
            AtomicPreparationSelection sources Y ∧
            ∀ i, Hilbert16.FramePolynomial.ChartRoomAssembly.RetainedCohortOperand P (Y i).field.core := by
  obtain ⟨X, _, ready⟩ := atomicFrameCohortSelection_with_sourcePreparationDomains_of_selection H (fun _ => True) (by
    obtain ⟨X, ready⟩ := atomicFrameCohortSelection_with_preparationDomains_and_ownRoomFits_exists H sourceLibraries hlarge
    exact ⟨X, trivial, ready⟩)
  exact ⟨X, ready⟩

theorem atomicFrameCohortSelection_with_forward_sourcePreparationDomains_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    AtomicFrameCohortSourceSelection H (fun X => RootForwardFreeRoom X.field.core) :=
  atomicFrameCohortSelection_with_sourcePreparationDomains_of_selection H (fun X => RootForwardFreeRoom X.field.core)
    (atomicFrameCohortSelection_with_forward_preparationDomains_exists H parentRoom parentForward sourceLibraries hlarge)

end Hilbert16.RawPackets
