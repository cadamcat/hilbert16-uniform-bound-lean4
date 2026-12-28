import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicForwardCohortContext
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.FrameCharts
import Hilbert16.RawPackets.Pending.AffineExponentialAtomMap
import Hilbert16.RawPackets.Pending.AtomicFrameContext
import Hilbert16.RawPackets.Pending.BoundedCallAtomFrame
import Hilbert16.RawPackets.Pending.CoordinateAtomMap
import Hilbert16.RawPackets.Pending.OrdinaryAnalyticAtomFrame
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Sources retained with the atoms selected on a common chart frame

Source: 11-counting.tex:838–879; 04-calculus.tex:90–158,245–354,623–652.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers
open Hilbert16.TerminalModels.TerminalRecipe Hilbert16.LocalElimination

/-- Select the context and each atom together with their actual primitive,
ordinary-function or finite polynomial constructions, then assemble those
same whole fields while retaining the chart metadata and both certified
source laws on the context and its literal final datum.
Source: 11-counting.tex:838–879; 04-calculus.tex:90–158,245–354,623–652. -/
private theorem atomicFrameSelection_of_context
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (roomLaw : AtomicFrameContext H → Prop)
    (select : ∃ X : AtomicFrameContext H, roomLaw X ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
        ∃ Y : AtomicFrameAtom X (A.atom i),
          Nonempty (PrimitiveChartFieldConstruction H.coordinates Y.field)) :
    ∃ X : AtomicFrameContext H, roomLaw X ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ Y : ∀ i : Fin A.count, AtomicFrameAtom X (A.atom i),
        (∀ i,
          Nonempty (PrimitiveChartFieldConstruction H.coordinates (Y i).field) ∨
          (∃ (U : Set (ComplexSpace H.ordinaryCount))
            (Gc : ComplexSpace H.ordinaryCount → ℂ) (g : Space H.ordinaryCount → ℝ)
            (hg : AnalyticAt ℝ g H.point),
            OrdinaryFunctionSourceConstruction X.field U Gc g hg (Y i).field) ∨
          ∃ (s : ℕ) (leaf : Fin s → LiteralPacketOn H.coordinates X.field)
            (p : RealPacketPolynomial s),
            Nonempty (RealPolynomialRecipe X.field (fun j => (leaf j).field)
              p.complex (Y i).field) ∧
            ∀ j,
              (∃ (U : Set (ComplexSpace H.ordinaryCount))
                (Gc : ComplexSpace H.ordinaryCount → ℂ) (g : Space H.ordinaryCount → ℝ)
                (hg : AnalyticAt ℝ g H.point),
                OrdinaryFunctionSourceConstruction X.field U Gc g hg (leaf j).field) ∨
              ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
                (C : MonomialFieldConstruction X.field γ N), C.field = (leaf j).field) ∧
        ∃ D : TerminalFrameAtomicPacketData A,
          OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions D.context.data.uniform_forward_anchors ∧
          OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains D.context.data.uniform_forward_anchors ∧
          D.scaleCount = H.scaleCount ∧ D.freeCount = H.freeCount ∧
          D.ordinaryCount = H.ordinaryCount ∧ HEq D.signature H.signature ∧
          HEq D.point H.point ∧ HEq D.coordinates H.coordinates ∧
          D.Tag = OneRateLayers.FlagLift H.signature ∧
          HEq D.context X.field ∧ ∀ i : Fin A.count, HEq (D.atomic i) (Y i).field := by
  classical
  obtain ⟨X, covered, hcut, hrebase, hXsource, hlargeSource⟩ := select
  refine ⟨X, covered, hcut, hrebase, hXsource, ?_⟩
  let Ordinary := fun Q : RealPacketField (OneRateLayers.FlagLift H.signature)
      H.signature H.ordinaryCount H.point =>
    ∃ (U : Set (ComplexSpace H.ordinaryCount))
      (Gc : ComplexSpace H.ordinaryCount → ℂ) (g : Space H.ordinaryCount → ℝ)
      (hg : AnalyticAt ℝ g H.point),
      OrdinaryFunctionSourceConstruction X.field U Gc g hg Q
  let Source := fun Q : RealPacketField (OneRateLayers.FlagLift H.signature)
      H.signature H.ordinaryCount H.point =>
    Nonempty (PrimitiveChartFieldConstruction H.coordinates Q) ∨ Ordinary Q ∨
    ∃ (s : ℕ) (leaf : Fin s → LiteralPacketOn H.coordinates X.field)
      (p : RealPacketPolynomial s),
      Nonempty (RealPolynomialRecipe X.field (fun j => (leaf j).field) p.complex Q) ∧
      ∀ j, Ordinary (leaf j).field ∨
        ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
          (C : MonomialFieldConstruction X.field γ N), C.field = (leaf j).field
  have hatom : ∀ i : Fin A.count,
      ∃ Y : AtomicFrameAtom X (A.atom i), Source Y.field := by
    intro i
    cases hi : A.atom i with
    | coordinate j =>
        obtain ⟨Z, s, leaf, p, hrecipe, hsource⟩ :=
          coordinateAtom_map_with_source H X.toMapContext j
        refine ⟨Z.toFrameAtom, Or.inr (Or.inr ⟨s, leaf, p, hrecipe, ?_⟩)⟩
        intro l
        rcases hsource l with hordinary | hmonomial
        · obtain ⟨f, U, V, _, _, _, _, _, _, hf, hsource⟩ := hordinary
          exact Or.inl ⟨U, V, f, hf, hsource⟩
        · obtain ⟨γ, N, C, _, hC⟩ := hmonomial
          exact Or.inr ⟨γ, N, C, hC⟩
    | primitive j word =>
        by_cases hj : (H.input j).IsOrdinary
        · obtain ⟨Z, arguments, _, _, room, _, _, extension, _, _, D, g,
            _, _, _, _, U, Gc, _, _, _, _, _, hg, hsource⟩ :=
            boundedCallAtom_map_with_source H X.toMapContext i j word hi hj
          exact ⟨Z.toFrameAtom, Or.inr (Or.inl ⟨U, Gc, g, hg, hsource⟩)⟩
        · rw [← hi]
          obtain ⟨Z, hsource⟩ := hlargeSource i j word hi hj
          exact ⟨Z, Or.inl hsource⟩
    | affineExponential c v =>
        obtain ⟨Z, leaf, γ, N, C, _, hC, hrecipe, U, V, f,
            _, _, _, _, _, _, hf, hsource⟩ :=
          affineExponentialAtom_map_with_source H X.toMapContext c v
        refine ⟨Z.toFrameAtom, Or.inr (Or.inr
          ⟨2, leaf, .mul (.input 0) (.input 1), hrecipe, ?_⟩)⟩
        intro l
        fin_cases l
        · exact Or.inr ⟨γ, N, C, hC⟩
        · exact Or.inl ⟨U, V, f, hf, hsource⟩
    | ordinaryAnalytic ar op slot =>
        have hargs := H.ordinary_arguments i
        rw [hi] at hargs
        obtain ⟨Z, args, _, _, _, U, Gc, _, _, _, _, _, hg, hsource⟩ :=
          ordinaryAnalyticAtom_map_with_source H X.toMapContext ar op slot hargs
        exact ⟨Z.toFrameAtom, Or.inr (Or.inl
          ⟨U, Gc, (fun t => op.value (args t)), hg, hsource⟩)⟩
  choose Y hY using hatom
  obtain ⟨D, hs, hk, hn, hF, hb, hC, hTag, hcontext, hatomic, hretain⟩ :=
    atomicFramePacketsOfAtoms_with_metadata_and_sourceRetention_exists H X Y
  obtain ⟨hDcut, hDrebase⟩ := hretain ⟨hcut, hrebase⟩
  exact ⟨Y, hY, D, hDcut, hDrebase, hs, hk, hn, hF, hb, hC, hTag, hcontext, hatomic⟩

/-- Keep the original source laws on the joint context and the selected atoms. -/
theorem atomicFrameSelection_with_sources_and_sourceRetention_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ Y : ∀ i : Fin A.count, AtomicFrameAtom X (A.atom i),
        (∀ i,
          Nonempty (PrimitiveChartFieldConstruction H.coordinates (Y i).field) ∨
          (∃ (U : Set (ComplexSpace H.ordinaryCount))
            (Gc : ComplexSpace H.ordinaryCount → ℂ) (g : Space H.ordinaryCount → ℝ)
            (hg : AnalyticAt ℝ g H.point),
            OrdinaryFunctionSourceConstruction X.field U Gc g hg (Y i).field) ∨
          ∃ (s : ℕ) (leaf : Fin s → LiteralPacketOn H.coordinates X.field)
            (p : RealPacketPolynomial s),
            Nonempty (RealPolynomialRecipe X.field (fun j => (leaf j).field)
              p.complex (Y i).field) ∧
            ∀ j,
              (∃ (U : Set (ComplexSpace H.ordinaryCount))
                (Gc : ComplexSpace H.ordinaryCount → ℂ) (g : Space H.ordinaryCount → ℝ)
                (hg : AnalyticAt ℝ g H.point),
                OrdinaryFunctionSourceConstruction X.field U Gc g hg (leaf j).field) ∨
              ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
                (C : MonomialFieldConstruction X.field γ N), C.field = (leaf j).field) ∧
        ∃ D : TerminalFrameAtomicPacketData A,
          OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions D.context.data.uniform_forward_anchors ∧
          OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains D.context.data.uniform_forward_anchors ∧
          D.scaleCount = H.scaleCount ∧ D.freeCount = H.freeCount ∧
          D.ordinaryCount = H.ordinaryCount ∧ HEq D.signature H.signature ∧
          HEq D.point H.point ∧ HEq D.coordinates H.coordinates ∧
          D.Tag = OneRateLayers.FlagLift H.signature ∧
          HEq D.context X.field ∧ ∀ i : Fin A.count, HEq (D.atomic i) (Y i).field := by
  obtain ⟨X, _, rest⟩ := atomicFrameSelection_of_context H (fun _ => True) (by
    obtain ⟨X, source⟩ := atomicFrameBase_with_sources_and_sourceRetention_exists H hlarge
    exact ⟨X, trivial, source⟩)
  exact ⟨X, rest⟩

/-- Keep the law on the selected context's free domain while constructing
each atom and the packet data from those same fields.
Source: 04-calculus.tex:90–158,623–652; 11-counting.tex:838–879. -/
theorem atomicFrameSelection_with_forwardCohorts
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (libraries : ∀ j, PrimitiveLibraryForwardCohorts (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H, RootForwardFreeRoom X.field.core ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ Y : ∀ i : Fin A.count, AtomicFrameAtom X (A.atom i),
        (∀ i,
          Nonempty (PrimitiveChartFieldConstruction H.coordinates (Y i).field) ∨
          (∃ (U : Set (ComplexSpace H.ordinaryCount))
            (Gc : ComplexSpace H.ordinaryCount → ℂ) (g : Space H.ordinaryCount → ℝ)
            (hg : AnalyticAt ℝ g H.point),
            OrdinaryFunctionSourceConstruction X.field U Gc g hg (Y i).field) ∨
          ∃ (s : ℕ) (leaf : Fin s → LiteralPacketOn H.coordinates X.field)
            (p : RealPacketPolynomial s),
            Nonempty (RealPolynomialRecipe X.field (fun j => (leaf j).field)
              p.complex (Y i).field) ∧
            ∀ j,
              (∃ (U : Set (ComplexSpace H.ordinaryCount))
                (Gc : ComplexSpace H.ordinaryCount → ℂ) (g : Space H.ordinaryCount → ℝ)
                (hg : AnalyticAt ℝ g H.point),
                OrdinaryFunctionSourceConstruction X.field U Gc g hg (leaf j).field) ∨
              ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
                (C : MonomialFieldConstruction X.field γ N), C.field = (leaf j).field) ∧
        ∃ D : TerminalFrameAtomicPacketData A,
          OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions D.context.data.uniform_forward_anchors ∧
          OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains D.context.data.uniform_forward_anchors ∧
          D.scaleCount = H.scaleCount ∧ D.freeCount = H.freeCount ∧
          D.ordinaryCount = H.ordinaryCount ∧ HEq D.signature H.signature ∧
          HEq D.point H.point ∧ HEq D.coordinates H.coordinates ∧
          D.Tag = OneRateLayers.FlagLift H.signature ∧
          HEq D.context X.field ∧ ∀ i : Fin A.count, HEq (D.atomic i) (Y i).field :=
  atomicFrameSelection_of_context H (fun X => RootForwardFreeRoom X.field.core)
    (H.context_with_forward_cohorts parentRoom parentForward libraries hlarge)

#print axioms atomicFrameSelection_with_forwardCohorts

/-- Select the context and atomic source constructions on the same chart frame.
Source: 11-counting.tex:838–879; 04-calculus.tex:90–158,245–354,623–652. -/
theorem atomicFrameSelection_with_sources_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ Y : ∀ i : Fin A.count, AtomicFrameAtom X (A.atom i),
        (∀ i,
          Nonempty (PrimitiveChartFieldConstruction H.coordinates (Y i).field) ∨
          (∃ (U : Set (ComplexSpace H.ordinaryCount))
            (Gc : ComplexSpace H.ordinaryCount → ℂ) (g : Space H.ordinaryCount → ℝ)
            (hg : AnalyticAt ℝ g H.point),
            OrdinaryFunctionSourceConstruction X.field U Gc g hg (Y i).field) ∨
          ∃ (s : ℕ) (leaf : Fin s → LiteralPacketOn H.coordinates X.field)
            (p : RealPacketPolynomial s),
            Nonempty (RealPolynomialRecipe X.field (fun j => (leaf j).field)
              p.complex (Y i).field) ∧
            ∀ j,
              (∃ (U : Set (ComplexSpace H.ordinaryCount))
                (Gc : ComplexSpace H.ordinaryCount → ℂ) (g : Space H.ordinaryCount → ℝ)
                (hg : AnalyticAt ℝ g H.point),
                OrdinaryFunctionSourceConstruction X.field U Gc g hg (leaf j).field) ∨
              ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
                (C : MonomialFieldConstruction X.field γ N), C.field = (leaf j).field) ∧
        ∃ D : TerminalFrameAtomicPacketData A,
          D.scaleCount = H.scaleCount ∧ D.freeCount = H.freeCount ∧
          D.ordinaryCount = H.ordinaryCount ∧ HEq D.signature H.signature ∧
          HEq D.point H.point ∧ HEq D.coordinates H.coordinates ∧
          D.Tag = OneRateLayers.FlagLift H.signature ∧
          HEq D.context X.field ∧ ∀ i : Fin A.count, HEq (D.atomic i) (Y i).field := by
  obtain ⟨X, _, _, hX, Y, hY, D, _, _, hD⟩ :=
    atomicFrameSelection_with_sources_and_sourceRetention_exists H hlarge
  exact ⟨X, hX, Y, hY, D, hD⟩

end Hilbert16.RawPackets
