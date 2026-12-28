import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicMapPreparationSources
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Certificates for the selected atomic sources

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

/-- A mapped source retains its original selected whole atom and stored map,
together with its complete construction and preparation domain certificate.
Source: 04-calculus.tex:95–158,245–354,623–652; 11-counting.tex:838–879. -/
def AtomicMappedSourceCertificate {H : AtomicFrameChart A} {X : AtomicFrameContext H}
    (P : AtomicFrameCohort X) {e : TerminalAtom T.call} (Y : AtomicFrameCohortAtom P e)
    (M : ScaledEvaluationMap X.field.core Y.field.core) : Prop :=
  Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core M.val.prepare ∧
    ∃ Z : AtomicMapAtom X.toMapContext e,
      Z.toCohortAtom P = Y ∧ HEq M Z.map ∧ AtomicMapPreparation.Source H X.toMapContext e Z

/-- Keep every output of the selected original atomic constructions.
Source: 04-calculus.tex:90–158,245–354,623–652; 11-counting.tex:838–879. -/
def AtomicPreparationSelection {H : AtomicFrameChart A} {X : AtomicFrameContext H}
    {P : AtomicFrameCohort X} (sources : AtomicFrameCohortConcretePlanSources P)
    (Y : ∀ i : Fin A.count, AtomicFrameCohortAtom P (A.atom i)) : Prop :=
  ∀ i,
          (((∃ ib : P.Index,
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              (Y i).field = (sources.original ib).field) ∨
          (∃ (U : Set (ComplexSpace H.ordinaryCount))
            (Gc : ComplexSpace H.ordinaryCount → ℂ) (g : Space H.ordinaryCount → ℝ)
            (hg : AnalyticAt ℝ g H.point),
            OrdinaryFunctionSourceConstruction X.field U Gc g hg (Y i).toAtomicFrameAtom.field) ∨
          ∃ (s : ℕ) (leaf : Fin s → LiteralPacketOn H.coordinates X.field)
            (p : RealPacketPolynomial s),
            Nonempty (RealPolynomialRecipe X.field (fun j => (leaf j).field)
              p.complex (Y i).toAtomicFrameAtom.field) ∧
            ∀ j,
              (∃ (U : Set (ComplexSpace H.ordinaryCount))
                (Gc : ComplexSpace H.ordinaryCount → ℂ) (g : Space H.ordinaryCount → ℝ)
                (hg : AnalyticAt ℝ g H.point),
                OrdinaryFunctionSourceConstruction X.field U Gc g hg (leaf j).field) ∨
              ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
                (C : MonomialFieldConstruction X.field γ N), C.field = (leaf j).field) ∧
          ∀ j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
            ∃ ib : P.Index,
              A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
                (Y i).field = (sources.original ib).field) ∧
          (((∃ ib : P.Index,
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              (Y i).field = (sources.original ib).field) ∧
            (∃ j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary)) ∨
            ∃ Z : AtomicMapAtom X.toMapContext (A.atom i),
              Z.toCohortAtom P = Y i ∧ AtomicMapPreparation.Source H X.toMapContext (A.atom i) Z)

end Hilbert16.RawPackets
