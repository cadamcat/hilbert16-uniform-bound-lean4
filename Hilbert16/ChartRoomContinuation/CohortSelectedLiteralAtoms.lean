import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicMapPreparationSources
import Hilbert16.RawPackets.AtomicOrdinaryLiteralSources
import Hilbert16.RawPackets.AtomicPolynomialLiteralSources
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
/-! # Selected mapped cohort atoms with their raw recipes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H}

open Hilbert16.RawPackets.AtomicMapPreparation

private theorem retainedPolynomial_of_literalLeaves (P : AtomicFrameCohort X) {s : ℕ}
    (leaf : Fin s → LiteralPacketOn H.coordinates X.field) (p : RealPacketPolynomial s)
    (literal : ∀ i, LiteralPolynomialLeaf X.toMapContext (leaf i).field.core) :
    RetainedCohortOperand P (polyOrdinaryTerminalCore (literalPacketTuple leaf) p.complex) := by
  apply RetainedCohortOperand.polynomial
  intro i
  change RetainedCohortOperand P (leaf i).field.core
  rcases literal i with ⟨I, eq⟩ | ⟨γ, coeff, rep, eq⟩
  · rw [eq]
    exact .ordinary I
  · rw [eq]
    exact .monomial X.field.core rfl rfl γ coeff rep

private theorem keepMappedRecipe (P : AtomicFrameCohort X) {e : TerminalAtom T.call}
    (Z : AtomicMapAtom X.toMapContext e) (source : Source H X.toMapContext e Z)
    (recipe : RetainedCohortOperand P Z.field.core) :
    ∃ Y : AtomicFrameCohortAtom P e,
      ∃ M : ScaledEvaluationMap X.field.core Y.field.core,
        AtomicMappedSourceCertificate P Y M ∧ RetainedCohortOperand P Y.field.core :=
  ⟨Z.toCohortAtom P, Z.map, ⟨source.domainPullbacks, Z, rfl, HEq.rfl, source⟩, recipe⟩

/-- Select the actual mapped atom, its preparation and its raw recipe on
one field and map, before forming polynomial payloads. Large primitive
atoms use their original cohort members. Source:
`04-calculus.tex:90–109,223–241,245–354,623–652`; `11-counting.tex:838–879`. -/
theorem exists_selectedMappedCohortAtom_with_recipe (P : AtomicFrameCohort X) (i : Fin A.count)
    (ordinaryCall : ∀ j word, A.atom i = .primitive j word → (H.input j).IsOrdinary) :
    ∃ Y : AtomicFrameCohortAtom P (A.atom i),
      ∃ M : ScaledEvaluationMap X.field.core Y.field.core,
        AtomicMappedSourceCertificate P Y M ∧ RetainedCohortOperand P Y.field.core := by
  cases hi : A.atom i with
  | coordinate j =>
      obtain ⟨Z, source, _, leaf, p, core, literal⟩ := coordinateAtom_literalSource X.toMapContext j
      apply keepMappedRecipe P Z source
      rw [core]
      exact retainedPolynomial_of_literalLeaves P leaf p literal
  | affineExponential c v =>
      obtain ⟨Z, source, leaf, core, literal⟩ := affineExponentialAtom_literalSource X.toMapContext c v
      apply keepMappedRecipe P Z source
      rw [core]
      exact retainedPolynomial_of_literalLeaves P leaf (.mul (.input 0) (.input 1)) literal
  | primitive j word =>
      obtain ⟨Z, source, I, core⟩ := boundedCallAtom_literalSource (X := X.toMapContext) i j word hi
        (ordinaryCall j word hi)
      apply keepMappedRecipe P Z source
      rw [core]
      exact .ordinary I
  | ordinaryAnalytic ar op slot =>
      have args := H.ordinary_arguments i
      rw [hi] at args
      obtain ⟨Z, source, I, core⟩ := ordinaryAnalyticAtom_literalSource (X := X.toMapContext) ar op slot args
      apply keepMappedRecipe P Z source
      rw [core]
      exact .ordinary I

#print axioms exists_selectedMappedCohortAtom_with_recipe

end Hilbert16.FramePolynomial.ChartRoomAssembly
