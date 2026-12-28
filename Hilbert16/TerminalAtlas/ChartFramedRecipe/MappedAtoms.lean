import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.LocalElimination.Source.AtomicMapSamples
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.AtomicMapPackets
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Recipe
import Hilbert16.TerminalAtlas.RetainedAtomicContext
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Chart sources of bounded-clock atomic packets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalAtlas

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers Hilbert16.RawPackets
open Hilbert16.TerminalModels.TerminalRecipe
open Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

/-- The actual mapped context and atom family, each retaining its chart source. -/
structure ChartFramedAtomSelection {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) where
  context : AtomicMapContext H
  context_recipe : ChartFramedFieldRecipe context.field
  atom : ∀ i : Fin A.count, AtomicMapAtom context (A.atom i)
  atom_recipe : ∀ i, ChartFramedFieldRecipe (atom i).field

/-- Assemble exactly the retained context and atoms on the supplied chart. -/
def ChartFramedAtomSelection.packet {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    {H : AtomicFrameChart A} (D : ChartFramedAtomSelection H) :
    TerminalAtomicPacketData A :=
  atomicMapPacketsOfAtoms H D.context D.atom

/-- An ordinary operation evaluated on the same initial chart.
Source: `04-calculus.tex:95–109,185–241`, `11-counting.tex:853–871`. -/
def SelectedOrdinaryAtom {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P Q : RealPacketField Tag F n b) : Prop :=
  ∃ (U : Set (ComplexSpace n)) (G : ComplexSpace n → ℂ) (g : Space n → ℝ)
    (hg : AnalyticAt ℝ g b), OrdinaryFunctionSourceConstruction P U G g hg Q

/-- Each factor of a converted coordinate or affine exponential is an
ordinary operation or one monomial of the current flag.
Source: `04-calculus.tex:245–354`, `11-counting.tex:838–862`. -/
def SelectedAtomicFactor {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P Q : RealPacketField Tag F n b) : Prop :=
  SelectedOrdinaryAtom P Q ∨
    ∃ (γ : Space m) (M : MonomialPacket P.core γ)
      (op : MonomialFieldConstruction P γ M), op.field = Q

/-- The selected small atoms keep their literal formula, including the
inputs of every polynomial, before forming the residuals.
Source: `04-calculus.tex:95–109,185–241,245–354`, `11-counting.tex:838–879`. -/
def SelectedMappedAtom {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P Q : RealPacketField Tag F n b) : Prop :=
  SelectedOrdinaryAtom P Q ∨
    ∃ (s : ℕ) (Y : Fin s → RealPacketField Tag F n b) (p : PacketPolynomial s),
      Nonempty (RealPolynomialRecipe P Y p Q) ∧ ∀ j, SelectedAtomicFactor P (Y j)

/-- Forget the particular ordinary and monomial alternatives only after
the field and all its inputs have been selected.
Source: `04-calculus.tex:95–109,245–354`, `11-counting.tex:838–879`. -/
theorem SelectedMappedAtom.charted {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {P Q : RealPacketField Tag F n b}
    (h : SelectedMappedAtom P Q) (r : ChartFramedFieldRecipe P) :
    Nonempty (ChartFramedFieldRecipe Q) := by
  rcases h with ⟨_, _, _, _, src⟩ | ⟨s, Y, p, ⟨op⟩, inputs⟩
  · exact ⟨.functionSource r src⟩
  have recipes (i) : Nonempty (ChartFramedFieldRecipe (Y i)) := by
    rcases inputs i with ⟨_, _, _, _, src⟩ | ⟨_, _, shift, eq⟩
    · exact ⟨.functionSource r src⟩
    · rw [← eq]
      exact ⟨.monomial r shift⟩
  exact ⟨.realPolynomial r op (fun i => (recipes i).some)⟩

/-- Select the bounded-clock atoms with the local transport of their
actual maps on the common chart.
Source: `04-calculus.tex:95–109,223–241,245–354`,
`11-counting.tex:838–879`. -/
def chartFramedAtomSelectionWithSamples
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hsmall : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary) :
    {D : ChartFramedAtomSelection H //
      (∀ i, SelectedMappedAtom D.context.field (D.atom i).field) ∧
      (∀ i, Nonempty (MapSampleTransport (D.atom i).map.val.toLoose))} := by
  classical
  -- Retained initial context: an ordinary ball in the common room, the chart
  -- extension restricted to that ball, and the literal constant-one field.
  let room := Metric.isOpen_iff.mp H.roomOrdinary_open H.point H.roomOrdinary_contains
  let ε : ℝ := room.choose
  have hε : 0 < ε := room.choose_spec.1
  let E := (Hilbert16.OneRateLayers.nonempty_flagChartExtension H.coordinates).some.restrict ε hε
  let Q := Hilbert16.TerminalAtlas.RetainedAtomicContext.ofExtension H E
    (fun _ ht => room.choose_spec.2
      (Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hε.le)) ht))
  let X := Q.toMapContext
  have hctx : Nonempty (ChartFramedFieldRecipe X.field) :=
    ⟨.chartConstant H.coordinates (H.signature.freeNode H.retainedFree).pos E
      H.roomFree_open H.roomFree_subset (H.covered.mono fun _ hq => hq.2)⟩
  have hatom : ∀ i : Fin A.count,
      ∃ Y : AtomicMapAtom X (A.atom i),
        Nonempty (MapSampleTransport Y.map.val.toLoose) ∧ SelectedMappedAtom X.field Y.field := by
    intro i
    cases hi : A.atom i with
    | coordinate j =>
      obtain ⟨Y, sample, s, leaf, p, recipe, factors⟩ := coordinateAtom_map_with_samples H X j
      refine ⟨Y, sample, .inr ⟨s, fun j => (leaf j).field, p.complex, recipe, ?_⟩⟩
      intro t
      rcases factors t with ord | mono
      · obtain ⟨g, U, Gc, _, _, _, _, _, _, hg, src⟩ := ord
        exact .inl ⟨U, Gc, g, hg, src⟩
      · obtain ⟨γ, M, op, _, eq⟩ := mono
        exact .inr ⟨γ, M, op, eq⟩
    | primitive j word =>
      obtain ⟨Y, sample, _, _, _, _, _, _, _, _, _, _, g,
          _, _, _, _, U, Gc, _, _, _, _, _, hg, src⟩ :=
        boundedCallAtom_map_with_samples H X i j word hi (hsmall i j word hi)
      exact ⟨Y, sample, .inl ⟨U, Gc, g, hg, src⟩⟩
    | affineExponential c v =>
      obtain ⟨Y, sample, leaf, γ, M, op, _, eq, recipe, U, Gc, g,
          _, _, _, _, _, _, hg, src⟩ :=
        affineExponentialAtom_map_with_samples H X c v
      refine ⟨Y, sample, .inr ⟨2, fun j => (leaf j).field, _, recipe, ?_⟩⟩
      intro t
      fin_cases t
      · exact .inr ⟨γ, M, op, eq⟩
      · exact .inl ⟨U, Gc, g, hg, src⟩
    | ordinaryAnalytic ar op slot =>
      have hargs := H.ordinary_arguments i
      rw [hi] at hargs
      obtain ⟨Y, sample, _, _, _, _, U, Gc, _, _, _, _, _, hg, src⟩ :=
        ordinaryAnalyticAtom_map_with_samples H X ar op slot hargs
      exact ⟨Y, sample, .inl ⟨U, Gc, _, hg, src⟩⟩
  let Y : ∀ i : Fin A.count, AtomicMapAtom X (A.atom i) := fun i => (hatom i).choose
  have hY : ∀ i, SelectedMappedAtom X.field (Y i).field := fun i => (hatom i).choose_spec.2
  exact ⟨{
    context := X
    context_recipe := hctx.some
    atom := Y
    atom_recipe := fun i => ((hY i).charted hctx.some).some }, hY, fun i => (hatom i).choose_spec.1⟩

/-- Select the bounded-clock context and atoms with their full source formulas
before assembling their packet data.
Source: 04-calculus.tex:90–158,245–354,623–652; 11-counting.tex:838–879. -/
def chartFramedAtomSelectionWithSources
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hsmall : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary) :
    {D : ChartFramedAtomSelection H // ∀ i, SelectedMappedAtom D.context.field (D.atom i).field} :=
  let selected := chartFramedAtomSelectionWithSamples H hsmall
  ⟨selected.val, selected.property.1⟩

/-- Select the bounded-clock context and atoms with their chart-framed constructions
before assembling their packet data.
Source: 04-calculus.tex:90–158,245–354,623–652; 11-counting.tex:838–879. -/
def chartFramedAtomSelection
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hsmall : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary) :
    ChartFramedAtomSelection H :=
  (chartFramedAtomSelectionWithSources H hsmall).val

/-- The selected packet retains the chart-framed constructions of its
literal context and every literal atomic field. -/
theorem exists_atomicMapPackets_chartFramed
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hsmall : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary) :
    ∃ D : TerminalAtomicPacketData A,
      Nonempty (ChartFramedFieldRecipe D.context) ∧
      ∀ i : Fin A.count, Nonempty (ChartFramedFieldRecipe (D.atomic i)) := by
  let D := chartFramedAtomSelection H hsmall
  exact ⟨D.packet, ⟨D.context_recipe⟩, fun i => ⟨D.atom_recipe i⟩⟩

end Hilbert16.TerminalAtlas
