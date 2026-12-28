import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameAtomSelectionSources
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.FieldPropertyTransport
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers
open Hilbert16.TerminalModels.TerminalRecipe

/-- Select the actual frame atoms with their finite construction data.
Source: 11-counting.tex:838–879; 04-calculus.tex:90–158,245–354,623–652. -/
theorem atomicFramePackets_with_finite_provenance_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ D : TerminalFrameAtomicPacketData A,
      Nonempty (FiniteFieldRecipe D.context) ∧
      ∀ i : Fin A.count, Nonempty (FiniteFieldRecipe (D.atomic i)) := by
  classical
  obtain ⟨X, ⟨hXsource⟩, Y, hsource, D, hm, hk, hn, hF, hb, _, hTag, hX, hY⟩ :=
    atomicFrameSelection_with_sources_exists H hlarge
  let hXrecipe : FiniteFieldRecipe X.field := .primitive hXsource
  have hYrecipe : ∀ i : Fin A.count, Nonempty (FiniteFieldRecipe (Y i).field) := by
    intro i
    rcases hsource i with hprimitive | hordinary | hpolynomial
    · obtain ⟨hprimitive⟩ := hprimitive
      exact ⟨.primitive hprimitive⟩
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
  let HasRecipe : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n},
      RealPacketField Tag F n b → Prop := fun P => Nonempty (FiniteFieldRecipe P)
  refine ⟨D, ?_, ?_⟩
  · exact realPacketField_property_of_metadata (@HasRecipe)
      hm hk hn hF hb hTag hX ⟨hXrecipe⟩
  · intro i
    exact realPacketField_property_of_metadata (@HasRecipe)
      hm hk hn hF hb hTag (hY i) (hYrecipe i)

end Hilbert16.RawPackets
