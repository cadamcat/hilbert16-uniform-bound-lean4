import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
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
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.AffineExponentialAtomMap
import Hilbert16.RawPackets.Pending.AtomicMapPackets
import Hilbert16.RawPackets.Pending.BoundedCallAtomFrame
import Hilbert16.RawPackets.Pending.CoordinateAtomMap
import Hilbert16.RawPackets.Pending.OrdinaryAnalyticAtomFrame
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.InitialChartField
import Hilbert16.TerminalAtlas.InitialChartFieldOf
import Hilbert16.TerminalAtlas.RetainedAtomicContext
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.InitialContextPolynomial
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Finite construction of bounded-clock atomic packets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers Hilbert16.RawPackets

/- Proof sketch. Start with retainedAtomicContext H, whose literal initial
field has the empty-input constant-one polynomial recipe. Choose atoms using
coordinateAtom_map_with_source, boundedCallAtom_map_with_source,
affineExponentialAtom_map_with_source and ordinaryAnalyticAtom_map_with_source.
Build the same-field recipes, then use atomicMapPacketsOfAtoms on those atoms.
Source: 04-calculus.tex:90–158,245–354,623–652; 11-counting.tex:838–879. -/
/-- Select bounded-clock atomic packets together with the finite constructions
of their actual context and every actual atomic field. -/
theorem exists_atomicMapPackets_finiteProvenance
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hsmall : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary) :
    ∃ D : TerminalAtomicPacketData A,
      Nonempty (FiniteFieldRecipe D.context) ∧
      ∀ i : Fin A.count, Nonempty (FiniteFieldRecipe (D.atomic i)) := by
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
  have hctx : Nonempty (FiniteFieldRecipe X.field) := by
    obtain ⟨recipe⟩ := initialChartFieldOf_polynomialRecipe H.coordinates
      (H.signature.freeNode H.retainedFree).pos E
      H.roomFree_open H.roomFree_subset
      (H.covered.mono fun _ hq => hq.2)
    exact ⟨FiniteFieldRecipe.realPolynomial recipe (fun j => Fin.elim0 j)⟩
  have hatom : ∀ i : Fin A.count,
      ∃ Y : AtomicMapAtom X (A.atom i), Nonempty (FiniteFieldRecipe Y.field) := by
    intro i
    obtain ⟨hctxTerm⟩ := hctx
    cases hi : A.atom i with
    | coordinate j =>
      obtain ⟨Y, _s, leaf, _p, hrecipe, hsource⟩ := coordinateAtom_map_with_source H X j
      obtain ⟨recipe⟩ := hrecipe
      have hleaf (t : Fin _) : Nonempty (FiniteFieldRecipe (leaf t).field) := by
        rcases hsource t with hord | hmon
        · obtain ⟨_f, _U, _V, _, _, _, _, _, _, _hf, hsrc⟩ := hord
          exact ⟨FiniteFieldRecipe.functionSource hctxTerm hsrc⟩
        · obtain ⟨_γ, _N, C, _, hC⟩ := hmon
          exact ⟨hC ▸ FiniteFieldRecipe.monomial C⟩
      exact ⟨Y, ⟨FiniteFieldRecipe.realPolynomial recipe
        (fun t => Classical.choice (hleaf t))⟩⟩
    | primitive j word =>
      obtain ⟨Y, _arguments, _, _, _room, _, _, _extension, _, _, _D, _g,
          _, _, _, _, _U, _Gc, _, _, _, _, _, _hg, hsrc⟩ :=
        boundedCallAtom_map_with_source H X i j word hi (hsmall i j word hi)
      exact ⟨Y, ⟨FiniteFieldRecipe.functionSource hctxTerm hsrc⟩⟩
    | affineExponential c v =>
      obtain ⟨Y, leaf, _γ, _N, C, _, hC, hrecipe, _U, _V, _f,
          _, _, _, _, _, _, _hf, hsrc⟩ :=
        affineExponentialAtom_map_with_source H X c v
      obtain ⟨recipe⟩ := hrecipe
      have hleaf (t : Fin 2) : Nonempty (FiniteFieldRecipe (leaf t).field) := by
        fin_cases t
        · exact ⟨hC ▸ FiniteFieldRecipe.monomial C⟩
        · exact ⟨FiniteFieldRecipe.functionSource hctxTerm hsrc⟩
      exact ⟨Y, ⟨FiniteFieldRecipe.realPolynomial recipe
        (fun t => Classical.choice (hleaf t))⟩⟩
    | ordinaryAnalytic ar op slot =>
      have hargs := H.ordinary_arguments i
      rw [hi] at hargs
      obtain ⟨Y, _args, _, _, _, _U, _Gc, _, _, _, _, _, _hg, hsrc⟩ :=
        ordinaryAnalyticAtom_map_with_source H X ar op slot hargs
      exact ⟨Y, ⟨FiniteFieldRecipe.functionSource hctxTerm hsrc⟩⟩
  let Y : ∀ i : Fin A.count, AtomicMapAtom X (A.atom i) := fun i => (hatom i).choose
  have hY : ∀ i, Nonempty (FiniteFieldRecipe (Y i).field) := fun i => (hatom i).choose_spec
  refine ⟨atomicMapPacketsOfAtoms H X Y, ?_, ?_⟩
  · rw [atomicMapPacketsOfAtoms_context]
    exact hctx
  · intro i
    rw [atomicMapPacketsOfAtoms_atomic]
    exact hY i

end Hilbert16.TerminalModels.TerminalRecipe
