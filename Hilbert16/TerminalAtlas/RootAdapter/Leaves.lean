import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.MappedAtoms
import Hilbert16.TerminalAtlas.RootAdapter.Expressions
import Hilbert16.TerminalModels.Pending.TerminalRecipe.OrdinarySourceAnalyticDomain
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # The selected primitive and ordinary leaves on the starting chart

Read the two arrays and the independent real function from the same
field. The library used in the coefficient test is the library of its
original primitive substitution.
Source: `04-calculus.tex:90–122,185–241,1107–1117`, `11-counting.tex:838–894`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom Hilbert16.OneRateLayers Hilbert16.RawPackets
open Hilbert16.TerminalModels.TerminalRecipe
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}

/-- Take the primitive coefficient table from the same library at
every substitution and derivative word.
Source: `04-calculus.tex:90–122,1107–1117`, `11-counting.tex:863–894`. -/
def table (L : RetestablePrimitiveLibrary model) : PrimitiveTable model :=
  fun m n k F b C input word => (L.packet m n k F b C input word).core.tree.array

/-- Each pair of table entries is related by the library's one descent
diagram for that retest. Both chart frames and the coefficient identities
are available before the scalar is assembled.
Source: `04-calculus.tex:90–122,1107–1117`, `11-counting.tex:881–894`. -/
theorem valid_table (L : RetestablePrimitiveLibrary model) : (table L).Valid := by
  refine ⟨L.chart_frame, ?_⟩
  intro m n k m' n' k' F F' b b' C D A A' R word
  obtain ⟨T⟩ := L.descent m n k m' n' k' F F' b b' C D A A' R word
  exact ⟨T.Context, T.sourceContext, T.targetContext, T.extraction, T.insertion_identity,
    T.ordinary_identity, T.increments_identity, T.coefficient_identity⟩

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {P Q : RealPacketField Tag F n b}

/-- One actual call, with all independent arguments retained before
any use of the graph equations.
Source: `04-calculus.tex:90–122`, `11-counting.tex:863–871`. -/
theorem primitive {Y : RealPacketField (FlagLift F) F n b}
    (c : PrimitiveChartFieldConstruction C Y) :
    (RootExpression.primitive c.model c.input c.word).realizes Y := by
  refine Eq.mpr (congrArg (fun Z : RealPacketField (FlagLift F) F n b =>
    (RootExpression.primitive c.model c.input c.word).realizes Z) c.field_eq) ?_
  constructor
  · rw [RootExpression.built]
    exact ⟨table c.library, valid_table c.library, c.canonical_array,
      c.extension, c.freeRoom, c.packet, c.packet.core.ordinaryDomain, c.packet.core.freeDomain,
      inside_self c.packet.core, PrimitiveTable.cutFreeTails_self c.packet.core,
      heq_of_eq (recut_self c.packet.core (inside_self c.packet.core)).symm⟩
  · intro x hx
    rw [RootExpression.eval]
    exact congrArg Complex.re ((c.packet.core.realFunction_identity x hx).symm.trans
      (c.packet.actual_jet x hx))

/-- The selected ordinary source has a fixed analytic germ and gives
that function on every representative of the actual central atlas.
Source: `04-calculus.tex:95–109,185–241`, `11-counting.tex:853–871`. -/
theorem ordinary (C : RealFlagCoordinates F n b) (src : SelectedOrdinaryAtom P Q) :
    ∃ f : RootExpression C, f.realizes Q := by
  obtain ⟨U, G, g, hg, h⟩ := src
  obtain ⟨op, hol, val⟩ := ordinaryFunctionSource_analytic_domain h
  have germ : ∀ᶠ t in 𝓝 b, G (fun i => (t i : ℂ)) = (g t : ℂ) := by
    filter_upwards [Q.core.ordinaryDomain_open.mem_nhds Q.core.ordinary_contains] with t ht
    exact (val t ht).2
  obtain ⟨_, _, real, central, _, zero, other, _⟩ := h.1
  let f : RootExpression C := .analytic g G (ordinarySourceAnalyticDomain G) hg op
    (val _ Q.core.ordinary_contains).1 hol germ
  refine ⟨f, ?_, ?_⟩
  · simp only [f, RootExpression.built]
    have hOrd : RootExpression.ordinary g G hg Q.core := ⟨central, zero, other⟩
    exact ⟨hOrd, fun r x hx => hOrd.analytic_at r x hx⟩
  · intro x hx
    simp only [f, RootExpression.eval]
    exact real x hx

/-- The two kinds of factors of a converted coordinate or exponential
use the original chart, even when the polynomial has repeated entries.
Source: `04-calculus.tex:245–354`, `11-counting.tex:838–862`. -/
theorem factor (flag : FieldFlagIdentity P C) (src : SelectedAtomicFactor P Q) :
    ∃ f : RootExpression C, f.realizes Q := by
  rcases src with h | ⟨γ, M, op, eq⟩
  · exact ordinary C h
  · subst Q
    exact ⟨.monomial γ, monomial flag op⟩

/-- Convert the selected atom before lifting its residual polynomial.
Source: `04-calculus.tex:95–109,185–241,245–354`, `11-counting.tex:838–871`. -/
theorem mapped (flag : FieldFlagIdentity P C) (src : SelectedMappedAtom P Q) :
    ∃ f : RootExpression C, f.realizes Q := by
  rcases src with h | ⟨s, Y, p, ⟨op⟩, inputs⟩
  · exact ordinary C h
  · choose fs hs using fun i => factor flag (inputs i)
    exact ⟨.polynomial p fs, polynomial op fs hs⟩

/-- The primitive context carries the chart's logarithm, the background
atlas and the first-band mark on the actual real domain.
Source: `04-calculus.tex:93–122,141–173,839–855`, `11-counting.tex:838–871`. -/
theorem primitive_frame {Y : RealPacketField (FlagLift F) F n b}
    (c : PrimitiveChartFieldConstruction C Y) : RootFrame C Y.core := by
  rw [c.field_eq]
  refine ⟨rfl, c.extension, c.packet.regular, heq_of_eq c.packet.logarithm_frame,
    heq_of_eq c.packet.backgroundAtlas_frame, ?_⟩
  intro x _
  exact heq_of_eq (congrFun c.packet.realLift_frame x)

end Hilbert16.TerminalAtlas.RootAdapter
