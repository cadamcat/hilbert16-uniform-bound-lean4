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
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.MappedAtoms
import Hilbert16.TerminalAtlas.RootAdapter.Expressions
import Hilbert16.TerminalAtlas.RootAdapter.Leaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ConstructedScalarOccurrences
import Hilbert16.TerminalModels.Pending.TerminalRecipe.OrdinarySourceAnalyticDomain
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # The selected original mapped recipe before any chart extension

The ordinary germ, displayed monomial or polynomial is fixed on the
starting chart, together with the actual old operand occurrence.
Every later replay uses this same choice.
Source: `04-calculus.tex:185–241,245–354,1107–1137`, `11-counting.tex:838–894`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.TerminalAtlas Hilbert16.TerminalModels.TerminalRecipe
open Hilbert16.EliminationCharts Hilbert16.PacketCalculus
open scoped Topology
open Refinement

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {P Y : RealPacketField Tag F n b}

/-- The selected mapped recipe fixes the original expression and its
actual operand occurrence. Each alternative retains the relevant source
for replaying an arbitrary eligible chart extension. -/
inductive SelectedMappedRecipe (P : RealPacketField Tag F n b) :
    (Y : RealPacketField Tag F n b) → (f : RootExpression C) → Occurrences Tag f → Type 1
  | analytic {Y : RealPacketField Tag F n b}
      {g : Space n → ℝ} {G : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
      {hg : AnalyticAt ℝ g b} {op : IsOpen U} {atBase : (fun i => (b i : ℂ)) ∈ U}
      {hol : AnalyticOnNhd ℂ G U} {germ : ∀ᶠ t in 𝓝 b, G (fun i => (t i : ℂ)) = (g t : ℂ)}
      (source : (RootExpression.analytic (C := C) g G U hg op atBase hol germ).realizes Y) :
      SelectedMappedRecipe P Y (.analytic g G U hg op atBase hol germ) ⟨()⟩
  | monomial {γ : Space m} {M : MonomialPacket P.core γ}
      (source : MonomialFieldConstruction P γ M) :
      SelectedMappedRecipe P source.field (.monomial γ) ⟨()⟩
  | polynomial {r : ℕ} (X : Fin r → RealPacketField Tag F n b) {Y : RealPacketField Tag F n b}
      (p : PacketPolynomial r) (source : RealPolynomialRecipe P X p Y)
      (f : Fin r → RootExpression C) (w : ∀ i, Occurrences Tag (f i))
      (children : ∀ i, SelectedMappedRecipe P (X i) (f i) (w i)) :
      SelectedMappedRecipe P Y (.polynomial p f) ⟨fun i => (X i).core,w⟩

/-- On the original chart the selected recipe realizes its given syntax
on the chosen cores, including the actual polynomial operands. -/
theorem SelectedMappedRecipe.realizes {f : RootExpression C} {w : Occurrences Tag f}
    (recipe : SelectedMappedRecipe P Y f w) (flag : FieldFlagIdentity P C) :
    f.realizes Y ∧ RealizesAt f w Y.core := by
  induction recipe with
  | analytic source => exact ⟨source,source.1⟩
  | monomial source =>
    have real := RootAdapter.monomial flag source
    exact ⟨real,real.1⟩
  | polynomial X p source f w children ih =>
    have real := fun i => (ih i).1
    exact ⟨RootAdapter.polynomial source f real,
      realizesAt_of_polynomial_recipe source f w (fun i => (ih i).2)
        (fun i => (RootAdapter.core_value (real i)).2)⟩

/-- The selected ordinary germ fixes the exact analytic expression on
the given original packet, independent of the later choice of chart.
Source: `04-calculus.tex:185–241`, `11-counting.tex:853–871`. -/
theorem exists_selectedMappedOrdinary (C : RealFlagCoordinates F n b)
    (source : SelectedOrdinaryAtom P Y) :
    ∃ (f : RootExpression C) (w : Occurrences Tag f), Nonempty (SelectedMappedRecipe P Y f w) := by
  obtain ⟨U,G,g,hg,src⟩ := source
  obtain ⟨op,hol,val⟩ := ordinaryFunctionSource_analytic_domain src
  have germ : ∀ᶠ t in 𝓝 b, G (fun i => (t i : ℂ)) = (g t : ℂ) := by
    filter_upwards [Y.core.ordinaryDomain_open.mem_nhds Y.core.ordinary_contains] with t ht
    exact (val t ht).2
  obtain ⟨_,_,real,central,_,zero,other,_⟩ := src.1
  let f : RootExpression C := .analytic g G (ordinarySourceAnalyticDomain G) hg op
    (val _ Y.core.ordinary_contains).1 hol germ
  have ordinary : RootExpression.ordinary g G hg Y.core := ⟨central,zero,other⟩
  have built : f.built Y.core := ⟨ordinary,fun r x hx => ordinary.analytic_at r x hx⟩
  exact ⟨f,⟨()⟩,⟨.analytic ⟨built,real⟩⟩⟩

/-- The exact mapped atom supplies its original occurrence before an
extension is chosen.
Source: `04-calculus.tex:185–241,245–354`, `11-counting.tex:838–871`. -/
theorem exists_selectedMappedRecipe (C : RealFlagCoordinates F n b)
    (source : SelectedMappedAtom P Y) :
    ∃ (f : RootExpression C) (w : Occurrences Tag f), Nonempty (SelectedMappedRecipe P Y f w) := by
  rcases source with ordinary | ⟨r,X,p,⟨recipe⟩,factors⟩
  · exact exists_selectedMappedOrdinary C ordinary
  have factor (i : Fin r) :
      ∃ (f : RootExpression C) (w : Occurrences Tag f), Nonempty (SelectedMappedRecipe P (X i) f w) := by
    rcases factors i with ordinary | ⟨γ,M,monomial,equality⟩
    · exact exists_selectedMappedOrdinary C ordinary
    · rw [← equality]
      exact ⟨.monomial γ,⟨()⟩,⟨.monomial monomial⟩⟩
  choose f w children using factor
  exact ⟨.polynomial p f,⟨fun i => (X i).core,w⟩,
    ⟨.polynomial X p recipe f w (fun i => (children i).some)⟩⟩

#print axioms SelectedMappedRecipe.realizes
#print axioms exists_selectedMappedOrdinary
#print axioms exists_selectedMappedRecipe

end Hilbert16.CleanRoom.Joint
