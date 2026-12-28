import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestFormalTailReads
import Hilbert16.CleanRoom.Tools.RetestImplicitBackgroundInputRules
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
import Hilbert16.CleanRoom.Tools.RetestIndependentMonomialFull
import Hilbert16.CleanRoom.Tools.RetestIndependentPullbackInjective
import Hilbert16.CleanRoom.Tools.RetestIndependentScaleFactors
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentSymbolDescent
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The retained actual ambient owning symbols of the original regular square -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {TU TW : Type}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}

/-- The selected actual owning symbols retain every signed coefficient
in both independent unknown directions. The original dependent background
arrays determine the current scale factors used in their finite recursion. -/
theorem independentOwningSymbols_of_backgrounds
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (bg : p.IndependentBackgroundArrays SU SW π base) :
    p.IndependentOwningSymbols π base (retainedSymbols SU.context SU.contextData)
      (retainedSymbols SW.context SW.contextData) := by
  have background (l : Fin E.m) (dep : l ∉ range E.F.freeNode) :=
    (p.independentArrays_iff_series π base _ _).mp (bg l dep)
  have injective := p.independentCoefficientPullback_injective π base select
  have monomial := fun γ sign => p.independentTaylorTree_retained π base injective γ background sign
  intro sign slot j imaginary
  exact p.independentSymbols_series_of_scale_factors π base SU.contextData SW.contextData slot imaginary select background
    (fun i _ => p.independentRetainedScaleSeries_of_monomial π base SU.contextData SW.contextData background monomial i) j sign

#print axioms independentOwningSymbols_of_backgrounds

end Hilbert16.CleanRoom.Retention

namespace Hilbert16.CleanRoom
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

/-- The two actual full formal reads of independently evaluated original
tails. They retain the same ambient symbol construction as differentiation. -/
def AmbientImplicitFormalReads : Prop :=
  ∀ {T : Type} {M N K Q : ℕ} {G : FlagSignature M K} {a : Space N} {v : Space Q}
    {R : OrdinaryImplicitProblem T G N Q a v} (S : RealSquarePacketSystem R) (tails : AmbientCoefficientTails S),
    AmbientCorrectionFormalRead (retainedSymbols S.context S.contextData) tails ∧
      RawTaylorFormalRead (retainedSymbols S.context S.contextData) tails

/-- The full retained-background implicit coefficient rule follows from
the actual original ambient correction and raw Taylor array reads. -/
theorem retainedImplicitInputRulesWithBackgrounds_of_formalReads (reads : AmbientImplicitFormalReads) :
    RetainedImplicitInputRulesWithBackgrounds source := by
  intro E D p TU TW q u PU PW SU SW π base select eqs bg tailsU tailsW basisU basisW LU LW
  obtain ⟨correctionU,rawU⟩ := reads SU tailsU
  obtain ⟨correctionW,rawW⟩ := reads SW tailsW
  let symbolsU := retainedSymbols SU.context SU.contextData
  let symbolsW := retainedSymbols SW.context SW.contextData
  exact ⟨p.oldTailRetainedRule_of_formal π base symbolsU symbolsW select eqs
      (p.independentOwningSymbols_of_backgrounds π base select bg) correctionU correctionW rawU rawW,
    p.oldTailInsertedRule_of_formal π base symbolsW eqs correctionW rawW,
    LW.zeroRule_of_formal symbolsW rawW⟩

#print axioms retainedImplicitInputRulesWithBackgrounds_of_formalReads

end Hilbert16.CleanRoom
