import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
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
import Hilbert16.CleanRoom.Tools.RetestFormalRawExtraction
import Hilbert16.CleanRoom.Tools.RetestFormalTailReads
import Hilbert16.CleanRoom.Tools.RetestImplicitBackgroundInputRules
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
import Hilbert16.CleanRoom.Tools.RetestIndependentOwningSymbols
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The finite array identities of a selected original implicit library -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}

/-- The selected finite coefficient formulas use the arrays of their
own constructed later tails, retaining the actual lateral determinations.
These identities concern the selected recursive library.
Source: 04-calculus.tex:1068–1105,1110–1114. -/
def OldImplicitTailLibrary.SelectedLibraryRawRead (L : OldImplicitTailLibrary S tails basis)
    (symbols : OwningDerivativeSymbols S.context) : Prop :=
  ∀ i j (start : L.start i = j.castSucc) a (sign : Bool),
    (L.atlas (L.childIndex i j start a)).tree.array sign =
      formalRawTaylorCoefficient symbols (L.atlas i).tree j a sign tails

/-- All selected independent coefficient operations read the same full
formal ring before the ordinary graph is substituted.
Source: 04-calculus.tex:1033–1048,1068–1105. -/
def OldImplicitTailLibrary.SelectedImplicitFormalLibrary (L : OldImplicitTailLibrary S tails basis) : Prop :=
  let symbols := retainedSymbols S.context S.contextData
  AmbientCorrectionFormalRead symbols tails ∧ L.SelectedLibraryRawRead symbols

/-- The selected library receipt excludes a nonzero selected child of a
zero old tail. -/
theorem OldImplicitTailLibrary.SelectedLibraryRawRead.zeroRule (L : OldImplicitTailLibrary S tails basis)
    (symbols : OwningDerivativeSymbols S.context) (read : L.SelectedLibraryRawRead symbols) : L.ZeroRule := by
  intro i j start a zero sign ν
  have h : (L.atlas i).tree.array sign = 0 := by
    apply CoefficientArray.ext
    funext g
    exact zero sign g
  rw [read,formalRawTaylorCoefficient_zero _ _ _ _ _ _ h]
  rfl

#print axioms OldImplicitTailLibrary.SelectedLibraryRawRead.zeroRule

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}

/-- The formal compatibility of two selected finite independent
libraries reads the original equation and dependent-background arrays.
The selected coefficient receipts are those of the actual finite grammar.
Source: 04-calculus.tex:1090–1117. -/
def RetainedImplicitInputRulesForSelectedLibraries (source : RootCertificate P A) : Prop :=
  ∀ {E D : Endpoint source} (p : Retention E D) {TU TW : Type} {q : ℕ} {u : Space q}
    {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
    {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
    (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u),
    (∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x) →
    (∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree) →
    p.IndependentBackgroundArrays SU SW π base →
    ∀ {tailsU : AmbientCoefficientTails SU} {tailsW : AmbientCoefficientTails SW}
      {basisU : OldImplicitTailBasis SU} {basisW : OldImplicitTailBasis SW}
      (LU : OldImplicitTailLibrary SU tailsU basisU) (LW : OldImplicitTailLibrary SW tailsW basisW),
      LU.SelectedImplicitFormalLibrary → LW.SelectedImplicitFormalLibrary →
      p.OldTailRetainedRule LU LW π base ∧ p.OldTailInsertedRule LU LW π base ∧ LW.ZeroRule

end Hilbert16.CleanRoom
