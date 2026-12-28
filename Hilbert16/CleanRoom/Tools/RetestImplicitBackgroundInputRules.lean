import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitActualRules
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
/-! # Independent implicit Taylor identities with retained dependent backgrounds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The current dependent logarithms are read from their original signed
background arrays, including their ordinary dependence before substitution.
Source: 04-calculus.tex:1012–1105. -/
def Retention.IndependentBackgroundArrays
    {E D : Endpoint source} (p : Retention E D) {TU TW : Type} {q : ℕ} {u : Space q}
    {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
    (SU : RealSquarePacketSystem PU) (SW : RealSquarePacketSystem PW)
    (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u) : Prop :=
  ∀ l, l ∉ range E.F.freeNode →
    p.IndependentArrays π base (SU.context.backgroundAtlas l).tree (SW.context.backgroundAtlas (p.node l)).tree

/-- The finite differentiated implicit rule uses both the retained equation
arrays and the retained dependent-background arrays of the actual original
regular square. The same formal operations preserve signed identities and
inserted zero bands. Source: 04-calculus.tex:1068–1105. -/
def RetainedImplicitInputRulesWithBackgrounds (source : RootCertificate P A) : Prop :=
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
      p.OldTailRetainedRule LU LW π base ∧ p.OldTailInsertedRule LU LW π base ∧ LW.ZeroRule

end Hilbert16.CleanRoom
