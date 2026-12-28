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
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
import Hilbert16.CleanRoom.Tools.RetestImplicitTransition
import Hilbert16.CleanRoom.Tools.RetestOrdinaryGraph
/-! # The finite coefficient rules of the actual regular square -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The independent-input finite Taylor operations preserve inserted
zero bands and retained signed arrays, including a zero old expression.
The equation arrays are compared before either limiting graph is applied. -/
def RetainedImplicitInputRules (source : RootCertificate P A) : Prop :=
  ∀ {E D : Endpoint source} (p : Retention E D) {TU TW : Type} {q : ℕ} {u : Space q}
    {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
    {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
    (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u),
    (∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x) →
    (∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree) →
    ∀ {tailsU : AmbientCoefficientTails SU} {tailsW : AmbientCoefficientTails SW}
      {basisU : OldImplicitTailBasis SU} {basisW : OldImplicitTailBasis SW}
      (LU : OldImplicitTailLibrary SU tailsU basisU) (LW : OldImplicitTailLibrary SW tailsW basisW),
      p.OldTailRetainedRule LU LW π base ∧ p.OldTailInsertedRule LU LW π base ∧ LW.ZeroRule

#print axioms RetainedImplicitInputRules

end Hilbert16.CleanRoom
