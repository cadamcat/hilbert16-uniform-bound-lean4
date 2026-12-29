import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.CleanRoom.Calculus.RetestSeries
/-! # The retained full formal arrays of implicit tail grafts -/

noncomputable section

namespace Hilbert16.Blueprint
open Set Classical

/-- Remove the just extracted owning coordinate from a later-tail
exponent, keeping all other coordinates fixed. -/
def resetOwningExponent {m : ℕ} (j : Fin m) (ν : Retest.FlagExponent m) : Retest.FlagExponent m :=
  exponentOfCoordinates m (Function.update (exponentCoordinates m ν) j 0)

@[simp] theorem resetOwningExponent_coordinates {m : ℕ} (j : Fin m) (ν : Retest.FlagExponent m) :
    exponentCoordinates m (resetOwningExponent j ν) = Function.update (exponentCoordinates m ν) j 0 := by
  rw [resetOwningExponent,exponentCoordinates_ofCoordinates]

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {G : LiftedImplicitGraph S R B} {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
  {L : OldImplicitTailLibrary S tails basis}

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

end Hilbert16.CleanRoom.Retention
