import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OwningRoomsData
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Admitted samples of fixed implicit graph functions

The inner and outer numerical root rooms identify actual graph germs.
Coverage requirements use those rooms, rather than all representatives
that an arbitrary larger lifted graph function might contain.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem}

/-- An actual inner or outer numerical root sample, including the
ordinary terminal outer level. No proxy existence flag is used.
Source: 04-calculus.tex:795–855,889–939,1006–1087. -/
inductive AdmittedImplicitGraphSample (G : LiftedImplicitGraph S R B) :
    (sign : Bool) → (p : Fin (m + 1)) → G.Lift → ComplexSpace (n + k) → Type 1
  | inner {O : PacketRequest m n k b} {U : PacketTest F n b O}
      {sign : Bool} {band : Fin m} {z : ℂ} {budget : ℝ}
      {selected : FiniteOwningTruncations P sign band budget}
      {N r broadOrder : ℕ} {M L broadConstant C precision : ℝ}
      (V : ActualFiniteOwningPair S R B U sign band z budget selected N r broadOrder
        M L broadConstant C precision) (D : ActualGraphRoomRepresentation G V) :
      AdmittedImplicitGraphSample G sign band.castSucc
        ((G.atDepth sign band.castSucc).tag D.inner) (U.input z)
  | outer {O : PacketRequest m n k b} {U : PacketTest F n b O}
      {sign : Bool} {band : Fin m} {z : ℂ} {budget : ℝ}
      {selected : FiniteOwningTruncations P sign band budget}
      {N r broadOrder : ℕ} {M L broadConstant C precision : ℝ}
      (V : ActualFiniteOwningPair S R B U sign band z budget selected N r broadOrder
        M L broadConstant C precision) (D : ActualGraphRoomRepresentation G V) :
      AdmittedImplicitGraphSample G sign (owningTailStart band)
        ((G.atDepth sign (owningTailStart band)).tag D.outer) (U.input z)

/-- Every admitted sample has the actual joint graph representative
supplied by its numerical room. -/
def AdmittedImplicitGraphSample.representative {G : LiftedImplicitGraph S R B}
    {sign : Bool} {p : Fin (m + 1)} {lift : G.Lift} {y : ComplexSpace (n + k)}
    (a : AdmittedImplicitGraphSample G sign p lift y) :
    VectorRepresentativeAt (G.atDepth sign p) lift y := by
  cases a with
  | inner V D => exact ⟨D.inner, D.inner_contains, rfl⟩
  | outer V D => exact ⟨D.outer, D.outer_contains, rfl⟩

/-- Original scalar samples on an admitted root supply every
independently differentiated scalar pullback germ. -/
theorem AdmittedImplicitGraphSample.scalar {G : LiftedImplicitGraph S R B}
    {sign : Bool} {p : Fin (m + 1)} {lift : G.Lift} {y : ComplexSpace (n + k)}
    (a : AdmittedImplicitGraphSample G sign p lift y)
    (f : LiftedFunction Tag ((n + q) + k))
    (r : RepresentativeAt f (G.erase lift) (ordinaryGraphInput y a.representative.value)) :
    Nonempty (RepresentativeAt ((G.atDepth sign p).pullback G.erase f) lift y) :=
  ⟨a.representative.pullback r⟩

#print axioms AdmittedImplicitGraphSample.representative
#print axioms AdmittedImplicitGraphSample.scalar

end Hilbert16.Blueprint
