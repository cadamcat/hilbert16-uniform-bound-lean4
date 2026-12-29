import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.Calculus.RateFamily
/-! # The solved list of a regular square and its parts

A regular square of a history is solved in independent parts. The comparison graph is there. The scalars of
an old list are read on it with their arrays, and the new list has the estimates of its served requests as
soon as the old list has them. A list with these estimates over a wide frame has a joint law. Together they
give the solution with all old raw expressions.
Source: `04-calculus.tex:34–77,210–241,663–673,943–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

namespace JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

end JointGrowth

section Solved

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}

/-- A finite old list read on one graph: the pulled back scalars with one frame and with the calculated
arrays, and the law of the finite list of them over a served chart of their frame whose rooms are served below one
ceiling of the angles: the service, the coherence order and the answered requests.
Source: `04-calculus.tex:210–241,663–673,943–1105`. -/
structure SolvedList (G : LiftedImplicitGraph S R branch) {s : ℕ} [NeZero s]
    (old : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)) where
  core : Fin s → PacketCore G.Lift F n b
  slots : ∀ i, Stage.PulledSlot G (old i) (core i)
  atlas : ∀ i, (core i).backgroundAtlas = (core 0).backgroundAtlas
  background : ∀ i, (core i).background = (core 0).background
  logarithm : ∀ i, (core i).logarithm = (core 0).logarithm
  domain : ∀ i, (core i).realDomain = (core 0).realDomain
  free : ∀ i, (core i).freeDomain = (core 0).freeDomain
  regime : Nonempty (PacketRegimeWitness (core 0))
  arrays : ∀ i, (old i).Positive → Stage.CalculatedScalar G (old i) (core i)
  backgrounds : Stage.CalculatedBackgrounds G (core 0)
  chart : ServedChart (core 0)
  near : Set (ComplexSpace n)
  order : ℕ
  law : JointGrowth.FiniteListLaw chart near order fun i =>
    { core := core i
      backgroundAtlas_frame := atlas i
      background_frame := background i
      logarithm_frame := logarithm i
      realLift_frame := (slots i).lift.trans (slots 0).lift.symm
      freeDomain_frame := free i }
  one : JointGrowth.OneCeilingRooms chart near
  cofinal : Stage.RoomCofinal S.context (core 0)

namespace SolvedList

variable {G : LiftedImplicitGraph S R branch} {s : ℕ} [NeZero s]
  {old : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)} (Z : SolvedList G old)

end SolvedList

/-- An old list contains the equations of a square, on its own real room. The defects of the solved coordinates
have the sources of the equations, so the equations are estimated together with the list.
Source: `04-calculus.tex:223–241,663–673,943–1016`. -/
def CarriesEquations (P : OrdinaryImplicitProblem Tag F n q b u) {s : ℕ}
    (old : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)) : Prop :=
  ∀ c, ∃ (e : Fin s) (inside : Inside (P.equation c) (old e).core.ordinaryDomain (old e).core.freeDomain),
    (old e).core = recut (P.equation c) _ _ inside

/-- An old list contains the context of a square, on its own real room. The re-expanded coefficients read the owning
derivative symbols of the context, so they are estimated together with the list.
Source: `04-calculus.tex:223–241,663–673,943–1016`. -/
def CarriesContext (S : RealSquarePacketSystem P) {s : ℕ}
    (old : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)) : Prop :=
  ∃ (e : Fin s) (inside : Inside S.context (old e).core.ordinaryDomain (old e).core.freeDomain),
    (old e).core = recut S.context _ _ inside

end Solved

namespace StageHistory

variable {Tag₀ Tag : Type} {m₀ k₀ n₀ m n k q d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {u : Space q}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

end StageHistory

end Hilbert16.CleanRoom
