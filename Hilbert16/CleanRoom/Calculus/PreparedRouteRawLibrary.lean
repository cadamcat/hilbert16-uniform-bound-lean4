import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
/-! # The prepared raw library on a selected regular graph -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint

/-- Later authorization is evaluated in the independent coordinates of
the corresponding chart. -/
abbrev LaterWordsFamily :=
  ∀ {m n k : ℕ} {b : Space n}, PacketRequest m n k b → PacketRequest m n k b → Prop

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section PreparedRawPayload

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q d w : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}
  (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)

/-- The evaluated list has a prepared record on the actual graph slots.
Source: `04-calculus.tex:210–241,663–673,1068–1105`. -/
def PreparedRawLibrary (graph : LiftedImplicitGraph S R₀ branch)
    (raw : Fin (d + 1 + w) → RealPacketField Tag F (n + q) (Fin.append b u)) : Prop :=
  ∃ Z : Fin (d + 1 + w) → PacketCore graph.Lift F n b,
    PreparedRecorded LaterWords (Z 0) Z ∧ SharedFrame Z ∧ (∀ i, PulledSlot graph (raw i) (Z i)) ∧ WideFrame (Z 0)

end PreparedRawPayload

section PreparedRawLibraryReader

open Filter Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.EliminationCharts Hilbert16.LocalElimination

variable {q d w : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}
  {Gx : LiftedImplicitGraph S R₀ branch}
  {old : Fin (d + 1 + w) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

namespace PreparedRawLibrary

variable (h : PreparedRawLibrary LaterWords Gx old)

end PreparedRawLibrary

end PreparedRawLibraryReader

section PreparedRawReady

open Filter Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.EliminationCharts Hilbert16.LocalElimination

variable {d : ℕ} (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)

/-- The realized context is positive and the raw slots share its
prepared record, determinations and real domain.
Source: `04-calculus.tex:95–109,223–241,1068–1105`. -/
def PreparedRawReady (Y : Fin (d + 1) → RealPacketField Tag F n b) : Prop :=
  PreparedRecorded LaterWords (Y 0).core (fun i => (Y i).core) ∧ (Y 0).Positive ∧
    Compatible (Y 0).core (fun i => (Y i).core) ∧
    ∀ i, (Y i).core.realDomain = (Y 0).core.realDomain

section Context

variable {q w : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}
  {Gx : LiftedImplicitGraph S R₀ branch}

variable {old : Fin (d + 1 + w) → RealPacketField Tag F (n + q) (Fin.append b u)}

end Context

variable {q w : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}
  {Gx : LiftedImplicitGraph S R₀ branch}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}
  {fs : Fin w → PacketFormula (d + 1) (n + q) m k}
  {formed : (Stage.evaluateList Y B fs).isSome}

end PreparedRawReady

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
