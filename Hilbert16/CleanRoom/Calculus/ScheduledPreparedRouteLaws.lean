import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Formula and regular solution along a finite history -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}

/-- Each well-formed formula on a reached product has a reading
on a common scheduled restriction. Source: `04-calculus.tex:185–241,623–652`. -/
def ScheduledPreparedFormationOn (source : RootCertificate P A) : Prop :=
  ∀ {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
    {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core},
    ScheduledPreparedRawStack source free Y B →
    ∀ f : PacketFormula (d + 1) n m k, Stage.wellFormed Y B f →
      Nonempty (ScheduledPreparedState.Reading Y B (f.value Y))

/-- At each reached regular square one selected graph carries all
the original slots and the projected reference clock.
Source: `04-calculus.tex:210–241,663–694,927–939,1018–1087`. -/
def ScheduledPreparedSolvesReachedSquares (source : RootCertificate P A) : Prop :=
  ∀ {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
    {free : Fin k₀ ↪o Fin k} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {B : PacketRegimeWitness (Y 0).core} (H : ScheduledPreparedChain source free Y B)
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx),
    Nonempty (ScheduledPreparedRegularStep (Stage.system Y idx H.solverReady reg) Y B)

/-- Both operations extend the finite calculation with retained occurrences
on the selected product. Source: `04-calculus.tex:185–241,1089–1105`. -/
structure ScheduledPreparedRouteLaws (source : RootCertificate P A) : Prop where
  formation : ScheduledPreparedFormationOn source
  solves : ScheduledPreparedSolvesReachedSquares source

#print axioms ScheduledPreparedRouteLaws

end Hilbert16.CleanRoom.Route
