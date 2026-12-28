import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.PrefixSupport
/-! # Retention through elementary operations without negative powers -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d t : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace PlainExtension

theorem store (H : ScheduledPreparedChain source free Y B)
    (f : PacketFormula (d+1) n m k) (valid : Stage.wellFormed Y B f)
    (read : ScheduledPreparedState.Reading Y B (value Y f))
    (pos : (read.next.fields read.slot).Positive) (safe : ∀ γ ∈ f.Monomials, 0 ≤ exponentOfCoordinates m γ) :
    PlainExtension H.endpoint (H.absorb f valid read pos).endpoint read.storedMap.map
      read.storedMap.subsequence read.storedMap.strictMono :=
  append (.absorb f) (.store f safe) rfl

theorem solve {q : ℕ} {u : Space q}
    {Y : Fin (d+1) → RealPacketField Tag F (n+q) (Fin.append b u)}
    {B : PacketRegimeWitness (Y 0).core} (H : ScheduledPreparedChain source free Y B)
    (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx)
    (J : ScheduledPreparedRegularStep (Stage.system Y idx H.solverReady reg) Y B) :
    PlainExtension H.endpoint (H.implicit idx H.solverReady reg J).endpoint (J.scalarMap 0).map J.clock J.strict :=
  append (.solve b u idx) (.empty rfl) rfl

theorem select (H : ScheduledPreparedChain source free Y B) (s : ℕ → ℕ) (hs : StrictMono s) :
    PlainExtension H.endpoint (H.subsequence s hs).endpoint id s hs :=
  append .select (.empty rfl) rfl

#print axioms store
#print axioms solve
#print axioms select

end PlainExtension
end Hilbert16.CleanRoom.Route
