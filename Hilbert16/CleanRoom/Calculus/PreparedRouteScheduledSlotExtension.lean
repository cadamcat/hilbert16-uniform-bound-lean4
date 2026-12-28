import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExtensionCost
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The only new division in the normalizing change -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route


open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space (n + 1)} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b} {B : PacketRegimeWitness (Y 0).core}


open Hilbert16.Retest Hilbert16.EliminationCharts

variable {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d+1)} {G : ScheduledLeading H.endpoint i} {p : ℕ}

namespace ScheduledDirection

variable (U : ScheduledDirection G p)


open scoped Topology

theorem extension {β : Space m} (pay : H.endpoint.SourceModerate (-exponentCoordinates m G.exponent) β) :
    ScheduledExtension H.endpoint U.chain.endpoint U.input β := by
  let f : PacketFormula (d+1) (n+1) m k :=
    .mul (.base i) (.monomial (-exponentCoordinates m G.exponent))
  let c : Space (n+1) := Fin.append (0 : Space n) (0 : Space 1)
  have charge : ChargedAt H.endpoint (.absorb f) β := by
    rintro γ ⟨δ, used, eq⟩ _
    have same : δ = γ := eq_of_heq (Sigma.mk.inj eq).2
    have mem : δ = -exponentCoordinates m G.exponent := by
      simpa only [f, Monomials, empty_union, mem_singleton_iff] using used
    refine ⟨β, HEq.rfl, ?_⟩
    exact (same.symm.trans mem).symm ▸ pay
  have first : ScheduledExtension H.endpoint U.stored.endpoint U.read.storedMap.map β :=
    ScheduledExtension.append (i := .absorb f) (s := U.read.storedMap.subsequence)
      (hs := U.read.storedMap.strictMono) rfl charge
  have turn : ScheduledExtension U.stored.endpoint U.chain.endpoint U.input β :=
    ScheduledExtension.append (i := (Move.affine b c U.L).instruction)
      (s := U.turn.clock) (hs := U.turn.strict) rfl (ChargedAt.unchanged rfl)
  exact first.trans turn

theorem scales (x : Space (n+1+k)) (hx : x ∈ (U.turn.slots 0).core.realDomain) (j : Fin m) :
    (U.turn.slots 0).scale x j = (Y 0).scale (U.input x) j :=
  ((U.turn.scalarMap 0).current_scale x hx j).trans
    (U.read.storedMap.current_scale _ ((U.turn.scalarMap 0).admissible _ hx) j)
#print axioms extension
#print axioms scales

end ScheduledDirection

end Hilbert16.CleanRoom.Route
