import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCarriedCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Shift
import Hilbert16.Retest.PrefixSupport
/-! # Testing the decay of a monomial on one selection -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.Retest PacketFormula

/-- A strict comparison on a single selected sequence extends
to the full product because both factors are monomials in the
current flag. Source: `05-elimination.tex:120–131,818–834`. -/
theorem scheduled_monomial_zero (uncut : D.NoCut)
    {x : ℕ → Space (D.n+D.k)} (near : Tendsto x atTop D.sourceFilter)
    {β : Space D.m} (small : Tendsto (monomialValue D.field β ∘ x) atTop (𝓝 0)) :
    Tendsto (monomialValue D.field β) D.sourceFilter (𝓝 0) := by
  apply uncut.monomial_zero
  rcases lt_trichotomy 0 (exponentOfCoordinates D.m β) with pos | eq | neg
  · exact pos
  · have zero : β = 0 := by
      rw [← exponentCoordinates_ofCoordinates D.m β, ← eq, ← exponentOfCoordinates_zero D.m,
        exponentCoordinates_ofCoordinates]
    obtain ⟨a, h⟩ := (small.eventually (gt_mem_nhds one_pos)).exists
    simp [zero, monomialValue] at h
  · have positive : 0 < exponentOfCoordinates D.m (-β) := by rw [negate_order]; exact neg_pos.mpr neg
    have inverse := (uncut.monomial_zero positive).comp near
    obtain ⟨a, h, h'⟩ := ((small.eventually (gt_mem_nhds one_pos)).and
      (inverse.eventually (ge_mem_nhds one_pos))).exists
    have bound : (monomialValue D.field β (x a))⁻¹ ≤ 1 :=
      (Factors.exponential_neg β (D.field.scale (x a))).symm.trans_le h'
    exact (not_lt_of_ge ((inv_le_one₀ (Real.exp_pos _)).mp bound) h).elim

#print axioms scheduled_monomial_zero

end Hilbert16.CleanRoom.Route
