import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeScale
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionNumber
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The common denominator bound at the end of a replay -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ChargedSince

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open private count matching from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeSamples
open private rescale_at from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeScale

theorem at_end {a : ℕ} (β : Space a) : ChargedSince D D.path.length β := by
  intro p hp le
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have eq := ScheduledPositions.index (E := D) hi
  have lt := (List.getElem?_eq_some_iff.mp hi).choose
  exact (not_le_of_gt (show p.before.path.length < D.path.length by omega) le).elim

private theorem recover_position
    (prior : ∀ q ∈ D.path, ∃ p ∈ E.path, q.before = p.before ∧ q.instruction = p.instruction)
    {p : ScheduledPreparedPosition source (E.n+E.k)} (member : p ∈ E.path)
    (earlier : p.before.path.length < D.path.length) :
    ∃ q ∈ D.path, q.before = p.before ∧ q.instruction = p.instruction := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp member
  have eq := ScheduledPositions.index (E := E) hj
  have lt : j < D.path.length := eq ▸ earlier
  have lookup : D.path[j]? = some D.path[j] := List.getElem?_eq_getElem lt
  obtain ⟨q, hq, before, same⟩ := prior D.path[j] (List.getElem_mem lt)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hq
  have old := ScheduledPositions.index (E := D) lookup
  rw [before, ScheduledPositions.index (E := E) hk] at old
  subst k
  have e := Option.some.inj (hk.symm.trans hj)
  subst q
  exact ⟨_, List.getElem_mem lt, before, same⟩

private theorem change_at {β δ : Space E.m} {p : ScheduledPreparedPosition source (E.n+E.k)}
    (uncut : E.NoCut) (mem : p ∈ E.path) (cost : ChargedAt p.before p.instruction β)
    (le : ∀ᶠ j in atTop, monomialValue E.field δ (E.anchors.point j) ≤
      monomialValue E.field β (E.anchors.point j)) : ChargedAt p.before p.instruction δ := by
  intro γ used neg
  obtain ⟨b, hb, old⟩ := cost γ used neg
  obtain ⟨d, hd, _⟩ := matching (count mem).symm δ
  exact ⟨d, hd.symm, rescale_at mem uncut hb hd.symm old (power := 1)
    (le.mono fun _ h => (pow_one _).trans_le h)⟩

/-- An old divisor need only be moderate in the original scalar,
which can be smaller than the newly inserted width. Separate the
two lists at the actual earlier endpoint. Read both bounds on the
completed chart before comparing their exponents.
Source: `05-elimination.tex:264–281,436–461,495–526,799–816`. -/
theorem join {start : ℕ} {β δ : Space E.m} {ρ : ℕ → ℝ} {a b : ℕ}
    (prior : ∀ q ∈ D.path, ∃ p ∈ E.path, q.before = p.before ∧ q.instruction = p.instruction)
    (uncut : E.NoCut) (old : ChargedSince D start β) (new : ChargedSince E D.path.length δ)
    (pos : 0 ≤ exponentOfCoordinates E.m δ)
    (left : ∀ᶠ j in atTop, ρ j ^ a ≤ monomialValue E.field β (E.anchors.point j))
    (right : ∀ᶠ j in atTop, ρ j ^ b ≤ monomialValue E.field δ (E.anchors.point j)) :
    ∃ (γ : Space E.m) (K : ℕ), ChargedSince E start γ ∧
      ∀ᶠ j in atTop, ρ j ^ K ≤ monomialValue E.field γ (E.anchors.point j) := by
  have read (x) : E.field.monomial (exponentOfCoordinates E.m δ) x = monomialValue E.field δ x := by
    simp only [RealPacketField.monomial, exponentCoordinates_ofCoordinates, monomialValue]
  obtain ⟨γ, K, price⟩ := scheduled_common_charge E β pos left
    (right.mono fun j h => h.trans_eq (read _).symm)
  refine ⟨γ, K, ?_, price.mono fun _ h => h.1⟩
  intro p hp active
  rcases le_or_gt D.path.length p.before.path.length with late | early
  · exact change_at uncut hp (new p hp late)
      (price.mono fun _ h => h.2.2.1.trans_eq (read _))
  obtain ⟨q, hq, before, same⟩ := recover_position prior hp early
  refine change_at uncut hp ?_ (price.mono fun _ h => h.2.1)
  rw [← before, ← same]
  rw [← before] at active
  exact old q hq active

#print axioms at_end
#print axioms join

end Hilbert16.CleanRoom.Route.ChargedSince
