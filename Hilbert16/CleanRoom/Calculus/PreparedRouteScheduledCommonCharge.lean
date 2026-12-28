import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeScale
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationNormalization.LeadingNormalization
import Hilbert16.Retest.PrefixSupport
/-! # A common monomial bound before storing a leading division -/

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

open Hilbert16.EliminationCharts Hilbert16.Retest

private theorem smaller_monomial {ν μ : FlagExponent E.m} (le : ν ≤ μ) :
    ∀ᶠ a in atTop, E.field.monomial μ (E.anchors.point a) ≤ E.field.monomial ν (E.anchors.point a) := by
  filter_upwards [monomial_eventually_le E.field E.anchors (sub_nonneg.mpr le)] with a h
  have positive : 0 < E.field.monomial ν (E.anchors.point a) := Real.exp_pos _
  have bound := mul_le_of_le_one_left positive.le ((le_abs_self _).trans h)
  rwa [← Hilbert16.EliminationNormalization.monomial_add, sub_add_cancel] at bound

/-- Two powers bounding different earlier costs can be replaced
by the smaller of the monomials in the ordered flag. This choice
makes no change to the selected sequence.
Source: `05-elimination.tex:120–131,436–461,687–705,784–816`. -/
theorem scheduled_common_charge (E : ScheduledPreparedEndpoint source)
    (β : Space E.m) {ν : FlagExponent E.m} (nonneg : 0 ≤ ν) {ρ : ℕ → ℝ} {a b : ℕ}
    (old : ∀ᶠ j in atTop, ρ j ^ a ≤ monomialValue E.field β (E.anchors.point j))
    (current : ∀ᶠ j in atTop, ρ j ^ b ≤ E.field.monomial ν (E.anchors.point j)) :
    ∃ (δ : Space E.m) (K : ℕ), ∀ᶠ j in atTop,
      ρ j ^ K ≤ monomialValue E.field δ (E.anchors.point j) ∧
      monomialValue E.field δ (E.anchors.point j) ≤ monomialValue E.field β (E.anchors.point j) ∧
      monomialValue E.field δ (E.anchors.point j) ≤ E.field.monomial ν (E.anchors.point j) ∧
      E.field.monomial ν (E.anchors.point j) ≤ 1 := by
  let μ := exponentOfCoordinates E.m β
  have same (x) : E.field.monomial μ x = monomialValue E.field β x := by
    simp only [μ, RealPacketField.monomial, exponentCoordinates_ofCoordinates, monomialValue]
  have small := monomial_eventually_le E.field E.anchors nonneg
  rcases le_total ν μ with lower | lower
  · refine ⟨β, a, ?_⟩
    filter_upwards [old, smaller_monomial (E := E) lower, small] with j h le tiny
    exact ⟨h, le_rfl, (same _).symm.trans_le le, (le_abs_self _).trans tiny⟩
  · refine ⟨exponentCoordinates E.m ν, b, ?_⟩
    filter_upwards [current, smaller_monomial (E := E) lower, small] with j h le tiny
    exact ⟨h, le.trans_eq (same _), le_rfl, (le_abs_self _).trans tiny⟩

theorem scheduled_leading_charge (uncut : E.NoCut) {start : ℕ} {β : Space E.m}
    (prior : ChargedSince E start β) {ν : FlagExponent E.m} (nonneg : 0 ≤ ν)
    {ρ : ℕ → ℝ} {a b : ℕ}
    (old : ∀ᶠ j in atTop, ρ j ^ a ≤ monomialValue E.field β (E.anchors.point j))
    (current : ∀ᶠ j in atTop, ρ j ^ b ≤ E.field.monomial ν (E.anchors.point j)) :
    ∃ (δ : Space E.m) (K : ℕ), ChargedSince E start δ ∧
      E.SourceModerate (-exponentCoordinates E.m ν) δ ∧
      ∀ᶠ j in atTop, ρ j ^ K ≤ monomialValue E.field δ (E.anchors.point j) := by
  obtain ⟨δ, K, price⟩ := scheduled_common_charge E β nonneg old current
  refine ⟨δ, K, prior.rescale uncut (power := 1) ?_, E.near_self.source_moderate strictMono_id uncut ?_,
    price.mono fun _ h => h.1⟩
  · exact price.mono fun _ h => (pow_one _).trans_le h.2.1
  refine ⟨1, ?_⟩
  filter_upwards [price] with j h
  have positive : 0 < E.field.monomial ν (E.anchors.point j) := Real.exp_pos _
  have le := h.2.2.1
  have tiny := h.2.2.2
  let x := E.anchors.point j
  change monomialValue E.field δ x ^ 1 ≤ Factors.exponential (-exponentCoordinates E.m ν) (E.field.scale x) ∧
    monomialValue E.field δ x ^ 1 ≤ (Factors.exponential (-exponentCoordinates E.m ν) (E.field.scale x))⁻¹
  rw [pow_one, Factors.exponential_neg, inv_inv]
  exact ⟨(le.trans tiny).trans ((one_le_inv₀ positive).mpr tiny), le⟩

#print axioms scheduled_common_charge
#print axioms scheduled_leading_charge

end Hilbert16.CleanRoom.Route
