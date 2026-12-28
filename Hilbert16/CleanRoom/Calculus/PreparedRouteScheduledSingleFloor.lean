import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessRead
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.EliminationNormalization.LeadingNormalization
import Hilbert16.Retest.PrefixSupport
/-! # The first-order exit on a realized floor -/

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

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {δ : NumericalWidth}

theorem scheduled_monomial_power (D : ScheduledPreparedEndpoint source)
    (ν : FlagExponent D.m) (J : ℕ) (x : Space (D.n+D.k)) :
    D.field.monomial (J • ν) x = D.field.monomial ν x ^ J := by
  induction J with
  | zero =>
    rw [zero_nsmul, pow_zero]
    exact Hilbert16.EliminationNormalization.monomial_zero_eq_one _ _
  | succ J ih =>
    rw [succ_nsmul, Hilbert16.EliminationNormalization.monomial_add, ih, pow_succ]

theorem scheduled_positive_power (positive : 0 < ν) (J : ℕ) : 0 < (J+1) • ν := by
  induction J with
  | zero => rwa [Nat.zero_add, one_smul]
  | succ J ih => rw [succ_nsmul]; exact add_pos ih positive

/-- After realization the width can be any prescribed power of
the strict factor. This is decided solely from the field tolerance.
Source: `05-elimination.tex:636–658,710–729,870–898`. -/
theorem scheduled_thickness_limit
    (small : FloorNegligible δ (scheduledSamples D w))
    (moderate : ∃ K : ℕ, ∀ᶠ a in atTop, δ.value a ^ K ≤ D.field.monomial ν (D.anchors.point a))
    (J : ℕ) :
    Tendsto (fun a => scheduledSamples D w a / D.field.monomial (J • ν) (D.anchors.point a))
      atTop (𝓝 0) := by
  obtain ⟨K, bound⟩ := moderate
  refine squeeze_zero_norm' ?_ δ.tends_zero
  filter_upwards [bound, small (K*J+1)] with a h low
  have pos : 0 < D.field.monomial ν (D.anchors.point a) := Real.exp_pos _
  rw [scheduled_monomial_power, norm_div, Real.norm_eq_abs (_ ^ J),
    abs_of_pos (pow_pos pos _), div_le_iff₀ (pow_pos pos _)]
  rw [pow_succ, pow_mul, mul_comm] at low
  exact low.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_pos (δ.positive a) K).le h J)
    (δ.positive a).le)

theorem ScheduledCurrentRetest.first_thickness (current : ScheduledCurrentRetest D)
    (laws : ScheduledPreparedRouteLaws source) (transverse : ScheduledTransverse D w)
    (small : FloorNegligible δ (scheduledSamples D w)) (positive : 0 < ν)
    (moderate : ∃ K : ℕ, ∀ᶠ a in atTop, δ.value a ^ K ≤ D.field.monomial ν (D.anchors.point a))
    (M : ℕ) : Nonempty (ScheduledThicknessOpening D w ((M+1) • ν) 0) :=
  current.open_thickness laws _ transverse _ (scheduled_positive_power (D := D) positive M) _
    (scheduled_thickness_limit small moderate (M+1))

#print axioms scheduled_monomial_power
#print axioms scheduled_positive_power
#print axioms scheduled_thickness_limit
#print axioms ScheduledCurrentRetest.first_thickness

end Hilbert16.CleanRoom.Route
