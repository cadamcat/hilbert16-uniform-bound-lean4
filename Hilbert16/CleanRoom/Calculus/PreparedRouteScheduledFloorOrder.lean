import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleSmall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationNormalization.LeadingNormalization
import Hilbert16.Retest.PrefixSupport
/-! # A negligible leading factor on the full product -/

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

open Hilbert16.EliminationCharts Hilbert16.Retest Hilbert16.FlagSequences
open private smaller_monomial from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCharge

theorem scheduled_slot_zero (uncut : E.NoCut) (i : Fin (E.d+1))
    (zero : (E.slots i).core.tree.array.IsZero) :
    ∀ᶠ x in E.sourceFilter, (E.slots i).value x = 0 := by
  apply uncut.source_test
  intro B
  let W := packetRestriction_regime_tail (E.chain.rawReady.2.2.1 i) B 0
    (fun a => (E.chain.rawReady.2.2.2 i).symm.subset (B.admissible a))
  obtain ⟨request, _, test⟩ := realZeroSeparation (E.slots i).data zero
    (PacketRequest.nonempty E.m E.n E.k E.b).some
  have vanish : ∀ᶠ a in atTop, (E.slots i).value (W.point a) = 0 := by
    apply packetRegime_eventually_of_targets W request (fun x => (E.slots i).value x = 0)
    intro targets
    filter_upwards [test targets] with a ha
    rw [Target.actual (P := E.slots i) targets] at ha
    exact Complex.ofReal_eq_zero.mp ha
  exact vanish

theorem scheduled_floor_lower {δ : ℕ → ℝ} (pos : ∀ a, 0 < δ a)
    (tiny : Tendsto δ atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (ratio : Tendsto (fun a => w a / (δ a / c)) atTop (𝓝 1)) :
    ∀ᶠ a in atTop, δ a ^ 2 ≤ w a := by
  filter_upwards [tiny.eventually (ge_mem_nhds (show 0 < (1/2:ℝ) / c by positivity)),
    ratio.eventually (le_mem_nhds (half_lt_self one_pos))] with a small large
  rw [sq]
  refine (mul_le_mul_of_nonneg_right small (pos a).le).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact (le_div_iff₀ (div_pos (pos a) hc)).mp large

/-- At the unchanged active exit the negligible monomial is
smaller than every prescribed power of the realized width.
The comparison of the exponents is made on the samples, and
then used on the whole product.
Source: `05-elimination.tex:636–658,687–705,984–1016`. -/
theorem scheduled_floor_division (uncut : E.NoCut) (formation : ScheduledPreparedFormationOn source)
    {α ν : FlagExponent E.m} (M : ℕ)
    (less : ∀ᶠ a in atTop, E.field.monomial α (E.anchors.point a) <
      E.field.monomial ν (E.anchors.point a) ^ M) :
    Tendsto (fun x => E.field.monomial α x / E.field.monomial ν x ^ M)
      E.sourceFilter (𝓝 0) := by
  have strict : M • ν < α := by
    by_contra! h
    obtain ⟨a, lt, le⟩ := (less.and (smaller_monomial (E := E) h)).exists
    rw [scheduled_monomial_power] at le
    exact lt.not_ge le
  have limit := (uncut.monomial_decay formation (sub_pos.mpr strict)).1
  refine limit.congr fun x => ?_
  have eq := Hilbert16.EliminationNormalization.monomial_add E.field (α - M • ν) (M • ν) x
  rw [sub_add_cancel, scheduled_monomial_power] at eq
  exact (eq_div_iff (pow_pos (Real.exp_pos _) M).ne').mpr eq.symm


#print axioms scheduled_slot_zero
#print axioms scheduled_floor_lower
#print axioms scheduled_floor_division

end Hilbert16.CleanRoom.Route
