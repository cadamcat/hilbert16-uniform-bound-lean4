import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedDomain
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLeadingDivision
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The width times a bounded ordinary input -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A bounded quotient gives a lower bound for every exponent even
when the limiting ordinary factor vanishes at the base point.
Source: `04-calculus.tex:197–205`, `05-elimination.tex:233–245,750–767`. -/
theorem ScheduledPreparedFormationOn.support_of_bound (formation : ScheduledPreparedFormationOn source)
    (D : ScheduledPreparedEndpoint source) (i : Fin (D.d + 1)) (ν : FlagExponent D.m)
    (bound : BoundedNear D.anchors.point D.b
      (value D.slots (.mul (.base i) (.monomial (-exponentCoordinates D.m ν))))) :
    ∀ side μ, ((D.slots i).core.tree.array side).coeff μ ≠ 0 → ν ≤ μ := by
  intro side μ ne
  obtain ⟨η, first⟩ := first_paired_exponent (D.slots i).core (fun h => ne (h side μ))
  obtain ⟨read, order, _⟩ := formation.shift_read D i η ν first
  obtain ⟨s, nonzero⟩ := order.1
  have lower : ν ≤ η := le_of_not_gt fun lt =>
    nonzero (read.positive_of_bound bound s (η - ν) (sub_neg.mpr lt))
  exact lower.trans (le_of_not_gt fun lt => ne (first.2 side μ lt))

/-- The receiving product stores the literal thickness at its current
scales. The centered ordinary parameter need not be nonzero.
Source: `05-elimination.tex:233–245,349–352,387–400,750–767`. -/
theorem ScheduledPreparedFormationOn.store_thickness (formation : ScheduledPreparedFormationOn source)
    (D : ScheduledPreparedEndpoint source) (ν : FlagExponent D.m) (strict : 0 < ν)
    (c : ℝ) (j : Fin D.n) :
    let f : PacketFormula (D.d + 1) D.n D.m D.k :=
      .mul (.add (.const c) (.ordinary j)) (.monomial (exponentCoordinates D.m ν))
    ∃ (valid : Stage.wellFormed D.slots D.anchors f)
      (read : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots f))
      (positive : (read.next.fields read.slot).Positive),
      let J := (D.chain.absorb f valid read positive).endpoint
      let i := Fin.last (D.d + 1)
      (∀ s, ((J.slots i).core.tree.array s).coeff 0 = 0) ∧
      ∀ x ∈ J.field.core.realDomain, (J.slots i).value x =
        (c + packetOrdinaryInput x j) * D.field.monomial ν x := by
  dsimp only
  let f : PacketFormula (D.d + 1) D.n D.m D.k :=
    .mul (.add (.const c) (.ordinary j)) (.monomial (exponentCoordinates D.m ν))
  have valid : Stage.wellFormed D.slots D.anchors f := ⟨⟨trivial, trivial⟩, trivial⟩
  let g (t : Space D.n) := c + t j
  have cont : Continuous g := continuous_const.add (continuous_apply _)
  have bound : BoundedNear D.anchors.point D.b (value D.slots f) :=
    (bounded_ordinary cont.continuousAt D.anchors.point).mul
      (monomial_boundedNear D.field D.anchors (exponentCoordinates D.m ν)
        (by simpa only [exponentOfCoordinates_coordinates] using strict.le))
  obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start D.chain) f valid
  let positive := read.positive_of_bound bound
  let J := (D.chain.absorb f valid read positive).endpoint
  let i := Fin.last (D.d + 1)
  have stored (x : Space (D.n + D.k)) (hx : x ∈ J.field.core.realDomain) :
      (J.slots i).value x = g (packetOrdinaryInput x) * D.field.monomial ν x :=
    read.stored_result_value hx
  have divided : BoundedNear J.anchors.point J.b
      (value J.slots (.mul (.base i) (.monomial (-exponentCoordinates J.m ν)))) := by
    apply (bounded_ordinary cont.continuousAt J.anchors.point).of_domain_eq (P := J.field)
    intro x hx
    have same : J.field.scale x = D.field.scale x := funext (read.storedMap.current_scale x hx)
    change g (packetOrdinaryInput x) = (J.slots i).value x *
      Real.exp (-(∑ a, (-exponentCoordinates J.m ν) a * J.field.scale x a))
    rw [stored x hx, same]
    change g (packetOrdinaryInput x) = g (packetOrdinaryInput x) *
      Real.exp (-(∑ a, exponentCoordinates D.m ν a * D.field.scale x a)) *
      Real.exp (-(∑ a, (-exponentCoordinates D.m ν) a * D.field.scale x a))
    rw [mul_assoc, ← Real.exp_add]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg, neg_add_cancel, Real.exp_zero, mul_one]
  refine ⟨valid, read, positive, fun s => ?_, stored⟩
  by_contra h
  exact strict.not_ge (formation.support_of_bound J i ν divided s 0 h)

#print axioms ScheduledPreparedFormationOn.support_of_bound
#print axioms ScheduledPreparedFormationOn.store_thickness

end Hilbert16.CleanRoom.Route
