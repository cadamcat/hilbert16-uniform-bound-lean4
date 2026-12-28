import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prepared width of a signed promotion -/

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

private theorem scheduled_log_unit_admissible (E : ScheduledPreparedEndpoint source) (c : ℝ) (v : Space E.n) :
    Stage.wellFormed E.slots E.anchors (.logUnit c v) := by
  unfold Stage.wellFormed PacketFormula.logUnit
  rw [PacketFormula.Admissible]
  refine ⟨isOpen_univ, ?_, ?_, fun _ => trivial, ?_, ?_⟩
  · intro x _
    have an : AnalyticAt ℂ (fun z : ComplexSpace (logSupport v).card =>
        ∑ j, (v (logInputs v j) : ℂ) * z j) x :=
      Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul
        ((ContinuousLinearMap.proj j : ComplexSpace (logSupport v).card →L[ℂ] ℂ).analyticAt _)
    exact analyticAt_cexp.comp (analyticAt_const.add an).neg
  · intro z _ h
    have eq (j : Fin (logSupport v).card) : z j = ((z j).re : ℂ) :=
      Complex.ext rfl (by simpa using h j)
    have hr : (fun i => (v (logInputs v i) : ℂ) * z i) =
        (fun i => ((v (logInputs v i) * (z i).re : ℝ) : ℂ)) := by
      funext i
      rw [Complex.ofReal_mul, ← eq i]
    rw [hr, ← Complex.ofReal_sum, ← Complex.ofReal_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.ofReal_im]
  · intro j
    exact bounded_ordinary (continuous_apply _).continuousAt E.anchors.point
  · refine ⟨(fun j => (E.b (logInputs v j) : ℂ)), mem_univ _, tendsto_pi_nhds.mpr ?_⟩
    intro i
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp E.anchors.ordinary_converges _)

/-- On the reached expansion the bounded affine log remainder multiplies
the strict monomial. The formula is stored as a positive slot with strictly
positive first exponent, and its values are read on the exact recut.
Source: `05-elimination.tex:103–118,138–155,233–245`; `04-calculus.tex:197–205`. -/
theorem ScheduledPreparedFormationOn.store_promotion_width (formation : ScheduledPreparedFormationOn source)
    (E : ScheduledPreparedEndpoint source) (ν : FlagExponent E.m) (strict : 0 < ν)
    (c : ℝ) (v : Space E.n) :
    let f : PacketFormula (E.d + 1) E.n E.m E.k :=
      .mul (.logUnit c v) (.monomial (exponentCoordinates E.m ν))
    ∃ (valid : Stage.wellFormed E.slots E.anchors f)
      (read : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
      (positive : (read.next.fields read.slot).Positive),
      let J := (E.chain.absorb f valid read positive).endpoint
      let w := Fin.last (E.d + 1)
      FirstPairedExponent (J.slots w).core ν ∧
      (∀ s μ, ((J.slots w).core.tree.array s).coeff μ ≠ 0 → 0 < μ) ∧
      ∀ x ∈ (J.slots 0).core.realDomain,
        (J.slots w).value x = (J.slots 0).monomial ν x *
          Real.exp (-(c + ∑ j, v j * packetOrdinaryInput x j)) := by
  dsimp only
  let g (t : Space E.n) := Real.exp (-(c + ∑ j, v j * t j))
  have cont : Continuous g := by unfold g; fun_prop
  let f : PacketFormula (E.d + 1) E.n E.m E.k :=
    .mul (.logUnit c v) (.monomial (exponentCoordinates E.m ν))
  have valid : Stage.wellFormed E.slots E.anchors f := ⟨scheduled_log_unit_admissible E c v, trivial⟩
  have formula (x : Space (E.n + E.k)) :
      value E.slots f x = g (packetOrdinaryInput x) * (E.slots 0).monomial ν x := by
    simp only [f, value, PacketFormula.eval, FloorPlan.logUnit_value, g,
      PacketFormula.eval, RealPacketField.monomial, packetOrdinaryInput]
  have bound : BoundedNear E.anchors.point E.b (value E.slots f) := by
    have monomial := monomial_boundedNear (E.slots 0) E.anchors (exponentCoordinates E.m ν)
      (by simpa only [exponentOfCoordinates_coordinates] using strict.le)
    rw [show value E.slots f = fun x => g (packetOrdinaryInput x) * (E.slots 0).monomial ν x
      from funext formula]
    exact (bounded_ordinary cont.continuousAt E.anchors.point).mul monomial
  obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start E.chain) f valid
  let positive := read.positive_of_bound bound
  let J := (E.chain.absorb f valid read positive).endpoint
  let w := Fin.last (E.d + 1)
  have stored (x : Space (E.n + E.k)) (hx : x ∈ (J.slots 0).core.realDomain) :
      (J.slots w).value x = (J.slots 0).monomial ν x * g (packetOrdinaryInput x) := by
    have scale := funext (read.storedMap.current_scale x hx)
    have monomial := congrArg (fun s : Space E.m => Real.exp (-(∑ j, exponentCoordinates E.m ν j * s j))) scale
    change (J.slots 0).monomial ν x = (E.slots 0).monomial ν x at monomial
    show (read.stored w).value x = _
    rw [read.stored_result_value hx, formula, monomial, mul_comm]
  have normalized (x : Space (E.n + E.k)) (hx : x ∈ (J.slots 0).core.realDomain) :
      g (packetOrdinaryInput x) =
        value J.slots (.mul (.base w) (.monomial (-exponentCoordinates J.m ν))) x := by
    simp only [value, PacketFormula.eval, stored x hx, RealPacketField.monomial,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
    rw [mul_comm (Real.exp _) (g _), mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have normalizedBound : BoundedNear J.anchors.point J.b
      (value J.slots (.mul (.base w) (.monomial (-exponentCoordinates J.m ν)))) :=
    (bounded_ordinary cont.continuousAt J.anchors.point).of_domain_eq
      (P := J.slots 0) (fun x hx => normalized x hx)
  have limit : Tendsto (fun a => scheduledSamples J w a / (J.slots 0).monomial ν (J.anchors.point a))
      atTop (𝓝 (g J.b)) := by
    refine ((cont.tendsto J.b).comp J.anchors.ordinary_converges).congr fun a => ?_
    rw [show scheduledSamples J w a = (J.slots w).value (J.anchors.point a) from rfl,
      stored _ (J.anchors.admissible a)]
    exact ((div_eq_iff (Real.exp_pos _).ne').mpr (mul_comm _ _)).symm
  obtain ⟨first, _⟩ := scheduled_leading_of_bounded_quotient formation J w ν normalizedBound
    (Real.exp_pos _).ne' limit
  exact ⟨valid, read, positive, first,
    fun s μ h => strict.trans_le (le_of_not_gt (fun before => h (first.2 s μ before))),
    fun x hx => stored x hx⟩

#print axioms ScheduledPreparedFormationOn.store_promotion_width

end Hilbert16.CleanRoom.Route
