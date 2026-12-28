import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedDomain
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredHistory
import Hilbert16.CleanRoom.StoredValues
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.Retest.PrefixSupport
/-! # The order of a monomial named by a stored slot

Every stored scalar is positive and hence bounded near the
ordinary base. If it is a pure current monomial, its exponent
cannot be negative. Thus a divided expression is never hidden
in a single slot of the exponent table.
Source: `04-calculus.tex:197–205,561–586`,
`05-elimination.tex:264–269,283–293,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem order_of_bounded_monomial (E : Endpoint source) (γ : Space E.m)
    (bound : PacketFormula.BoundedNear E.anchors.point E.b
      (fun x => Real.exp (-(∑ j, γ j * E.field.scale x j)))) :
    0 ≤ exponentOfCoordinates E.m γ := by
  by_contra! neg
  have pos : 0 < exponentOfCoordinates E.m (-γ) := by
    rw [negate_order]
    exact neg_pos.mpr neg
  have decay := strict_monomial_decay E.field E.anchors pos
  obtain ⟨r, M, hr, hM, ev⟩ := bound
  have limit := decay.mul_const M
  rw [zero_mul] at limit
  obtain ⟨i, hi, ho, small⟩ := (ev.and ((E.anchors.ordinary_converges.eventually
    (ball_mem_nhds _ hr)).and (limit.eventually (gt_mem_nhds one_pos)))).exists
  have here := hi _ ho
  have split : Fin.append (fun j => E.anchors.point i (Fin.castAdd E.k j))
      (fun j => E.anchors.point i (Fin.natAdd E.n j)) = E.anchors.point i := by
    funext j
    induction j using Fin.addCases <;> simp
  rw [split, abs_of_pos (Real.exp_pos _)] at here
  simp only [Function.comp_apply, RealPacketField.monomial, exponentCoordinates_ofCoordinates,
    Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg] at small
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at here
  rw [mul_comm] at small
  exact not_lt_of_ge here small

theorem Endpoint.named_order (E : Endpoint source) (i : Fin (E.d + 1)) (γ : Space E.m)
    (named : Factors.named E.m E.instructions i.val = some γ) :
    0 ≤ exponentOfCoordinates E.m γ := by
  have bound : PacketFormula.BoundedNear E.anchors.point E.b (E.slots i).value :=
    E.history.jet_bounded (.base i) rfl (E.history.positive i) []
  exact order_of_bounded_monomial E γ (bound.of_domain_eq (P := E.field)
    (fun x hx => E.history.chain.describes x hx i γ named))

theorem Endpoint.pure_order (E : Endpoint source)
    (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (ok : (E.history.packet f).isSome) (pos : ((E.history.packet f).get ok).Positive)
    (γ : Space E.m) (known : f.pureExponent (Factors.named E.m E.instructions) = some γ) :
    0 ≤ exponentOfCoordinates E.m γ := by
  have bound : PacketFormula.BoundedNear E.anchors.point E.b (E.history.value f) :=
    E.history.jet_bounded f ok pos []
  exact order_of_bounded_monomial E γ (bound.of_domain_eq (P := E.field)
    (fun x hx => f.pureExponent_value _ (fun i => (E.slots i).value) E.field.scale x
      (E.history.chain.describes x hx) γ known))

#print axioms Endpoint.pure_order
#print axioms order_of_bounded_monomial
#print axioms Endpoint.named_order

end Hilbert16.CleanRoom
