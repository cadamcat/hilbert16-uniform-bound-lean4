import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.FlagSequences.ExponentTransport
/-! # The leading monomial of a calibrated transverse rescaling -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

namespace Segment

/-- The exact old-node embedding of the final chart. -/
def oldNodeEmbedding (C : Segment X I E) : Fin X.m ↪o Fin E.m :=
  OrderEmbedding.ofStrictMono C.oldNode (fun i j h => by
    change (C.retention.node i).val < (C.retention.node j).val
    exact C.retention.node.strictMono h)

/-- The exponent of a transverse power adds to the old leading
exponent, whose monomial is read at the exact original hit. -/
theorem leadingSize_factor (C : Segment X I E) (hits : C.Hits)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (nz' : ¬ (E.slots (C.outputSlot i hits.slots)).core.tree.array.IsZero)
    (p : ℕ) (ν : Space E.m)
    (exponent : exponentCoordinates E.m (E.firstExponent (C.outputSlot i hits.slots) nz') =
      extendScaleCoefficient C.oldNodeEmbedding (exponentCoordinates X.m (X.firstExponent i nz)) +
        p • ν) :
    ∀ a, E.leadingSize (C.outputSlot i hits.slots) nz' a =
      X.leadingSize i nz (C.index a) * monomialValue E.field ν (E.anchors.point a) ^ p := by
  intro a
  let γ := exponentCoordinates X.m (X.firstExponent i nz)
  let x := E.anchors.point a
  have sum : (∑ j, (extendScaleCoefficient C.oldNodeEmbedding γ + p • ν) j *
      E.field.scale x j) =
      (∑ j, γ j * X.field.scale (X.anchors.point (C.index a)) j) +
      (p : ℝ) * (∑ j, ν j * E.field.scale x j) := by
    simp only [Pi.add_apply,Pi.smul_apply,add_mul,Finset.sum_add_distrib]
    simp only [nsmul_eq_mul,mul_assoc]
    rw [← Finset.mul_sum,extendScaleCoefficient_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show C.oldNodeEmbedding j = C.oldNode j from rfl,
      hits.current x (E.anchors.admissible a) j,hits.exact_hit]
  simp only [Endpoint.leadingSize,Function.comp_apply,RealPacketField.monomial,monomialValue,exponent]
  change Real.exp (-(∑ j, (extendScaleCoefficient C.oldNodeEmbedding γ + p • ν) j * E.field.scale x j)) = _
  rw [sum,neg_add,Real.exp_add,show -((p : ℝ) * (∑ j, ν j * E.field.scale x j)) =
    (p : ℝ) * (-(∑ j, ν j * E.field.scale x j)) by ring,Real.exp_nat_mul]

/-- A calibrated transverse monomial and its exact exponent identity
transfer the physical Taylor reading to the unit on the lifted chart. -/
theorem unit_of_calibrated_width (calculus : Packages.FormulaPacketClosure source)
    (C : Segment X I E) (hits : C.Hits)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (nz' : ¬ (E.slots (C.outputSlot i hits.slots)).core.tree.array.IsZero)
    (p : ℕ) (ν : Space E.m)
    (exponent : exponentCoordinates E.m (E.firstExponent (C.outputSlot i hits.slots) nz') =
      extendScaleCoefficient C.oldNodeEmbedding (exponentCoordinates X.m (X.firstExponent i nz)) +
        p • ν)
    (idx : ℕ → ℕ) (w : ℕ → ℝ) (t : ℕ → ℕ) (ht : StrictMono t)
    (clock : ∀ a, C.index a = idx (t a))
    (calibrated : Tendsto (fun a => monomialValue E.field ν (E.anchors.point a) / w (t a))
      atTop (𝓝 1))
    {c : ℝ} (hc : c ≠ 0)
    (lim : Tendsto (fun a => (X.samples i (idx a) / X.leadingSize i nz (idx a)) / w a ^ p)
      atTop (𝓝 c)) : E.UnitAt (C.outputSlot i hits.slots) := by
  let j := C.outputSlot i hits.slots
  have chosen := lim.comp ht.tendsto_atTop
  have power := calibrated.pow p
  rw [one_pow] at power
  have quotient := chosen.div power one_ne_zero
  rw [div_one] at quotient
  have out : Tendsto (fun a => E.samples j a / E.leadingSize j nz' a) atTop (𝓝 c) := by
    refine quotient.congr' ?_
    filter_upwards [calibrated.eventually_ne one_ne_zero] with a ha
    have read : E.samples j a = X.samples i (C.index a) := by
      change (E.slots j).value (E.anchors.point a) = (X.slots i).value (X.anchors.point (C.index a))
      rw [hits.values i _ (E.anchors.admissible a),hits.exact_hit]
    have factor := C.leadingSize_factor hits i nz nz' p ν exponent a
    have nw : w (t a) ≠ 0 := fun h => ha (by rw [h,div_zero])
    have nw' : monomialValue E.field ν (E.anchors.point a) ≠ 0 := Real.exp_ne_zero _
    have na : X.leadingSize i nz (idx (t a)) ≠ 0 := Real.exp_ne_zero _
    change (X.samples i (idx (t a)) / X.leadingSize i nz (idx (t a)) / w (t a) ^ p) /
      (monomialValue E.field ν (E.anchors.point a) / w (t a)) ^ p = _
    rw [read,factor,clock]
    rw [div_pow]
    field_simp [nw,nw',na]
    <;> ring
  exact InductionCases.unit_of_quotient_limit calculus E j nz' (Complex.ofReal_ne_zero.mpr hc)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp out)

end Segment

#print axioms Segment.leadingSize_factor
#print axioms Segment.unit_of_calibrated_width

end Hilbert16.CleanRoom
