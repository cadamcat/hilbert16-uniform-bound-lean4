import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ChosenNormalization
import Hilbert16.CleanRoom.Tools.TransverseUnit
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed transverse monomial at the physical hit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

/-- The product of the retained first monomial and a prescribed
transverse monomial, read at an exact original hit. -/
theorem prescribed_monomial (C : Segment X I E) (hits : C.Hits)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (p : ℕ) (ν : Space E.m) (a : ℕ) :
    monomialValue E.field
      (extendScaleCoefficient C.oldNodeEmbedding (exponentCoordinates X.m (X.firstExponent i nz)) +
        p • ν) (E.anchors.point a) =
      X.leadingSize i nz (C.index a) * monomialValue E.field ν (E.anchors.point a)^p := by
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
  simp only [Endpoint.leadingSize,Function.comp_apply,RealPacketField.monomial,monomialValue]
  change Real.exp (-(∑ j, (extendScaleCoefficient C.oldNodeEmbedding γ + p • ν) j * E.field.scale x j)) = _
  rw [sum,neg_add,Real.exp_add,show -((p : ℝ) * (∑ j, ν j * E.field.scale x j)) =
    (p : ℝ) * (-(∑ j, ν j * E.field.scale x j)) by ring,Real.exp_nat_mul]

/-- Uniform boundedness of the prescribed quotient and its physical
Taylor limit prove the actual leading order and unit, allowing a
nonzero limiting regular factor in the transverse calibration. -/
theorem unit_of_physical_normalization (calculus : Packages.FormulaPacketClosure source)
    (C : Segment X I E) (hits : C.Hits)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (nz' : ¬ (E.slots (C.outputSlot i hits.slots)).core.tree.array.IsZero)
    (p : ℕ) (ν : Space E.m)
    (idx : ℕ → ℕ) (w : ℕ → ℝ) (t : ℕ → ℕ) (ht : StrictMono t)
    (clock : ∀ a, C.index a = idx (t a))
    {d c : ℝ} (hd : d ≠ 0) (hc : c ≠ 0)
    (calibrated : Tendsto (fun a => monomialValue E.field ν (E.anchors.point a) / w (t a))
      atTop (𝓝 d))
    (lim : Tendsto (fun a => (X.samples i (idx a) / X.leadingSize i nz (idx a)) / w a^p)
      atTop (𝓝 c))
    (bounded : PacketFormula.BoundedNear E.anchors.point E.b
      (E.history.value (.mul (.base (C.outputSlot i hits.slots)) (.monomial
        (-(extendScaleCoefficient C.oldNodeEmbedding
          (exponentCoordinates X.m (X.firstExponent i nz)) + p • ν)))))) :
    E.UnitAt (C.outputSlot i hits.slots) := by
  let j := C.outputSlot i hits.slots
  let γ := extendScaleCoefficient C.oldNodeEmbedding (exponentCoordinates X.m (X.firstExponent i nz)) + p • ν
  let f : PacketFormula (E.d+1) E.n E.m E.k := .mul (.base j) (.monomial (-γ))
  have read : Tendsto (E.history.value f ∘ E.anchors.point) atTop (𝓝 (c/d^p)) := by
    refine ((lim.comp ht.tendsto_atTop).div (calibrated.pow p) (pow_ne_zero _ hd)).congr' ?_
    filter_upwards [calibrated.eventually_ne hd] with a ha
    have original : E.samples j a = X.samples i (C.index a) := by
      change (E.slots j).value (E.anchors.point a) = (X.slots i).value (X.anchors.point (C.index a))
      rw [hits.values i _ (E.anchors.admissible a),hits.exact_hit]
    have factor := C.prescribed_monomial hits i nz p ν a
    have nw : w (t a) ≠ 0 := fun h => ha (by rw [h,div_zero])
    have nw' : monomialValue E.field ν (E.anchors.point a) ≠ 0 := Real.exp_ne_zero _
    have na : X.leadingSize i nz (idx (t a)) ≠ 0 := Real.exp_ne_zero _
    have value : E.history.value f (E.anchors.point a) =
        E.samples j a / monomialValue E.field γ (E.anchors.point a) := by
      simp only [f,StageHistory.value,PacketFormula.value,PacketFormula.eval,Endpoint.samples,
        monomialValue,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_neg,Real.exp_neg,div_eq_mul_inv]
      simp only [Function.comp_apply,Endpoint.field,inv_inv]
    change (X.samples i (idx (t a)) / X.leadingSize i nz (idx (t a)) / w (t a)^p) /
      (monomialValue E.field ν (E.anchors.point a) / w (t a))^p =
      E.history.value f (E.anchors.point a)
    rw [value,show monomialValue E.field γ (E.anchors.point a) = _ from factor, original,clock,div_pow]
    field_simp [nw,nw',na]
    <;> ring
  exact (E.unit_of_chosen_normalization calculus j nz' γ f rfl bounded
    (div_ne_zero hc (pow_ne_zero _ hd)) read).2

#print axioms prescribed_monomial
#print axioms unit_of_physical_normalization

end Hilbert16.CleanRoom.Segment
