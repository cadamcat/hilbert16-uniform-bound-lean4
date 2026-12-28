import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ChosenNormalization
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionSignedOriginal
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.ZeroExit
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed positive normalization at a promoted physical hit

The original signed Taylor limit gives the limiting unit of the
normalized scalar once the prescribed transverse monomial is read
at the same physical hit. The ordinary bound determines that this
prescribed exponent is the actual first one.
Source: `05-elimination.tex:627–635,818–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin) {I E : Endpoint origin.prepared} (V : Segment Q.X I E)

/-- The retained leading exponent plus the transverse exponent to
the directional order of the scalar. -/
def prescribedExponent (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero) (ν : Space E.m) : Space E.m :=
  extendScaleCoefficient (OrderEmbedding.ofStrictMono V.oldNode (fun i j h => by
    change (V.retention.node i).val < (V.retention.node j).val
    exact V.retention.node.strictMono h))
    (exponentCoordinates Q.X.m (Q.X.firstExponent Q.i nz)) + Q.r • ν

/-- The prescribed monomial reads both its factors at the actual
exact original hit. -/
theorem prescribedExponent_monomial (hits : V.Hits)
    (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero) (ν : Space E.m) (a : ℕ) :
    monomialValue E.field (Q.prescribedExponent V nz ν) (E.anchors.point a) =
      Q.X.leadingSize Q.i nz (V.index a) * monomialValue E.field ν (E.anchors.point a)^Q.r := by
  let γ := exponentCoordinates Q.X.m (Q.X.firstExponent Q.i nz)
  let x := E.anchors.point a
  let old := OrderEmbedding.ofStrictMono V.oldNode (fun i j h => by
    change (V.retention.node i).val < (V.retention.node j).val
    exact V.retention.node.strictMono h)
  have sum : (∑ j, (extendScaleCoefficient old γ + Q.r • ν) j * E.field.scale x j) =
      (∑ j, γ j * Q.X.field.scale (Q.X.anchors.point (V.index a)) j) +
      (Q.r : ℝ) * (∑ j, ν j * E.field.scale x j) := by
    have term (j : Fin E.m) : (extendScaleCoefficient old γ + Q.r • ν) j * E.field.scale x j =
        extendScaleCoefficient old γ j * E.field.scale x j + (Q.r : ℝ) * (ν j * E.field.scale x j) := by
      change (extendScaleCoefficient old γ j + Q.r • ν j) * E.field.scale x j = _
      rw [nsmul_eq_mul]
      ring
    simp only [term,Finset.sum_add_distrib,← Finset.mul_sum,extendScaleCoefficient_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show old j = V.oldNode j from rfl,hits.current x (E.anchors.admissible a) j,hits.exact_hit]
  simp only [Endpoint.leadingSize,Function.comp_apply,RealPacketField.monomial,monomialValue]
  change Real.exp (-(∑ j, (extendScaleCoefficient old γ + Q.r • ν) j * E.field.scale x j)) = _
  rw [sum,neg_add,Real.exp_add,show -((Q.r : ℝ) * (∑ j, ν j * E.field.scale x j)) =
    (Q.r : ℝ) * (-(∑ j, ν j * E.field.scale x j)) by ring,Real.exp_nat_mul]

/-- The prescribed quotient on the selected physical hits has a
nonzero signed limit, independently of its formal positivity. -/
theorem promoted_physical_limit (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j)) (hits : V.Hits)
    (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero) (ν : Space E.m)
    (s : ℕ → ℕ) (hs : StrictMono s) (clock : ∀ a, V.index a = Q.clock (s a))
    {d : ℝ} (hd : d ≠ 0)
    (calibrated : Tendsto (fun a => monomialValue E.field ν (E.anchors.point a) / Q.w (s a)) atTop (𝓝 d))
    : (¬ (E.slots (V.outputSlot Q.i hits.slots)).core.tree.array.IsZero) ∧
      ∃ c : ℝ, c ≠ 0 ∧ Tendsto (E.history.value
        (.mul (.base (V.outputSlot Q.i hits.slots)) (.monomial (-(Q.prescribedExponent V nz ν)))) ∘ E.anchors.point) atTop (𝓝 c) := by
  obtain ⟨nz₀,c,hc,lim⟩ := Q.original_signed_limit negligible
  have same : nz₀ = nz := Subsingleton.elim _ _
  subst nz₀
  let j := V.outputSlot Q.i hits.slots
  let γ := Q.prescribedExponent V nz ν
  let f : PacketFormula (E.d+1) E.n E.m E.k := .mul (.base j) (.monomial (-γ))
  have original (a : ℕ) : E.samples j a = Q.X.samples Q.i (V.index a) := by
    change (E.slots j).value (E.anchors.point a) = (Q.X.slots Q.i).value (Q.X.anchors.point (V.index a))
    rw [hits.values Q.i _ (E.anchors.admissible a),hits.exact_hit]
  have nz' : ¬ (E.slots j).core.tree.array.IsZero := by
    intro zero
    obtain ⟨a,hzero,hlimit⟩ := ((E.samples_zero j zero).and ((lim.comp hs.tendsto_atTop).eventually_ne hc)).exists
    rw [original,clock] at hzero
    apply hlimit
    change (Q.X.samples Q.i (Q.clock (s a)) / Q.X.leadingSize Q.i nz (Q.clock (s a))) / Q.w (s a)^Q.r = 0
    rw [hzero,zero_div,zero_div]
  have read : Tendsto (E.history.value f ∘ E.anchors.point) atTop (𝓝 (c/d^Q.r)) := by
    refine ((lim.comp hs.tendsto_atTop).div (calibrated.pow Q.r) (pow_ne_zero _ hd)).congr' ?_
    filter_upwards [calibrated.eventually_ne hd] with a ha
    have factor := Q.prescribedExponent_monomial V hits nz ν a
    have nw : Q.w (s a) ≠ 0 := fun h => ha (by rw [h,div_zero])
    have nw' : monomialValue E.field ν (E.anchors.point a) ≠ 0 := Real.exp_ne_zero _
    have na : Q.X.leadingSize Q.i nz (Q.clock (s a)) ≠ 0 := Real.exp_ne_zero _
    have value : E.history.value f (E.anchors.point a) = E.samples j a / monomialValue E.field γ (E.anchors.point a) := by
      simp only [f,StageHistory.value,PacketFormula.value,PacketFormula.eval,Endpoint.samples,
        monomialValue,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_neg,Real.exp_neg,div_eq_mul_inv]
      simp only [Function.comp_apply,Endpoint.field,inv_inv]
    change (Q.X.samples Q.i (Q.clock (s a)) / Q.X.leadingSize Q.i nz (Q.clock (s a)) / Q.w (s a)^Q.r) /
      (monomialValue E.field ν (E.anchors.point a) / Q.w (s a))^Q.r = E.history.value f (E.anchors.point a)
    rw [value,show monomialValue E.field γ (E.anchors.point a) = _ from factor, original,clock,div_pow]
    field_simp [nw,nw',na]
    <;> ring
  exact ⟨nz',c/d^Q.r,div_ne_zero hc (pow_ne_zero _ hd),read⟩

/-- At the actual selected physical hits the normalized field has a
nonzero limiting unit. Positivity on the fixed ordinary room is
exactly the remaining uniform Taylor bound. -/
theorem unit_of_promoted_physical_limit (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j)) (hits : V.Hits)
    (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero) (ν : Space E.m)
    (s : ℕ → ℕ) (hs : StrictMono s) (clock : ∀ a, V.index a = Q.clock (s a))
    {d : ℝ} (hd : d ≠ 0)
    (calibrated : Tendsto (fun a => monomialValue E.field ν (E.anchors.point a) / Q.w (s a)) atTop (𝓝 d))
    (bounded : PacketFormula.BoundedNear E.anchors.point E.b (E.history.value
      (.mul (.base (V.outputSlot Q.i hits.slots)) (.monomial (-(Q.prescribedExponent V nz ν)))))) :
    E.UnitAt (V.outputSlot Q.i hits.slots) := by
  obtain ⟨ne,c,hc,lim⟩ := Q.promoted_physical_limit V negligible hits nz ν s hs clock hd calibrated
  exact (E.unit_of_chosen_normalization Q.available.1 _ ne _ _ rfl bounded hc lim).2

/-- A positive prescribed quotient remains a unit after correcting
the anchors, provided the actual numerical limit is calibrated. -/
theorem unit_of_positive_promoted_physical_limit (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j)) (hits : V.Hits)
    (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero) (ν : Space E.m)
    (s : ℕ → ℕ) (hs : StrictMono s) (clock : ∀ a, V.index a = Q.clock (s a))
    {d : ℝ} (hd : d ≠ 0)
    (calibrated : Tendsto (fun a => monomialValue E.field ν (E.anchors.point a) / Q.w (s a)) atTop (𝓝 d))
    (ok : (E.history.packet
      (.mul (.base (V.outputSlot Q.i hits.slots)) (.monomial (-(Q.prescribedExponent V nz ν))))).isSome)
    (positive : ((E.history.packet
      (.mul (.base (V.outputSlot Q.i hits.slots)) (.monomial (-(Q.prescribedExponent V nz ν))))).get ok).Positive) :
    E.UnitAt (V.outputSlot Q.i hits.slots) := by
  obtain ⟨ne,c,hc,lim⟩ := Q.promoted_physical_limit V negligible hits nz ν s hs clock hd calibrated
  exact (E.unit_of_positive_chosen_normalization Q.available.1 _ ne _ _ rfl ok positive hc lim).2

#print axioms prescribedExponent_monomial
#print axioms promoted_physical_limit
#print axioms unit_of_positive_promoted_physical_limit
#print axioms unit_of_promoted_physical_limit

end Hilbert16.CleanRoom.InductionCases.PromotionCall
