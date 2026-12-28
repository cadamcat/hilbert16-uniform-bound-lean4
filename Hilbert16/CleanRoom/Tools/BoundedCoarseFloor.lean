import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.TransverseUnit
import Hilbert16.CleanRoom.Unit
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The inherited floor through a visible factor

In the coarse mode of the bounded case the leading monomial at the end of the
bounded prefix is the original leading monomial, read along the clock of the
prefix, times a power of the visible width. A visible factor cannot make a
non-negligible size negligible, so the inherited numerical floor still applies at
the smaller directional order. Source: `05-elimination.tex:785–803`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

/-- A size which is not negligible stays not negligible after multiplication by a
power of a visible factor. -/
theorem not_negligible_mul_visible_pow {δ : NumericalWidth} {a m e : ℕ → ℝ} {p : ℕ}
    (live : ¬ FloorNegligible δ a) (factor : ∀ k, e k = a k * m k ^ p) (visible : Visible δ m) :
    ¬ FloorNegligible δ e := by
  intro small
  apply live
  intro N
  obtain ⟨K,_,lower⟩ := visible
  filter_upwards [small (N + K*p), lower] with k hk hl
  rw [Real.norm_eq_abs] at hk ⊢
  have hδ := δ.positive k
  have powPos : 0 < δ.value k ^ (K*p) := pow_pos hδ _
  have mLower : δ.value k ^ (K*p) ≤ |m k| ^ p := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_pos hδ K).le hl p
  rw [factor, abs_mul, abs_pow, pow_add] at hk
  by_contra! big
  have : δ.value k ^ N * δ.value k ^ (K*p) < |a k| * |m k| ^ p :=
    mul_lt_mul big mLower powPos (abs_nonneg _)
  exact this.not_ge hk

#print axioms not_negligible_mul_visible_pow

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I W J E : Endpoint source}

/-- Through two calculations with exact hits, an exponent which adds a power of a
monomial to the twice extended old leading exponent gives the old leading monomial
at the twice selected hit times that power. -/
theorem Segment.leadingSize_factor_two (C : Segment X I W) (hC : C.Hits) (V : Segment W J E) (hV : V.Hits)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (nz' : ¬ (E.slots (V.outputSlot (C.outputSlot i hC.slots) hV.slots)).core.tree.array.IsZero)
    (p : ℕ) (μ : Space E.m)
    (exponent : exponentCoordinates E.m (E.firstExponent (V.outputSlot (C.outputSlot i hC.slots) hV.slots) nz') =
      extendScaleCoefficient V.oldNodeEmbedding
        (extendScaleCoefficient C.oldNodeEmbedding (exponentCoordinates X.m (X.firstExponent i nz))) + p • μ) :
    ∀ a, E.leadingSize (V.outputSlot (C.outputSlot i hC.slots) hV.slots) nz' a =
      X.leadingSize i nz (C.index (V.index a)) * monomialValue E.field μ (E.anchors.point a) ^ p := by
  intro a
  let γ := exponentCoordinates X.m (X.firstExponent i nz)
  let x := E.anchors.point a
  have inner : (∑ j, extendScaleCoefficient V.oldNodeEmbedding (extendScaleCoefficient C.oldNodeEmbedding γ) j *
      E.field.scale x j) = ∑ j, γ j * X.field.scale (X.anchors.point (C.index (V.index a))) j := by
    rw [extendScaleCoefficient_sum]
    have stepV : ∀ j, E.field.scale x (V.oldNodeEmbedding j) = W.field.scale (W.anchors.point (V.index a)) j := by
      intro j
      rw [show V.oldNodeEmbedding j = V.oldNode j from rfl, hV.current x (E.anchors.admissible a) j, hV.exact_hit]
    simp only [stepV]
    rw [extendScaleCoefficient_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show C.oldNodeEmbedding j = C.oldNode j from rfl,
      hC.current _ (W.anchors.admissible (V.index a)) j, hC.exact_hit]
  have sum : (∑ j, (extendScaleCoefficient V.oldNodeEmbedding (extendScaleCoefficient C.oldNodeEmbedding γ) + p • μ) j *
      E.field.scale x j) =
      (∑ j, γ j * X.field.scale (X.anchors.point (C.index (V.index a))) j) +
      (p : ℝ) * (∑ j, μ j * E.field.scale x j) := by
    simp only [Pi.add_apply,Pi.smul_apply,add_mul,Finset.sum_add_distrib]
    simp only [nsmul_eq_mul,mul_assoc]
    rw [← Finset.mul_sum,inner]
  simp only [Endpoint.leadingSize,Function.comp_apply,RealPacketField.monomial,monomialValue,exponent]
  change Real.exp (-(∑ j, (extendScaleCoefficient V.oldNodeEmbedding (extendScaleCoefficient C.oldNodeEmbedding γ) +
    p • μ) j * E.field.scale x j)) = _
  rw [sum,neg_add,Real.exp_add,show -((p : ℝ) * (∑ j, μ j * E.field.scale x j)) =
    (p : ℝ) * (-(∑ j, μ j * E.field.scale x j)) by ring,Real.exp_nat_mul]

#print axioms Segment.leadingSize_factor_two

/-- At a unit, samples which are negligible make the leading monomial negligible. -/
theorem Endpoint.negligible_leading_of_unit {i : Fin (X.d+1)} {δ : NumericalWidth}
    (unit : X.UnitAt i) (small : FloorNegligible δ (X.samples i)) :
    ∃ nz, FloorNegligible δ (X.leadingSize i nz) := by
  obtain ⟨nz, ok, _, lim⟩ := unit
  refine ⟨nz, ?_⟩
  set R := (X.history.packet (X.division i nz)).get ok with hR
  have res := X.history.packet_result _ (Option.some_get ok).symm
  have actual := (X.normalized i nz (Option.some_get ok).symm).2.2
  obtain ⟨ne, tends⟩ := lim true
  have cpos := norm_pos_iff.mpr ne
  have lower := tends.norm.eventually (lt_mem_nhds (half_lt_self cpos))
  have smallδ := δ.tends_zero.eventually (ge_mem_nhds (half_pos cpos))
  intro N
  filter_upwards [small (N+1), PacketFormula.result_tail X.slots X.anchors res, lower, smallδ]
    with a hs inside hl hδ
  change ‖X.field.monomial (X.firstExponent i nz) (X.anchors.point a)‖ ≤ δ.value a ^ N
  change ‖(X.slots i).value (X.anchors.point a)‖ ≤ δ.value a ^ (N+1) at hs
  rw [actual _ inside, norm_mul] at hs
  have hRv : δ.value a ≤ ‖R.value (X.anchors.point a)‖ := by
    rw [← Complex.norm_real]
    exact hδ.trans hl.le
  have step : ‖X.field.monomial (X.firstExponent i nz) (X.anchors.point a)‖ * δ.value a ≤
      δ.value a ^ N * δ.value a :=
    calc _ ≤ ‖X.field.monomial (X.firstExponent i nz) (X.anchors.point a)‖ * ‖R.value (X.anchors.point a)‖ :=
          mul_le_mul_of_nonneg_left hRv (norm_nonneg _)
      _ ≤ δ.value a ^ (N+1) := hs
      _ = δ.value a ^ N * δ.value a := pow_succ _ _
  exact le_of_mul_le_mul_right step (δ.positive a)

#print axioms Endpoint.negligible_leading_of_unit

end Hilbert16.CleanRoom
