import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.PromotedUnitRead
import Hilbert16.CleanRoom.Tools.TransverseUnit
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The unit of the original scalar after the direct promotion

The exact normalized coordinate equation supplies the promoted
monomial as an extra exterior factor. The old exponent is extended
by zero at the new nodes. The remaining signed analytic unit has
its nonzero limit on every regime of the promoted chart.
Source: `05-elimination.tex:627–635,687–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I K E : Endpoint source}

/-- Zero extension of a monomial reads its exact old value on the
hit chart. -/
theorem monomial_at_hits (C : Segment X I E) (hits : C.Hits) (γ : Space X.m)
    (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
    E.field.monomial (exponentOfCoordinates E.m (extendScaleCoefficient C.oldNodeEmbedding γ)) x =
      X.field.monomial (exponentOfCoordinates X.m γ) (C.input x) := by
  unfold RealPacketField.monomial
  simp only [exponentCoordinates_ofCoordinates,extendScaleCoefficient_sum]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (γ i * ·) (hits.current x hx i)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once the normalized original scalar is the actual signed width,
the original scalar's own first exponent has a nonzero unit. -/
theorem unit_of_direct_promotion (C : Segment X I E) (hits : C.Hits)
    (S : Segment K K E) (plain : S.Plain) (hitS : S.Hits)
    (calculus : Packages.FormulaPacketClosure source)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (w : StageWidth K) (regular : w.Regular K) (sign : Bool)
    (normalized : ∀ x ∈ E.field.core.realDomain,
      X.history.value (X.division i nz) (C.input x) = w.current K (S.input x) * lateralSign sign) :
    E.UnitAt (C.outputSlot i hits.slots) := by
  let ν := exponentCoordinates X.m (X.firstExponent i nz)
  let α := extendScaleCoefficient C.oldNodeEmbedding ν
  let β := extendScaleCoefficient S.oldNodeEmbedding w.exponent
  let γ := exponentOfCoordinates E.m (α+β)
  let f (x : Space (E.n+E.k)) := lateralSign sign * K.history.value w.unit (S.input x)
  have factor (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
      (E.slots (C.outputSlot i hits.slots)).value x = E.field.monomial γ x * f x := by
    have read := normalized x hx
    have old : (X.slots i).value (C.input x) = X.field.monomial (exponentOfCoordinates X.m ν) (C.input x) *
        X.history.value (X.division i nz) (C.input x) := by
      change _ = X.field.monomial (exponentOfCoordinates X.m ν) (C.input x) *
        ((X.slots i).value (C.input x) * Real.exp (-(∑ j, (-ν) j * X.field.scale (C.input x) j)))
      unfold RealPacketField.monomial
      simp only [exponentCoordinates_ofCoordinates,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_neg]
      rw [mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    rw [hits.values i x hx,old,read,← C.monomial_at_hits hits ν x hx,Width.current_product,
      ← S.monomial_at_hits hitS w.exponent x hx]
    unfold RealPacketField.monomial γ α β f
    simp only [exponentCoordinates_ofCoordinates,Pi.add_apply,add_mul,Finset.sum_add_distrib,neg_add,Real.exp_add]
    ring
  obtain ⟨c,hc,lim⟩ := regular.unit_every_regime w calculus
  have hsign : lateralSign sign ≠ 0 := by cases sign <;> norm_num [lateralSign]
  refine E.unit_of_regime_factor (C.outputSlot i hits.slots) calculus γ f (lateralSign sign*c)
    (mul_ne_zero hsign hc.ne') factor fun W => ?_
  rw [show f = fun x => lateralSign sign * K.history.value w.unit (S.atStart x) from by dsimp only [f]; rw [plain.input]]
  exact (S.earlier.common_limit_pullback _ c lim W).const_mul _

#print axioms monomial_at_hits
#print axioms unit_of_direct_promotion

end Hilbert16.CleanRoom.Segment
