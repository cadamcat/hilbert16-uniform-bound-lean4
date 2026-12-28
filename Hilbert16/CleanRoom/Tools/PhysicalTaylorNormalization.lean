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
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.Tools.PhysicalNormalization
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.TransverseUnit
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.FlagSequences.ExponentTransport
/-! # The prescribed normalized scalar throughout the physical lifted domain -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Segment

variable {X I E : Endpoint source}

/-- The retained monomial is the actual old monomial throughout
the chart on which the segment reads the original scales. -/
theorem monomial_of_hit (B : Segment X I E) (hits : B.Hits)
    (γ : Space X.m) (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
    monomialValue E.field (extendScaleCoefficient B.oldNodeEmbedding γ) x =
      monomialValue X.field γ (B.input x) := by
  unfold monomialValue
  rw [extendScaleCoefficient_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (γ i * ·) (hits.current x hx i)

end Segment

namespace Endpoint

variable {E : Endpoint source}

/-- Dividing a stored scalar by an arbitrary prescribed monomial
is the literal multiplication by the negative exponent. -/
theorem chosen_division_value (E : Endpoint source) (i : Fin (E.d+1))
    (γ : Space E.m) (x : Space (E.n+E.k)) :
    E.history.value (.mul (.base i) (.monomial (-γ))) x =
      (E.slots i).value x / monomialValue E.field γ x := by
  apply (eq_div_iff (Real.exp_ne_zero _)).mpr
  simp only [StageHistory.value,PacketFormula.value,PacketFormula.eval,monomialValue,Endpoint.field]
  rw [mul_assoc,← Real.exp_add]
  simp [Finset.sum_neg_distrib]

end Endpoint

namespace InductionCases

variable {X Y : Endpoint source}

/-- The normalized directional scalar reads the original stored
scalar divided by its first monomial at all actual admitted
inputs, not only at the reference samples. -/
theorem axis.normalized_value {i : Fin (X.d+1)} {p : ℕ} {z : Fin Y.n}
    (h : axis X i p Y z) :
    ∃ nz : ¬ (X.slots i).core.tree.array.IsZero, ∀ x ∈ Y.field.core.realDomain,
      (Y.slots (Fin.last Y.d)).value x =
        (X.slots i).value (X.inputAt Y h.1 x) / X.field.monomial (X.firstExponent i nz) (X.inputAt Y h.1 x) := by
  have count := h.slotCount
  obtain ⟨prior,_,_,_,nz,c,L,steps⟩ := h
  refine ⟨nz,fun x hx => ?_⟩
  have stored : Y.instructions[X.instructions.length]? = some (.absorb (X.division i nz)) := by
    rw [steps,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  rw [prior.stored (X.division i nz) stored (Fin.last Y.d) count _ hx,X.division_value]

end InductionCases

namespace Width

variable {U : Endpoint source} {w : StageWidth U}

/-- With constant unit one the actual width is its prescribed
monomial throughout the independent domain. -/
theorem current_of_pure (pure : w.unit = .const 1) (x : Space (U.n+U.k)) :
    w.current U x = monomialValue U.field w.exponent x := by
  simp [Width.current,Width.formula,pure,StageHistory.value,PacketFormula.value,PacketFormula.eval,
    monomialValue,Endpoint.field]

end Width

namespace InductionCases

variable {X Y W U E : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The actual lifted scalar divided by the product of the original
leading monomial and the prescribed transverse monomial to power
p is exactly the normalized directional scalar through the real
regular inverse, divided by the current pure width to power p. -/
theorem physical_taylor_normalization {i : Fin (X.d+1)} {p : ℕ} {z : Fin Y.n}
    (axisH : axis X i p Y z) (prior : Y.Earlier W)
    (C : Segment X X W) (plain : C.Plain) (Ch : C.Hits)
    (V : Segment W U E) (Vh : V.Hits)
    (width : StageWidth U) (pure : width.unit = .const 1) :
    ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero) (γ : Space E.m),
      γ = extendScaleCoefficient V.oldNodeEmbedding
          (extendScaleCoefficient C.oldNodeEmbedding (exponentCoordinates X.m (X.firstExponent i nz))) +
            p • (width.exponent ∘ Fin.cast V.sameFlag.symm) ∧
      ∀ x ∈ E.field.core.realDomain,
        E.history.value (.mul (.base (V.outputSlot (C.outputSlot i Ch.slots) Vh.slots)) (.monomial (-γ))) x =
          (Y.slots (Fin.last Y.d)).value (Y.inputAt W prior (V.input x)) /
            width.current U (V.atStart x) ^ p := by
  obtain ⟨nz,normal⟩ := axisH.normalized_value
  let β := extendScaleCoefficient C.oldNodeEmbedding (exponentCoordinates X.m (X.firstExponent i nz))
  let ν := width.exponent ∘ Fin.cast V.sameFlag.symm
  let γ := extendScaleCoefficient V.oldNodeEmbedding β + p • ν
  refine ⟨nz,γ,rfl,fun x hx => ?_⟩
  have wh := Vh.inside hx
  have yh := prior.inside _ wh
  have relation : X.inputAt Y axisH.1 (Y.inputAt W prior (V.input x)) = C.input (V.input x) := by
    rw [plain.input]
    change X.inputAt Y axisH.1 (Y.inputAt W prior (V.input x)) = X.inputAt W C.earlier (V.input x)
    exact (congrFun (Endpoint.inputAt_trans axisH.1 prior) (V.input x)).symm
  have lead : monomialValue E.field (extendScaleCoefficient V.oldNodeEmbedding β) x =
      X.field.monomial (X.firstExponent i nz) (C.input (V.input x)) := by
    rw [V.monomial_of_hit Vh β x hx,C.monomial_of_hit Ch _ _ wh]
    rfl
  have transverse : monomialValue E.field ν x = width.current U (V.atStart x) := by
    rw [Width.current_of_pure pure]
    exact V.earlier.monomial_back V.sameFlag.symm _ _ hx
  have product : monomialValue E.field γ x =
      monomialValue E.field (extendScaleCoefficient V.oldNodeEmbedding β) x *
        monomialValue E.field ν x ^ p := by
    unfold γ monomialValue
    simp only [Pi.add_apply,Pi.smul_apply,add_mul,Finset.sum_add_distrib,nsmul_eq_mul,mul_assoc]
    simp only [Pi.mul_apply,Pi.natCast_apply,mul_assoc]
    rw [← Finset.mul_sum,neg_add,Real.exp_add,
      show -((p:ℝ) * (∑ j, ν j * E.field.scale x j)) =
        (p:ℝ) * (-(∑ j, ν j * E.field.scale x j)) by ring,Real.exp_nat_mul]
  rw [E.chosen_division_value,Vh.values _ x hx,Ch.values i _ wh,product,lead,transverse,normal _ yh,relation]
  exact (div_div _ _ _).symm

#print axioms Segment.monomial_of_hit
#print axioms Endpoint.chosen_division_value
#print axioms axis.normalized_value
#print axioms Width.current_of_pure
#print axioms physical_taylor_normalization

end InductionCases
end Hilbert16.CleanRoom
