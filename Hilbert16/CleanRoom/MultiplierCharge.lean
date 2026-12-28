import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CommonCharge
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WidthLowerOrder
import Hilbert16.CleanRoom.WidthTerms
import Hilbert16.Retest.PrefixSupport
/-! # The finite denominator loss at a structural width

At an inner occurrence use the original charge. At an outer
occurrence the width exponent is added to the term before
collection. Charge its inverse from that sum and the original
width, all on the same sequence of center hits.
Source: `05-elimination.tex:264–281,283–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r B a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {q : Position source (D.n + D.k)}

private theorem neg_cast_iff {M N : ℕ} (same : M = N) (δ : Space M) :
    exponentOfCoordinates N (δ ∘ Fin.cast same.symm) < 0 ↔
      exponentOfCoordinates M δ < 0 := by
  subst N
  exact Iff.rfl

set_option maxHeartbeats 1800000 in
theorem multiplier_charge
    (units : ∀ᶠ i in atTop, 0 < R.referenceTransverse i ∧ R.referenceTransverse i ≤ 1)
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (index : a ≤ C.shape.length) (mem : q ∈ C.interval a)
    (same : q.before.m = J.m) (unit : q.before.Expression) (γ : Space q.before.m)
    (store : q.instruction = .absorb (.mul unit (.monomial γ)))
    (width : γ ∘ Fin.cast same.symm ∈ Factors.inventory J.F J.instructions C.changes)
    (δ : Space q.before.m) (seen : δ ∈ (unit.exposed q.before.instructions).exponents)
    (neg : exponentOfCoordinates q.before.m δ < 0) :
    ∃ j, C.reverseExponents.get j = -(δ ∘ Fin.cast same.symm) ∧
      Factors.moderate (C.reverseExponents.get j) (fun i => J.field.scale (R.hit i))
        R.referenceTransverse ∧
      ∀ᶠ i in atTop, R.referenceTransverse i ^ (B + B) ≤
        monomialValue J.field (C.reverseExponents.get j) (R.hit i) := by
  obtain ⟨j, eq⟩ := Segment.reverse_multiplier index mem same unit γ store (-δ)
    (.inr (by rwa [neg_neg])) (by rw [negate_order]; exact neg_nonneg.mpr neg.le)
  have read : C.reverseExponents.get j = -(δ ∘ Fin.cast same.symm) := eq
  have above := C.reverse_nonnegative j
  rw [read] at above
  obtain ⟨hm, scales⟩ := C.earlier.scale_positions
  have lower : ∀ᶠ i in atTop, R.referenceTransverse i ^ (B + B) ≤
      Factors.exponential (-(δ ∘ Fin.cast same.symm)) (J.field.scale (R.hit i)) := by
    rcases List.mem_append.mp seen with outer | inner
    · apply Factors.width_lower D.anchors.flag hm scales units (low _ width)
      intro negative
      have add : δ ∘ Fin.cast same.symm + γ ∘ Fin.cast same.symm =
          (δ + γ) ∘ Fin.cast same.symm := rfl
      rw [add, neg_cast_iff same] at negative
      rw [add]
      exact low _ (Segment.interval_inverted mem same _ store _
        (PacketFormula.width_lifted (u := unit.exposed q.before.instructions) outer) negative).2
    · have charge := (Segment.interval_inverted mem same _ store δ
        (PacketFormula.width_exponents.mpr (Or.inr inner)) neg).2
      filter_upwards [units, low _ charge] with i hi bound
      exact (pow_le_pow_of_le_one hi.1.le hi.2 (Nat.le_add_right B B)).trans bound
  refine ⟨j, read, ?_⟩
  rw [read]
  exact ⟨Factors.moderate_of_lower D.anchors.flag hm scales units above lower, lower⟩

#print axioms multiplier_charge

end Hilbert16.CleanRoom.LiftRequest
