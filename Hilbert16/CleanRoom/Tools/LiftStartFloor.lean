import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionReferenceWidth
/-! # The floor of a start room below the promoted reference scale

A floor read at the reference indices of a lift request as a calibrated
reference width is bounded below by the square of the ambient reference
transverse: at a reference index the square of the reference transverse is
at most the reference width (`comparable_reference_of_calibration`), and off
the reference indices the ambient reference transverse is zero.
Source: `05-elimination.tex:84–98,245–251,389–400,847–861`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

/-- A nonnegative floor which is at least the square of the reference
transverse at every far reference index is at least the square of the ambient
reference transverse, capped at one. -/
theorem startFloor_of_reference {σ : ℕ → ℝ} (nonneg : ∀ a, 0 ≤ σ a)
    (bound : ∀ᶠ t in atTop, R.referenceTransverse t ^ 2 ≤ σ (R.referenceIndex t)) :
    ∀ᶠ a in atTop, min 1 (1 * R.ambientReferenceTransverse a ^ 2) ≤ σ a := by
  have strict : StrictMono R.referenceIndex :=
    (Endpoint.indexAt_strictMono R.augmented.2.2.2.1).comp (Endpoint.indexAt_strictMono C.earlier)
  obtain ⟨N, hN⟩ := eventually_atTop.mp bound
  filter_upwards [eventually_ge_atTop (R.referenceIndex N)] with a ha
  by_cases hit : ∃ t, R.referenceIndex t = a
  · obtain ⟨t, rfl⟩ := hit
    have ht : N ≤ t := strict.le_iff_le.mp ha
    rw [ambientReferenceTransverse, onClock_at _ R.referenceIndex_inj, one_mul]
    exact (min_le_right _ _).trans (hN t ht)
  · have zero : R.ambientReferenceTransverse a = 0 := by
      rw [ambientReferenceTransverse, onClock, dif_neg hit]
    rw [zero, zero_pow two_ne_zero, mul_zero, min_eq_right zero_le_one]
    exact nonneg a

/-- A calibrated promotion request has the square of its ambient reference
transverse, capped at one, below every floor read at its reference indices as
the absolute physical width. -/
theorem startFloor_of_calibration (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {c : Space l} {q : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d c q ξ) (cal : R.Calibrated) (ref : NumericalWidth)
    (physical : ∀ᶠ t in atTop, |R.physicalWidth (R.referenceIndex t)| = ref.value t)
    {σ : ℕ → ℝ} (nonneg : ∀ a, 0 ≤ σ a) (floor : ∀ t, σ (R.referenceIndex t) = ref.value t) :
    ∀ᶠ a in atTop, min 1 (1 * R.ambientReferenceTransverse a ^ 2) ≤ σ a := by
  apply R.startFloor_of_reference nonneg
  filter_upwards [R.comparable_reference_of_calibration calculus mode cal ref physical] with t ht
  rw [floor]
  exact ht.2.2.2.1

#print axioms startFloor_of_reference
#print axioms startFloor_of_calibration

end Hilbert16.CleanRoom.LiftRequest
