import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Paying the numerical controls of a fixed planned output

A request is prepared against a fixed planned request by taking over its side
weight, join bounds, buffers, safe interval, collar window and backstep, and
raising its jet and Taylor orders. Its labels, joins, words, uses, transitions,
normalizations, ordinary room and ordinary domain requirements are unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Take over the numerical angular controls of `P` in `R` and raise both
orders to at least those of `P` and `N`. Source: 03-separation.tex:91–112;
04-calculus.tex:223–231. -/
def plannedPreparation {n' : ℕ} {b' : Space n'} (R : PacketRequest m n k b)
    (P : PacketRequest m n' k b') (N : ℕ) : PacketRequest m n k b :=
  { R with
    minimumSideWeight := P.minimumSideWeight
    minimumSideWeight_positive := P.minimumSideWeight_positive
    maximumJoinEpsilon := P.maximumJoinEpsilon
    maximumJoinEpsilon_positive := P.maximumJoinEpsilon_positive
    angularBufferPowers := P.angularBufferPowers
    safeIntervalLength := P.safeIntervalLength
    safeIntervalLength_positive := P.safeIntervalLength_positive
    collarWindowConstant := P.collarWindowConstant
    collarWindowConstant_positive := P.collarWindowConstant_positive
    backstep := P.backstep
    backstep_positive := P.backstep_positive
    jetOrder := max (max R.jetOrder P.jetOrder) N
    taylorOrder := max (max R.taylorOrder P.taylorOrder) N }

/-- The preparation refines the request whenever the planned controls are at
least as demanding as the request's own. Source: 04-calculus.tex:223–231. -/
theorem plannedPreparation_refines {n' : ℕ} {b' : Space n'} {R : PacketRequest m n k b}
    {P : PacketRequest m n' k b'}
    (hside : R.minimumSideWeight ≤ P.minimumSideWeight)
    (heps : ∀ j, P.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j)
    (hback : R.backstep ≤ P.backstep) (N : ℕ) :
    R.Refines (plannedPreparation R P N) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, (fun _ h => h), hside, heps, (fun _ h => h),
    subset_rfl, (Nat.le_max_left _ _).trans (Nat.le_max_left _ _),
    (Nat.le_max_left _ _).trans (Nat.le_max_left _ _), hback, subset_rfl, subset_rfl,
    (fun _ h => h)⟩

/-- Preparing against the actual plan of an output pays all of its planned
output controls. Source: 03-separation.tex:91–112; 04-calculus.tex:223–231,695–731. -/
theorem plannedPreparation_controls {C : PacketCore Tag F n b} (D : PacketData C)
    (S R : PacketRequest m n k b) (N : ℕ) :
    PlannedOutputControls D S (plannedPreparation R (D.plan S).working N) :=
  ⟨le_rfl, (fun _ => le_rfl), (fun _ h => h), le_rfl, le_rfl,
    (Nat.le_max_right _ _).trans (Nat.le_max_left _ _),
    (Nat.le_max_right _ _).trans (Nat.le_max_left _ _), le_rfl⟩

/-- The preparation reaches both prescribed orders. -/
theorem plannedPreparation_orders {n' : ℕ} {b' : Space n'} (R : PacketRequest m n k b)
    (P : PacketRequest m n' k b') (N : ℕ) :
    N ≤ (plannedPreparation R P N).jetOrder ∧ N ≤ (plannedPreparation R P N).taylorOrder :=
  ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩

/-- Planned output controls are those of the planned numerical controls only:
two plans with the same numerical controls ask the same of an input.
Source: 04-calculus.tex:46–52,223–231,356–402. -/
theorem plannedOutputControls_of_numericalControlsSame {C₀ C₁ : PacketCore Tag F n b}
    {D₀ : PacketData C₀} {D₁ : PacketData C₁} {R₀ R₁ Q : PacketRequest m n k b}
    (h : (D₁.plan R₁).working.NumericalControlsSame (D₀.plan R₀).working) :
    PlannedOutputControls D₁ R₁ Q ↔ PlannedOutputControls D₀ R₀ Q := by
  unfold PlannedOutputControls
  rw [h.minimumSideWeight, h.maximumJoinEpsilon, h.angularBufferPowers,
    h.safeIntervalLength, h.collarWindowConstant, h.jetOrder, h.taylorOrder, h.backstep]

/-- Planned output controls pass to an input with the same numerical
controls. Source: 04-calculus.tex:223–231. -/
theorem PlannedOutputControls.of_numerical {C : PacketCore Tag F n b} {D : PacketData C}
    {R Q Q' : PacketRequest m n k b} (h : Q'.NumericalControlsSame Q)
    (hQ : PlannedOutputControls D R Q) : PlannedOutputControls D R Q' := by
  unfold PlannedOutputControls at hQ ⊢
  rw [h.minimumSideWeight, h.maximumJoinEpsilon, h.angularBufferPowers,
    h.safeIntervalLength, h.collarWindowConstant, h.jetOrder, h.taylorOrder, h.backstep]
  exact hQ

end Hilbert16.InversePackets.DatumEstimates
