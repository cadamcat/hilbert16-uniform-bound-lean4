import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Constraints
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Original
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.SelectedAffine
/-! # Affine subspaces of arbitrary selected original-trial interpolants -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

variable {n N : ℕ} {b : Space n}

/-- Every selected interpolant of the actual original datum stays in all
affine subspaces containing the original path. The original jets supply the
homogeneous equations, so no affine-jet premise or new interpolant is needed.
Source: 04-calculus.tex:695–745. -/
theorem originalSelectedTrialInterpolant_constraints (Q : OrdinaryInterpolationRequest n b)
    (T : OrdinaryTest n b N) (z : ℂ) (height room remainder)
    (hu : (z.re : ℂ) ∈ T.domain) {c c₀ C : ℝ} (hc : 0 < c)
    (I : LowerJetInterpolant Q (originalTrialDatum Q T z height room remainder) c c₀ C)
    (hheight : |c * z.im| < Real.pi / 2) :
    ∀ (p : ℕ) (M : Fin p → Fin n → ℝ),
      (∀ v, OrdinaryConstraint b M (T.value v)) →
        ∀ v, OrdinaryConstraint b M (I.test.value v) := by
  intro p M hpath v e
  have hrow : ∀ v, interpolationComplexForm (M e) (T.value v) =
      (interpolationRealForm (M e) b : ℂ) := by
    intro v
    apply sub_eq_zero.mp
    simpa [interpolationComplexForm, interpolationRealForm, mul_sub,
      Finset.sum_sub_distrib] using hpath v e
  obtain ⟨hzero, hjets, htarget⟩ :=
    originalTrialDatum_affine_inputs Q T z height room remainder hu (M e) hrow
  have h := interpolation_selected_affine _ (M e) hc I hheight hzero hjets htarget v
  have hz := sub_eq_zero.mpr h
  simpa [interpolationComplexForm, interpolationRealForm, mul_sub,
    Finset.sum_sub_distrib] using hz

end Hilbert16.InversePackets.DatumEstimates
