import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Original
/-! # Ordinary affine subspaces of the original trial interpolant -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

variable {n N : ℕ} {b : Space n}

/-- The concrete interpolant stays in every real affine ordinary subspace
containing the original path. The same interpolant satisfies every equation
simultaneously, together with its original bounds, target and lower jets.
Source: 04-calculus.tex:715–745. -/
theorem originalTrialInterpolant_constraints (Q : OrdinaryInterpolationRequest n b)
    (T : OrdinaryTest n b N) (z : ℂ) (height room remainder)
    (hu : (z.re : ℂ) ∈ T.domain) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀c : c₀ ≤ iScale Q)
    (hh : |(originalTrialDatum Q T z height room remainder).height| < iRadius Q)
    (hamp : interpolationAmplitude (originalTrialDatum Q T z height room remainder) c₀ <
      iRadius Q) :
    ∀ (p : ℕ) (M : Fin p → Fin n → ℝ),
      (∀ v, OrdinaryConstraint b M (T.value v)) →
        ∀ v, OrdinaryConstraint b M
          ((iInterpolant Q (originalTrialDatum Q T z height room remainder)
            hc₀ hc₀c hh hamp).test.value v) := by
  intro p M hpath v e
  have hrow : ∀ v, interpolationComplexForm (M e) (T.value v) =
      (interpolationRealForm (M e) b : ℂ) := by
    intro v
    apply sub_eq_zero.mp
    simpa [interpolationComplexForm, interpolationRealForm, mul_sub,
      Finset.sum_sub_distrib] using hpath v e
  have h := originalTrialInterpolant_affine Q T z height room remainder hu
    hc₀ hc₀c hh hamp (M e) hrow v
  have hz := sub_eq_zero.mpr h
  simpa [interpolationComplexForm, interpolationRealForm, mul_sub,
    Finset.sum_sub_distrib] using hz

end Hilbert16.InversePackets.DatumEstimates
