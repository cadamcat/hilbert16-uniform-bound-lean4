import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Formula
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
/-! # Affine retention from the original ordinary path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.OrdinaryPacketPackages
open Set Filter
open scoped BigOperators Topology

variable {n N : ℕ} {b : Space n}

/-- Every positive source jet of an ordinary path lies in the homogeneous
kernel of each real affine relation of the path. The derivatives are taken
on its original real domain. Source: 04-calculus.tex:695–727. -/
theorem interpolation_sourceJet_kernel (T : OrdinaryTest n b N) (w : Space n)
    (hpath : ∀ z, interpolationComplexForm w (T.value z) = (interpolationRealForm w b : ℂ))
    (u : ℝ) (hu : (u : ℂ) ∈ T.domain) {a : ℕ} (ha : 0 < a) :
    interpolationRealForm w (T.sourceJet a u) = 0 := by
  have heq : EqOn (fun v : ℝ => ∑ j, (w j : ℂ) * (T.real_reference v j : ℂ))
      (fun _ => (interpolationRealForm w b : ℂ)) (testRealDomain T) := by
    intro v hv
    have h := hpath (v : ℂ)
    rw [T.real_agreement v hv] at h
    exact h
  have hsum := iteratedDerivWithin_sum_const_mul
    (testRealDomain_open T).uniqueDiffOn hu (a := a) Finset.univ (fun j => (w j : ℂ))
    (testReference_smooth T)
  have hc := iteratedDerivWithin_congr (n := a) heq hu
  rw [hsum, iteratedDerivWithin_const] at hc
  have hcast : (interpolationRealForm w (T.sourceJet a u) : ℂ) =
      ∑ j, (w j : ℂ) * iteratedDerivWithin a
        (fun v : ℝ => (T.real_reference v j : ℂ)) (testRealDomain T) u := by
    rw [← interpolationComplexForm_real]
    change (∑ j, (w j : ℂ) * (T.sourceJet a u j : ℂ)) = _
    apply Finset.sum_congr rfl
    intro j _
    rw [T.sourceJet_complex, Hilbert16.FlagPaths.realJet_eq_iteratedDeriv,
      iteratedDerivWithin_of_isOpen (testRealDomain_open T) hu]
  have hzero : (interpolationRealForm w (T.sourceJet a u) : ℂ) = 0 := by
    rw [hcast, hc]
    simp [ha.ne']
  exact_mod_cast hzero

/-- The real value and all positive jets of the actual original-trial datum
satisfy every affine relation of the original path.
Source: 04-calculus.tex:695–727. -/
theorem originalTrialDatum_affine_inputs (Q : OrdinaryInterpolationRequest n b)
    (T : OrdinaryTest n b N) (z : ℂ) (height room remainder)
    (hu : (z.re : ℂ) ∈ T.domain) (w : Space n)
    (hpath : ∀ v, interpolationComplexForm w (T.value v) = (interpolationRealForm w b : ℂ)) :
    interpolationRealForm w ((originalTrialDatum Q T z height room remainder).jet 0) =
        interpolationRealForm w b ∧
      (∀ a, 0 < a → a ≤ Q.matchOrder →
        interpolationRealForm w ((originalTrialDatum Q T z height room remainder).jet a) = 0) ∧
      interpolationComplexForm w (originalTrialDatum Q T z height room remainder).target =
        (interpolationRealForm w b : ℂ) := by
  refine ⟨?_, fun a ha _ => interpolation_sourceJet_kernel T w hpath z.re hu ha, hpath z⟩
  have h := hpath (z.re : ℂ)
  rw [T.real_agreement z.re hu, interpolationComplexForm_real] at h
  exact_mod_cast h

/-- Construct the same bounded interpolant from the original path and retain
all its real affine relations simultaneously, with no affine-jet premise.
The ordinary range, bounds, exact target and lower jets are the fields of this
same constructed interpolant. Source: 04-calculus.tex:695–745. -/
theorem originalTrialInterpolant_affine (Q : OrdinaryInterpolationRequest n b)
    (T : OrdinaryTest n b N) (z : ℂ) (height room remainder)
    (hu : (z.re : ℂ) ∈ T.domain) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀c : c₀ ≤ iScale Q)
    (hh : |(originalTrialDatum Q T z height room remainder).height| < iRadius Q)
    (hamp : interpolationAmplitude (originalTrialDatum Q T z height room remainder) c₀ <
      iRadius Q) :
    ∀ w : Space n,
      (∀ v, interpolationComplexForm w (T.value v) = (interpolationRealForm w b : ℂ)) →
        ∀ v, interpolationComplexForm w
          ((iInterpolant Q (originalTrialDatum Q T z height room remainder)
            hc₀ hc₀c hh hamp).test.value v) = (interpolationRealForm w b : ℂ) := by
  intro w hpath
  obtain ⟨hzero, hjets, htarget⟩ :=
    originalTrialDatum_affine_inputs Q T z height room remainder hu w hpath
  exact interpolation_interpolant_affine _ w hc₀ hc₀c hh hamp hzero hjets htarget

end Hilbert16.InversePackets.DatumEstimates
