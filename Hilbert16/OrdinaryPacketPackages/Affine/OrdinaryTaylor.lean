import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
/-! # Finite ordinary Taylor extraction under an affine change -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open scoped BigOperators

variable {n N : ℕ} {b c : Space n}

/-- Finite real Taylor extraction commutes with the affine ordinary change
at every point where the original real reference is analytic.
Source: 04-calculus.tex:34–57,185–241. -/
theorem affineOrdinaryTest_realTaylor (L : Space n ≃L[ℝ] Space n)
    (T : OrdinaryTest n b N) (M : ℕ) (u v : ℝ) (hu : (u : ℂ) ∈ T.domain)
    (j : Fin n) :
    realTaylor M (fun w => ((affineOrdinaryTest b c L T).real_reference w j : ℂ)) u v =
      complexAffineOrdinary c b L.symm
        (fun i => realTaylor M (fun w => (T.real_reference w i : ℂ)) u v) j := by
  let d : Space n := c - L.symm b
  let coeff : Fin n → ℂ := fun i => (L.symm.toContinuousLinearMap (Pi.single i 1) j : ℂ)
  have hjet (a : ℕ) :
      realJet a (fun w => ((affineOrdinaryTest b c L T).real_reference w j : ℂ)) u =
        (if a = 0 then (d j : ℂ) else 0) +
          ∑ i, coeff i * realJet a (fun w => (T.real_reference w i : ℂ)) u := by
    cases a with
    | zero =>
      change (((d + L.symm.toContinuousLinearMap (T.real_reference u)) j : ℝ) : ℂ) =
        (d j : ℂ) + ∑ i, coeff i * (T.real_reference u i : ℂ)
      rw [Pi.add_apply, Complex.ofReal_add, clm_apply_eq_sum]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, coeff]
    | succ a =>
      rw [ite_eq_right (Nat.succ_ne_zero a), zero_add]
      exact realJet_affine_image (testRealDomain_open T) hu (testReference_smooth T)
        d L.symm.toContinuousLinearMap j (Nat.succ_pos a)
  simp only [complexAffineOrdinary, Pi.add_apply, complexOrdinaryLinear_apply]
  change (∑ a ∈ Finset.range (M + 1), (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) *
      realJet a (fun w => ((affineOrdinaryTest b c L T).real_reference w j : ℂ)) u) =
    (d j : ℂ) + ∑ i, coeff i *
      (∑ a ∈ Finset.range (M + 1), (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) *
        realJet a (fun w => (T.real_reference w i : ℂ)) u)
  simp_rw [hjet, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  have hconstant : (∑ a ∈ Finset.range (M + 1),
      (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) *
        (if a = 0 then (d j : ℂ) else 0)) = (d j : ℂ) := by
    simp [mul_ite]
  rw [hconstant, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  ring

end Hilbert16.InversePackets.DatumEstimates
