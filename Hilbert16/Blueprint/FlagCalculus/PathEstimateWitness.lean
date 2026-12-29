import Hilbert16.FlagPaths.PathEstimates
import Hilbert16.PackageProofs.BackgroundSensitivity.ExponentialDifference
import Hilbert16.PackageProofs.BackgroundSensitivity.LeadingDerivative
/-! # A holomorphic one-node path with controlled zero backgrounds -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A single free node has no dependent triangular equations.
Source: 02-flags.tex:33–49,288–294. -/
def singleFreeSignature : FlagSignature 1 1 where
  freeNode := (OrderIso.refl _).toOrderEmbedding
  coefficient := fun _ _ => 0
  triangular := by intros; rfl
  leading := by intro i hi; exact (hi ⟨i, rfl⟩).elim

/-- The smallest-node continuation is the entire exponential. -/
def singleFreePath (q : ℕ) : FreePath singleFreeSignature where
  domain := univ
  domain_open := isOpen_univ
  start := (q : ℝ) + 1
  ray := by intros; trivial
  anchor := (q : ℝ) + 3
  anchor_after_start := by linarith
  freeLog z _ := Complex.exp z
  freeLog_analytic := fun z _ => analyticAt_pi_iff.mpr fun _ => analyticAt_cexp
  freeLog_real := by intro u hu i; simp
  referenceBackground := fun _ _ => 0
  referenceBackground_smooth := contDiff_const
  referenceLog := fun _ => Real.exp
  referenceLog_smooth := fun _ => Real.contDiff_exp
  free_agreement := fun _ u _ => (Complex.exp_ofReal_re u).symm
  dependent_agreement := by intro i u hu hi; exact (hi ⟨i, rfl⟩).elim
  smallestNode := 0
  smallest_last := rfl
  smallest_free := ⟨0, rfl⟩
  smallest_log := by intros; rfl
  uncappedAnchor := fun _ => none
  uncapped_positive := by intro i x h; cases h

private theorem realJet_zero (r : ℕ) : realJet r (fun _ : ℝ => (0 : ℂ)) = 0 := by
  ext u
  simp [Hilbert16.FlagPaths.realJet_eq_iteratedDeriv, iteratedDeriv_const]

def zeroControlledBackground (J : ℕ) : ControlledBackground J where
  domain := univ
  domain_open := isOpen_univ
  reference := fun _ => 0
  value := fun _ => 0
  smooth := contDiffOn_const
  reference_smooth := contDiff_const
  constant := 1
  constant_positive := zero_lt_one
  comparison := by
    intro a ha u v hv
    have ht : realTaylor J (fun _ => 0) u = 0 := by
      ext t; simp [realTaylor, realJet_zero]
    rw [ht]
    change ‖realJet a (fun _ : ℝ => (0 : ℂ)) v -
      realJet a (fun _ : ℝ => (0 : ℂ)) v‖ ≤ 1 * |v| ^ (J + 1 - a)
    simpa only [realJet_zero, Pi.zero_apply, sub_self, norm_zero] using
      (show (0 : ℝ) ≤ 1 * |v| ^ (J + 1 - a) by positivity)
  real_jet_bound := by intros; simp [realJet_zero]

end Hilbert16.Blueprint
