import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.OrdinaryTaylor
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-! # Finite ordinary Taylor controls under an affine change -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open scoped BigOperators

variable {m n k N : ℕ} {F : FlagSignature m k} {b c : Space n}

/-- An affine change rescales the common finite jet and Taylor-error bounds
by constants of that change. The regions, backsteps and requested order are
unchanged. The original real reference at each comparison is in its domain
by the root angular room, so no extra real-domain premise is required.
Source: 04-calculus.tex:34–62,185–241. -/
def affinePullTaylorControl (L : Space n ≃L[ℝ] Space n)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (first : Fin m) (first_zero : first.val = 0) (M : ℕ)
    (H : OrdinaryTaylorControl A M) : OrdinaryTaylorControl (pullControlled b c L A) M where
  constant := ‖c - L.symm b‖ + inverseBound L * H.constant
  constant_positive := by
    have := inverseBound_pos L
    have := H.constant_positive
    positivity
  smallJets := fun w => scaleModulus (H.smallJets w) (inverseBound L) (inverseBound_pos L).le
  real_jet_bound := by
    intro i j a ha u hu hforward
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · change ‖((affineOrdinaryMap c b L.symm ((A.test i).ordinary.real_reference u) j : ℝ) : ℂ)‖ ≤ _
      exact affine_reference_value_le b c L _ j H.constant_positive.le
        (fun i' => H.real_jet_bound i i' 0 (Nat.zero_le _) u hu hforward)
    · change ‖realJet a (fun v => ((((c - L.symm b) + L.symm.toContinuousLinearMap
          ((A.test i).ordinary.real_reference v)) j : ℝ) : ℂ)) u‖ ≤ _
      rw [realJet_affine_image (testRealDomain_open (A.test i).ordinary) hu
        (testReference_smooth (A.test i).ordinary) (c - L.symm b) L.symm.toContinuousLinearMap j hpos]
      refine (sum_coeff_le L j
        (fun i' => H.real_jet_bound i i' a ha u hu hforward) H.constant_positive.le).trans ?_
      exact le_add_of_nonneg_left (norm_nonneg _)
  positive_jet_small := by
    intro w i j a hpos ha u hu hforward hw
    change ‖realJet a (fun v => ((((c - L.symm b) + L.symm.toContinuousLinearMap
        ((A.test i).ordinary.real_reference v)) j : ℝ) : ℂ)) u‖ ≤ _
    rw [realJet_affine_image (testRealDomain_open (A.test i).ordinary) hu
      (testReference_smooth (A.test i).ordinary) (c - L.symm b) L.symm.toContinuousLinearMap j hpos]
    exact sum_coeff_le L j (fun i' => H.positive_jet_small w i i' a hpos ha u hu hforward hw)
      ((H.smallJets w).nonnegative u)
  comparison := by
    intro i sign band j u v hz hforward
    have hu : (u : ℂ) ∈ (A.test i).ordinary.domain := by
      have hstart : ((A.test i).geometry.room true first).start < u := by
        have h := (A.test i).cut_lt_re_of_mem_room hz
        rw [(A.test i).geometry.common_start true first, (A.test i).geometry_backstep]
        simpa using h
      exact ((A.test i).room_ordinary_range ((A.test i).geometry.root_ray first first_zero true u hstart)).1
    change ‖complexAffineOrdinary c b L.symm ((A.test i).ordinary.value _ ) j -
      realTaylor M (fun w => ((affineOrdinaryTest b c L (A.test i).ordinary).real_reference w j : ℂ))
        u v‖ ≤ _
    rw [affineOrdinaryTest_realTaylor L (A.test i).ordinary M u v hu j]
    simp only [complexAffineOrdinary, Pi.add_apply, complexOrdinaryLinear_apply]
    change ‖((c - L.symm b) j : ℂ) +
        ∑ l, (L.symm.toContinuousLinearMap (Pi.single l 1) j : ℂ) *
          (A.test i).ordinary.value ((u : ℂ) + Complex.I * v) l -
      (((c - L.symm b) j : ℂ) +
        ∑ l, (L.symm.toContinuousLinearMap (Pi.single l 1) j : ℂ) *
          realTaylor M (fun w => ((A.test i).ordinary.real_reference w l : ℂ)) u v)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    refine (sum_coeff_le L j (fun l => H.comparison i sign band l u v hz hforward)
      (mul_nonneg H.constant_positive.le (pow_nonneg (abs_nonneg v) _))).trans ?_
    calc
      inverseBound L * (H.constant * |v| ^ (M + 1)) =
          inverseBound L * H.constant * |v| ^ (M + 1) := by ring
      _ ≤ (‖c - L.symm b‖ + inverseBound L * H.constant) * |v| ^ (M + 1) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _))
          (pow_nonneg (abs_nonneg v) _)

/-- The actual pushed affine family has the same finite Taylor controls after
the forward affine change, with its fixed rescaling of constants.
Source: 04-calculus.tex:34–62,185–241. -/
def affinePushTaylorControl (L : Space n ≃L[ℝ] Space n)
    {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F c (pullRequest b c L W) ι)
    (first : Fin m) (first_zero : first.val = 0) (M : ℕ)
    (H : OrdinaryTaylorControl A M) : OrdinaryTaylorControl (pushControlled b c L A) M :=
  affinePullTaylorControl (c := b) L.symm A first first_zero M H

end Hilbert16.InversePackets.DatumEstimates
