import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.UniversalRoomWidth.CosineZero
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.UniversalRoomWidth.LastClock
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.UniversalRoomWidth.RoomSlices
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open UniversalRoomWidth

/-- The last free exponential clock bounds every angular room independently
of its stored geometry constants.
Source: 02-flags.tex:288–364,581–634. -/
theorem angularRooms_im_lt_four_div_exp {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    (z : ℂ) (hz : z ∈ (geometry.room sign j).domain) (hre : 1 ≤ z.re) :
    |z.im| < 4 / Real.exp z.re := by
  have hu : geometry.commonStart < z.re := by
    have := hz.1
    rwa [geometry.common_start] at this
  obtain ⟨t, ht0, ht, hsin⟩ := first_cosine_zero hre
  by_contra hbound
  have hbound : 4 / Real.exp z.re ≤ |z.im| := le_of_not_gt hbound
  have habs : |signedHeight sign z| = |z.im| := by
    cases sign <;> simp [signedHeight, lateralSign]
  rw [← habs] at hbound
  have hpre := slices_preconnected geometry sign hu
  have hzero := zero_mem_slices geometry sign hu
  have hpoint := mem_slices geometry sign j hz
  have hcos : ∀ v : ℝ, v = t ∨ v = -t →
      (Complex.exp (Complex.exp (atHeight sign z.re v))).re = 0 := by
    intro v hv
    rcases hv with rfl | rfl <;> cases sign <;>
      simp [Complex.exp_re, Complex.exp_im, atHeight, lateralSign,
        Real.sin_neg, mul_neg, hsin, Real.cos_neg, Real.cos_pi_div_two]
  by_cases hheight : 0 ≤ signedHeight sign z
  · rw [abs_of_nonneg hheight] at hbound
    have hv := hpre.Icc_subset hzero hpoint
      (show t ∈ Set.Icc 0 (signedHeight sign z) from ⟨ht0.le, by linarith⟩)
    have hp := doubleExp_re_pos_on_slice geometry sign hu hv
    rw [hcos t (Or.inl rfl)] at hp
    exact lt_irrefl _ hp
  · have hheight' : signedHeight sign z < 0 := lt_of_not_ge hheight
    rw [abs_of_neg hheight'] at hbound
    have hv := hpre.Icc_subset hpoint hzero
      (show -t ∈ Set.Icc (signedHeight sign z) 0 from ⟨by linarith, by linarith⟩)
    have hp := doubleExp_re_pos_on_slice geometry sign hu hv
    rw [hcos (-t) (Or.inr rfl)] at hp
    exact lt_irrefl _ hp

end Hilbert16.OrdinaryPacketPackages
