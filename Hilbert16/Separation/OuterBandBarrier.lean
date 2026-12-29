import Hilbert16.Separation.PositiveCorrections
import Hilbert16.Separation.OuterBandComparison
/-!
Compatible lifts turn absolute scale errors into absolute power-barrier
errors. This controls the actual corrected outer barrier across its
entering collar without amplifying a logarithm error by the owning scale.
Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- Two exponential lifts in the same principal difference strip select
the exact subtractive lift, without an injectivity assumption on a domain. -/
theorem eq_subtractiveLogLift_of_exp_eq {L M S : ℂ}
    (hidentity : Complex.exp M = S) (hbranch : |(M - L).im| < Real.pi) :
    M = subtractiveLogLift L (Complex.exp L - S) := by
  have hquotient : 1 - (Complex.exp L - S) / Complex.exp L = Complex.exp (M - L) := by
    rw [Complex.exp_sub, hidentity]
    field_simp
    ring
  rw [subtractiveLogLift, hquotient,
    Complex.log_exp (abs_lt.mp hbranch).1 (abs_lt.mp hbranch).2.le]
  ring

/-- Nearby compatible logarithms convert an absolute scale error into
an absolute power-barrier error with a constant independent of the scale. -/
theorem norm_scalePowerBarrier_sub_le_of_compatible_lifts {L M S : ℂ} {K : ℝ}
    (hidentity : Complex.exp M = S) (hbranch : |(M - L).im| < Real.pi)
    (hL : 17 ≤ L.re) (hK : 2 ≤ K) (hKupper : K ≤ 4)
    (hsmall : ‖S - Complex.exp L‖ ≤ 1) :
    ‖scalePowerBarrier S M K - scalePowerBarrier (Complex.exp L) L K‖ ≤
      2 * ‖S - Complex.exp L‖ := by
  have hlift := eq_subtractiveLogLift_of_exp_eq hidentity hbranch
  have hbound := norm_scalePowerBarrier_subtractive_sub_le (bias := Complex.exp L - S) hL hK hKupper
    (by simpa only [norm_sub_rev] using hsmall)
  rw [hlift]
  simpa only [sub_sub_cancel, norm_sub_rev] using hbound

/-- Absolute retained scale errors and a nearby compatible current lift
control the entire barrier, including every later-rate summand. -/
theorem norm_band_barrier_sub_le_of_compatible_lifts {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (B : BandDetermination P) (p : Fin m)
    (scale : Fin m → ℂ) (M : ℂ) {W K δ : ℝ} {z : ℂ}
    (hW : 0 ≤ W) (hK : 2 ≤ K) (hKupper : K ≤ 4)
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1) (hL : 17 ≤ (B.logarithm p z).re)
    (hidentity : Complex.exp M = scale p)
    (hlog : ‖M - B.logarithm p z‖ ≤ 1)
    (hscale : ∀ r, p ≤ r → ‖scale r - B.scale r z‖ ≤ δ) :
    ‖scalePowerBarrier (scale p) M K -
        (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r - B.barrier p W K z‖ ≤
      (2 + W * m) * δ := by
  have hbranch : |(M - B.logarithm p z).im| < Real.pi :=
    ((Complex.abs_im_le_norm _).trans hlog).trans_lt (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) Real.two_le_pi)
  have hcurrent := norm_scalePowerBarrier_sub_le_of_compatible_lifts hidentity hbranch
    hL hK hKupper ((hscale p le_rfl).trans hδsmall)
  change ‖scalePowerBarrier (scale p) M K -
    scalePowerBarrier (B.scale p z) (B.logarithm p z) K‖ ≤ 2 * ‖scale p - B.scale p z‖ at hcurrent
  have hsum : ‖∑ r ∈ Finset.univ.filter (p < ·), (scale r - B.scale r z)‖ ≤ (m : ℝ) * δ := by
    calc
      _ ≤ ∑ r ∈ Finset.univ.filter (p < ·), ‖scale r - B.scale r z‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.univ.filter (p < ·), δ :=
        Finset.sum_le_sum fun r hr => hscale r (Finset.mem_filter.mp hr).2.le
      _ ≤ ∑ _r : Fin m, δ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => hδ)
      _ = _ := by simp
  have heq : scalePowerBarrier (scale p) M K -
      (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r - B.barrier p W K z =
      (scalePowerBarrier (scale p) M K - scalePowerBarrier (B.scale p z) (B.logarithm p z) K) -
        (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), (scale r - B.scale r z) := by
    rw [Finset.sum_sub_distrib]
    unfold BandDetermination.barrier scalePowerBarrier
    ring
  rw [heq]
  calc
    _ ≤ ‖scalePowerBarrier (scale p) M K - scalePowerBarrier (B.scale p z) (B.logarithm p z) K‖ +
        ‖(W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), (scale r - B.scale r z)‖ := norm_sub_le _ _
    _ ≤ 2 * δ + W * ((m : ℝ) * δ) := add_le_add
      (hcurrent.trans (mul_le_mul_of_nonneg_left (hscale p le_rfl) (by norm_num)))
      (by rw [norm_mul, Complex.norm_of_nonneg hW]; exact mul_le_mul_of_nonneg_left hsum hW)
    _ = _ := by ring

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

end Hilbert16.Separation
