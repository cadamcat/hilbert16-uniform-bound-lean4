import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SubtractiveBarrier
/-!
# Real-scale bounds for corrected first-band proxies

Small absolute bias preserves a positive logarithmic floor. The original
angular real-part comparisons bound every corrected scale, and hence the
complete corrected barrier, by the current real reference scale.
Source: 03-separation.tex:321–335,413–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Hilbert16.Blueprint
open scoped BigOperators

/-- A unit subtraction changes a logarithm above seventeen by at most one. -/
theorem subtractiveLogLift_re_ge_sixteen {L bias : ℂ}
    (hL : 17 ≤ L.re) (hbias : ‖bias‖ ≤ 1) :
    16 ≤ (subtractiveLogLift L bias).re := by
  have hden : 2 ≤ Real.exp L.re := by linarith [Real.add_one_le_exp L.re]
  have hsmall : ‖bias‖ / Real.exp L.re ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hchange : ‖subtractiveLogLift L bias - L‖ ≤ 1 := by
    apply (subtractiveLogLift_properties hsmall).2.trans
    rw [div_le_one (Real.exp_pos _)]
    linarith
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hchange)).1
  simp only [Complex.sub_re] at hre
  linarith

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Ordered reference logarithms and unit angular error bound every
corrected scale by the same multiple of the current real scale. -/
theorem norm_firstBandBiasedScale_le_reference (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0) {bias : ℂ → ℂ} {sign : Bool} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign p).domain)
    (herror : T.geometry.error.value z.re ≤ 1)
    (hfloor : 17 ≤ (firstBandLog T p p z).re) (hbias : ‖bias z‖ ≤ 1)
    (horder : ∀ l, T.path.referenceLog l z.re ≤ T.path.referenceLog p z.re)
    (l : Fin m) :
    ‖firstBandBiasedScale T p bias l z‖ ≤ (Real.exp 1 + 1) * T.path.scale p z.re := by
  have hraw (j : Fin m) :
      ‖firstBandScale T p j z‖ ≤ Real.exp 1 * T.path.scale p z.re := by
    have hpj : p ≤ j := by change p.val ≤ j.val; omega
    have hreal := (abs_le.mp (T.geometry.angular_real sign p j z hpj hz)).2
    rw [← firstBandLog_eqOn E hp j sign hz] at hreal
    rw [firstBandScale, Complex.norm_exp, FreePath.scale, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [horder j])
  have hreal := (abs_le.mp (T.geometry.angular_real sign p p z le_rfl hz)).2
  rw [← firstBandLog_eqOn E hp p sign hz] at hreal
  have hreference : 0 ≤ T.path.referenceLog p z.re := by linarith
  have hscale : 1 ≤ T.path.scale p z.re := by
    exact Real.one_le_exp_iff.mpr hreference
  by_cases hl : l = p
  · subst l
    simp only [firstBandBiasedScale, ite_true]
    calc
      _ ≤ ‖firstBandScale T p p z‖ + ‖bias z‖ := norm_sub_le _ _
      _ ≤ Real.exp 1 * T.path.scale p z.re + T.path.scale p z.re :=
        add_le_add (hraw p) (hbias.trans hscale)
      _ = _ := by ring
  · simp only [firstBandBiasedScale, ite_eq_right hl]
    exact (hraw l).trans (by nlinarith [Real.exp_pos (T.path.referenceLog p z.re)])

/-- A common norm bound on all scales controls the full later sum and
the inverse logarithmic power, including when there are no later indices. -/
theorem norm_full_power_barrier_le {m : ℕ} (p : Fin m) (scale : Fin m → ℂ)
    {L : ℂ} {W K B : ℝ} (hB : 0 ≤ B) (hscale : ∀ l, ‖scale l‖ ≤ B)
    (hK : 1 ≤ K) (hL : 16 ≤ L.re) :
    ‖scale p - (W : ℂ) * ∑ l ∈ Finset.univ.filter (p < ·), scale l -
      scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤
        (2 + |W| * (m : ℝ)) * B := by
  classical
  let S := Finset.univ.filter (p < ·)
  have hcard : (S.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show S.card ≤ m by simpa using Finset.card_le_univ S)
  have hsum : ‖∑ l ∈ S, scale l‖ ≤ (m : ℝ) * B := by
    calc
      _ ≤ ∑ l ∈ S, ‖scale l‖ := norm_sum_le _ _
      _ ≤ ∑ _l ∈ S, B := Finset.sum_le_sum fun l _ => hscale l
      _ = (S.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * B := mul_le_mul_of_nonneg_right hcard hB
  have hinverse : (Complex.exp ((K : ℂ) * Complex.log L))⁻¹ = inverseLogPower K L := by
    simp only [inverseLogPower, neg_mul, Complex.exp_neg]
  have hpower : ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ B := by
    rw [div_eq_mul_inv, hinverse, norm_mul]
    have hinverseBound : ‖inverseLogPower K L‖ ≤ 1 :=
      (norm_inverseLogPower_le hK hL).trans (by norm_num)
    calc
      _ ≤ ‖scale p‖ * 1 := mul_le_mul_of_nonneg_left hinverseBound (norm_nonneg _)
      _ ≤ B := by simpa only [mul_one] using hscale p
  calc
    _ ≤ ‖scale p - (W : ℂ) * ∑ l ∈ S, scale l‖ +
        ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ := norm_sub_le _ _
    _ ≤ (‖scale p‖ + ‖(W : ℂ) * ∑ l ∈ S, scale l‖) +
        ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ = (‖scale p‖ + |W| * ‖∑ l ∈ S, scale l‖) +
        ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (B + |W| * ((m : ℝ) * B)) + B := add_le_add
      (add_le_add (hscale p) (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))) hpower
    _ = _ := by ring

end Hilbert16.PackageProofs.HolomorphicProxies
