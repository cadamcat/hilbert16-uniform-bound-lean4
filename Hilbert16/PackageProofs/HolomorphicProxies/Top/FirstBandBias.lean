import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.AnalyticSubtraction
import Hilbert16.PackageProofs.HolomorphicProxies.Top.BiasModulus
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SubtractiveBarrier
/-!
# Inward holomorphic perturbations of the first-band scales

Only the current scale is perturbed. Its prescribed logarithm is lifted
compatibly, and the unchanged later-scale sum cancels in the barrier error.
One common bias dominates the controlled family's side approximation error.
Source: 03-separation.tex:117–120,413–433,1376–1379.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- The current scale is shifted inward; later scales keep their values. -/
def firstBandBiasedScale (T : PacketTest F n b R) (p : Fin m)
    (bias : ℂ → ℂ) (l : Fin m) : ℂ → ℂ :=
  if l = p then fun z => firstBandScale T p l z - bias z else firstBandScale T p l

/-- The current logarithm keeps the compatible prescribed lift. -/
def firstBandBiasedLog (T : PacketTest F n b R) (p : Fin m)
    (bias : ℂ → ℂ) (l : Fin m) : ℂ → ℂ :=
  if l = p then fun z => subtractiveLogLift (firstBandLog T p l z) (bias z)
  else firstBandLog T p l

/-- The unperturbed barrier with its full later-scale sum. -/
def firstBandBarrier (T : PacketTest F n b R) (p : Fin m) (W K : ℝ) (z : ℂ) : ℂ :=
  firstBandScale T p p z - (W : ℂ) *
    ∑ l ∈ Finset.univ.filter (p < ·), firstBandScale T p l z -
      firstBandScale T p p z / Complex.exp ((K : ℂ) * Complex.log (firstBandLog T p p z))

/-- The perturbed barrier uses exactly the perturbed scales and lift. -/
def firstBandBiasedBarrier (T : PacketTest F n b R) (p : Fin m)
    (bias : ℂ → ℂ) (W K : ℝ) (z : ℂ) : ℂ :=
  firstBandBiasedScale T p bias p z - (W : ℂ) *
    ∑ l ∈ Finset.univ.filter (p < ·), firstBandBiasedScale T p bias l z -
      firstBandBiasedScale T p bias p z /
        Complex.exp ((K : ℂ) * Complex.log (firstBandBiasedLog T p bias p z))

/-- Every later term cancels from the actual full barrier difference. -/
theorem firstBandBiasedBarrier_sub (T : PacketTest F n b R) (p : Fin m)
    (bias : ℂ → ℂ) (W K : ℝ) (z : ℂ) :
    firstBandBiasedBarrier T p bias W K z - firstBandBarrier T p W K z =
      scalePowerBarrier (Complex.exp (firstBandLog T p p z) - bias z)
          (subtractiveLogLift (firstBandLog T p p z) (bias z)) K -
        scalePowerBarrier (Complex.exp (firstBandLog T p p z)) (firstBandLog T p p z) K := by
  have hsum : ∑ l ∈ Finset.univ.filter (p < ·), firstBandBiasedScale T p bias l z =
      ∑ l ∈ Finset.univ.filter (p < ·), firstBandScale T p l z := by
    apply Finset.sum_congr rfl
    intro l hl
    simp only [firstBandBiasedScale, ite_eq_right (ne_of_gt (Finset.mem_filter.mp hl).2)]
  unfold firstBandBiasedBarrier
  rw [hsum]
  simp only [firstBandBiasedScale, firstBandBiasedLog, ite_true,
    firstBandBarrier, firstBandScale, scalePowerBarrier]
  ring

/-- The common biased scales remain holomorphic on the actual first-band
room union wherever the bias itself is holomorphic. -/
theorem firstBandBiasedScale_analyticAt {T : PacketTest F n b R}
    (E : PacketEvaluation C T) {p : Fin m} (hp : p.val = 0) {bias : ℂ → ℂ} {z : ℂ}
    (hz : ∃ sign, z ∈ (T.geometry.room sign p).domain)
    (hbias : AnalyticAt ℂ bias z) (l : Fin m) :
    AnalyticAt ℂ (firstBandBiasedScale T p bias l) z := by
  by_cases hl : l = p
  · subst l
    apply ((firstBandScale_analyticOnNhd E hp p z hz).sub hbias).congr
    exact Eventually.of_forall (fun w => by simp only [firstBandBiasedScale, ite_true]; rfl)
  · simpa only [firstBandBiasedScale, ite_eq_right hl] using
      firstBandScale_analyticOnNhd E hp l z hz

/-- Small relative subtraction preserves analyticity of the prescribed lift. -/
theorem firstBandBiasedLog_analyticAt {T : PacketTest F n b R}
    (E : PacketEvaluation C T) {p : Fin m} (hp : p.val = 0) {bias : ℂ → ℂ} {z : ℂ}
    (hz : ∃ sign, z ∈ (T.geometry.room sign p).domain)
    (hbias : AnalyticAt ℂ bias z)
    (hsmall : ‖bias z‖ / Real.exp (firstBandLog T p p z).re ≤ 1 / 2) (l : Fin m) :
    AnalyticAt ℂ (firstBandBiasedLog T p bias l) z := by
  by_cases hl : l = p
  · subst l
    simpa only [firstBandBiasedLog, ite_true] using
      analyticAt_subtractiveLogLift (firstBandLog_analyticOnNhd E hp p z hz) hbias hsmall
  · simpa only [firstBandBiasedLog, ite_eq_right hl] using
      firstBandLog_analyticOnNhd E hp l z hz

/-- The biased logarithms exponentiate to the very same biased scales. -/
theorem firstBandBiased_exp_identity (T : PacketTest F n b R) (p : Fin m)
    (bias : ℂ → ℂ) (z : ℂ)
    (hsmall : ‖bias z‖ / Real.exp (firstBandLog T p p z).re ≤ 1 / 2) (l : Fin m) :
    Complex.exp (firstBandBiasedLog T p bias l z) = firstBandBiasedScale T p bias l z := by
  by_cases hl : l = p
  · subst l
    simpa only [firstBandBiasedLog, firstBandBiasedScale, ite_true, firstBandScale] using
      (subtractiveLogLift_properties hsmall).1
  · simp only [firstBandBiasedLog, firstBandBiasedScale, ite_eq_right hl, firstBandScale]

/-- The absolute scale error and compatible logarithm error are bounded by
the same bias independently of the member and index. -/
theorem firstBandBiased_approximation (T : PacketTest F n b R) (p : Fin m)
    (bias : ℂ → ℂ) (z : ℂ) (hfloor : 17 ≤ (firstBandLog T p p z).re)
    (hbias : ‖bias z‖ ≤ 1) (l : Fin m) :
    ‖firstBandBiasedScale T p bias l z - firstBandScale T p l z‖ ≤ ‖bias z‖ ∧
      ‖firstBandBiasedLog T p bias l z - firstBandLog T p l z‖ ≤ 2 * ‖bias z‖ := by
  by_cases hl : l = p
  · subst l
    have hden : 2 ≤ Real.exp (firstBandLog T p p z).re := by
      linarith [Real.add_one_le_exp (firstBandLog T p p z).re]
    have hsmall : ‖bias z‖ / Real.exp (firstBandLog T p p z).re ≤ 1 / 2 := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith
    refine ⟨?_, ?_⟩
    · simp only [firstBandBiasedScale, ite_true, sub_sub_cancel_left, norm_neg, le_refl]
    · simp only [firstBandBiasedLog, ite_true]
      apply (subtractiveLogLift_properties hsmall).2.trans
      rw [div_le_iff₀ (Real.exp_pos _)]
      nlinarith [norm_nonneg (bias z)]
  · simp only [firstBandBiasedScale, firstBandBiasedLog, ite_eq_right hl,
      sub_self, norm_zero, norm_nonneg, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _),
      and_self]

/-- A sector-controlled bias gives a uniform inward decrease of the full
barrier; the bound is independent of its later-scale weight. -/
theorem firstBandBiasedBarrier_decrease (T : PacketTest F n b R) (p : Fin m)
    (bias : ℂ → ℂ) (W K : ℝ) (z : ℂ) (hfloor : 17 ≤ (firstBandLog T p p z).re)
    (hK : 2 ≤ K) (hKupper : K ≤ 4) (hbias : ‖bias z‖ ≤ 1)
    (hsector : ‖bias z‖ ≤ 2 * (bias z).re) :
    ‖firstBandBiasedBarrier T p bias W K z - firstBandBarrier T p W K z + bias z‖ ≤
        ‖bias z‖ / 8 ∧
      (firstBandBiasedBarrier T p bias W K z).re ≤
        (firstBandBarrier T p W K z).re - (3 / 4 : ℝ) * (bias z).re := by
  have hnorm : ‖firstBandBiasedBarrier T p bias W K z -
      firstBandBarrier T p W K z + bias z‖ ≤ ‖bias z‖ / 8 := by
    rw [firstBandBiasedBarrier_sub]
    exact (scalePowerBarrier_subtractive_control hfloor hK hKupper hbias).2.2
  refine ⟨hnorm, ?_⟩
  have hreal := (Complex.re_le_norm
    (firstBandBiasedBarrier T p bias W K z - firstBandBarrier T p W K z + bias z)).trans hnorm
  simp only [Complex.add_re, Complex.sub_re] at hreal
  linarith

/-- Before perturbation, the common barrier agrees exactly with each
original determination wherever its first-band room is defined. -/
theorem firstBandBarrier_eq_on_room {T : PacketTest F n b R} (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0) (sign : Bool) (W K : ℝ) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign p).domain) :
    firstBandBarrier T p W K z = (T.geometry.determination sign p).barrier p W K z := by
  have hlog (l : Fin m) := firstBandLog_eqOn E hp l sign hz
  unfold firstBandBarrier firstBandScale BandDetermination.barrier BandDetermination.scale
  simp only [hlog]

/-- The approximate defining equation bounds the raw barrier at every
zero of the original defining function in its actual room. -/
theorem firstBandBarrier_re_le_side_error {T : PacketTest F n b R} (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0) (sign : Bool) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign p).domain)
    (hside : (T.geometry.sideDefining sign p z).re = 0) :
    (firstBandBarrier T p T.geometry.sideWeight T.geometry.sidePower z).re ≤
      T.geometry.error.value z.re := by
  rw [firstBandBarrier_eq_on_room E hp sign T.geometry.sideWeight T.geometry.sidePower hz]
  have hreal := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (T.geometry.side_approximation sign p z hz))).1
  simp only [Complex.sub_re, hside] at hreal
  linarith

/-- A bias chosen from the common angular error makes the corrected
barrier strictly negative on every original side zero in the unit strip. -/
theorem firstBandBiasedBarrier_re_neg_on_side {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    {p : Fin m} (hp : p.val = 0) (i : ι) (sign : Bool) (bias : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign p).domain)
    (hside : ((A.test i).geometry.sideDefining sign p z).re = 0)
    (hfloor : 17 ≤ (firstBandLog (A.test i) p p z).re)
    (hbias : ‖bias z‖ ≤ 1) (hsector : ‖bias z‖ ≤ 2 * (bias z).re)
    (hmajorant : (sideBiasTarget A.geometry_error).value z.re ≤ (bias z).re) :
    (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower z).re < 0 := by
  have hold := firstBandBarrier_re_le_side_error (E i) hp sign hz hside
  have hdecrease := (firstBandBiasedBarrier_decrease (A.test i) p bias
    (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z hfloor
    (A.test i).geometry.sidePower_lower (A.test i).geometry.sidePower_upper hbias hsector).2
  have herror := A.geometry_error_le_of_mem_room hz
  change 4 * (A.geometry_error.value z.re + Real.exp (-z.re)) ≤ (bias z).re at hmajorant
  nlinarith [Real.exp_pos (-z.re), A.geometry_error.nonnegative z.re]

end Hilbert16.PackageProofs.HolomorphicProxies
