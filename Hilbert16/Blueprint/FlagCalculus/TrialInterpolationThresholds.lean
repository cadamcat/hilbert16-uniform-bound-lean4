import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Uniform far thresholds for the original trial interpolants -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- The broad bump pays the actual value offset using one positive scale.
The formula is fixed before choosing the trial interpolant.
Source: 04-calculus.tex:713–727,765–785. -/
def trialBumpScale (S : OrdinaryInterpolationScheme Q) (D : OrdinaryInterpolationDatum Q) : ℝ :=
  S.scale / (1 + |D.anchor|) / (1 + ‖D.jet 0 - b‖)

theorem trialBumpScale_positive (S : OrdinaryInterpolationScheme Q)
    (D : OrdinaryInterpolationDatum Q) : 0 < trialBumpScale S D := by
  have hscale := S.scale_positive
  unfold trialBumpScale
  positivity

theorem trialBumpScale_le (S : OrdinaryInterpolationScheme Q)
    (D : OrdinaryInterpolationDatum Q) : trialBumpScale S D ≤ S.scale := by
  have hscale := S.scale_positive
  apply le_trans (div_le_self (by positivity) (by linarith [norm_nonneg (D.jet 0 - b)]))
  exact div_le_self S.scale_positive.le (by linarith [abs_nonneg D.anchor])

theorem trialBumpScale_offset (S : OrdinaryInterpolationScheme Q)
    (D : OrdinaryInterpolationDatum Q) :
    trialBumpScale S D * ‖D.jet 0 - b‖ ≤ S.scale / (1 + |D.anchor|) := by
  have hscale := S.scale_positive
  unfold trialBumpScale
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + ‖D.jet 0 - b‖)]
  exact mul_le_mul_of_nonneg_left (by linarith : ‖D.jet 0 - b‖ ≤ 1 + ‖D.jet 0 - b‖)
    (by positivity)

/-- Every prescribed positive jet has the common source modulus; the
extra zeroth index harmlessly bounds the omitted zero term.
Source: 04-calculus.tex:765–780. -/
theorem interpolationJetSize_le_modulus (D : OrdinaryInterpolationDatum Q)
    (μ : VanishingModulus)
    (jets : ∀ a, 0 < a → a ≤ Q.matchOrder → ‖D.jet a‖ ≤ μ.value D.anchor) :
    interpolationJetSize D ≤ (Q.matchOrder + 1 : ℕ) * μ.value D.anchor := by
  unfold interpolationJetSize
  calc
    _ ≤ ∑ a ∈ Finset.range (Q.matchOrder + 1), μ.value D.anchor := by
      apply Finset.sum_le_sum
      intro a ha
      by_cases hz : a = 0
      · simp only [hz, ite_true]
        exact μ.nonnegative D.anchor
      · rw [if_neg hz]
        exact jets a (Nat.pos_of_ne_zero hz) (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    _ = _ := by simp

/-- The entire amplitude has one vanishing envelope before trial samples.
There is no common time-of-return assumption on the selected tests.
Source: 04-calculus.tex:765–786. -/
def trialAmplitudeEnvelope (S : OrdinaryInterpolationScheme Q)
    (jets heights : VanishingModulus) : VanishingModulus where
  value := fun u => S.scale / (1 + |u|) +
    (Q.matchOrder + 1 : ℕ) * jets.value u +
    (1 + Q.targetError) * heights.value u ^ (Q.errorOrder - Q.lowerOrder - 2)
  nonnegative := by
    intro u
    have hs := S.scale_positive
    have hj := jets.nonnegative u
    have hh := heights.nonnegative u
    have he := Q.targetError_nonnegative
    positivity
  tends_zero := by
    have hden : Tendsto (fun u : ℝ => 1 + |u|) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop
    have hb : Tendsto (fun u : ℝ => S.scale / (1 + |u|)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hden.inv_tendsto_atTop.const_mul S.scale
    have he : Q.errorOrder - Q.lowerOrder - 2 ≠ 0 := by
      have h := Q.error_margin
      omega
    have hh : Tendsto (fun u => heights.value u ^ (Q.errorOrder - Q.lowerOrder - 2)) atTop (𝓝 0) := by
      simpa only [zero_pow he] using heights.tends_zero.pow (Q.errorOrder - Q.lowerOrder - 2)
    simpa only [mul_zero, zero_add, add_zero] using
      (hb.add (jets.tends_zero.const_mul ((Q.matchOrder + 1 : ℕ) : ℝ))).add
        (hh.const_mul (1 + Q.targetError))

theorem interpolationAmplitude_le_envelope (S : OrdinaryInterpolationScheme Q)
    (D : OrdinaryInterpolationDatum Q) (jets heights : VanishingModulus)
    (hj : ∀ a, 0 < a → a ≤ Q.matchOrder → ‖D.jet a‖ ≤ jets.value D.anchor)
    (hh : |D.height| ≤ heights.value D.anchor) :
    interpolationAmplitude D (trialBumpScale S D) ≤
      (trialAmplitudeEnvelope S jets heights).value D.anchor := by
  have hpow : |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2) ≤
      heights.value D.anchor ^ (Q.errorOrder - Q.lowerOrder - 2) := by
    gcongr
  exact add_le_add (add_le_add (trialBumpScale_offset S D)
    (interpolationJetSize_le_modulus D jets hj))
      (mul_le_mul_of_nonneg_left hpow (by linarith [Q.targetError_nonnegative]))

/-- One far threshold precedes EVERY actual datum and target. The output
retains the original data and the explicit adaptive bump scales, so later
source constructions use these same functions and jets.
Source: 04-calculus.tex:702–711,765–786,847–855. -/
theorem trialInterpolation_far_threshold (S : OrdinaryInterpolationScheme Q)
    (jets heights : VanishingModulus) :
    ∃ start : ℝ, ∀ (ι : Type) (data : ι → OrdinaryInterpolationDatum Q),
      (∀ i a, 0 < a → a ≤ Q.matchOrder → ‖(data i).jet a‖ ≤ jets.value (data i).anchor) →
      (∀ i, |(data i).height| ≤ heights.value (data i).anchor) →
      (∀ i, start ≤ (data i).anchor) →
        ∃ I : OrdinaryInterpolationFamilyInput S ι,
          I.datum = data ∧ I.bumpScale = fun i => trialBumpScale S (data i) := by
  have ha := (trialAmplitudeEnvelope S jets heights).tends_zero.eventually
    (gt_mem_nhds S.radius_positive)
  have hh := heights.tends_zero.eventually (gt_mem_nhds S.radius_positive)
  obtain ⟨start, hstart⟩ := eventually_atTop.mp (ha.and hh)
  refine ⟨start, ?_⟩
  intro ι data hj hheight hafter
  exact ⟨{
    datum := data
    bumpScale := fun i => trialBumpScale S (data i)
    bump_positive := fun i => trialBumpScale_positive S (data i)
    bump_le := fun i => trialBumpScale_le S (data i)
    height_small := fun i => (hheight i).trans_lt (hstart _ (hafter i)).2
    amplitude_small := fun i => (interpolationAmplitude_le_envelope S (data i) jets heights
      (hj i) (hheight i)).trans_lt (hstart _ (hafter i)).1
    small := trialAmplitudeEnvelope S jets heights
    amplitude_bound := fun i => interpolationAmplitude_le_envelope S (data i) jets heights
      (hj i) (hheight i) }, rfl, rfl⟩

#print axioms trialBumpScale_offset
#print axioms interpolationJetSize_le_modulus
#print axioms trialAmplitudeEnvelope
#print axioms trialInterpolation_far_threshold

end Hilbert16.Blueprint
