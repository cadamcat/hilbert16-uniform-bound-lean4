import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
/-! # The common small amplitude of the broad comparison interpolants -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- One far threshold works for every moving target when the assigned
positive jets and heights have common vanishing moduli. A narrower
offset bump pays the uniformly bounded displacement of the zeroth jet.
Source: `04-calculus.tex:741–745,751–786,847–855`. -/
theorem comparisonInterpolationInput (S : OrdinaryInterpolationScheme Q)
    (jets heights : VanishingModulus) {K : ℝ} (nonnegative : 0 ≤ K) :
    ∃ start : ℝ, ∀ (ι : Type) (data : ι → OrdinaryInterpolationDatum Q),
      (∀ i, start ≤ (data i).anchor) →
      (∀ i, ‖(data i).jet 0 - b‖ ≤ K) →
      (∀ i a, 0 < a → a ≤ Q.matchOrder → ‖(data i).jet a‖ ≤ jets.value (data i).anchor) →
      (∀ i, |(data i).height| ≤ heights.value (data i).anchor) →
      ∃ I : OrdinaryInterpolationFamilyInput S ι, I.datum = data := by
  let broad (u : ℝ) := Real.exp (-u)
  have broadTends : Tendsto broad atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  let ε : VanishingModulus := {
    value := fun u => K * broad u + (Q.matchOrder + 1 : ℝ) * jets.value u +
      (1 + Q.targetError) * heights.value u
    nonnegative := fun u => by
      have hj := jets.nonnegative u
      have hh := heights.nonnegative u
      have ht := Q.targetError_nonnegative
      positivity
    tends_zero := by
      simpa only [mul_zero, zero_add] using
        (((tendsto_const_nhds (x := K)).mul broadTends).add
          ((tendsto_const_nhds (x := (Q.matchOrder + 1 : ℝ))).mul jets.tends_zero)).add
          ((tendsto_const_nhds (x := 1 + Q.targetError)).mul heights.tends_zero)
  }
  obtain ⟨start, all⟩ := eventually_atTop.mp
    ((ε.tends_zero.eventually (Iio_mem_nhds S.radius_positive)).and
      (heights.tends_zero.eventually (Iio_mem_nhds (lt_min zero_lt_one S.radius_positive))))
  refine ⟨start, fun ι data after frozen small short => ?_⟩
  let c (i : ι) := min S.scale (broad (data i).anchor)
  have cpos (i : ι) : 0 < c i := lt_min S.scale_positive (Real.exp_pos _)
  have bound (i : ι) : interpolationAmplitude (data i) (c i) ≤ ε.value (data i).anchor := by
    let D := data i
    have haveHeight := (all D.anchor (after i)).2
    have height1 : |D.height| ≤ 1 :=
      (short i).trans (haveHeight.le.trans (min_le_left _ _))
    have exponent : 1 ≤ Q.errorOrder - Q.lowerOrder - 2 := by
      have margin := Q.error_margin
      omega
    have hm : |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2) ≤ heights.value D.anchor :=
      (pow_le_pow_of_le_one (abs_nonneg _) height1 exponent).trans (by simpa only [pow_one] using short i)
    have hjet : interpolationJetSize D ≤ (Q.matchOrder + 1 : ℝ) * jets.value D.anchor := by
      unfold interpolationJetSize
      calc
        _ ≤ ∑ _ ∈ Finset.range (Q.matchOrder + 1), jets.value D.anchor := by
          apply Finset.sum_le_sum
          intro a ha
          by_cases h : a = 0
          · simpa only [h, if_pos] using jets.nonnegative D.anchor
          · rw [if_neg h]
            exact small i a (Nat.pos_of_ne_zero h) (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have offset : c i * ‖D.jet 0 - b‖ ≤ K * broad D.anchor := by
      calc
        _ ≤ broad D.anchor * K :=
          mul_le_mul (min_le_right _ _) (frozen i) (norm_nonneg _) (Real.exp_nonneg _)
        _ = _ := mul_comm _ _
    exact add_le_add (add_le_add offset hjet)
      (mul_le_mul_of_nonneg_left hm (by linarith [Q.targetError_nonnegative]))
  exact ⟨{
    datum := data
    bumpScale := c
    bump_positive := cpos
    bump_le := fun _ => min_le_left _ _
    height_small := fun i => (short i).trans_lt ((all _ (after i)).2.trans_le (min_le_right _ _))
    amplitude_small := fun i => (bound i).trans_lt (all _ (after i)).1
    small := ε
    amplitude_bound := bound
  }, rfl⟩

#print axioms comparisonInterpolationInput

end Hilbert16.CleanRoom
