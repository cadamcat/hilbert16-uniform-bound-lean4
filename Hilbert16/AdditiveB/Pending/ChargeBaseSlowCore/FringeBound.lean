import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
/-! # Gevrey bound of the fringe coefficients of a slow expansion -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner chargeArguments chargeSeries
  chargeProfileSum)
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeExpansion

variable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}

/-- The fringe coefficients of an expansion are bounded by `G ^ (j + 1) j!` on the capped fringe room.
Proof sketch: `G := (E.count + 1) * max_t (E.term t).outer.gevrey` (or `1 + ∑_t gevrey_t`); each term is bounded by
`outer_bound` at `u = args …` (in `ball center radius` by `inner_mem`, `‖ζ 0‖ ≤ ‖ζ‖ < 2 r`); a sum of at most `count`
terms each `≤ g ^ (j + 1) j!` is `≤ (count + 1) g ^ (j + 1) j! ≤ ((count + 1) g) ^ (j + 1) j!`.
Source: `06-additive.tex:778–779,1173–1196`. -/
theorem exists_fringe_bound (E : SlowChargeExpansion d r θ₀ α₀ room upper) (π : ℤ × ℤ × ℕ × ℕ) :
    ∃ G : ℝ, 0 < G ∧
      ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
          w ∈ room → ‖ζ 0‖ ^ d * R < 128 * ‖q‖ →
            ‖E.fringe π j R q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) := by
  -- a common bound `M` for the Gevrey constants of the terms, with `M ≥ 1`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + ∑ t : Fin E.count, (E.term t).outer.gevrey := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ t : Fin E.count, (E.term t).outer.gevrey :=
      Finset.sum_nonneg fun t _ => by linarith [(E.term t).outer.one_le_gevrey]
    linarith
  have hgM : ∀ t : Fin E.count, (E.term t).outer.gevrey ≤ M := by
    intro t
    have := Finset.single_le_sum (f := fun t' : Fin E.count => (E.term t').outer.gevrey)
      (fun t' _ => by linarith [(E.term t').outer.one_le_gevrey]) (Finset.mem_univ t)
    linarith
  refine ⟨((E.count : ℝ) + 1) * M, mul_pos (by positivity) (by linarith), ?_⟩
  intro j R q ζ w hq hqR hζ hw hd
  have hζ0 : ‖ζ 0‖ < 2 * r := lt_of_le_of_lt (norm_le_pi_norm ζ 0) (mem_ball_zero_iff.mp hζ)
  -- each term is bounded by `M ^ (j + 1) * j!`
  have hterm : ∀ t : Fin E.count,
      ‖(E.term t).fringeCoeff j R q ζ w‖ ≤ M ^ (j + 1) * (j.factorial : ℝ) := by
    intro t
    have hrad : 0 < (E.term t).outer.radius := (E.term t).outer.radius_pos
    have hpi : ‖(E.term t).args R q (ζ 0) w - (E.term t).outer.center‖ ≤
        (E.term t).outer.radius / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
      simpa [SlowChargeTerm.args] using (E.term t).inner_mem i R q (ζ 0) w hq hqR hζ0 hw hd
    have hball : (E.term t).args R q (ζ 0) w ∈
        Metric.ball (E.term t).outer.center (E.term t).outer.radius := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    have hb := (E.term t).outer.outer_bound j q ζ w _ hq hζ hw hball
    have hg0 : 0 ≤ (E.term t).outer.gevrey := by linarith [(E.term t).outer.one_le_gevrey]
    have hpow : (E.term t).outer.gevrey ^ (j + 1) ≤ M ^ (j + 1) :=
      pow_le_pow_left₀ hg0 (hgM t) (j + 1)
    calc ‖(E.term t).fringeCoeff j R q ζ w‖
        = ‖(E.term t).outer.outer j q ζ w ((E.term t).args R q (ζ 0) w)‖ := rfl
      _ ≤ (E.term t).outer.gevrey ^ (j + 1) * (j.factorial : ℝ) := hb
      _ ≤ M ^ (j + 1) * (j.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
  -- at most `count` terms contribute
  have hcard : (E.termsOf π).card ≤ E.count := by
    unfold SlowChargeExpansion.termsOf
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hcardR : ((E.termsOf π).card : ℝ) ≤ (E.count : ℝ) := by exact_mod_cast hcard
  have hcount : (E.count : ℝ) ≤ ((E.count : ℝ) + 1) ^ (j + 1) := by
    have h0 : (0 : ℝ) ≤ E.count := Nat.cast_nonneg _
    have := le_self_pow₀ (a := (E.count : ℝ) + 1) (n := j + 1) (by linarith) (Nat.succ_ne_zero j)
    linarith
  have hXnn : 0 ≤ M ^ (j + 1) * (j.factorial : ℝ) :=
    mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  unfold SlowChargeExpansion.fringe
  calc ‖∑ t ∈ E.termsOf π, (E.term t).fringeCoeff j R q ζ w‖
      ≤ ∑ t ∈ E.termsOf π, ‖(E.term t).fringeCoeff j R q ζ w‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ E.termsOf π, M ^ (j + 1) * (j.factorial : ℝ) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = ((E.termsOf π).card : ℝ) * (M ^ (j + 1) * (j.factorial : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (E.count : ℝ) * (M ^ (j + 1) * (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hcardR hXnn
    _ ≤ ((E.count : ℝ) + 1) ^ (j + 1) * (M ^ (j + 1) * (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hcount hXnn
    _ = (((E.count : ℝ) + 1) * M) ^ (j + 1) * (j.factorial : ℝ) := by
        rw [mul_pow]
        ring

end SlowChargeExpansion

end Hilbert16.AdditiveB
