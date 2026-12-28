import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixValues
/-! # A uniform margin between inner clock rooms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- Take `eta := min ((T - threshold) / 2) (angle * T / (4 * (angle + 1)))`.
For `q'` in the closed ball, the changes of both real and imaginary parts
are at most `eta`. The real threshold follows from its first bound.
The signed angular margin is at least `angle * q.re / 2`, while its
change is at most `(angle + 1) * eta`, less than `angle * T / 2`.
Source: `06-additive.tex:1209–1300,1436–1450`; `07-regular.tex:528–557`. -/
theorem additiveInnerRoom_exists_uniform_closedBall (threshold T angle : ℝ)
    (hT : threshold < T) (hTpos : 0 < T) (hangle : 0 < angle) :
    ∃ η : ℝ, 0 < η ∧ ∀ (sign : Bool) (q : ℂ),
      q ∈ additiveInnerRoom T (angle / 2) sign →
        Metric.closedBall q η ⊆ additiveInnerRoom threshold angle sign := by
  have hden : (0 : ℝ) < 4 * (angle + 1) := by linarith
  have hη1 : (0 : ℝ) < (T - threshold) / 2 := by linarith
  have hη2 : (0 : ℝ) < angle * T / (4 * (angle + 1)) := div_pos (mul_pos hangle hTpos) hden
  obtain ⟨η, hηpos, hηa, hηb⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ (T - threshold) / 2 ∧
      η * (4 * (angle + 1)) ≤ angle * T :=
    ⟨min ((T - threshold) / 2) (angle * T / (4 * (angle + 1))), lt_min hη1 hη2,
      min_le_left _ _, (le_div_iff₀ hden).mp (min_le_right _ _)⟩
  have hB : 0 < angle * T := mul_pos hangle hTpos
  refine ⟨η, hηpos, ?_⟩
  intro sign q hq q' hq'
  simp only [additiveInnerRoom, Set.mem_setOf_eq] at hq ⊢
  obtain ⟨hx, hang⟩ := hq
  have hd : dist q' q ≤ η := Metric.mem_closedBall.mp hq'
  rw [Complex.dist_eq] at hd
  obtain ⟨hre1, hre2⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans hd)
  obtain ⟨him1, him2⟩ := abs_le.mp ((Complex.abs_im_le_norm _).trans hd)
  simp only [Complex.sub_re, Complex.sub_im] at hre1 hre2 him1 him2
  have hxT : angle * T < angle * q.re := mul_lt_mul_of_pos_left hx hangle
  have hx1 : angle * (-η) ≤ angle * (q'.re - q.re) := mul_le_mul_of_nonneg_left hre1 hangle.le
  have hx2 : angle * (q'.re - q.re) ≤ angle * η := mul_le_mul_of_nonneg_left hre2 hangle.le
  split_ifs at hang ⊢ with hs
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

end Hilbert16.AdditiveA
