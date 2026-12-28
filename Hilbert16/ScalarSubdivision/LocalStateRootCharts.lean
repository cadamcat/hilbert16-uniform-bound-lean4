import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.RealRootMargins
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Regular roots on fixed intervals for nearby ordinary and profile data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- A regular baseline root gives a fixed state interval and an ordinary
and profile neighborhood on which the root is unique and regular.
Source: 09-subdivision.tex:365–401. -/
theorem local_state_root_chart {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (q : Space n × ℝ)
    (hD : complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    (hzero : stateFieldValue E q.1 0 q.2 = 0)
    {c : ℝ} (hc : 0 < c) (hm : c ≤ |stateFieldDerivative E ((q.1, 0), q.2)|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 2 * ρ < ε ∧ 0 < δ ∧
      ∀ y : Space n, dist y q.1 < δ → ∀ X : Space r, ‖X‖ < δ →
        (∀ t ∈ Icc (q.2 - ρ) (q.2 + ρ),
          complexify (stateProfileArguments y X t) ∈ E.domain) ∧
        ∃ z ∈ Ioo (q.2 - ρ) (q.2 + ρ), stateFieldValue E y X z = 0 ∧
          c / 2 ≤ |stateFieldDerivative E ((y, X), z)| ∧
          ∀ w ∈ Icc (q.2 - ρ) (q.2 + ρ), stateFieldValue E y X w = 0 → w = z := by
  let W := {v : (Space n × Space r) × ℝ |
    complexify (stateProfileArguments v.1.1 v.1.2 v.2) ∈ E.domain}
  have hW : IsOpen W := E.domain_open.preimage
    ((complexify_continuous _).comp (stateProfileArguments_continuous n r))
  obtain ⟨a, ha, hroom⟩ := Metric.isOpen_iff.mp hW ((q.1, 0), q.2) hD
  obtain ⟨b, hb, hderiv⟩ := Metric.continuousAt_iff.mp
    (stateFieldDerivative_continuousAt E ((q.1, 0), q.2) hD) (c / 2) (half_pos hc)
  let R := min a b
  have hR : 0 < R := lt_min ha hb
  let ρ := min (R / 2) (ε / 4)
  have hρ : 0 < ρ := lt_min (half_pos hR) (by positivity)
  have hρR : ρ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hρε : 2 * ρ < ε := by
    have h := min_le_right (R / 2) (ε / 4)
    change 2 * min (R / 2) (ε / 4) < ε
    linarith
  obtain ⟨d, hd, hvalue⟩ := Metric.continuousAt_iff.mp
    (stateFieldValue_analytic E ((q.1, 0), q.2) hD).continuousAt
    ((c / 2) * ρ) (mul_pos (half_pos hc) hρ)
  let δ := min (R / 2) (d / 2)
  have hδ : 0 < δ := lt_min (half_pos hR) (half_pos hd)
  have hδR : δ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hδd : δ < d := (min_le_right _ _).trans_lt (half_lt_self hd)
  refine ⟨ρ, δ, hρ, hρε, hδ, ?_⟩
  intro y hy X hX
  have hdist (t : ℝ) (ht : t ∈ Icc (q.2 - ρ) (q.2 + ρ)) :
      dist ((y, X), t) ((q.1, (0 : Space r)), q.2) < R := by
    simp only [Prod.dist_eq, dist_zero_right, Real.dist_eq, max_lt_iff]
    exact ⟨⟨hy.trans hδR, hX.trans hδR⟩,
      (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_lt hρR⟩
  have hdom (t : ℝ) (ht : t ∈ Icc (q.2 - ρ) (q.2 + ρ)) :
      complexify (stateProfileArguments y X t) ∈ E.domain :=
    hroom ((hdist t ht).trans_le (min_le_left _ _))
  have hvar (t : ℝ) (ht : t ∈ Icc (q.2 - ρ) (q.2 + ρ)) :
      |stateFieldDerivative E ((y, X), t) - stateFieldDerivative E ((q.1, 0), q.2)| < c / 2 := by
    simpa only [Real.dist_eq] using hderiv ((hdist t ht).trans_le (min_le_right _ _))
  have hsmall : |stateFieldValue E y X q.2| < (c / 2) * ρ := by
    have hdist₀ : dist ((y, X), q.2) ((q.1, (0 : Space r)), q.2) < d := by
      simp only [Prod.dist_eq, dist_zero_right, dist_self, max_lt_iff]
      exact ⟨⟨hy.trans hδd, hX.trans hδd⟩, hd⟩
    simpa only [Real.dist_eq, hzero, sub_zero] using hvalue hdist₀
  have hsign : (∀ t ∈ Icc (q.2 - ρ) (q.2 + ρ), c / 2 ≤ stateFieldDerivative E ((y, X), t)) ∨
      (∀ t ∈ Icc (q.2 - ρ) (q.2 + ρ), stateFieldDerivative E ((y, X), t) ≤ -(c / 2)) := by
    by_cases hs : 0 ≤ stateFieldDerivative E ((q.1, 0), q.2)
    · left
      rw [abs_of_nonneg hs] at hm
      intro t ht
      linarith [(abs_lt.mp (hvar t ht)).1]
    · right
      rw [abs_of_neg (lt_of_not_ge hs)] at hm
      intro t ht
      linarith [(abs_lt.mp (hvar t ht)).2]
  obtain ⟨z, hz, hroot, hmargin, _hdist, huniq⟩ := exists_unique_root_of_derivative_margin hρ (half_pos hc)
    (fun t ht => stateFieldValue_hasDerivAt E y X t (hdom t ht)) hsign hsmall
  exact ⟨hdom, z, hz, hroot, hmargin, huniq⟩

#print axioms local_state_root_chart

end Hilbert16.ScalarSubdivision
