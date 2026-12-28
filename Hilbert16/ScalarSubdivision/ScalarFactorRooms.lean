import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.AnalyticProfileSmallness
import Hilbert16.ScalarSubdivision.CompactProfileRooms
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Finite normalized scalar factors with uniform profile estimates -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- Finite actual ScalarFactors retain one analytic field, global
normalization, spare complex room and arbitrarily small profile correction
and weighted logarithmic derivative on compact ordinary arguments.
Source: 09-subdivision.tex:138–146,233–261. -/
theorem exists_profileScalarFactors_explicit {a n r : ℕ} (E : BoundedAnalyticField (n + r))
    (ordinary : Space a → Space n) (s : Fin r → ℝ) {S : Set (Space n)}
    (hS : IsCompact S)
    (hSD : ∀ y ∈ S, complexify (Fin.append y (0 : Space r)) ∈ E.domain)
    (hzero : ∀ y, fieldProfileValue E y 0 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ q : ℕ, ∃ f : Fin q → ScalarFactor a r,
      (∀ k, ∃ center : ComplexSpace (n + r), ∃ radius : ℝ, ∃ hradius : 0 < radius,
        ∃ hroom : Metric.ball center (2 * radius) ⊆ E.domain,
          f k = stateIndependentFactor E ordinary center radius hradius hroom) ∧
      (∀ k p X z, (f k).value p X z = fieldProfileValue E (ordinary p) X) ∧
      (∀ k p, (f k).value p 0 0 = 1) ∧
      ∀ p, ordinary p ∈ S → ∀ X : Space r, ‖X‖ < δ →
        (∀ j, |X j| < ε) ∧
        (∃ k, complexify ((f k).arguments p X 0) ∈ Metric.ball (f k).center (f k).radius) ∧
        ∀ k, |(f k).value p X 0 - 1| +
          |∑ j, s j * X j * fderiv ℝ (fun Y => (f k).value p Y 0) X (Pi.single j 1)| < ε := by
  obtain ⟨ρ, hρ, q, center, hroom, hcover⟩ := compact_profile_room_cover E hS hSD
  obtain ⟨η, hη, hηε, hsmall⟩ := boundedField_profile_smallness E s hS hSD
    (fun y _ => hzero y) hε
  let f : Fin q → ScalarFactor a r := fun k => stateIndependentFactor E ordinary
    (complexify (Fin.append (center k) (0 : Space r))) ρ hρ (hroom k).2
  have hvalue (k : Fin q) (p : Space a) (X : Space r) (z : ℝ) :
      (f k).value p X z = fieldProfileValue E (ordinary p) X :=
    stateIndependentFactor_value E ordinary _ ρ hρ (hroom k).2 p X z
  refine ⟨min η (ρ / 2), lt_min hη (half_pos hρ), (min_le_left _ _).trans hηε,
    q, f, (fun k => ⟨_, ρ, hρ, (hroom k).2, rfl⟩),
    hvalue, fun k p => (hvalue k p 0 0).trans (hzero _), fun p hp X hX => ?_⟩
  have hXη : ‖X‖ < η := hX.trans_le (min_le_left _ _)
  have hXρ : ‖X‖ < ρ := (hX.trans_le (min_le_right _ _)).trans (half_lt_self hρ)
  refine ⟨fun j => ?_, ?_, fun k => ?_⟩
  · have hj : |X j| ≤ ‖X‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm X j
    exact hj.trans_lt (hXη.trans_le hηε)
  · obtain ⟨k, hk⟩ := hcover (ordinary p) hp
    refine ⟨k, ?_⟩
    change complexify (Fin.append (Fin.append (ordinary p) X) (fun _ : Fin 1 => (0 : ℝ))) ∈
      Metric.ball (Fin.append (complexify (Fin.append (center k) (0 : Space r)))
        (0 : ComplexSpace 1)) ρ
    rw [Metric.mem_ball, dist_eq_norm]
    apply (pi_norm_lt_iff hρ).mpr
    intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · have hk' : ‖complexify (Fin.append (ordinary p) (0 : Space r)) -
            complexify (Fin.append (center k) (0 : Space r))‖ < ρ / 2 := by
          simpa only [dist_eq_norm] using hk
        have hc := (norm_le_pi_norm
          (complexify (Fin.append (ordinary p) (0 : Space r)) -
            complexify (Fin.append (center k) (0 : Space r))) (Fin.castAdd r l)).trans_lt hk'
        simpa only [Pi.sub_apply, complexify, Fin.append_left] using hc.trans (half_lt_self hρ)
      · have hl := (norm_le_pi_norm X l).trans_lt hXρ
        simpa only [Pi.sub_apply, complexify, Fin.append_left, Fin.append_right, Pi.zero_apply,
          Complex.ofReal_zero, sub_zero, Complex.norm_real] using hl
    · simp only [Pi.sub_apply, complexify, Fin.append_right, Pi.zero_apply,
        Complex.ofReal_zero, sub_self, norm_zero]
      exact hρ
  · simp_rw [hvalue]
    exact (hsmall (ordinary p) hp X hXη).2

theorem exists_profileScalarFactors {a n r : ℕ} (E : BoundedAnalyticField (n + r))
    (ordinary : Space a → Space n) (s : Fin r → ℝ) {S : Set (Space n)}
    (hS : IsCompact S)
    (hSD : ∀ y ∈ S, complexify (Fin.append y (0 : Space r)) ∈ E.domain)
    (hzero : ∀ y, fieldProfileValue E y 0 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ q : ℕ, ∃ f : Fin q → ScalarFactor a r,
      (∀ k p X z, (f k).value p X z = fieldProfileValue E (ordinary p) X) ∧
      (∀ k p, (f k).value p 0 0 = 1) ∧
      ∀ p, ordinary p ∈ S → ∀ X : Space r, ‖X‖ < δ →
        (∀ j, |X j| < ε) ∧
        (∃ k, complexify ((f k).arguments p X 0) ∈ Metric.ball (f k).center (f k).radius) ∧
        ∀ k, |(f k).value p X 0 - 1| +
          |∑ j, s j * X j * fderiv ℝ (fun Y => (f k).value p Y 0) X (Pi.single j 1)| < ε := by
  obtain ⟨δ, hδ, hδε, q, f, _, hv, hn, hb⟩ :=
    exists_profileScalarFactors_explicit E ordinary s hS hSD hzero hε
  exact ⟨δ, hδ, hδε, q, f, hv, hn, hb⟩

#print axioms exists_profileScalarFactors_explicit
#print axioms exists_profileScalarFactors

end Hilbert16.ScalarSubdivision
