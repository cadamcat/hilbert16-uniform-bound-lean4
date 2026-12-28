import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AllSmallRationalField
import Hilbert16.ScalarSubdivision.AllSmallScalarFactors
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.AnalyticProfileSmallness
import Hilbert16.ScalarSubdivision.CompactProfileRooms
import Hilbert16.ScalarSubdivision.DirectionalContactSubdivision
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedAllSmallProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCorrection
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RealProfileNormalization
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SplitAnalyticField
import Hilbert16.ScalarSubdivision.StateIndependentFactor
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Normalized factors with small logarithmic clock derivative

The finite normalized factors of the all-small prepared profiles also have a
small weighted logarithmic derivative for the time exponents: the profile
tolerance is the minimum of the tolerances for the state and the time weights.
Source: 09-subdivision.tex:233–269.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- Finite actual ScalarFactors with two weighted logarithmic derivatives
small. Source: 09-subdivision.tex:138–146,233–261. -/
theorem exists_profileScalarFactors_explicit2 {a n r : ℕ} (E : BoundedAnalyticField (n + r))
    (ordinary : Space a → Space n) (s s2 : Fin r → ℝ) {S : Set (Space n)}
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
        (∀ k, |(f k).value p X 0 - 1| +
          |∑ j, s j * X j * fderiv ℝ (fun Y => (f k).value p Y 0) X (Pi.single j 1)| < ε) ∧
        ∀ k, |∑ j, s2 j * X j * fderiv ℝ (fun Y => (f k).value p Y 0) X (Pi.single j 1)| < ε := by
  obtain ⟨ρ, hρ, q, center, hroom, hcover⟩ := compact_profile_room_cover E hS hSD
  obtain ⟨η1, hη1, hη1ε, hsmall⟩ := boundedField_profile_smallness E s hS hSD
    (fun y _ => hzero y) hε
  obtain ⟨η2, hη2, -, hsmall2⟩ := boundedField_profile_smallness E s2 hS hSD
    (fun y _ => hzero y) hε
  set η := min η1 η2 with hηdef
  have hη : 0 < η := lt_min hη1 hη2
  have hηε : η ≤ ε := (min_le_left _ _).trans hη1ε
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
  refine ⟨fun j => ?_, ?_, fun k => ?_, fun k => ?_⟩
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
    exact (hsmall (ordinary p) hp X (hXη.trans_le (min_le_left _ _))).2
  · simp_rw [hvalue]
    have h := (hsmall2 (ordinary p) hp X (hXη.trans_le (min_le_right _ _))).2
    exact lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) h


variable {a m : ℕ} {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    {F : RegularPolynomialFactorizations g} {j : OpenPoleBand F}
    {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- One finite family of normalized factors represents the exact rational
prefactor on the actual profile tuple. Its tolerance is chosen before any
physical far cut. Source: 09-subdivision.tex:233–269. -/
theorem PreparedPoleBand.exists_allSmallScalarFactors_clock (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool)
    (V : RealComplexStrongUnits (E.preparation.prepared c).unit)
    (R T : Finset (Fin (F.degree j.val))) (denominator oldClock : Fin (poleBandDataCount f F j m))
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (baseline : Space a → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ ε ∧
      ∃ q : ℕ, ∃ factors : Fin q → ScalarFactor a (E.allSmallProfiles c r large).count,
        (∀ k, ∃ G : BoundedAnalyticField
          (((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val)) +
            (E.allSmallProfiles c r large).count),
          ∃ center, ∃ radius : ℝ, ∃ hradius : 0 < radius,
          ∃ hroom : Metric.ball center (2 * radius) ⊆ G.domain,
            factors k = stateIndependentFactor G (E.allSmallOrdinary c) center radius hradius hroom) ∧
        (∀ p, E.allSmallOrdinary c p ∈ pureArgumentBox
          (E.preparation.prepared c).argumentCount (F.degree j.val) K → baseline p ≠ 0) ∧
        (∀ k p, (factors k).value p 0 0 = 1) ∧
        (∀ k p X z, (factors k).value p X z = (factors k).value p X 0) ∧
        (∀ k p τ u, E.allSmallOrdinary c p ∈ pureArgumentBox
          (E.preparation.prepared c).argumentCount (F.degree j.val) K →
          (rationalPrefactorFunction V (poleBandCorrectionData f F j m r large R T)
            denominator oldClock (complexify (E.correctionInput c r large p τ u))).re =
              baseline p * (factors k).value p ((E.allSmallProfiles c r large).value p τ u) 0) ∧
        ∀ p, E.allSmallOrdinary c p ∈ pureArgumentBox
          (E.preparation.prepared c).argumentCount (F.degree j.val) K →
          ∀ X : Space (E.allSmallProfiles c r large).count, ‖X‖ < δ →
            (∀ l, |X l| < ε) ∧
            (∃ k, complexify ((factors k).arguments p X 0) ∈
              Metric.ball (factors k).center (factors k).radius) ∧
            (∀ k, |(factors k).value p X 0 - 1| +
              |∑ l, ((E.allSmallProfiles c r large).statePower l : ℝ) * X l *
                fderiv ℝ (fun Y => (factors k).value p Y 0) X (Pi.single l 1)| < ε) ∧
            ∀ k, |∑ l, ((E.allSmallProfiles c r large).clockPower l : ℝ) * X l *
                fderiv ℝ (fun Y => (factors k).value p Y 0) X (Pi.single l 1)| < ε := by
  obtain ⟨B, G, hB, hG, _, hbase⟩ := exists_allSmallRationalFields V
    (poleBandCorrectionData f F j m r large R T) denominator oldClock (E.contactPower c) K
  obtain ⟨δ, hδ, hδε, q, factors, hfactor, hv, hn, hsmall⟩ :=
    exists_profileScalarFactors_explicit2 G (E.allSmallOrdinary c)
      (fun l => ((E.allSmallProfiles c r large).statePower l : ℝ))
      (fun l => ((E.allSmallProfiles c r large).clockPower l : ℝ))
      (pureArgumentBox_isCompact (E.preparation.prepared c).argumentCount (F.degree j.val) K)
      (fun y hy => (hbase y hy).2.2) (normalizedField_zero B G hG) hε
  refine ⟨fun p => fieldProfileValue B (E.allSmallOrdinary c p) 0,
    δ, hδ, hδε, q, factors, ?_, ?_, hn, ?_, ?_, hsmall⟩
  · intro k
    obtain ⟨center, radius, hradius, hroom, hk⟩ := hfactor k
    exact ⟨G, center, radius, hradius, hroom, hk⟩
  · intro p hp
    exact zeroProfile_realValue_nonzero B _ (hbase _ hp).1 (hbase _ hp).2.1
  · intro k p X z
    exact (hv k p X z).trans (hv k p X 0).symm
  · intro k p τ u hp
    exact (E.allSmallField_value c r large V R T denominator oldClock B hB p τ u).symm.trans
      ((normalizedField_factorization_at_baseline B G hG (E.allSmallOrdinary c p)
        ((E.allSmallProfiles c r large).value p τ u) (hbase _ hp).1 (hbase _ hp).2.1).trans
          (congrArg (fun z => fieldProfileValue B (E.allSmallOrdinary c p) 0 * z)
            (hv k p ((E.allSmallProfiles c r large).value p τ u) 0).symm))


end Hilbert16.ScalarSubdivision
