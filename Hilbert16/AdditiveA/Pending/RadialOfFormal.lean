import Hilbert16.AdditiveA.Pending.EntryAnalytic
import Hilbert16.AdditiveA.Pending.RadialPartialEq
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Radial restrictions of the lateral entries -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Coefficient `fun q R e w z => L.entry (entries e) upper q R (q, w, z)`,
threshold `L.geometry.threshold`, radii `min F.profileRadius (B.profileRadius / 4)` and
`min F.parameterRadius (B.parameterRadius / 4)` (below `B`'s radii). For
`w ∈ Icc q R` and `z` in the radial box, `(q, w, z)` is a working point of `F`:
`(q : ℂ) ∈ innerRoom` and the padded ball around `w` lie in the polygon by
`L.geometry.radial_room`, and the box is monotone in its radii.
`continuous`, `analytic`: `entry_analytic` composed with `w ↦ (q, w, z)`.
`constant`: one plus the sum of the finitely many `K` of `F.lateral_bound
(entries e) D` and `F.lateral_remainder (entries e) D`; `cutoff`: a positive
reciprocal sum bounded by every remainder `c`. `remainder` uses
`additiveASlowPartial_eq_radial` (the two functions of `z` agree), and
`‖(w : ℂ)‖ = w`. -/
/-- The actual lateral entries restricted to the radial interval form radial
slow coefficients of the formal series, with the lateral threshold and the
smaller of the formal and primitive rooms.
Source: `06-additive.tex:285–316,666–694`. -/
theorem exists_radial_of_formal {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    (F : AdditiveAFormalCoefficients L) (length : ℕ)
    (entries : Fin length → AdditiveASlowEntry) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ) (upper : Bool) :
    ∃ C : RadialSlowCoefficients (F.series entries degree) B D,
      C.threshold = L.geometry.threshold ∧
      C.profileRadius = min F.profileRadius (B.profileRadius / 4) ∧
      C.parameterRadius = min F.parameterRadius (B.parameterRadius / 4) ∧
      ∀ q R e w z, C.coefficient q R e w z =
        L.entry (entries e) upper q R ((q : ℂ), (w : ℂ), z) := by
  classical
  let profileRadius := min F.profileRadius (B.profileRadius / 4)
  let parameterRadius := min F.parameterRadius (B.parameterRadius / 4)
  let boundWitness (e : Fin length) := F.lateral_bound (entries e) D
  let remainderWitness (e : Fin length) := F.lateral_remainder (entries e) D
  let Kbound : Fin length → ℝ := fun e => Classical.choose (boundWitness e)
  let Kremainder : Fin length → ℝ := fun e => Classical.choose (remainderWitness e)
  let cutoffEntry : Fin length → ℝ := fun e =>
    Classical.choose (Classical.choose_spec (remainderWitness e))
  let constant := 1 + ∑ e : Fin length, (Kbound e + Kremainder e)
  let cutoff := 1 / (1 + ∑ e, (cutoffEntry e)⁻¹)
  have hKbound (e : Fin length) :
      0 < Kbound e ∧ ∀ upper' q R x word, L.geometry.threshold < q → 4 * q < R →
        word.length ≤ D →
        additiveAWorkingPoint L F.profileRadius F.parameterRadius upper' q R x →
        ‖complexProfileJet word
          (fun z => L.entry (entries e) upper' q R (x.1, x.2.1, z)) x.2.2‖ ≤
          Kbound e * Real.rpow ‖x.2.1‖ (radialJetWeight S.slow word : ℝ) := by
    exact Classical.choose_spec (boundWitness e)
  have hKremainder (e : Fin length) :
      0 < Kremainder e ∧ 0 < cutoffEntry e ∧
        ∀ upper' q R x word (J : ℕ), L.geometry.threshold < q → 4 * q < R →
          word.length ≤ D → 1 ≤ J → (J : ℝ) ≤ cutoffEntry e * ‖x.2.1‖ →
          additiveAWorkingPoint L F.profileRadius F.parameterRadius upper' q R x →
          ‖complexProfileJet word
            (fun z => L.entry (entries e) upper' q R (x.1, x.2.1, z) -
              additiveASlowPartial L F.coefficient (entries e) J upper' q R
                (x.1, x.2.1, z)) x.2.2‖ ≤
            Kremainder e ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow ‖x.2.1‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := by
    exact Classical.choose_spec (Classical.choose_spec (remainderWitness e))
  have hKbound_le (e : Fin length) : Kbound e ≤ constant := by
    have hsum : Kbound e + Kremainder e ≤
        ∑ i ∈ Finset.univ, (Kbound i + Kremainder i) := by
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun i => Kbound i + Kremainder i)
        (by intro i hi; exact add_nonneg (hKbound i).1.le (hKremainder i).1.le)
        (Finset.mem_univ e)
    have hsum' : (∑ i ∈ Finset.univ, (Kbound i + Kremainder i)) =
        ∑ i : Fin length, (Kbound i + Kremainder i) := by simp
    dsimp [constant]
    rw [← hsum'] at hsum
    linarith [(hKremainder e).1.le]
  have hKremainder_le (e : Fin length) : Kremainder e ≤ constant := by
    have hsum : Kbound e + Kremainder e ≤
        ∑ i ∈ Finset.univ, (Kbound i + Kremainder i) := by
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun i => Kbound i + Kremainder i)
        (by intro i hi; exact add_nonneg (hKbound i).1.le (hKremainder i).1.le)
        (Finset.mem_univ e)
    have hsum' : (∑ i ∈ Finset.univ, (Kbound i + Kremainder i)) =
        ∑ i : Fin length, (Kbound i + Kremainder i) := by simp
    dsimp [constant]
    rw [← hsum'] at hsum
    linarith [(hKbound e).1.le]
  have hcutoff_positive : 0 < cutoff := by
    apply div_pos one_pos
    have hsum : 0 ≤ ∑ e : Fin length, (cutoffEntry e)⁻¹ := by
      apply Finset.sum_nonneg
      intro e he
      exact inv_nonneg.mpr (hKremainder e).2.1.le
    linarith
  have hcutoff_le (e : Fin length) : cutoff ≤ cutoffEntry e := by
    have hsum : (cutoffEntry e)⁻¹ ≤ ∑ i ∈ Finset.univ, (cutoffEntry i)⁻¹ := by
      exact Finset.single_le_sum (s := Finset.univ) (f := fun i => (cutoffEntry i)⁻¹)
        (by intro i hi; exact inv_nonneg.mpr (hKremainder i).2.1.le)
        (Finset.mem_univ e)
    have hsum' : (∑ i ∈ Finset.univ, (cutoffEntry i)⁻¹) =
        ∑ i : Fin length, (cutoffEntry i)⁻¹ := by simp
    rw [hsum'] at hsum
    have hdenom : 1 + (cutoffEntry e)⁻¹ ≤ 1 + ∑ i : Fin length, (cutoffEntry i)⁻¹ := by
      linarith
    have hsum_nonneg : 0 ≤ ∑ i : Fin length, (cutoffEntry i)⁻¹ := by
      apply Finset.sum_nonneg
      intro i hi
      exact inv_nonneg.mpr (hKremainder i).2.1.le
    have hdenom_pos : 0 < 1 + ∑ i : Fin length, (cutoffEntry i)⁻¹ := by linarith
    apply (div_le_iff₀ hdenom_pos).2
    calc
      1 = cutoffEntry e * (cutoffEntry e)⁻¹ :=
        (mul_inv_cancel₀ (ne_of_gt (hKremainder e).2.1)).symm
      _ ≤ cutoffEntry e * (1 + ∑ i : Fin length, (cutoffEntry i)⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith) (hKremainder e).2.1.le
  have hprofile_pos : 0 < profileRadius := by
    dsimp [profileRadius]
    exact lt_min F.profileRadius_positive (by positivity [B.profileRadius_positive])
  have hprofile_small : profileRadius < B.profileRadius := by
    dsimp [profileRadius]
    calc
      min F.profileRadius (B.profileRadius / 4) ≤ B.profileRadius / 4 := min_le_right _ _
      _ < B.profileRadius := by linarith [B.profileRadius_positive]
  have hparameter_pos : 0 < parameterRadius := by
    dsimp [parameterRadius]
    exact lt_min F.parameterRadius_positive (by positivity [B.parameterRadius_positive])
  have hparameter_small : parameterRadius < B.parameterRadius := by
    dsimp [parameterRadius]
    calc
      min F.parameterRadius (B.parameterRadius / 4) ≤ B.parameterRadius / 4 := min_le_right _ _
      _ < B.parameterRadius := by linarith [B.parameterRadius_positive]
  have hformal_profile_small : F.profileRadius < L.profileRadius := by
    have := F.profileRoom
    linarith [F.profileRadius_positive]
  have hformal_parameter_small : F.parameterRadius < L.parameterRadius := by
    have := F.parameterRoom
    linarith [F.parameterRadius_positive]
  have hprofile_to_L : profileRadius < L.profileRadius := by
    calc
      profileRadius ≤ F.profileRadius := min_le_left _ _
      _ < L.profileRadius := hformal_profile_small
  have hparameter_to_L : parameterRadius < L.parameterRadius := by
    calc
      parameterRadius ≤ F.parameterRadius := min_le_left _ _
      _ < L.parameterRadius := hformal_parameter_small
  have working (q R w : ℝ) (z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
      (hq : L.geometry.threshold < q) (hR : 4 * q < R) (hw : w ∈ Icc q R)
      (hz : z ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        profileRadius parameterRadius R) :
      additiveAWorkingPoint L F.profileRadius F.parameterRadius upper q R
        ((q : ℂ), (w : ℂ), z) := by
    have hqpos : 0 < q := lt_trans (lt_trans zero_lt_one L.geometry.threshold_large) hq
    have hqR : q ≤ R := by nlinarith
    have hqinterval : q ∈ Icc q R := ⟨le_rfl, hqR⟩
    obtain ⟨hqpolygon, _⟩ := L.geometry.radial_room upper q R q hq hR hqinterval
    have hqinner : (q : ℂ) ∈ L.geometry.innerRoom upper q R := by
      refine ⟨hqpolygon, ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg hqpos.le]
        linarith
      · rw [Complex.norm_real, Real.norm_of_nonneg hqpos.le]
        linarith
    obtain ⟨hwpolygon, hwball⟩ := L.geometry.radial_room upper q R w hq hR hw
    have hwpos : 0 < w := lt_of_lt_of_le hqpos hw.1
    have hnorm : ‖(w : ℂ)‖ = w := by
      rw [Complex.norm_real, Real.norm_of_nonneg hwpos.le]
    have hsmallball : Metric.ball (w : ℂ)
        (L.geometry.padding / 2 * ‖(w : ℂ)‖) ⊆
          additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
            L.geometry.tilt q R upper := by
      apply Set.Subset.trans ?_ hwball
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      have hradius : L.geometry.padding / 2 * ‖(w : ℂ)‖ ≤
          L.geometry.padding * |w| := by
        rw [hnorm, abs_of_pos hwpos]
        nlinarith [L.geometry.padding_positive]
      exact hy.trans_le hradius
    have hzF : z ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        F.profileRadius F.parameterRadius R := by
      rcases hz with ⟨hzp, hza⟩
      exact ⟨lt_of_lt_of_le hzp (by simpa [profileRadius] using
          (min_le_left F.profileRadius (B.profileRadius / 4))),
        lt_of_lt_of_le hza (by simpa [parameterRadius] using
          (min_le_left F.parameterRadius (B.parameterRadius / 4)))⟩
    change ((q : ℂ) ∈ L.geometry.innerRoom upper q R ∧
      (w : ℂ) ∈ L.geometry.domain upper q R ∧
      z ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        F.profileRadius F.parameterRadius R) ∧
      (w : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
        L.geometry.tilt q R upper ∧
      Metric.ball (w : ℂ) (L.geometry.padding / 2 * ‖(w : ℂ)‖) ⊆
        additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
          L.geometry.tilt q R upper
    exact ⟨⟨hqinner, Or.inl (Or.inl hwpolygon), hzF⟩, hwpolygon, hsmallball⟩
  have entry_mapsTo (q R w : ℝ) (z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
      (hq : L.geometry.threshold < q) (hR : 4 * q < R) (hw : w ∈ Icc q R)
      (hz : z ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        profileRadius parameterRadius R) :
      ((q : ℂ), (w : ℂ), z) ∈ additiveAParameterDomain L.geometry S
        L.profileRadius L.parameterRadius upper q R := by
    have hwork := working q R w z hq hR hw hz
    have hzL : z ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        L.profileRadius L.parameterRadius R := by
      rcases hz with ⟨hzp, hza⟩
      exact ⟨lt_of_lt_of_le hzp hprofile_to_L.le,
        lt_of_lt_of_le hza hparameter_to_L.le⟩
    change ((q : ℂ) ∈ L.geometry.innerRoom upper q R ∧
      (w : ℂ) ∈ L.geometry.domain upper q R ∧
      z ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        L.profileRadius L.parameterRadius R)
    exact ⟨hwork.1.1, hwork.1.2.1, hzL⟩
  let C : RadialSlowCoefficients (F.series entries degree) B D := {
    threshold := L.geometry.threshold
    threshold_large := L.geometry.threshold_large
    profileRadius := profileRadius
    profileRadius_positive := hprofile_pos
    profileRadius_smaller := hprofile_small
    parameterRadius := parameterRadius
    parameterRadius_positive := hparameter_pos
    parameterRadius_smaller := hparameter_small
    coefficient := fun q R e w z => L.entry (entries e) upper q R ((q : ℂ), (w : ℂ), z)
    continuous := by
      intro q R e hq hR
      let φ : ℝ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) →
          ℂ × ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
        fun wz => ((q : ℂ), (wz.1 : ℂ), wz.2)
      have hφ : Continuous φ := by fun_prop
      have hentry := (entry_analytic L (entries e) upper q R hq hR).continuousOn
      change ContinuousOn (L.entry (entries e) upper q R ∘ φ)
        (Icc q R ×ˢ radialProfileBox S.slow (complexify S.parameterCenter)
          profileRadius parameterRadius R)
      apply hentry.comp hφ.continuousOn
      intro wz hwz
      rcases hwz with ⟨hw, hz⟩
      exact entry_mapsTo q R wz.1 wz.2 hq hR hw hz
    analytic := by
      intro q R e w hq hR hw
      let φ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) →
          ℂ × ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
        fun z => ((q : ℂ), (w : ℂ), z)
      have hφ : AnalyticOnNhd ℂ φ
          (radialProfileBox S.slow (complexify S.parameterCenter)
            profileRadius parameterRadius R) := by
        exact (analyticOnNhd_const.prod (analyticOnNhd_const.prod analyticOnNhd_id)).mono
          (Set.subset_univ _)
      have hentry := entry_analytic L (entries e) upper q R hq hR
      change AnalyticOnNhd ℂ (L.entry (entries e) upper q R ∘ φ)
        (radialProfileBox S.slow (complexify S.parameterCenter)
          profileRadius parameterRadius R)
      apply AnalyticOnNhd.comp hentry hφ
      intro z hz
      exact entry_mapsTo q R w z hq hR hw hz
    constant := constant
    constant_positive := by
      dsimp [constant]
      have hsum : 0 ≤ ∑ e : Fin length, (Kbound e + Kremainder e) := by
        apply Finset.sum_nonneg
        intro e he
        exact add_nonneg (hKbound e).1.le (hKremainder e).1.le
      linarith
    cutoff := cutoff
    cutoff_positive := hcutoff_positive
    bounded := by
      intro q R e word w z hq hR hword hw hz
      have hwpos : 0 < w := lt_of_lt_of_le
        (lt_trans (lt_trans zero_lt_one L.geometry.threshold_large) hq) hw.1
      have hnorm : ‖(w : ℂ)‖ = w := by
        rw [Complex.norm_real, Real.norm_of_nonneg hwpos.le]
      have h := (hKbound e).2 upper q R ((q : ℂ), (w : ℂ), z) word hq hR hword
        (working q R w z hq hR hw hz)
      calc
        ‖complexProfileJet word
            (fun x => L.entry (entries e) upper q R ((q : ℂ), (w : ℂ), x)) z‖ ≤
            Kbound e * Real.rpow ‖(w : ℂ)‖ (radialJetWeight S.slow word : ℝ) := by
              have h' : ‖complexProfileJet word
                  (fun x => L.entry (entries e) upper q R ((q : ℂ), (w : ℂ), x)) z‖ ≤
                  Kbound e * Real.rpow ‖(w : ℂ)‖
                    (radialJetWeight S.slow word : ℝ) := by
                simpa only [Prod.fst, Prod.snd] using h
              simpa only [hnorm] using h'
        _ ≤ constant * Real.rpow w (radialJetWeight S.slow word : ℝ) := by
              rw [hnorm]
              exact mul_le_mul_of_nonneg_right (hKbound_le e)
                (Real.rpow_nonneg hwpos.le _)
    remainder := by
      intro q R e word J w z hq hR hword hJ hcut hw hz
      have hwpos : 0 < w := lt_of_lt_of_le
        (lt_trans (lt_trans zero_lt_one L.geometry.threshold_large) hq) hw.1
      have hnorm : ‖(w : ℂ)‖ = w := by
        rw [Complex.norm_real, Real.norm_of_nonneg hwpos.le]
      have hcut' : (J : ℝ) ≤ cutoffEntry e * ‖(w : ℂ)‖ := by
        calc
          (J : ℝ) ≤ cutoff * w := hcut
          _ ≤ cutoffEntry e * w := mul_le_mul_of_nonneg_right (hcutoff_le e) hwpos.le
          _ = cutoffEntry e * ‖(w : ℂ)‖ := by rw [hnorm]
      have hpartial : (fun x => additiveASlowPartial L F.coefficient (entries e)
          J upper q R ((q : ℂ), (w : ℂ), x)) =
          (fun x => radialSlowPartial (F.series entries degree) e J q w x) := by
        funext x
        exact additiveASlowPartial_eq_radial F entries degree e J upper q R w hq hR hw x
      have hfun : (fun x => L.entry (entries e) upper q R ((q : ℂ), (w : ℂ), x) -
          additiveASlowPartial L F.coefficient (entries e) J upper q R
            ((q : ℂ), (w : ℂ), x)) =
          (fun x => L.entry (entries e) upper q R ((q : ℂ), (w : ℂ), x) -
            radialSlowPartial (F.series entries degree) e J q w x) := by
        funext x
        exact congrArg (fun y : ℂ => L.entry (entries e) upper q R
          ((q : ℂ), (w : ℂ), x) - y) (congrFun hpartial x)
      have h := (hKremainder e).2.2 upper q R ((q : ℂ), (w : ℂ), z) word J
        hq hR hword hJ hcut' (working q R w z hq hR hw hz)
      have hpow := pow_le_pow_left₀ (le_of_lt (hKremainder e).1) (hKremainder_le e)
        (J + 1)
      calc
        ‖complexProfileJet word
            (fun x => L.entry (entries e) upper q R ((q : ℂ), (w : ℂ), x) -
              radialSlowPartial (F.series entries degree) e J q w x) z‖ ≤
            Kremainder e ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow ‖(w : ℂ)‖
                ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := by
              have h' : ‖complexProfileJet word
                  (fun x => L.entry (entries e) upper q R ((q : ℂ), (w : ℂ), x) -
                    additiveASlowPartial L F.coefficient (entries e) J upper q R
                      ((q : ℂ), (w : ℂ), x)) z‖ ≤
                  Kremainder e ^ (J + 1) * (J.factorial : ℝ) *
                    Real.rpow ‖(w : ℂ)‖
                      ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := by
                simpa only [Prod.fst, Prod.snd] using h
              rw [hfun] at h'
              simpa only [hnorm] using h'
        _ ≤ constant ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow w ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := by
              rw [hnorm]
              apply mul_le_mul_of_nonneg_right
              · exact mul_le_mul_of_nonneg_right hpow (by positivity)
              · exact Real.rpow_nonneg hwpos.le _
    }
  refine ⟨C, rfl, rfl, rfl, ?_⟩
  intro q R e w z
  rfl

end Hilbert16.AdditiveA
