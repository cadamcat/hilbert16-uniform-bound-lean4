import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.PreparedCoefficientAnnuli
import Hilbert16.RegularSubdivision.Box.PreparedCoefficientContactAnnuli
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.CoefficientMonomialIdentity
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedClock
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.TimeContactSelection
/-! # Complete coefficient annulus coverage with contact bins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic parameterBase)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

theorem preparedCoefficientCorrectionProfiles_small_reg (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) (p : Space a) (τ u : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hpure : ∀ k, Q.argumentExponent k ≠ 0 →
      |Q.argumentCoefficient k p * Real.rpow τ (Q.argumentExponent k : ℝ)| < δ)
    (hmixed : ∀ k, |(preparedCoefficientMixedProfiles R Q r).value p τ u k| < δ) :
    ‖(preparedCoefficientCorrectionProfiles R Q r).value p τ u‖ < δ := by
  have ht := pureTimeProfiles_small Q.argumentCoefficient Q.argumentExponent p τ u hδ hpure
  dsimp only [preparedCoefficientCorrectionProfiles, appendScalarProfiles, pureTimeProfiles,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles, numeratorProfiles]
  apply (pi_norm_lt_iff hδ).mpr
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [pureTimeProfiles, ScalarProfiles.value, Fin.append_left] using
      (norm_le_pi_norm ((pureTimeProfiles Q.argumentCoefficient Q.argumentExponent).value p τ u) k).trans_lt ht
  · have h := hmixed k
    dsimp only [preparedCoefficientMixedProfiles, appendScalarProfiles,
      preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles, numeratorProfiles] at h
    simpa only [ScalarProfiles.value, Fin.append_left, Fin.append_right, Real.norm_eq_abs] using h

/-- Only mixed coefficient ratios must be small on the later piece.
Every bounded pure-time argument is covered by the small-profile branch
or a finite family of actual contact annuli. No further preparation is
used, and zero time powers remain ordinary arguments.
Source: 09-subdivision.tex:115–146,243–261,467–477. -/
theorem preparedCoefficient_complete_annulus_subdivision_reg (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (r : Fin (M + 1)) (hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower R Q r ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ ε ∧ ∀ S : ScalarIdentityPiece A,
      S.region ⊆ (preparedClockPiece P hV hopen Q).region →
      S.coordinate = (preparedClockPiece P hV hopen Q).coordinate →
      S.scalar = (preparedClockPiece P hV hopen Q).scalar →
      (∀ x ∈ S.region, 0 < (P.coordinate x).2) →
      (∀ x ∈ S.region, (R.numerator (clockBasePoint P x)).coeff r.val ≠ 0) →
      (∀ x ∈ S.region, (R.denominator (clockBasePoint P x)).coeff 0 ≠ 0) →
      (∀ x ∈ S.region, ∀ k, |(preparedCoefficientMixedProfiles R Q r).value
        (fun j => x (Fin.castAdd 2 j)) (S.coordinate x).1 (P.coordinate x).2 k| < μ) →
      ∃ D : ScalarPieceSubdivision S, ∀ k, RegAnn (D.piece k) ε := by
  classical
  let T := preparedClockPiece P hV hopen Q
  obtain ⟨δ, hδ, hδε, hsmallAnnuli⟩ := preparedCoefficient_annulus_subdivision_reg R hV hopen Q E r hlin hε
  obtain ⟨η, μ, hη, _, hμ, hcontactAnnuli⟩ :=
    preparedCoefficient_contact_annulus_subdivision_reg R hV hopen Q E r hε
  refine ⟨min δ μ, lt_min hδ hμ, (min_le_left _ _).trans hδε,
    fun S hsub hcoord hscalar hpos hN hD hmix => ?_⟩
  have hbase : ∀ x ∈ S.region, (fun k => x (Fin.castAdd 2 k)) ∈ parameterBase V := by
    intro x hx
    exact ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using (hsub hx).2⟩
  have hbound (k : Fin Q.argumentCount) (x : Space (a + 2)) (hx : x ∈ S.region) :
      timeArgumentWeight S (Q.argumentCoefficient k) (Q.argumentExponent k) x ≤ 1 := by
    have hb := preparedClockPiece_bounded_arguments P hV hopen Q x (hsub hx) k
    have ht : 0 < Real.rpow (S.coordinate x).1 (Q.argumentExponent k : ℝ) := Real.rpow_pos_of_pos (S.positive_clock x hx) (Q.argumentExponent k : ℝ)
    rw [← hcoord] at hb
    rw [abs_mul, abs_of_pos ht] at hb
    exact hb
  obtain ⟨D, hcover⟩ := timeContactSubdivision_with_zero_powers S Q.argumentDefinable hbase
    Q.argumentExponent hδ (by norm_num : (0 : ℝ) < 1) hη hbound
  have hchildren (k : Fin D.count) :
      ∃ F : ScalarPieceSubdivision (D.piece k), ∀ l, RegAnn (F.piece l) ε := by
    rcases hcover k with hs | ⟨j, c, _, _, heq⟩
    · apply hsmallAnnuli (D.piece k) ((D.subset k).trans hsub)
        (hs.1.trans hcoord) (hs.2.1.trans hscalar)
        (fun x hx => hpos x (D.subset k hx)) (fun x hx => hN x (D.subset k hx))
        (fun x hx => hD x (D.subset k hx))
      intro x hx
      have hcx : (D.piece k).coordinate x = (S.coordinate x) := congrFun hs.1 x
      have hstate : ((D.piece k).coordinate x).2 = (P.coordinate x).2 := by
        rw [hcx, hcoord]
        rfl
      rw [hstate, hcx]
      apply preparedCoefficientCorrectionProfiles_small_reg R Q r _ _ _ hδ
      · intro j hj
        have ht := Real.rpow_pos_of_pos (S.positive_clock x (D.subset k hx)) (Q.argumentExponent j : ℝ)
        simpa only [timeArgumentWeight, abs_mul, Real.rpow_eq_pow, abs_of_pos ht] using hs.2.2 x hx j hj
      · intro j
        exact (hmix x (D.subset k hx) j).trans_le (min_le_left _ _)
    · let baseline := fun p => c * contactScale (Q.argumentCoefficient j p) (Q.argumentExponent j : ℝ)
      have hb := contactBaseline_definable (Q.argumentDefinable j) (Q.argumentExponent j) c
      apply hcontactAnnuli baseline hb (D.piece k)
      · rw [heq]
        change clockChangeCoordinate S baseline 1 = clockChangeCoordinate T baseline 1
        unfold clockChangeCoordinate
        rw [hcoord]
      · rw [heq]
        change clockChangeScalar S baseline 1 = clockChangeScalar T baseline 1
        unfold clockChangeScalar
        rw [hscalar]
      · intro x hx
        rw [heq] at hx
        change x ∈ S.region ∧ _ ∧ _ ∧ _ at hx
        change x ∈ T.region ∧ _ ∧ _ ∧ _
        exact ⟨hsub hx.1, hx.2.1, by simpa only [hcoord] using hx.2.2.1,
          by simpa only [hcoord] using hx.2.2.2⟩
      · exact fun x hx => hpos x (D.subset k hx)
      · exact fun x hx => hN x (D.subset k hx)
      · exact fun x hx => hD x (D.subset k hx)
      · intro x hx l
        have h := (hmix x (D.subset k hx) l).trans_le (min_le_right _ _)
        simpa only [hcoord] using h
  choose F hF using hchildren
  obtain ⟨G, hG⟩ := D.exists_compose_reg F
  refine ⟨G, fun k => ?_⟩
  obtain ⟨j, l, hk⟩ := hG k
  rw [hk]
  exact hF j l

#print axioms preparedCoefficientCorrectionProfiles_small_reg
#print axioms preparedCoefficient_complete_annulus_subdivision_reg

end Hilbert16.ScalarSubdivision
