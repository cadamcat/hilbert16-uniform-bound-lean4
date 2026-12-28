import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PreparedCriticalIdentities
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeBoxes
import Hilbert16.RegularSubdivision.Box.ReclockedSlopeBoxes
import Hilbert16.RegularSubdivision.Box.ReclockedSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ActualSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ClockChangeAfterScaling
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedRestrictedCharts
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedSlopeSubdivision
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.SlopeRegimeSubdivision
import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.ScalarSubdivision.UniformBoxRestriction
/-! # The three actual uniform boxes on a common prepared inner domain -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic PreparedFamily parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

def InnerBoxAlternative_reg {R : ScalarIdentityPiece A} (F : UniformBoxForm R) (n : ℕ) : Prop :=
  F.order = n ∨ F.order = 1 ∨
    F.order = n + 1 ∧ ∃ M : ℝ, 0 < M ∧ ∀ x ∈ R.region,
      ∀ z ∈ Metric.ball (0 : ℂ) (2 * F.radius),
        ‖F.extension (fun j => x (Fin.castAdd 2 j)) (R.coordinate x).1 z‖ ≤ M

def InnerBoxRegimeAlternative_reg {R : ScalarIdentityPiece A} (F : UniformBoxForm R) (n : ℕ)
    (ρ : Space (a + 2) → ℝ) (α β : ℝ) : Prop :=
  (F.order = n ∧ ∀ x ∈ R.region, ρ x < α) ∨
    (F.order = 1 ∧ ∀ x ∈ R.region, β < ρ x) ∨
      (F.order = n + 1 ∧
        (∃ M : ℝ, 0 < M ∧ ∀ x ∈ R.region,
          ∀ z ∈ Metric.ball (0 : ℂ) (2 * F.radius),
            ‖F.extension (fun j => x (Fin.castAdd 2 j)) (R.coordinate x).1 z‖ ≤ M) ∧
        ∀ x ∈ R.region, α / 2 < ρ x ∧ ρ x < 2 * β)

theorem InnerBoxRegimeAlternative_reg.toAlternative_reg {R : ScalarIdentityPiece A}
    {F : UniformBoxForm R} {n : ℕ} {ρ : Space (a + 2) → ℝ} {α β : ℝ}
    (h : InnerBoxRegimeAlternative_reg F n ρ α β) : InnerBoxAlternative_reg F n := by
  rcases h with ⟨hn, _⟩ | ⟨h1, _⟩ | ⟨hn, hb, _⟩
  · exact Or.inl hn
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨hn, hb⟩)

namespace RegularCriticalBranch

/-- One common scale cutoff works for all three overlapping slope
regimes. The retained-order alternative includes the absolute bound
in the prepared clock. Source: 09-subdivision.tex:479–550. -/
theorem exists_preparedInnerSlopeBoxes_with_regime_reg (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    {K H : ℝ} (hK : 1 ≤ K) (hH : 0 < H) :
    ∃ δ α β : ℝ, 0 < δ ∧ δ * H ≤ B.radius / 4 ∧ 0 < α ∧ α ≤ β ∧
      ∀ (earlier : Fin m → Space (a + 1) → ℝ) (V : Set (Space (a + 1)))
        (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
        (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
        (Q : PreparedFamily V (C.preparationData earlier))
        (hne : ∀ p ∈ parameterBase V, Q.coefficient (radiusIndex n m) p ≠ 0),
        (∀ q ∈ V,
          K⁻¹ * PreparedFamily.pureRepresentative Q (radiusIndex n m) q ≤ C.radius q ∧
            C.radius q ≤ K * PreparedFamily.pureRepresentative Q (radiusIndex n m) q) →
        ∀ R : ScalarIdentityPiece A,
          R.region ⊆ preparedInnerCoreRegion C.positiveCenterPiece hdef hopen Q
            (radiusIndex n m) hne δ H →
          SlopeRegimeProperty (preparedStatePiece C.positiveCenterPiece hdef hopen Q
            (radiusIndex n m) hne)
              (preparedSlopeValue C.positiveCenterPiece Q (radiusIndex n m)
                (criticalLeadingSlot_reg n m) n) α β R →
          ∃ F : UniformBoxForm R, F.radius = H ∧ InnerBoxRegimeAlternative_reg F n
            (preparedSlopeValue C.positiveCenterPiece Q (radiusIndex n m)
              (criticalLeadingSlot_reg n m) n) α β := by
  obtain ⟨δs, αs, hδs, hαs, hsmall⟩ := C.exists_reclockedSmallSlopeInnerBox_reg hn hK hH
  obtain ⟨δl, β, hδl, hβ, hlarge⟩ := C.exists_reclockedLargeSlopeInnerBox_reg hK hH
  obtain ⟨δb, hδb, hbounded⟩ := C.exists_reclockedBoundedInnerBox_reg hn hK hH
    (show 0 ≤ 2 * β by positivity)
  let δ := min (min δs (min δl δb)) (B.radius / (4 * H))
  let α := min αs β
  have hδH : δ * H ≤ B.radius / 4 := by
    have h : δ ≤ B.radius / (4 * H) := min_le_right _ _
    calc
      δ * H ≤ (B.radius / (4 * H)) * H := mul_le_mul_of_nonneg_right h hH.le
      _ = B.radius / 4 := by field_simp [ne_of_gt hH]
  refine ⟨δ, α, β, lt_min (lt_min hδs (lt_min hδl hδb)) (div_pos B.radius_positive (by positivity)),
    hδH, lt_min hαs hβ, min_le_right _ _, ?_⟩
  intro earlier V hV hdef hopen Q hne hcompare R hcore hregime
  let s := C.preparedRadiusScale earlier Q
  have hsub : R.region ⊆ preparedClockRegion C.positiveCenterPiece V := fun x hx => (hcore hx).1
  let D := preparedRestrictedScalingDomain C.positiveCenterPiece hdef hopen Q (radiusIndex n m) hne R hsub
  let E := preparedClockDomain C.positiveCenterPiece hdef hopen Q
  have hfun : (fun p τ => s (Fin.snoc p τ)) = PreparedFamily.clockScale Q (radiusIndex n m) := by
    funext p τ
    simp only [s, preparedRadiusScale, Fin.init_snoc, Fin.snoc_last]
  have hq {x : Space (a + 2)} (hx : x ∈ R.region) : clockBasePoint P x ∈ V := by
    simpa only [C.positiveCenterPiece_clockBasePoint] using (hsub hx).2
  have hsval (x : Space (a + 2)) : s (clockBasePoint P x) =
      preparedScaleValue C.positiveCenterPiece Q (radiusIndex n m) x :=
    C.preparedRadiusScale_value_reg earlier Q x
  have hs {x : Space (a + 2)} (hx : x ∈ R.region) : 0 < s (clockBasePoint P x) := by
    rw [hsval]; exact (hcore hx).2.1
  have hsδ {x : Space (a + 2)} (hx : x ∈ R.region) : s (clockBasePoint P x) ≤ min δs (min δl δb) := by
    rw [hsval]; exact (hcore hx).2.2.1.le.trans (min_le_left _ _)
  have hcomp {x : Space (a + 2)} (hx : x ∈ R.region) :
      K⁻¹ * s (clockBasePoint P x) ≤ C.radius (clockBasePoint P x) ∧
        C.radius (clockBasePoint P x) ≤ K * s (clockBasePoint P x) := by
    have h := hcompare _ (hq hx)
    rwa [← C.preparedRadiusScale_eq earlier Q (hq hx)] at h
  have hradius {x : Space (a + 2)} (hx : x ∈ R.region) : 0 < C.radius (clockBasePoint P x) :=
    (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hK)) (hs hx)).trans_le (hcomp hx).1
  have hslope {x : Space (a + 2)} (hx : x ∈ R.region) :
      |innerScalingSlope s (clockBasePoint P x) / C.innerLeading (clockBasePoint P x) 1 (s (clockBasePoint P x))| =
        preparedSlopeValue C.positiveCenterPiece Q (radiusIndex n m) (criticalLeadingSlot_reg n m) n x := by
    rw [C.preparedRadiusScale_slope_ratio earlier hV Q hne (hq hx)]
    unfold preparedSlopeValue
    rw [C.preparedEulerLeading_critical_reg earlier Q x]
    simp only [preparedEulerMultiplier, clockBasePoint_eq, C.positiveCenterPiece_coordinate,
      Fin.init_snoc, Fin.snoc_last]
  have hstate {x : Space (a + 2)} (hx : x ∈ R.region) :
      |((stateScalingPiece C.positiveCenterPiece (PreparedFamily.clockScale Q (radiusIndex n m)) D).coordinate x).2| < H :=
    (hcore hx).2.2.2
  have hc : R.coordinate =
      (preparedRestrictedStatePiece C.positiveCenterPiece hdef hopen Q (radiusIndex n m) hne R hsub).coordinate :=
    hregime.1
  have hf : R.scalar =
      (preparedRestrictedStatePiece C.positiveCenterPiece hdef hopen Q (radiusIndex n m) hne R hsub).scalar :=
    hregime.2.1
  rcases hregime.2.2 with hsm | hlg | hbd
  · have hchoice := hsmall s
    rw [hfun] at hchoice
    obtain ⟨F, horder, hr⟩ := hchoice D Q.center Q.side Q.sideSign E hsub (by
      intro x hx
      refine ⟨hs hx, (hsδ hx).trans (min_le_left _ _), hradius hx, hcomp hx, ?_, hstate hx⟩
      rw [hslope hx]
      exact (hsm x hx).le.trans (min_le_left _ _))
    exact ⟨UniformBoxForm.restrictTo F (R := R) Subset.rfl hc hf, hr, Or.inl ⟨horder, hsm⟩⟩
  · have hchoice := hlarge s
    rw [hfun] at hchoice
    obtain ⟨F, horder, hr⟩ := hchoice D Q.center Q.side Q.sideSign E hsub (by
      intro x hx
      refine ⟨hs hx, (hsδ hx).trans ((min_le_right _ _).trans (min_le_left _ _)), (hcomp hx).2, ?_, hstate hx⟩
      rw [hslope hx]
      exact (hlg x hx).le)
    exact ⟨UniformBoxForm.restrictTo F (R := R) Subset.rfl hc hf, hr, Or.inr (Or.inl ⟨horder, hlg⟩)⟩
  · have hchoice := hbounded s
    rw [hfun] at hchoice
    obtain ⟨F, horder, hr, M, hM, hbound⟩ := hchoice D Q.center Q.side Q.sideSign E hsub
      (α / 2) |(Q.exponent (radiusIndex n m) : ℝ)| (half_pos (lt_min hαs hβ)) (abs_nonneg _) (by
        intro x hx
        refine ⟨hs hx, (hsδ hx).trans ((min_le_right _ _).trans (min_le_right _ _)), (hcomp hx).2, ?_, ?_, hstate hx⟩
        · rw [hslope hx]
          exact ⟨(hbd x hx).1.le, (hbd x hx).2.le⟩
        · have h := C.preparedRadiusScale_newDrift_reg earlier Q hV hne (hq hx)
          simpa only [clockBasePoint_eq, C.positiveCenterPiece_coordinate, Fin.init_snoc,
            Fin.snoc_last, h] using le_of_eq (congrArg abs h))
    refine ⟨UniformBoxForm.restrictTo F (R := R) Subset.rfl hc hf, hr, Or.inr (Or.inr ⟨horder, ⟨M, hM, ?_⟩, hbd⟩)⟩
    intro x hx z hz
    change ‖F.extension _ (R.coordinate x).1 z‖ ≤ M
    rw [hc]
    exact hbound x hx z hz

theorem exists_preparedInnerSlopeBoxes_reg (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    {K H : ℝ} (hK : 1 ≤ K) (hH : 0 < H) :
    ∃ δ α β : ℝ, 0 < δ ∧ δ * H ≤ B.radius / 4 ∧ 0 < α ∧ α ≤ β ∧
      ∀ (earlier : Fin m → Space (a + 1) → ℝ) (V : Set (Space (a + 1)))
        (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
        (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
        (Q : PreparedFamily V (C.preparationData earlier))
        (hne : ∀ p ∈ parameterBase V, Q.coefficient (radiusIndex n m) p ≠ 0),
        (∀ q ∈ V,
          K⁻¹ * PreparedFamily.pureRepresentative Q (radiusIndex n m) q ≤ C.radius q ∧
            C.radius q ≤ K * PreparedFamily.pureRepresentative Q (radiusIndex n m) q) →
        ∀ R : ScalarIdentityPiece A,
          R.region ⊆ preparedInnerCoreRegion C.positiveCenterPiece hdef hopen Q
            (radiusIndex n m) hne δ H →
          SlopeRegimeProperty (preparedStatePiece C.positiveCenterPiece hdef hopen Q
            (radiusIndex n m) hne)
              (preparedSlopeValue C.positiveCenterPiece Q (radiusIndex n m)
                (criticalLeadingSlot_reg n m) n) α β R →
          ∃ F : UniformBoxForm R, F.radius = H ∧ InnerBoxAlternative_reg F n := by
  obtain ⟨δ, α, β, hδ, hδH, hα, hαβ, hboxes⟩ :=
    C.exists_preparedInnerSlopeBoxes_with_regime_reg hn hK hH (m := m)
  refine ⟨δ, α, β, hδ, hδH, hα, hαβ, ?_⟩
  intro earlier V hV hdef hopen Q hne hcompare R hcore hregime
  obtain ⟨F, hr, hcase⟩ := hboxes earlier V hV hdef hopen Q hne hcompare R hcore hregime
  exact ⟨F, hr, InnerBoxRegimeAlternative_reg.toAlternative_reg hcase⟩

end RegularCriticalBranch

#print axioms InnerBoxRegimeAlternative_reg.toAlternative_reg
#print axioms RegularCriticalBranch.exists_preparedInnerSlopeBoxes_with_regime_reg
#print axioms RegularCriticalBranch.exists_preparedInnerSlopeBoxes_reg

end Hilbert16.ScalarSubdivision
