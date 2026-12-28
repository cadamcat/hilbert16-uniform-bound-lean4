import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Atlas.Basic
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.CompactStateTerminalRooms
import Hilbert16.RegularSubdivision.Box.FiniteTerminalUnions
import Hilbert16.RegularSubdivision.Box.NormalizedFirstOrderTerminalSubdivision
import Hilbert16.RegularSubdivision.Box.PreparedScaledContactFirstJets
import Hilbert16.RegularSubdivision.Box.StateTerminalRooms
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.RegularRoomSubdivision
import Hilbert16.RegularSubdivision.RegularRooms
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CompactRealRationalCoefficients
import Hilbert16.ScalarSubdivision.CompactStateProfileMargins
import Hilbert16.ScalarSubdivision.CompactStateScalarFactors
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.NormalizedRationalBoxJets
import Hilbert16.ScalarSubdivision.NormalizedScaledCoefficientData
import Hilbert16.ScalarSubdivision.PoleFreeDiskNormalization
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalJetRegularity
import Hilbert16.ScalarSubdivision.PreparedRationalProfileData
import Hilbert16.ScalarSubdivision.PreparedRationalSelectors
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledContactInput
import Hilbert16.ScalarSubdivision.PreparedScaledContactScalar
import Hilbert16.ScalarSubdivision.PreparedScaledContactSubdivision
import Hilbert16.ScalarSubdivision.PreparedScaledDerivativeBaselines
import Hilbert16.ScalarSubdivision.PreparedScaledNozeroBaselines
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.RationalCoefficientFields
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.ScalarFactorPullback
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateContactArguments
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
import Hilbert16.ScalarSubdivision.StateScalarFactors
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
import Hilbert16.ScalarSubdivision.TimeProfileSmallCuts
/-! # Literal chart atlases through the first-order terminal cut

The first-order terminal cut of a prepared rational box keeps the prepared
clock chart on every terminal piece except the contact pieces, which change the
clock by a parameter-only baseline; their terminal pieces keep the contact
chart. Hence every terminal piece has a literal chart atlas when the box chart
has one. Source: 09-subdivision.tex:355–401,746–764.
-/

noncomputable section

namespace Hilbert16.RegularSubdivision

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A finite family of regular rooms gives an actual open definable physical
piece and a finite subdivision into terminal boxes with state rooms.
Source: 09-subdivision.tex:365–401. -/
theorem regularTerminalRoomSubdivision_chart {n : ℕ}
    (P : ScalarIdentityPiece A) (X : ScalarProfiles a) (hpure : ∀ j, X.statePower j = 0)
    (E : BoundedAnalyticField (n + X.count + 1)) {ε : ℝ}
    {count : ℕ} (rooms : Fin count → RegularStateTerminalRoom E ε)
    (ordinary : Space a → Space n)
    (hordinary : ∀ k, GloballySubanalyticOn P.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k))
    (hcoefficient : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))))
    (amplitude : Space a → ℝ) (hamp : ∀ x ∈ P.region, 0 < amplitude (fun j => x (Fin.castAdd 2 j)))
    (power : ℚ)
    (hidentity : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      P.scalar p (P.coordinate x) = amplitude p * Real.rpow (P.coordinate x).1 (power : ℝ) *
        stateFieldValue E (ordinary p) (X.value p (P.coordinate x).1 1) (P.coordinate x).2) :
    ∃ S : ScalarIdentityPiece A,
      S.region = {x | x ∈ P.region ∧ ∃ k, complexify (terminalStateArguments P ordinary X x) ∈
        Metric.ball (rooms k).center (rooms k).radius} ∧
      S.coordinate = P.coordinate ∧ S.scalar = P.scalar ∧
      ∃ D : ScalarPieceSubdivision S, ∀ j, (D.piece j).coordinate = S.coordinate ∧
        ∃ N : TerminalBoxForm (D.piece j) ε,
        BoxStateRegular N ∧ N.profiles = X ∧ N.clockPower = power := by
  let arguments := terminalStateArguments P ordinary X
  have hdef := terminalStateArguments_definable P ordinary X hordinary hcoefficient
  have hcont := terminalStateArguments_fiber_continuous P ordinary X
  let piece (k : Fin count) := argumentRoomPiece P arguments hdef hcont
    (rooms k).center (rooms k).radius (rooms k).radius_positive
  let U := {x | ∃ k, x ∈ (piece k).region}
  have hsub : U ⊆ P.region := by
    rintro x ⟨k, hk⟩
    exact hk.1
  have hU : Preparation.GloballySubanalytic U :=
    globallySubanalytic_exists_fin (fun k => (piece k).region) (fun k => (piece k).region_definable)
  have hopen (p : Space a) : IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U} := by
    change IsOpen {z : Plane | ∃ k, Fin.append p (planeCoordinates z) ∈ (piece k).region}
    simp only [ofPred_exists]
    exact isOpen_iUnion (fun k => (piece k).region_fiber_open p)
  let S := restrictScalarPiece P U hsub hopen hU
  let D : ScalarPieceSubdivision S := {
    count := count
    piece := piece
    subset := fun k x hx => ⟨k, hx⟩
    dense := by
      intro p z hz
      obtain ⟨k, hk⟩ := hz
      exact mem_iUnion.mpr ⟨k, subset_closure hk⟩ }
  refine ⟨S, ?_, rfl, rfl, D, ?_⟩
  · ext x
    constructor
    · rintro ⟨k, hx⟩
      exact ⟨hx.1, k, hx.2⟩
    · rintro ⟨hx, k, hk⟩
      exact ⟨k, hx, hk⟩
  · intro k
    refine ⟨rfl, ?_⟩
    have hpos : 0 < (rooms k).factorRadius :=
      (rooms k).radius_positive.trans_le (rooms k).radius_le
    have hball : Metric.ball (rooms k).center (rooms k).radius ⊆
        Metric.ball (rooms k).center (rooms k).factorRadius :=
      Metric.ball_subset_ball (rooms k).radius_le
    refine ⟨{
      profiles := X
      pure_time := hpure
      factor := stateDependentFactor E ordinary (rooms k).center (rooms k).factorRadius
        hpos (rooms k).larger_room
      amplitude := amplitude
      amplitude_positive := fun x hx => hamp x hx.1
      clockPower := power
      profile_small := ?_
      room := fun x hx => hball hx.2
      identity := fun x hx => hidentity x hx.1
      alternative := ?_ }, ?_, rfl, rfl⟩
    · intro x hx j
      exact (rooms k).profile_small _ _ _ hx.2 j
    · rcases (rooms k).alternative with ⟨c, hc, hm⟩ | ⟨root, c, hc, hroot, ⟨η, hη, hnear⟩, -⟩
      · exact Or.inl ⟨c, hc, fun x hx => hm _ _ _ hx.2⟩
      · refine Or.inr ⟨fun p Y => root (ordinary p) Y, c, hc, ?_, ?_⟩
        · intro x hx
          exact hroot _ _ _ hx.2
        · refine ⟨η, hη, ?_⟩
          intro x hx
          dsimp only
          intro Y hY
          exact hnear (ordinary (fun j => x (Fin.castAdd 2 j)))
            (X.value (fun j => x (Fin.castAdd 2 j)) ((D.piece k).coordinate x).1 1)
            ((D.piece k).coordinate x).2 Y hx.2 hY
    · rcases (rooms k).alternative with ⟨c, hc, hm⟩ | ⟨root, c, hc, hroot, ⟨η, hη, hnear⟩, hstate⟩
      · exact Or.inl ⟨c, hc, fun x hx => hm _ _ _ hx.2⟩
      · refine Or.inr ⟨fun p Y => root (ordinary p) Y, c, hc, ?_, ?_, ?_⟩
        · intro x hx
          exact hroot _ _ _ hx.2
        · refine ⟨η, hη, ?_⟩
          intro x hx
          dsimp only
          intro Y hY
          exact hnear (ordinary (fun j => x (Fin.castAdd 2 j)))
            (X.value (fun j => x (Fin.castAdd 2 j)) ((D.piece k).coordinate x).1 1)
            ((D.piece k).coordinate x).2 Y hx.2 hY
        · intro x hx
          dsimp only
          intro w hw
          exact hstate _ _ _ hx.2 w hw


end Hilbert16.RegularSubdivision

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)
open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn parameterBase)

/-- A finite family of nonvanishing or simple-root rooms gives an actual
open definable physical piece and a finite terminal subdivision of it.
Source: 09-subdivision.tex:365–401. -/
theorem terminalRoomSubdivision_reg_chart {d a n : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (X : ScalarProfiles a) (hpure : ∀ j, X.statePower j = 0)
    (E : BoundedAnalyticField (n + X.count + 1)) {ε : ℝ}
    {count : ℕ} (rooms : Fin count → StateTerminalRoom_reg E ε)
    (ordinary : Space a → Space n)
    (hordinary : ∀ k, GloballySubanalyticOn P.region (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k))
    (hcoefficient : ∀ k, GloballySubanalyticOn P.region (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))))
    (amplitude : Space a → ℝ) (hamp : ∀ x ∈ P.region, 0 < amplitude (fun j => x (Fin.castAdd 2 j)))
    (power : ℚ)
    (hidentity : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      P.scalar p (P.coordinate x) = amplitude p * Real.rpow (P.coordinate x).1 (power : ℝ) *
        stateFieldValue E (ordinary p) (X.value p (P.coordinate x).1 1) (P.coordinate x).2) :
    ∃ S : ScalarIdentityPiece A,
      S.region = {x | x ∈ P.region ∧ ∃ k, complexify (terminalStateArguments P ordinary X x) ∈
        Metric.ball (rooms k).center (rooms k).radius} ∧
      S.coordinate = P.coordinate ∧ S.scalar = P.scalar ∧
      ∃ D : ScalarPieceSubdivision S, ∀ j, (D.piece j).coordinate = S.coordinate ∧
        Hilbert16.RegularSubdivision.RegBox (D.piece j) ε := by
  obtain ⟨S, hS, hc, hs, D, hD⟩ := Hilbert16.RegularSubdivision.regularTerminalRoomSubdivision_chart
    P X hpure E rooms ordinary hordinary hcoefficient amplitude hamp power hidentity
  exact ⟨S, hS, hc, hs, D, fun j => ⟨(hD j).1, (hD j).2.elim fun N hN => ⟨N, hN.1⟩⟩⟩


/-- Nonvanishing on compact paired ordinary-state data gives an actual
open definable profile cut with a finite terminal subdivision. The margin
and analytic rooms are fixed before the cut.
Source: 09-subdivision.tex:384–401. -/
theorem exists_compactNozeroTerminalCut_reg_chart {d a n : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (X : ScalarProfiles a) (hpure : ∀ j, X.statePower j = 0)
    (E : BoundedAnalyticField (n + X.count + 1))
    {K : Set (Space n × ℝ)} (hK : IsCompact K)
    (hKD : ∀ q ∈ K, complexify (stateProfileArguments q.1 (0 : Space X.count) q.2) ∈ E.domain)
    (hnonzero : ∀ q ∈ K, stateFieldValue E q.1 0 q.2 ≠ 0)
    (ordinary : Space a → Space n)
    (hordinary : ∀ k, GloballySubanalyticOn P.region (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k))
    (hcoefficient : ∀ k, GloballySubanalyticOn P.region (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))))
    (hbaseline : ∀ x ∈ P.region,
      (ordinary (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2) ∈ K)
    (amplitude : Space a → ℝ) (hamp : ∀ x ∈ P.region, 0 < amplitude (fun j => x (Fin.castAdd 2 j)))
    (power : ℚ)
    (hidentity : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      P.scalar p (P.coordinate x) = amplitude p * Real.rpow (P.coordinate x).1 (power : ℝ) *
        stateFieldValue E (ordinary p) (X.value p (P.coordinate x).1 1) (P.coordinate x).2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ ε ∧
      ∃ D : ScalarPieceSubdivision (timeProfileSmallPiece P X hcoefficient δ hδ),
        ∀ j, (D.piece j).coordinate = P.coordinate ∧ RegBox (D.piece j) ε := by
  obtain ⟨c, η, hc, hη, hbound⟩ := compact_state_profile_nonvanishing E hK hKD hnonzero
  obtain ⟨ζ, hζ, hζε, count, kernels, hexplicit, hvalue, hcover⟩ :=
    exists_compactStateScalarFactorKernels E hK hKD hε
  choose center radius hradius hroom hkernel using hexplicit
  let δ := min η ζ
  have hδ : 0 < δ := lt_min hη hζ
  let Q := timeProfileSmallPiece P X hcoefficient δ hδ
  have hsub : Q.region ⊆ P.region := fun x hx => hx.1
  have hsmall (x : Space (a + 2)) (hx : x ∈ Q.region) :
      ‖X.value (fun j => x (Fin.castAdd 2 j)) (Q.coordinate x).1 1‖ < δ :=
    ((timeProfileSmallPiece_mem_iff P X hcoefficient δ hδ x).mp hx).2
  have hbQ (x : Space (a + 2)) (hx : x ∈ Q.region) :
      (ordinary (fun j => x (Fin.castAdd 2 j)), (Q.coordinate x).2) ∈ K := hbaseline x (hsub hx)
  have hoQ (k : Fin n) : GloballySubanalyticOn Q.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) :=
    globallySubanalyticOn_mono (hordinary k) Q.region_definable hsub
  have hcQ := timeProfileSmallPiece_coefficient_definable P X hcoefficient δ hδ
  refine ⟨δ, hδ, (min_le_right _ _).trans hζε, ?_⟩
  let arguments := terminalStateArguments Q ordinary X
  have hdef := terminalStateArguments_definable Q ordinary X hoQ hcQ
  have hcont := terminalStateArguments_fiber_continuous Q ordinary X
  have hroomcover : ∀ x ∈ Q.region,
      ∃ k, complexify (arguments x) ∈ Metric.ball (center k) (radius k) := by
    intro x hx
    obtain ⟨_, k, hk⟩ := hcover _ (hbQ x hx) _
      ((hsmall x hx).trans_le (min_le_right _ _))
    rw [hkernel k] at hk
    exact ⟨k, hk⟩
  obtain ⟨D, hD⟩ := argumentRoomSubdivision Q arguments hdef hcont center radius hradius hroomcover
  refine ⟨D, fun j => ?_⟩
  obtain ⟨k, hk⟩ := hD j
  rw [hk]
  refine ⟨rfl, ?_⟩
  let R := argumentRoomPiece Q arguments hdef hcont (center k) (radius k) (hradius k)
  refine ⟨{
    profiles := X
    pure_time := hpure
    factor := parameterPullbackFactor (kernels k) ordinary
    amplitude := amplitude
    amplitude_positive := fun x hx => hamp x (hsub hx.1)
    clockPower := power
    profile_small := ?_
    room := ?_
    identity := ?_
    alternative := ?_ }, ?_⟩
  · intro x hx l
    have hj : |X.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1 l| ≤
        ‖X.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm
        (X.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1) l
    exact hj.trans_lt ((hsmall x hx.1).trans_le ((min_le_right _ _).trans hζε))
  · intro x hx
    change complexify ((parameterPullbackFactor (kernels k) ordinary).arguments _ _ _) ∈
      Metric.ball (kernels k).center (kernels k).radius
    rw [parameterPullbackFactor_arguments, hkernel k]
    exact hx.2
  · intro x hx
    change P.scalar _ (P.coordinate x) = _ * _ *
      (parameterPullbackFactor (kernels k) ordinary).value _ _ _
    rw [parameterPullbackFactor_value, hvalue]
    exact hidentity x (hsub hx.1)
  · left
    refine ⟨c, hc, fun x hx => ?_⟩
    rw [parameterPullbackFactor_value, hvalue]
    exact (hbound _ (hbQ x hx.1) _
      ((hsmall x hx.1).trans_le (min_le_left _ _))).2.le
  · left
    refine ⟨c, hc, fun x hx => ?_⟩
    rw [parameterPullbackFactor_value, hvalue]
    exact (hbound _ (hbQ x hx.1) _
      ((hsmall x hx.1).trans_le (min_le_left _ _))).2.le


/-- An actual analytic rational coefficient representation with nonzero
numerator on a compact regular baseline gives a finite physical terminal
subdivision on an actual open definable profile cut. The field, margin
and rooms precede the cut.
Source: 09-subdivision.tex:384–401,433–450. -/
theorem exists_rationalNozeroTerminalCut_reg_chart {d a n : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (X : ScalarProfiles a) (hpure : ∀ j, X.statePower j = 0)
    (M q : ℕ) {U : Set (ComplexSpace (n + X.count + 1))} (hU : IsOpen U)
    (f : ComplexSpace (n + X.count + 1) → ComplexSpace ((M + 1) + (q + 1) + 1))
    (hf : AnalyticOnNhd ℂ f U)
    (realMap : Space (n + X.count + 1) → Space ((M + 1) + (q + 1) + 1))
    (hreal : ∀ x, complexify x ∈ U → f (complexify x) = complexify (realMap x))
    {K : Set (Space n × ℝ)} (hK : IsCompact K)
    (hKU : ∀ v ∈ K, complexify (stateProfileArguments v.1 (0 : Space X.count) v.2) ∈ U)
    (hden : ∀ v ∈ K, rationalStateDenominator M q
      (f (complexify (stateProfileArguments v.1 (0 : Space X.count) v.2))) ≠ 0)
    (hnum : ∀ v ∈ K, rationalStateNumerator M q
      (f (complexify (stateProfileArguments v.1 (0 : Space X.count) v.2))) ≠ 0)
    (ordinary : Space a → Space n)
    (hordinary : ∀ k, GloballySubanalyticOn P.region (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k))
    (hcoefficient : ∀ k, GloballySubanalyticOn P.region (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))))
    (hbaseline : ∀ x ∈ P.region,
      (ordinary (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2) ∈ K)
    (amplitude : Space a → ℝ) (hamp : ∀ x ∈ P.region, 0 < amplitude (fun j => x (Fin.castAdd 2 j)))
    (power : ℚ)
    (hidentity : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      P.scalar p (P.coordinate x) = amplitude p * Real.rpow (P.coordinate x).1 (power : ℝ) *
        (rationalStateFunction M q (f (complexify (terminalStateArguments P ordinary X x)))).re)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ ε ∧
      ∃ D : ScalarPieceSubdivision (timeProfileSmallPiece P X hcoefficient δ hδ),
        ∀ j, (D.piece j).coordinate = P.coordinate ∧ RegBox (D.piece j) ε := by
  let J : Space n × ℝ → Space (n + X.count + 1) :=
    fun v => stateProfileArguments v.1 (0 : Space X.count) v.2
  have hJK : IsCompact (J '' K) := hK.image (zeroStateProfileArguments_continuous n X.count)
  obtain ⟨E, hE, _hEU, hKE, _hvalue⟩ := exists_rationalCoefficientField M q hU f hf realMap hreal hJK
    (by rintro _ ⟨v, hv, rfl⟩; exact hKU v hv)
    (by rintro _ ⟨v, hv, rfl⟩; exact hden v hv)
  have hKD (v : Space n × ℝ) (hv : v ∈ K) : complexify (J v) ∈ E.domain :=
    hKE _ ⟨v, hv, rfl⟩
  have hnonzero (v : Space n × ℝ) (hv : v ∈ K) : stateFieldValue E v.1 0 v.2 ≠ 0 := by
    intro hz
    have hne : E.value (complexify (J v)) ≠ 0 := by
      rw [hE]
      exact div_ne_zero (hnum v hv) (hden v hv)
    apply hne
    apply Complex.ext
    · exact hz
    · exact E.real_values _ (hKD v hv)
  apply exists_compactNozeroTerminalCut_reg_chart P X hpure E hK hKD hnonzero ordinary
    hordinary hcoefficient hbaseline amplitude hamp power _ hε
  intro x hx
  change P.scalar _ (P.coordinate x) = _ * _ * (E.value (complexify (terminalStateArguments P ordinary X x))).re
  rw [hE]
  exact hidentity x hx


section PQ

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A} {ε : ℝ}

/-- A finite terminal subdivision restricts to any open physical
subpiece. Every child retains its original terminal chart.
Source: 09-subdivision.tex:384–401,543–555. -/
theorem ScalarPieceSubdivision.exists_restrict_terminal_reg_chart (K : ScalarIdentityPiece A)
    (D : ScalarPieceSubdivision P) (hD : ∀ k, (D.piece k).coordinate = K.coordinate ∧ RegBox (D.piece k) ε)
    (Q : ScalarIdentityPiece A) (hsub : Q.region ⊆ P.region) :
    ∃ E : ScalarPieceSubdivision Q, ∀ k, (E.piece k).coordinate = K.coordinate ∧ RegBox (E.piece k) ε := by
  obtain ⟨E, hE⟩ := D.exists_restrict Q hsub
  refine ⟨E, fun k => ?_⟩
  obtain ⟨l, hl⟩ := hE k
  rw [hl]
  exact ⟨(hD l).1, (hD l).2.restrictTo (fun _ hx => hx.2) rfl rfl⟩


end PQ

section MQ

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A selected normalized nozero field admits an actual profile-small
physical cut with finitely many terminal boxes. The first cut fixes a
compact regular nozero baseline; the final cut follows the analytic room
and nonvanishing choices. Source: 09-subdivision.tex:367–401. -/
theorem exists_selectedPreparedScaledNozeroTerminalCut_reg_chart {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀)
    {ν : ℝ} (hν : 0 < ν)
    (hratio : ∀ x ∈ preparedClockRegion P C,
      ν ≤ |(R.numerator (clockBasePoint P x)).eval (P.coordinate x).2 /
        (R.denominator (clockBasePoint P x)).eval (P.coordinate x).2|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ S : ScalarIdentityPiece A,
      S.region = {x | x ∈ preparedClockRegion P C ∧
        ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ} ∧
      S.coordinate = (preparedClockPiece P hC hopen Q).coordinate ∧
      S.scalar = (preparedClockPiece P hC hopen Q).scalar ∧
      ∃ D : ScalarPieceSubdivision S, ∀ j, (D.piece j).coordinate = S.coordinate ∧
        RegBox (D.piece j) ε := by
  obtain ⟨δ₀, hδ₀, hK, hKU, hgood⟩ :=
    preparedScaled_nozero_baseline R hC hopen Q E hB hb hs hK₀ hregular hactual hν hratio
  let T := preparedClockPiece P hC hopen Q
  let X := preparedScaledProfiles R Q
  let ordinary := preparedScaledOrdinary R Q
  let r := scaledPreparedPowers R Q
  let K := closure ((fun x : Space (a + 2) =>
    (ordinary (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2)) ''
      {x | x ∈ preparedClockRegion P C ∧
        ‖X.value (fun j => x (Fin.castAdd 2 j)) (T.coordinate x).1 1‖ < δ₀})
  have hcoefficient : ∀ k : Fin X.count, GloballySubanalyticOn T.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    preparedScaledProfiles_coefficient_definable R hC Q
  let S₀ := timeProfileSmallPiece T X hcoefficient δ₀ hδ₀
  have hsub : S₀.region ⊆ preparedClockRegion P C := fun _ hx => hx.1
  have hcoef₀ : ∀ k : Fin X.count, GloballySubanalyticOn S₀.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    timeProfileSmallPiece_coefficient_definable T X hcoefficient δ₀ hδ₀
  have hordinary₀ (k) : GloballySubanalyticOn S₀.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) :=
    globallySubanalyticOn_mono (preparedScaledOrdinary_definable R hC Q k) S₀.region_definable hsub
  have hbaseline (x : Space (a + 2)) (hx : x ∈ S₀.region) :
      (ordinary (fun j => x (Fin.castAdd 2 j)), (S₀.coordinate x).2) ∈ K := by
    apply subset_closure
    exact ⟨x, (timeProfileSmallPiece_mem_iff T X hcoefficient δ₀ hδ₀ x).mp hx, rfl⟩
  obtain ⟨δ₁, hδ₁, hδε, D, hD⟩ := exists_rationalNozeroTerminalCut_reg_chart S₀ X (fun _ => rfl) M q
    (preparedRationalSplit_domain_open E.scaleClockQuotient r)
    (preparedRationalSplitMap E.scaleClockQuotient Q.side r)
    (preparedRationalSplitMap_analytic E.scaleClockQuotient Q.side r)
    (fun x => preparedRationalRealMap (scaleClockUnitFamily Q.unit) Q.side (statePureArgumentMap r x))
    (preparedRationalSplitMap_real E.scaleClockQuotient Q.side r) hK hKU
    (fun v hv => (hgood v hv).1) (fun v hv => (hgood v hv).2)
    ordinary hordinary₀ hcoef₀ hbaseline (preparedScaledAmplitude R Q)
    (fun x hx => (preparedScaledSplit_scalar_identity R hC hopen Q E (hsub hx)).1)
    (preparedScaledPower R Q)
    (fun x hx => (preparedScaledSplit_scalar_identity R hC hopen Q E (hsub hx)).2) hε
  let S₁ := timeProfileSmallPiece S₀ X hcoef₀ δ₁ hδ₁
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, (min_le_right _ _).trans hδε, S₁, ?_, rfl, rfl, D, hD⟩
  ext x
  constructor
  · intro hx
    have hx₁ := (timeProfileSmallPiece_mem_iff S₀ X hcoef₀ δ₁ hδ₁ x).mp hx
    have hx₀ := (timeProfileSmallPiece_mem_iff T X hcoefficient δ₀ hδ₀ x).mp hx₁.1
    exact ⟨hx₀.1, lt_min hx₀.2 hx₁.2⟩
  · rintro ⟨hx, hsmall⟩
    have hm := lt_min_iff.mp hsmall
    exact (timeProfileSmallPiece_mem_iff S₀ X hcoef₀ δ₁ hδ₁ x).mpr
      ⟨(timeProfileSmallPiece_mem_iff T X hcoefficient δ₀ hδ₀ x).mpr ⟨hx, hm.1⟩, hm.2⟩


/-- A selected normalized state-derivative margin gives actual terminal
pieces containing every sufficiently small profile. A finite compact
cover supplies both nonvanishing and simple-root alternatives before the
final profile tolerance. Source: 09-subdivision.tex:365–401. -/
theorem exists_selectedPreparedScaledTerminalCut_reg_chart {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ₀ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ₀)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀)
    {ν : ℝ} (hν : 0 < ν)
    (hmargin : ∀ x ∈ preparedClockRegion P C,
      ν ≤ |deriv (fun z : ℝ => (R.numerator (clockBasePoint P x)).eval z /
        (R.denominator (clockBasePoint P x)).eval z) (P.coordinate x).2|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ S : ScalarIdentityPiece A,
      S.region ⊆ preparedClockRegion P C ∧
      S.coordinate = (preparedClockPiece P hC hopen Q).coordinate ∧
      S.scalar = (preparedClockPiece P hC hopen Q).scalar ∧
      (∀ x ∈ preparedClockRegion P C,
        ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ → x ∈ S.region) ∧
      ∃ D : ScalarPieceSubdivision S, ∀ j, (D.piece j).coordinate = S.coordinate ∧
        RegBox (D.piece j) ε := by
  obtain ⟨δ₀, hδ₀, K, hK, F, hF, hKD, hm, hbaseline⟩ :=
    preparedScaled_derivative_baseline R hC hopen Q E hB hb hs hK₀ hregular hactual hν hmargin
  have hc : 0 < ν / E.scaleClockQuotient.bound / 2 :=
    half_pos (div_pos hν (zero_lt_one.trans_le E.scaleClockQuotient.bound_one))
  obtain ⟨δ₁, hδ₁, hδ₁ε, count, rooms, hcover⟩ :=
    exists_compactStateTerminalRooms_reg F hK hKD hc hm hε
  let T := preparedClockPiece P hC hopen Q
  let X := preparedScaledProfiles R Q
  let ordinary := preparedScaledOrdinary R Q
  have ho : ∀ k, GloballySubanalyticOn T.region (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) :=
    preparedScaledOrdinary_definable R hC Q
  have hx : ∀ k : Fin X.count, GloballySubanalyticOn T.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    preparedScaledProfiles_coefficient_definable R hC Q
  have hid (x : Space (a + 2)) (hx : x ∈ T.region) :
      T.scalar (fun j => x (Fin.castAdd 2 j)) (T.coordinate x) =
        preparedScaledAmplitude R Q (fun j => x (Fin.castAdd 2 j)) *
          Real.rpow (T.coordinate x).1 (preparedScaledPower R Q : ℝ) *
          stateFieldValue F (ordinary (fun j => x (Fin.castAdd 2 j)))
            (X.value (fun j => x (Fin.castAdd 2 j)) (T.coordinate x).1 1) (T.coordinate x).2 := by
    change T.scalar _ (T.coordinate x) = _ * _ * (F.value _).re
    rw [hF]
    exact (preparedScaledSplit_scalar_identity R hC hopen Q E hx).2
  obtain ⟨S, hS, hcoord, hscalar, D, hD⟩ := terminalRoomSubdivision_reg_chart T X (fun _ => rfl) F rooms
    ordinary ho hx (preparedScaledAmplitude R Q)
    (fun x hx => (preparedScaledSplit_scalar_identity R hC hopen Q E hx).1)
    (preparedScaledPower R Q) hid
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, (min_le_right _ _).trans hδ₁ε,
    S, ?_, hcoord, hscalar, ?_, D, hD⟩
  · intro x hx
    have hxS : x ∈ T.region ∧ ∃ k, complexify (terminalStateArguments T ordinary X x) ∈
        Metric.ball (rooms k).center (rooms k).radius :=
      Eq.mp (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS) hx
    exact hxS.1
  · intro x hx hsmall
    have hq := hbaseline x hx (hsmall.trans_le (min_le_left _ _))
    obtain ⟨k, hk⟩ := hcover
      (ordinary (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2) hq
      (X.value (fun j => x (Fin.castAdd 2 j)) (T.coordinate x).1 1)
      (hsmall.trans_le (min_le_right _ _))
    exact Eq.mpr (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS) ⟨hx, k, hk⟩


/-- A uniform normalized first-jet sum bound supplies the actual open
selectors and terminalizes all sufficiently small profiles. Both selectors
retain the same coefficient preparation; their final profile tolerances
are combined after the finite terminal rooms have been fixed.
Source: 09-subdivision.tex:355–401. -/
theorem exists_preparedFirstJetTerminalCut_reg_chart {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (hR : R.DefinableOn C) (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ₀ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ₀)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀)
    {c : ℝ} (hc : 0 < c)
    (hsum : ∀ x ∈ preparedClockRegion P C, c ≤ |R.rationalValue x| + |R.rationalStateDerivative x|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ S : ScalarIdentityPiece A,
      S.region ⊆ preparedClockRegion P C ∧
      S.coordinate = (preparedClockPiece P hC hopen Q).coordinate ∧
      S.scalar = (preparedClockPiece P hC hopen Q).scalar ∧
      (∀ x ∈ preparedClockRegion P C,
        ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ → x ∈ S.region) ∧
      ∃ D : ScalarPieceSubdivision S, ∀ j, (D.piece j).coordinate = S.coordinate ∧
        RegBox (D.piece j) ε := by
  let ν := c / 3
  have hν : 0 < ν := by dsimp only [ν]; positivity
  let P₀ := preparedRationalSelectorPiece R hC hopen hR Q ν false
  let P₁ := preparedRationalSelectorPiece R hC hopen hR Q ν true
  let R₀ := preparedRationalSelectorData R hC hopen hR Q ν false
  let R₁ := preparedRationalSelectorData R hC hopen hR Q ν true
  have hm₀ (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P₀ C) :
      ν ≤ |R₀.rationalValue x| := hx.1.2.le
  have hm₁ (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P₁ C) :
      ν ≤ |R₁.rationalStateDerivative x| := hx.1.2.le
  obtain ⟨δ₀, hδ₀, hδ₀ε, S₀, hS₀, _hcoord₀, _hscalar₀, D₀, hD₀⟩ :=
    exists_selectedPreparedScaledNozeroTerminalCut_reg_chart R₀ hC hopen Q E hB hb
      (fun x hx => hs x hx.1.1) hK₀ hregular (fun x hx => hactual x hx.1.1) hν hm₀ hε
  obtain ⟨δ₁, hδ₁, _hδ₁ε, S₁, hS₁, _hcoord₁, _hscalar₁, hcover₁, D₁, hD₁⟩ :=
    exists_selectedPreparedScaledTerminalCut_reg_chart R₁ hC hopen Q E hB hb
      (fun x hx => hs x hx.1.1) hK₀ hregular (fun x hx => hactual x hx.1.1) hν hm₁ hε
  let T := preparedClockPiece P hC hopen Q
  let pieces : Fin 2 → ScalarIdentityPiece A := ![S₀, S₁]
  have hsub₀ : S₀.region ⊆ T.region := by
    intro x hx
    have hx' : x ∈ preparedClockRegion P₀ C ∧
        ‖(preparedScaledProfiles R₀ Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P₀ hC hopen Q).coordinate x).1 1‖ < δ₀ :=
      Eq.mp (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS₀) hx
    exact hx'.1.1.1
  have hsub₁ : S₁.region ⊆ T.region := fun x hx => (hS₁ hx).1.1
  have hsub : ∀ j, (pieces j).region ⊆ T.region := by
    intro j
    fin_cases j
    · exact hsub₀
    · exact hsub₁
  let D : (j : Fin 2) → ScalarPieceSubdivision (pieces j) :=
    Fin.cases D₀ (Fin.cases D₁ (fun j => Fin.elim0 j))
  have hD : ∀ j k, ((D j).piece k).coordinate = T.coordinate ∧ RegBox ((D j).piece k) ε := by
    intro j k
    fin_cases j
    · exact ⟨(hD₀ k).1.trans _hcoord₀, (hD₀ k).2⟩
    · exact ⟨(hD₁ k).1.trans _hcoord₁, (hD₁ k).2⟩
  obtain ⟨S, hS, hcoord, hscalar, F, hF⟩ := exists_terminalPieceUnion_reg T pieces hsub
    (fun V => V.coordinate = T.coordinate ∧ RegBox V ε) D hD
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, (min_le_left _ _).trans hδ₀ε,
    S, ?_, hcoord, hscalar, ?_, F, fun k => ⟨(hF k).1.trans hcoord.symm, (hF k).2⟩⟩
  · intro x hx
    obtain ⟨j, hj⟩ := Eq.mp (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS) hx
    exact hsub j hj
  · intro x hx hsmall
    have hgap : ν + ν < c := by dsimp only [ν]; linarith
    rcases preparedRationalSelectorRegions_cover R hgap hx (hsum x hx) with h₀ | h₁
    · have hx₀ : x ∈ S₀.region :=
        Eq.mpr (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS₀)
          ⟨⟨h₀, hx.2⟩, hsmall.trans_le (min_le_left _ _)⟩
      exact Eq.mpr (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS) ⟨0, hx₀⟩
    · have hx₁ := hcover₁ x ⟨h₁, hx.2⟩ (hsmall.trans_le (min_le_right _ _))
      exact Eq.mpr (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS) ⟨1, hx₁⟩


/-- A terminal cut containing every small profile extends to a finite
subdivision of the entire prepared piece. The remaining children are
actual contact charts selected from the complete coefficient and unit
argument tuple. Source: 09-subdivision.tex:115–146,384–401. -/
theorem preparedScaledTerminal_or_contact_of_cut_reg_chart {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    {δ η ε : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (S : ScalarIdentityPiece A)
    (hcover : ∀ x ∈ preparedClockRegion P C,
      ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j))
        ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ → x ∈ S.region)
    (E : ScalarPieceSubdivision S)
    (hE : ∀ k, (E.piece k).coordinate = (preparedClockPiece P hC hopen Q).coordinate ∧
      RegBox (E.piece k) ε) :
    let T := preparedClockPiece P hC hopen Q
    ∃ D : ScalarPieceSubdivision T, ∀ k,
      ((D.piece k).coordinate = T.coordinate ∧ RegBox (D.piece k) ε) ∨
      ∃ j c, scaledPreparedPowers R Q j ≠ 0 ∧ 0 < c ∧
        D.piece k = pureTimeContactPiece T (scaledPreparedMonomials_definable R Q j)
          (scaledPreparedPowers R Q j) c η := by
  classical
  dsimp only
  let T := preparedClockPiece P hC hopen Q
  let property := fun V : ScalarIdentityPiece A =>
    (V.coordinate = T.coordinate ∧ RegBox V ε) ∨
      ∃ j c, scaledPreparedPowers R Q j ≠ 0 ∧ 0 < c ∧
        V = pureTimeContactPiece T (scaledPreparedMonomials_definable R Q j)
          (scaledPreparedPowers R Q j) c η
  obtain ⟨D, hD⟩ := preparedScaledContactSubdivision R hC hopen Q hB hb hδ hη
  have hchildren (k : Fin D.count) :
      ∃ F : ScalarPieceSubdivision (D.piece k), ∀ l, property (F.piece l) := by
    rcases hD k with hs | hc
    · obtain ⟨F, hF⟩ := E.exists_restrict_terminal_reg_chart T hE (D.piece k)
        (fun x hx => hcover x (D.subset k hx) (hs.2.2 x hx))
      exact ⟨F, fun l => Or.inl (hF l)⟩
    · exact ⟨identityPieceSubdivision_reg _, fun _ => Or.inr hc⟩
  choose F hF using hchildren
  obtain ⟨G, hG⟩ := D.exists_compose_reg F
  refine ⟨G, fun k => ?_⟩
  obtain ⟨j, l, hk⟩ := hG k
  rw [hk]
  exact hF j l


/-- One contact width terminalizes every definable nonnegative baseline
bin using the same fixed normalized preparation and full state field.
The physical bins themselves supply strict baseline positivity.
Source: 09-subdivision.tex:138–146,384–401. -/
theorem preparedScaledContact_terminal_subdivisions_reg_chart {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀)
    {c : ℝ} (hc : 0 < c)
    (hsum : ∀ x ∈ preparedClockRegion P C,
      c ≤ |R.rationalValue x| + |R.rationalStateDerivative x|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η ≤ ε ∧
      ∀ baseline : Space a → ℝ,
        ∀ hbaseline : GloballySubanalyticOn (parameterBase C) baseline,
          (∀ p ∈ parameterBase C, 0 ≤ baseline p) →
          ∃ D : ScalarPieceSubdivision
            (contactClockPiece (preparedClockPiece P hC hopen Q) hbaseline η),
              ∀ k, (D.piece k).coordinate =
                (contactClockPiece (preparedClockPiece P hC hopen Q) hbaseline η).coordinate ∧
                RegBox (D.piece k) ε := by
  obtain ⟨G, hG, count, rooms, η, hη, hηhalf, hηε, hcover⟩ :=
    preparedScaledContact_firstJet_rooms_reg R hC hopen Q E hB hb hs hK₀ hregular hactual hc hsum hε
  refine ⟨η, hη, hηhalf, hηε, fun baseline hbaseline hnonneg => ?_⟩
  let T := preparedClockPiece P hC hopen Q
  let U := contactClockPiece T hbaseline η
  let X := contactClockProfiles baseline
  let ordinary : Space a → Space (Q.argumentCount + ((M + 1) + (q + 1))) :=
    fun p j => scaledPreparedMonomials R Q j p * Real.rpow (baseline p) (scaledPreparedPowers R Q j : ℝ)
  let amplitude : Space a → ℝ := fun p => preparedScaledAmplitude R Q p *
    Real.rpow (baseline p) ((preparedScaledPower R Q : ℝ) - 1)
  have hord (k) : GloballySubanalyticOn U.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) := by
    have hm := globallySubanalyticOn_mul (scaledPreparedMonomials_definable R Q k)
      (globallySubanalyticOn_rpow_rat hbaseline hnonneg (scaledPreparedPowers R Q k))
    exact globallySubanalyticOn_mono (preparedParameterDatum_definable P hC hm)
      U.region_definable (fun _ hx => hx.1)
  have hcoef (k : Fin X.count) : GloballySubanalyticOn U.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    globallySubanalyticOn_mono
      (preparedParameterDatum_definable P hC (globallySubanalyticOn_inv hbaseline))
      U.region_definable (fun _ hx => hx.1)
  have hvalue (p : Space a) (θ s : ℝ) :
      stateFieldValue G (ordinary p) (X.value p θ 1) s =
        (preparedScaledContactFunction R Q E
          (complexify (preparedScaledContactInput R Q baseline p θ s))).re := by
    have hX : X.value p θ 1 = fun _ : Fin 1 => θ / baseline p :=
      funext (contactClockProfiles_value baseline p θ 1)
    rw [hX]
    change (G.value (complexify (stateContactArguments (ordinary p) (θ / baseline p) s))).re = _
    rw [hG]
    rfl
  have hamp (x : Space (a + 2)) (hx : x ∈ U.region) :
      0 < amplitude (fun j => x (Fin.castAdd 2 j)) :=
    (preparedScaledContact_scalar_identity R hC hopen Q E hbaseline η hη hx).1
  have hid (x : Space (a + 2)) (hx : x ∈ U.region) :
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      U.scalar p (U.coordinate x) = amplitude p * Real.rpow (U.coordinate x).1 ((1 : ℚ) : ℝ) *
        stateFieldValue G (ordinary p) (X.value p (U.coordinate x).1 1) (U.coordinate x).2 := by
    dsimp only
    simp only [Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one]
    simp only [X] at hvalue ⊢
    rw [hvalue]
    exact (preparedScaledContact_scalar_identity R hC hopen Q E hbaseline η hη hx).2
  obtain ⟨S, hS, hcoord, _, D, hD⟩ := terminalRoomSubdivision_reg_chart U X (fun _ => rfl) G rooms
    ordinary hord hcoef amplitude hamp 1 hid
  have hwhole (x : Space (a + 2)) (hx : x ∈ U.region) : x ∈ S.region := by
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let t := baseline p
    let θ := (U.coordinate x).1
    have ht : 0 < t := by
      have hmul : 0 < (1 + η) * t := (T.positive_clock x hx.1).trans hx.2.2.2
      exact (mul_pos_iff_of_pos_left (show 0 < 1 + η by linarith)).mp hmul
    have hθ : 0 < θ := U.positive_clock x hx
    have htime : (T.coordinate x).1 = t + θ := by
      dsimp only [t, θ, U, contactClockPiece, clockChangePiece, clockChangeCoordinate, signedClock]
      ring
    have hrelative : θ / t < η := by
      apply (div_lt_iff₀ ht).mpr
      have hupper : (T.coordinate x).1 < (1 + η) * t := hx.2.2.2
      rw [htime] at hupper
      nlinarith
    obtain ⟨k, hk⟩ := hcover x hx.1 t θ ht hθ htime hrelative
    rw [hS]
    refine ⟨hx, k, ?_⟩
    have hX : X.value p θ 1 = fun _ : Fin 1 => θ / t :=
      funext (contactClockProfiles_value baseline p θ 1)
    change complexify (stateProfileArguments (ordinary p) (X.value p θ 1) (U.coordinate x).2) ∈ _
    rw [hX]
    exact hk
  refine ⟨{
    count := D.count
    piece := D.piece
    subset := fun k x hx => (Eq.mp (congrArg (fun V : Set (Space (a + 2)) => x ∈ V) hS)
      (D.subset k hx)).1
    dense := fun p _ hz => D.dense p (hwhole _ hz) }, fun k => ⟨(hD k).1.trans hcoord, (hD k).2⟩⟩


end MQ

section ND

variable {d a M q l : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- An actual rational box of order at most one admits finite terminal
pieces on every sufficiently small profile. Its numerator may have any
fixed degree: the actual box and rational jet identities supply the
normalized first-jet margin before the final profile tolerance is chosen.
Source: 09-subdivision.tex:355–401. -/
theorem RationalDiskData.normalized_box_order_le_one_terminal_cut_reg_chart
    (D : RationalDiskData R ρ) (T : UniformBoxForm P) (horder : T.order ≤ 1)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    (u : Space (a + 1) → Fin l → ℂ) (hlq : l ≤ q) {B : ℝ} (hB : 0 ≤ B)
    (hroom : 2 * ρ * B ≤ 1 / 2)
    (hfactor : ∀ v ∈ D.base, (normalizedRationalDenominator (R.denominator v)).map Complex.ofRealHom =
      inversePolePolynomial (u v))
    (hu : ∀ v ∈ D.base, ∀ k, ‖u v k‖ ≤ B)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C}) (hCD : C ⊆ D.base)
    (hR : R.DefinableOn C)
    (Q : PreparedFamily C (D.normalizedData hN).preparationData) (E : RealComplexStrongUnits Q.unit)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ S : ScalarIdentityPiece A,
      S.region ⊆ preparedClockRegion P C ∧
      S.coordinate = (preparedClockPiece P hC hopen Q).coordinate ∧
      S.scalar = (preparedClockPiece P hC hopen Q).scalar ∧
      (∀ x ∈ preparedClockRegion P C,
        ‖(preparedScaledProfiles (D.normalizedData hN) Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ → x ∈ S.region) ∧
      ∃ F : ScalarPieceSubdivision S, ∀ j, (F.piece j).coordinate = S.coordinate ∧
        RegBox (F.piece j) ε := by
  obtain ⟨c, hc, hsum⟩ :=
    D.normalized_firstJet_lower_bound_of_box_order_le_one hN T horder u hB hroom hfactor hu
  obtain ⟨L, hL, hcoef⟩ := D.normalizedData_coefficients_bounded hN hNbase u hB hfactor hu
  obtain ⟨hK, hreg, hactual⟩ := D.normalizedData_compact_regular hN u hlq hB hroom hfactor hu
  exact exists_preparedFirstJetTerminalCut_reg_chart (D.normalizedData hN) hC hopen
    (D.normalizedData_definable hN hC hR) Q E hL
    (fun v hv => hcoef v (hCD hv)) (fun x hx => (D.state_small x hx.1).le)
    hK hreg hactual hc (fun x hx => hsum x hx.1) hε


/-- Every retained nonzero rational box of order at most one has the
small-profile terminal subdivision after whole-base normalization.
The larger pole-free disk supplies the compact coefficient family and
all inverse-pole bounds. Source: 09-subdivision.tex:355–401. -/
theorem RationalDiskData.normalized_box_terminal_cut_of_poleFree_reg_chart
    (D : RationalDiskData R ρ) (T : UniformBoxForm P) (horder : T.order ≤ 1)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    {r : ℝ} (hr : 0 < r) (hroom : r ≤ ρ / 2)
    (hstate : ∀ x ∈ P.region, |(P.coordinate x).2| < r)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C}) (hCD : C ⊆ D.base)
    (hR : R.DefinableOn C)
    (Q : PreparedFamily C (D.normalizedData hN).preparationData) (E : RealComplexStrongUnits Q.unit)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ S : ScalarIdentityPiece A,
      S.region ⊆ preparedClockRegion P C ∧
      S.coordinate = (preparedClockPiece P hC hopen Q).coordinate ∧
      S.scalar = (preparedClockPiece P hC hopen Q).scalar ∧
      (∀ x ∈ preparedClockRegion P C,
        ‖(preparedScaledProfiles (D.normalizedData hN) Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ → x ∈ S.region) ∧
      ∃ F : ScalarPieceSubdivision S, ∀ j, (F.piece j).coordinate = S.coordinate ∧
        RegBox (F.piece j) ε := by
  obtain ⟨u, hfactor, hu⟩ := D.exists_inversePoleFamily
  have hsmall : 2 * r * (2 * ρ)⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_le_iff₀ (show 0 < 2 * ρ by linarith [D.radius_positive])]
    linarith
  let S := D.shrink hr (by linarith [D.radius_positive]) hstate
  exact S.normalized_box_order_le_one_terminal_cut_reg_chart T horder hN hNbase u le_rfl
    (inv_nonneg.mpr (by linarith [D.radius_positive])) hsmall hfactor hu hC hopen hCD hR Q E hε


/-- Every nonzero rational box of order at most one has a complete finite
terminal-or-contact subdivision. All terminal rooms are fixed before the
profile tolerance, and the full coefficient monomial contact cover uses
the same preparation. Source: 09-subdivision.tex:355–401. -/
theorem RationalDiskData.normalized_first_order_terminal_or_contact_reg_chart
    (D : RationalDiskData R ρ) (B : UniformBoxForm P) (horder : B.order ≤ 1)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    {r : ℝ} (hr : 0 < r) (hroom : r ≤ ρ / 2)
    (hstate : ∀ x ∈ P.region, |(P.coordinate x).2| < r)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C}) (hCD : C ⊆ D.base)
    (hR : R.DefinableOn C)
    (Q : PreparedFamily C (D.normalizedData hN).preparationData) (E : RealComplexStrongUnits Q.unit)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let N := D.normalizedData hN
    let T := preparedClockPiece P hC hopen Q
    ∃ S : ScalarPieceSubdivision T, ∀ k,
      ((S.piece k).coordinate = T.coordinate ∧ RegBox (S.piece k) ε) ∨
      ∃ j c, scaledPreparedPowers N Q j ≠ 0 ∧ 0 < c ∧
        S.piece k = pureTimeContactPiece T (scaledPreparedMonomials_definable N Q j)
          (scaledPreparedPowers N Q j) c η := by
  obtain ⟨δ, hδ, _, S, _, hSc, _, hcover, F, hF⟩ :=
    D.normalized_box_terminal_cut_of_poleFree_reg_chart B horder hN hNbase hr hroom hstate
      hC hopen hCD hR Q E hε
  obtain ⟨L, hL, hb⟩ := D.normalizedData_coefficients_bounded_of_poleFree hN hNbase
  exact preparedScaledTerminal_or_contact_of_cut_reg_chart (D.normalizedData hN) hC hopen Q
    hL (fun v hv k => hb v (hCD hv) k) hδ hη S hcover F (fun k => ⟨(hF k).1.trans hSc, (hF k).2⟩)


/-- Every retained nonzero rational box of order at most one has a
complete terminal subdivision after one fixed coefficient preparation.
The larger pole-free disk supplies the compact data, and the contact
width follows the finite nozero and regular-root rooms.
Source: 09-subdivision.tex:355–401. -/
theorem RationalDiskData.normalized_first_order_terminal_subdivision_reg_atlas
    (D : RationalDiskData R ρ) (B : UniformBoxForm P) (horder : B.order ≤ 1)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    {r : ℝ} (hr : 0 < r) (hroom : r ≤ ρ / 2)
    (hstate : ∀ x ∈ P.region, |(P.coordinate x).2| < r)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C}) (hCD : C ⊆ D.base)
    (hR : R.DefinableOn C)
    (Q : PreparedFamily C (D.normalizedData hN).preparationData) (E : RealComplexStrongUnits Q.unit)
    {ε : ℝ} (hε : 0 < ε) (hPat : P.HasLiteralChartAtlas) :
    ∃ F : ScalarPieceSubdivision (preparedClockPiece P hC hopen Q),
      ∀ k, (F.piece k).HasLiteralChartAtlas ∧ RegBox (F.piece k) ε := by
  classical
  let N := D.normalizedData hN
  obtain ⟨u, hfactor, hu⟩ := D.exists_inversePoleFamily
  have hsmall : 2 * r * (2 * ρ)⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_le_iff₀ (show 0 < 2 * ρ by linarith [D.radius_positive])]
    linarith
  let D' := D.shrink hr (by linarith [D.radius_positive]) hstate
  obtain ⟨c, hc, hsum⟩ := D'.normalized_firstJet_lower_bound_of_box_order_le_one hN B horder
    u (inv_nonneg.mpr (by linarith [D.radius_positive])) hsmall hfactor hu
  obtain ⟨L, hL, hcoef⟩ := D.normalizedData_coefficients_bounded_of_poleFree hN hNbase
  obtain ⟨hK, hregular, hactual⟩ := D.normalizedData_compact_regular_of_poleFree hN hr hroom hstate
  obtain ⟨η, hη, _, _, hterminal⟩ := preparedScaledContact_terminal_subdivisions_reg_chart N hC hopen Q E
    hL (fun v hv => hcoef v (hCD hv)) (fun x hx => (hstate x hx.1).le)
    hK hregular hactual hc (fun x hx => hsum x hx.1) hε
  have hTat := preparedClockPiece_atlas P hC hopen Q hPat
  obtain ⟨F, hF⟩ := D.normalized_first_order_terminal_or_contact_reg_chart B horder hN hNbase
    hr hroom hstate hC hopen hCD hR Q E hε hη
  have hchildren (k : Fin F.count) :
      ∃ G : ScalarPieceSubdivision (F.piece k), ∀ l, (G.piece l).HasLiteralChartAtlas ∧
        RegBox (G.piece l) ε := by
    rcases hF k with ht | ⟨j, b, _hj, hb, heq⟩
    · refine ⟨identityPieceSubdivision_reg _, fun _ => ⟨?_, ht.2⟩⟩
      exact hTat.mono (F.subset k) (fun x _ => congrFun ht.1 x)
    · rw [heq]
      have hCat := pureTimeContactPiece_atlas _ (scaledPreparedMonomials_definable N Q j)
        (scaledPreparedPowers N Q j) b η hTat
      suffices hW : ∃ G : ScalarPieceSubdivision (pureTimeContactPiece
          (preparedClockPiece P hC hopen Q) (scaledPreparedMonomials_definable N Q j)
          (scaledPreparedPowers N Q j) b η), ∀ l, (G.piece l).coordinate =
            (pureTimeContactPiece (preparedClockPiece P hC hopen Q)
              (scaledPreparedMonomials_definable N Q j) (scaledPreparedPowers N Q j) b η).coordinate ∧
            RegBox (G.piece l) ε by
        obtain ⟨G, hG⟩ := hW
        exact ⟨G, fun l => ⟨hCat.mono (G.subset l) (fun x _ => congrFun (hG l).1 x), (hG l).2⟩⟩
      apply hterminal (fun p => b * contactScale (scaledPreparedMonomials N Q j p)
        (scaledPreparedPowers N Q j : ℝ))
        (contactBaseline_definable (scaledPreparedMonomials_definable N Q j)
          (scaledPreparedPowers N Q j) b)
      intro p _
      exact mul_nonneg hb.le (Real.rpow_nonneg (abs_nonneg _) _)
  choose G hG using hchildren
  obtain ⟨H, hH⟩ := F.exists_compose_reg G
  refine ⟨H, fun k => ?_⟩
  obtain ⟨j, l, hk⟩ := hH k
  rw [hk]
  exact hG j l


end ND

end Hilbert16.ScalarSubdivision
