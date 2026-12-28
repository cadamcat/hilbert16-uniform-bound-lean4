import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.RegularRoomSubdivision
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.ScalarSubdivision.CompactStateProfileMargins
import Hilbert16.ScalarSubdivision.CompactStateScalarFactors
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarFactorPullback
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StateScalarFactors
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
import Hilbert16.ScalarSubdivision.TimeProfileSmallCuts
/-! # Terminal nozero subdivisions after an actual profile cut -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

/-- Nonvanishing on compact paired ordinary-state data gives an actual
open definable profile cut with a finite terminal subdivision. The margin
and analytic rooms are fixed before the cut.
Source: 09-subdivision.tex:384–401. -/
theorem exists_compactNozeroTerminalCut_reg {d a n : ℕ} {A : PolynomialFieldFamily d a}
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
        ∀ j, RegBox (D.piece j) ε := by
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

#print axioms exists_compactNozeroTerminalCut_reg

end Hilbert16.ScalarSubdivision
