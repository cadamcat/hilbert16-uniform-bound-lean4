import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.CompLetter
import Hilbert16.TerminalAnnuli.L2BwdAdmit
import Hilbert16.TerminalAnnuli.L2CheckAdmit
import Hilbert16.TerminalAnnuli.L2CompClose
import Hilbert16.TerminalAnnuli.L2FwdAdmit
import Hilbert16.TerminalAnnuli.L2KSign
import Hilbert16.TerminalAnnuli.L2MainAdmit
import Hilbert16.TerminalAnnuli.L2PathPack
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2Sign
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.L2TrimDisp
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.Passages
import Hilbert16.TerminalAnnuli.PathClock
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Long increasing subarcs are represented by trimmed letters

For an actual subarc of a bounded-slope logarithmic annulus whose signed
clock increases by more than twice the trim length, the two trim passages,
the backward trim and the main kernel passage are all admitted, and the
trimmed letter of the cell represents the whole subarc. The admissions use
uniform displacement bounds on every clock subinterval, one-sided decay of
the end amplitudes inside the main passage and exactness of the trim
passages along the actual logarithmic state.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Uniform displacement bound on clock subintervals of an increasing subarc. -/
theorem l2_path_disp (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (hε : 0 ≤ ε)
    (A0c : ℝ) (m : ℝ) (hm : 0 < m) (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (βmax : ℝ) (hβmax : 0 < βmax)
    (hβ : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ)| ≤ βmax)
    (p : Space a) (W : ℝ → ℝ) (θL θR : ℝ)
    (hfacts : ∀ ϑ ∈ Icc θL θR,
        HasDerivAt W (signedAmp C N p * clockFactor N p C.sign W ϑ) ϑ ∧
        (∀ j, |clockProfiles (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
          (fun j => (N.profiles.statePower j : ℝ)) (annulusChi N p) W ϑ j| < ε) ∧
        |clockFactor N p C.sign W ϑ - 1| < ε ∧
        |clockFactor N p C.sign W ϑ - 1| ≤
          (4 * N.factor.field.bound / N.factor.radius) *
          ‖clockProfiles (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
            (fun j => (N.profiles.statePower j : ℝ)) (annulusChi N p) W ϑ‖)
    (Cmax Z : ℝ)
    (hCmax : |signedAmp C N p| ≤ Cmax)
    (hZ : Cmax * (4 * N.factor.field.bound / N.factor.radius) *
      (2 * N.profiles.count * ε) * (2 / (m / 2)) ≤ Z)
    (hsmallC : βmax * Cmax * ε ≤ (m / 2) / 2)
    (hδ : |signedAmp C N p - A0c| < m / (2 * βmax))
    {s t : ℝ} (hs : θL ≤ s) (hst : s ≤ t) (ht : t ≤ θR) :
    |W t - W s - signedAmp C N p * (t - s)| ≤ Z := by
  have hK : 0 ≤ 4 * N.factor.field.bound / N.factor.radius :=
    div_nonneg (by linarith [N.factor.field.bound_positive]) N.factor.radius_positive.le
  have hsmall : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ) * signedAmp C N p| * ε ≤
      (m / 2) / 2 := by
    intro j
    rw [abs_mul]
    have h1 : |(((N.profiles.statePower j : ℚ)) : ℝ)| * |signedAmp C N p| ≤ βmax * Cmax :=
      mul_le_mul (hβ j) hCmax (abs_nonneg _) hβmax.le
    calc |(((N.profiles.statePower j : ℚ)) : ℝ)| * |signedAmp C N p| * ε
        ≤ βmax * Cmax * ε := mul_le_mul_of_nonneg_right h1 hε
      _ ≤ (m / 2) / 2 := hsmallC
  have hd := l2_sub_disp_le C N hε A0c m hm hsep βmax hβmax hβ (signedAmp C N p) hδ p W
    (clockFactor N p C.sign W) (4 * N.factor.field.bound / N.factor.radius) ε hK θL θR
    (fun ϑ hϑ => (hfacts ϑ hϑ).1) (fun ϑ hϑ => (hfacts ϑ hϑ).2.2.1.le)
    (fun ϑ hϑ => (hfacts ϑ hϑ).2.2.2) hsmall (fun ϑ hϑ => (hfacts ϑ hϑ).2.1) hs hst ht
  refine le_trans hd (le_trans ?_ hZ)
  have hc : 0 ≤ (2 * (N.profiles.count : ℝ) * ε) * (2 / (m / 2)) :=
    mul_nonneg (mul_nonneg (by positivity) hε) (by positivity)
  have := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCmax hK) hc
  simpa only [mul_assoc] using this

/-- Long increasing subarcs are represented by the trimmed letters. -/
theorem l2_long_cover (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (hm1 : N.statePower = 1) (hc0 : N.clockPower = 0)
    (hε : 0 ≤ ε) (hεR : ε < N.factor.radius / 2)
    (kap : ℚ) (A0c : ℝ) (hkap : (kap : ℝ) * |A0c| = A0c) (hA0c : A0c ≠ 0)
    (m : ℝ) (hm : 0 < m) (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (βmax : ℝ) (hβmax : 0 < βmax)
    (hβ : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ)| ≤ βmax)
    (D : LogSpecData (leftCount (l2LeftSet C N A0c))
      (rightCount (l2LeftSet C N A0c)) N.profiles.count N.factor.ordinaryCount)
    (hDσ : D.σ = partitionEquiv (l2LeftSet C N A0c))
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower)
    (hDκ : D.κ = kap)
    (hDlower : D.lower = m)
    (hDF : D.factor = N.factor.field)
    (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec) (M : MixedRoom D.spec)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (sysC : ∀ i j, TerminalLetterSystem (compPresentation C i j D M1 M2 Δ M))
    (Cmax Z : ℝ)
    (hZ : Cmax * (4 * N.factor.field.bound / N.factor.radius) *
      (2 * N.profiles.count * ε) * (2 / (m / 2)) ≤ Z)
    (hsmallC : βmax * Cmax * ε ≤ (m / 2) / 2)
    (hcap1E : ε ≤ M1.amp) (hcap1H : ε * Real.exp (βmax * Z) < M1.amp)
    (hcap2E : ε ≤ M2.amp) (hcap2H : ε * Real.exp (βmax * Z) < M2.amp)
    (hcapE : ε * Real.exp (-(m / 4) * Δ) < M.amp)
    (hcapH : ε * Real.exp (-(m / 4) * Δ) * Real.exp (βmax * Z) < M.amp)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hCmax : |signedAmp C N (A.parameter V)| ≤ Cmax)
    (hnear : |signedAmp C N (A.parameter V) - A0c| < |A0c|)
    (hδ : |signedAmp C N (A.parameter V) - A0c| < m / (2 * βmax))
    (hslope1 : |signedAmp C N (A.parameter V)| < M1.maxSlope)
    (hslope2 : |signedAmp C N (A.parameter V)| < M2.maxSlope)
    (hslope : |signedAmp C N (A.parameter V)| < M.maxSlope)
    (hη1 : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) : Space (N.factor.ordinaryCount + 1)) -
        D.parameterCenter‖ < M1.pSlack)
    (hη2 : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      (-signedAmp C N (A.parameter V)) : Space (N.factor.ordinaryCount + 1)) -
        D.reverse.parameterCenter‖ < M2.pSlack)
    (hη : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) : Space (N.factor.ordinaryCount + 1)) -
        D.parameterCenter‖ < M.pSlack)
    (hlong : (C.sign : ℝ) * logClockAlong P V curve start + Δ <
      (C.sign : ℝ) * logClockAlong P V curve finish - Δ) :
    ∃ i j, Nonempty (TerminalSubarc
      (compLetter C i j D M1 M2 Δ M lib (sysC i j) N.factor.ordinary
        (signedAmp C N) (annulusChi N)) V curve start finish) := by
  have hksign := ksign_eq kap A0c hA0c hkap
  set θL := (C.sign : ℝ) * logClockAlong P V curve start with hθLdef
  set θR := (C.sign : ℝ) * logClockAlong P V curve finish with hθRdef
  set vL := logStateAlong P V curve start with hvLdef
  set vR := logStateAlong P V curve finish with hvRdef
  have hinc : θL < θR := by linarith
  obtain ⟨W, hWL, hWR, hfacts⟩ := l2_path_pack C N hm1 hc0 hεR V hV curve start finish h hinc
  set xL : Space (a + 2) := Fin.append (A.parameter V) (planeCoordinates (curve start))
    with hxLdef
  set xR : Space (a + 2) := Fin.append (A.parameter V) (planeCoordinates (curve finish))
    with hxRdef
  have hxL : xL ∈ P.region := h.admissible start (left_mem_Icc.mpr h.ordered.le)
  have hxR : xR ∈ P.region := h.admissible finish (right_mem_Icc.mpr h.ordered.le)
  have hpL : (fun i => xL (Fin.castAdd 2 i)) = A.parameter V := append_castAdd_param _ _
  have hpR : (fun i => xR (Fin.castAdd 2 i)) = A.parameter V := append_castAdd_param _ _
  obtain ⟨hκ', hκ, hA0ne⟩ := sign_preserved (kap : ℝ) hksign A0c
    (signedAmp C N (A.parameter V)) hA0c hkap hnear
  rw [← hDκ] at hκ hκ'
  have hnorm := spec_factor_normalized N D hDF (A.parameter V)
  have hv : ∀ ϑ ∈ Icc θL θR, HasDerivAt W (signedAmp C N (A.parameter V) *
      D.factor.realValue (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
        (logTrajProfiles D.a D.β (annulusChi N (A.parameter V)) ϑ (W ϑ)))
        (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
    intro ϑ hϑ
    rw [← clockFactor_eq_spec C N D hDa hDβ hDF]
    exact (hfacts ϑ hϑ).1
  have hdisp : ∀ s t, θL ≤ s → s ≤ t → t ≤ θR →
      |W t - W s - signedAmp C N (A.parameter V) * (t - s)| ≤ Z :=
    fun s t hs hst ht => l2_path_disp C N hε A0c m hm hsep βmax hβmax hβ (A.parameter V)
      W θL θR hfacts Cmax Z hCmax hZ hsmallC hδ hs hst ht
  have hEnds : ∀ ϑ ∈ Icc θL θR, ∀ j,
      |clockProfiles (fun j => (((C.sign * N.profiles.clockPower j : ℚ)) : ℝ))
        (fun j => (((N.profiles.statePower j : ℚ)) : ℝ))
        (annulusChi N (A.parameter V)) W ϑ j| < ε := fun ϑ hϑ => (hfacts ϑ hϑ).2.1
  have hL1 : θL + Δ ≤ θR := by linarith
  have hR1 : θL ≤ θR - Δ := by linarith
  -- forward trim
  have hFwd : argsFrom D (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      θL vL (θL + Δ) ∈ M1.domain := by
    have hZf : |W (θL + Δ) - vL - signedAmp C N (A.parameter V) * Δ| ≤ Z := by
      have := hdisp θL (θL + Δ) le_rfl (by linarith) hL1
      rw [hWL] at this
      simpa only [add_sub_cancel_left] using this
    have h1 := fwd_admit C N hε kap A0c hkap hA0c hksign m hm hsep βmax hβmax hβ D hDσ hDa
      hDβ hDκ hDlower M1 xL hxL θL vL rfl rfl Δ hΔ W
      (by rw [hpL]; exact fun ϑ hϑ => hEnds ϑ ⟨hϑ.1, le_trans hϑ.2 hL1⟩)
      Z (by rw [hpL]; exact hZf) Cmax (by rw [hpL]; exact hCmax) hcap1E hcap1H
      (by rw [hpL]; exact hnear) (by rw [hpL]; exact hδ) (by rw [hpL]; exact hslope1)
      (by rw [hpL]; exact hη1)
    rw [hpL] at h1
    exact h1
  -- backward trim
  have hBwd : argsFrom D.reverse (N.factor.ordinary (A.parameter V))
      (-signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      (-θR) vR (-θR + Δ) ∈ M2.domain := by
    have hZb : |W (θR - Δ) - vR - (-signedAmp C N (A.parameter V)) * Δ| ≤ Z := by
      have := hdisp (θR - Δ) θR hR1 (by linarith) le_rfl
      have heq : W (θR - Δ) - vR - (-signedAmp C N (A.parameter V)) * Δ =
          -(W θR - W (θR - Δ) - signedAmp C N (A.parameter V) * (θR - (θR - Δ))) := by
        rw [hWR]; ring
      rw [heq, abs_neg]
      exact this
    have h1 := bwd_admit C N hε A0c m hm hsep βmax hβmax hβ D hDσ hDa hDβ hDlower M2 xR hxR
      θR vR rfl rfl Δ hΔ W
      (by rw [hpR]; exact fun ϑ hϑ => hEnds ϑ ⟨le_trans hR1 hϑ.1, hϑ.2⟩)
      Z (by rw [hpR]; exact hZb) hcap2E hcap2H (by rw [hpR]; exact hδ)
      (by rw [hpR]; exact hκ') (by rw [hpR]; exact hA0ne)
      (by rw [hpR, abs_neg]; exact hslope2) (by rw [hpR]; exact hη2)
    rw [hpR] at h1
    exact h1
  -- trim exactness
  have hcv1 : fwdPass D M1 Δ (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V)) θL (W θL) =
        W (θL + Δ) :=
    fwdPass_exact D M1 Δ hΔ _ _ hκ hκ' _ hnorm W θL
      (fun ϑ hϑ => hv ϑ ⟨hϑ.1, le_trans hϑ.2 hL1⟩) (by rw [hWL]; exact hFwd)
  have hcv2 : bwdPass D M2 Δ (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V)) θR (W θR) =
        W (θR - Δ) :=
    bwdPass_exact D M2 Δ hΔ _ _ hκ hκ' _ hnorm W θR
      (fun ϑ hϑ => hv ϑ ⟨le_trans hR1 hϑ.1, hϑ.2⟩) (by rw [hWR]; exact hBwd)
  -- main passage
  have hMain : argsFrom D (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      (θL + Δ) (fwdPass D M1 Δ (N.factor.ordinary (A.parameter V))
        (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
        θL vL) (θR - Δ) ∈ M.domain := by
    have hZm : |W (θR - Δ) - fwdPass D M1 Δ (N.factor.ordinary (A.parameter V))
        (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V)) θL (W θL) -
        signedAmp C N (A.parameter V) * ((θR - Δ) - (θL + Δ))| ≤ Z := by
      rw [hcv1]
      exact hdisp (θL + Δ) (θR - Δ) (by linarith) hlong.le (by linarith)
    have h1 := main_admit C N hε kap A0c hkap hA0c hksign m hm hsep βmax hβmax hβ D hDσ hDa
      hDβ hDκ hDlower M1 M xL hxL θL θR Δ hΔ hlong W
      (clockFactor N (A.parameter V) C.sign W) ε
      (by rw [hpL]; exact fun ϑ hϑ => (hfacts ϑ hϑ).1)
      (fun ϑ hϑ => (hfacts ϑ hϑ).2.2.1.le)
      (by
        rw [hpL]
        intro j
        rw [abs_mul]
        have h1 : |(((N.profiles.statePower j : ℚ)) : ℝ)| *
            |signedAmp C N (A.parameter V)| ≤ βmax * Cmax :=
          mul_le_mul (hβ j) hCmax (abs_nonneg _) hβmax.le
        calc |(((N.profiles.statePower j : ℚ)) : ℝ)| * |signedAmp C N (A.parameter V)| * ε
            ≤ βmax * Cmax * ε := mul_le_mul_of_nonneg_right h1 hε
          _ ≤ (m / 2) / 2 := hsmallC)
      (by rw [hpL]; exact hEnds)
      (by rw [hpL]; exact hcv1) Z (by rw [hpL]; exact hZm) hcapE hcapH
      (by rw [hpL]; exact hnear) (by rw [hpL]; exact hδ) (by rw [hpL]; exact hslope)
      (by rw [hpL]; exact hη)
    rw [hpL, hWL] at h1
    exact h1
  -- check passage
  have hCheck : argsFrom D (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      (θR - Δ) (bwdPass D M2 Δ (N.factor.ordinary (A.parameter V))
        (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
        θR vR) θR ∈ M1.domain := by
    have hWR' : W θR = vR := hWR
    rw [← hWR']
    have hZc : |W θR - bwdPass D M2 Δ (N.factor.ordinary (A.parameter V))
        (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V)) θR (W θR) -
        signedAmp C N (A.parameter V) * Δ| ≤ Z := by
      rw [hcv2]
      have := hdisp (θR - Δ) θR hR1 (by linarith) le_rfl
      simpa only [sub_sub_cancel] using this
    exact check_admit C N hε kap A0c hkap hA0c hksign m hm hsep βmax hβmax hβ D hDσ hDa
      hDβ hDκ hDlower M1 (A.parameter V) (signedAmp C N (A.parameter V)) W θL θR Δ hΔ hR1
      _ hcv2 hEnds Z hZc hcap1E hcap1H hnear hδ hslope1 hη1
  exact comp_case_closed C N hm1 hc0 D M1 M2 Δ hΔ M hDa hDβ hDF lib sysC V curve start finish
    h θL vL θR vR rfl rfl rfl rfl hκ hκ' hFwd hBwd hMain hCheck

#print axioms l2_path_disp
#print axioms l2_long_cover

end Hilbert16.TerminalAnnuli
