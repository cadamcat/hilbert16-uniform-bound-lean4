import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenLayerPathZero
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.GenMixedLetter
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FwdBwd
import Hilbert16.TerminalAnnuli.L3MixAdmit
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3OBase
import Hilbert16.TerminalAnnuli.L3PathData
import Hilbert16.TerminalAnnuli.L3PathEst
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.L3ZeroCommon
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.Passages
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Long increasing subarcs of large clock ratio lie in the mixed base

Trims of clock-ratio length `Δ_W` (clock length `Δ_W / s`) are admitted by
the large mixed rooms. After them, fast profiles have decayed by at least
`exp(-(a_m/2) Δ_W / slope)` and slow profiles by `exp(-β_min Δ_W)`, so the
library mixed passage on the interval between them is admitted when its
amplitude exceeds the decayed bound and the parameter is near its center.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A left amplitude after a trim, with a rate bound integrated over the trim. -/
theorem left_amp_rate (χj aj βj θ1 Δ v1 v2 q Zd y0 βm cW amp : ℝ)
    (hy : |χj * Real.exp (aj * θ1 + βj * v1)| ≤ y0)
    (hz : |v2 - v1 - q * ((θ1 + Δ) - θ1)| ≤ Zd) (hrate : (aj + βj * q) * Δ ≤ -cW)
    (hβ : |βj| ≤ βm) (hy0 : 0 ≤ y0) (hZd : 0 ≤ Zd)
    (h : y0 * Real.exp (-cW + βm * Zd) < amp) :
    |χj * Real.exp (aj * (θ1 + Δ) + βj * v2)| < amp := by
  have h1 := profile_disp_le χj aj βj θ1 (θ1 + Δ) v1 v2 q Zd hz
  refine lt_of_le_of_lt (h1.trans (mul_le_mul hy ?_ (Real.exp_pos _).le hy0)) h
  apply Real.exp_le_exp.mpr
  have e : (aj + βj * q) * (θ1 + Δ - θ1) = (aj + βj * q) * Δ := by ring
  rw [e]
  have h3 : |βj| * Zd ≤ βm * Zd := mul_le_mul_of_nonneg_right hβ hZd
  linarith

/-- A right amplitude before a trim, with a rate bound integrated over the trim. -/
theorem right_amp_rate (χj aj βj θ2 Δ v2 v3 q Zd y0 βm cW : ℝ)
    (hy : |χj * Real.exp (aj * θ2 + βj * v3)| ≤ y0)
    (hz3 : |v2 - v3 - q * ((θ2 - Δ) - θ2)| ≤ Zd) (hrate : cW ≤ (aj + βj * q) * Δ)
    (hβ : |βj| ≤ βm) (hy0 : 0 ≤ y0) (hZd : 0 ≤ Zd) :
    |χj * Real.exp (aj * (θ2 - Δ) + βj * v2)| ≤ y0 * Real.exp (-cW + βm * Zd) := by
  have h1 := profile_disp_le χj aj βj θ2 (θ2 - Δ) v3 v2 q Zd hz3
  refine h1.trans (mul_le_mul hy ?_ (Real.exp_pos _).le hy0)
  apply Real.exp_le_exp.mpr
  have e : (aj + βj * q) * (θ2 - Δ - θ2) = -((aj + βj * q) * Δ) := by ring
  rw [e]
  have h3 : |βj| * Zd ≤ βm * Zd := mul_le_mul_of_nonneg_right hβ hZd
  linarith

/-- Integrated left rates over a trim of clock-ratio length `Δ_W`. -/
theorem left_rate_trim {r : ℕ} {S0 : Finset (Fin r)} {aq βq : Fin r → ℚ} {κ : ℚ}
    (R : L3Rates S0 aq βq κ) (βmin : ℝ) (hβmin : ∀ j ∈ S0, βmin ≤ |(βq j : ℝ)|)
    (s ΔW : ℝ) (hs : 0 < s) (hsR : s ≤ R.slope) (hΔW : 0 ≤ ΔW) (j : Fin r)
    (hj : j ∈ l3LeftSet S0 aq βq κ) :
    ((aq j : ℝ) + (βq j : ℝ) * ((κ : ℝ) * s)) * (ΔW / s) ≤
      -(min βmin (R.am / 2 / R.slope) * ΔW) := by
  have hslope : 0 < R.slope := lt_of_lt_of_le hs hsR
  by_cases hjs : j ∈ S0
  · rw [show (aq j : ℝ) + (βq j : ℝ) * ((κ : ℝ) * s) = -(|(βq j : ℝ)| * s) by
      linarith [(R.left_slow_rate j hj hjs s).1]]
    have e : -(|(βq j : ℝ)| * s) * (ΔW / s) = -(|(βq j : ℝ)| * ΔW) := by field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right
      ((min_le_left βmin (R.am / 2 / R.slope)).trans (hβmin j hjs)) hΔW
    linarith
  · have hr := R.left_fast_rate j hj hjs s hs.le hsR
    have h1 : R.am / 2 / R.slope * ΔW ≤ R.am / 2 * (ΔW / s) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith [R.am_pos])
      exact div_le_div_of_nonneg_left hΔW hs hsR
    have h2 : ((aq j : ℝ) + (βq j : ℝ) * ((κ : ℝ) * s)) * (ΔW / s) ≤ -(R.am / 2) * (ΔW / s) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hΔW hs.le)
    have := mul_le_mul_of_nonneg_right (min_le_right βmin (R.am / 2 / R.slope)) hΔW
    nlinarith

/-- Integrated right rates over a trim of clock-ratio length `Δ_W`. -/
theorem right_rate_trim {r : ℕ} {S0 : Finset (Fin r)} {aq βq : Fin r → ℚ} {κ : ℚ}
    (R : L3Rates S0 aq βq κ) (βmin : ℝ) (hβmin : ∀ j ∈ S0, βmin ≤ |(βq j : ℝ)|)
    (s ΔW : ℝ) (hs : 0 < s) (hsR : s ≤ R.slope) (hΔW : 0 ≤ ΔW) (j : Fin r)
    (hj : j ∉ l3LeftSet S0 aq βq κ) :
    min βmin (R.am / 2 / R.slope) * ΔW ≤
      ((aq j : ℝ) + (βq j : ℝ) * ((κ : ℝ) * s)) * (ΔW / s) := by
  have hslope : 0 < R.slope := lt_of_lt_of_le hs hsR
  by_cases hjs : j ∈ S0
  · rw [(R.right_slow_rate j hj hjs s).1]
    have e : |(βq j : ℝ)| * s * (ΔW / s) = |(βq j : ℝ)| * ΔW := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hβmin j hjs)) hΔW
  · have hr := R.right_fast_rate j hj hjs s hs.le hsR
    have h1 : R.am / 2 / R.slope * ΔW ≤ R.am / 2 * (ΔW / s) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith [R.am_pos])
      exact div_le_div_of_nonneg_left hΔW hs hsR
    have h2 : R.am / 2 * (ΔW / s) ≤ ((aq j : ℝ) + (βq j : ℝ) * ((κ : ℝ) * s)) * (ΔW / s) :=
      mul_le_mul_of_nonneg_right hr (div_nonneg hΔW hs.le)
    have := mul_le_mul_of_nonneg_right (min_le_right βmin (R.am / 2 / R.slope)) hΔW
    nlinarith


set_option maxHeartbeats 1000000 in
/-- Long increasing subarcs of large clock ratio lie in the trimmed mixed base. -/
theorem l3_m_base {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    (hy0 : 0 ≤ Z.y0) {κ : ℚ} (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
    (hRβ : R.βmax = Z.T.βmax) (βmin : ℝ) (hβmin : ∀ j ∈ Z.S0, βmin ≤ |(N.profiles.statePower j : ℝ)|)
    (o0r : Space N.factor.ordinaryCount) (ho0r : ‖complexify o0r - Z.T.o0‖ ≤ Z.T.δ / 4) (pc : ℝ)
    (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη) (hρX0 : 0 < ρX)
    (hρη : ρη ≤ Z.T.δ / 4)
    (hρX : ρX * Real.exp (Z.T.βmax * Rz) ≤ min Z.T.r0 Z.T.rF) (hAmax : |pc| + ρη ≤ Amax)
    (M1 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).spec) (M2 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).reverse.spec) (M : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).spec)
    (ΔW : ℝ) (hΔW : 0 < ΔW)
    {i j : Fin C.count} {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ}
    (PD : L3Path Z R i j V γ α β)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2))
    (hamp1 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M1.amp)
    (hamp2 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M2.amp)
    (hmax1 : R.slope < M1.maxSlope) (hmax2 : R.slope < M2.maxSlope)
    (hpc1 : |pc| + R.slope < M1.pSlack) (hpc2 : |pc| + R.slope < M2.pSlack)
    (hordc1 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M1.pSlack)
    (hordc2 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M2.pSlack)
    (hampM : Z.y0 * Real.exp (-(min βmin (R.am / 2 / R.slope) * ΔW) +
      R.βmax * (4 * Z.Zb R.slope R.am)) < M.amp)
    (hmaxM : R.slope < M.maxSlope)
    (hηM : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s) :
      Space (N.factor.ordinaryCount + 1)) - Fin.snoc (α := fun _ => ℝ) o0r pc‖ < M.pSlack)
    (hlong : 2 * ΔW < PD.s * ((C.sign : ℝ) * logClockAlong P V γ β -
      (C.sign : ℝ) * logClockAlong P V γ α))
    (Tmax : ℝ) (htmax : ΔW / PD.s < Tmax) :
    Fin.append (Z.par V) (endpointPair (γ α) (γ β)) ∈
      gMBase Z.G i j Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M1 M2 ΔW (κ : ℝ) M Tmax := by
  set p := A.parameter V with hp
  set ord := N.factor.ordinary p with hordd
  set χ := annulusChiD N p with hχ
  set θα := (C.sign : ℝ) * logClockAlong P V γ α with hθα
  set θβ := (C.sign : ℝ) * logClockAlong P V γ β with hθβ
  set y := Fin.append (Z.par V) (endpointPair (γ α) (γ β)) with hydef
  have hord' : gord y = ord := gord_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _
  have hchi : gchi y = χ := gchi_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _
  have hβm : 0 ≤ R.βmax := by rw [hRβ]; exact Z.T.βmax_nonneg
  have hZb0 : 0 ≤ Z.Zb R.slope R.am := by
    unfold L3CellData.Zb; have := Z.T.fastK_nonneg; have := R.am_pos
    have := R.slope_nonneg; positivity
  have hκa := R.κ_abs
  have hκ2 : (κ : ℝ) * κ = 1 := by rcases R.κ_cases with h | h <;> simp [h]
  have hs := PD.s_pos
  set Δ := ΔW / PD.s with hΔdef
  have hΔ : 0 < Δ := div_pos hΔW hs
  have htrim : gTrim Z.G i Z.T Z.L (l3aq C N) ΔW (κ : ℝ) y = Δ := by
    unfold gTrim; rw [PD.phat, ← mul_assoc, hκ2, one_mul]
  have hlen : 2 * Δ < θβ - θα := by
    rw [hΔdef, ← mul_div_assoc, div_lt_iff₀ hs]; linarith
  have hI : ∀ {u : ℝ}, θα ≤ u → u ≤ θβ → u ∈ Icc θα θβ := fun h1 h2 => ⟨h1, h2⟩
  have hθ1 : θα + Δ ∈ Icc θα θβ := hI (by linarith) (by linarith)
  have hθ2 : θβ - Δ ∈ Icc θα θβ := hI (by linarith) (by linarith)
  have hαI : θα ∈ Icc θα θβ := hI le_rfl PD.inc.le
  have hβI : θβ ∈ Icc θα θβ := hI PD.inc.le le_rfl
  have hκ : ((l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).κ : ℝ) * |(κ : ℝ) * PD.s| = (κ : ℝ) * PD.s := by
    show (κ : ℝ) * _ = _
    rw [abs_mul, hκa, one_mul, abs_of_pos PD.s_pos]
  have hκ' : ((l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).κ : ℝ) * ((κ : ℝ) * PD.s) = |(κ : ℝ) * PD.s| := by
    show (κ : ℝ) * _ = _
    rw [abs_mul, hκa, one_mul, abs_of_pos PD.s_pos, ← mul_assoc, hκ2, one_mul]
  have hnorm : (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).factor.realValue (Fin.append (Fin.append ord (0 : Space N.profiles.count))
      (fun _ : Fin 1 => (0 : ℝ))) = 1 := Z.T.field_zero_one ord hord
  have hv : ∀ ϑ ∈ Icc θα θβ, HasDerivAt PD.Wt (((κ : ℝ) * PD.s) * (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).factor.realValue
      (Fin.append (Fin.append ord (logTrajProfiles (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).a (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).β χ ϑ (PD.Wt ϑ)))
        (fun _ : Fin 1 => (0 : ℝ)))) ϑ := fun ϑ hϑ => PD.law ϑ hϑ
  have hsub : ∀ {u w : ℝ}, θα ≤ u → w ≤ θβ → ∀ ϑ ∈ Icc u w, ϑ ∈ Icc θα θβ :=
    fun hu hw ϑ hϑ => ⟨hu.trans hϑ.1, hϑ.2.trans hw⟩
  have hfwd : argsFrom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) ord ((κ : ℝ) * PD.s) χ θα (PD.Wt θα) (θα + Δ) ∈ M1.domain :=
    l3_fwd_admit Z R o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax PD hRβ hy0 M1
      θα (θα + Δ) hαI hθ1 (by linarith) _ (PD.disp2 θα (θα + Δ) hαI hθ1) hamp1 hmax1 hpc1 hordc1
  have hbwd : argsFrom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax).reverse ord (-((κ : ℝ) * PD.s)) χ (-θβ) (PD.Wt θβ) (-θβ + Δ) ∈
      M2.domain := by
    have h := l3_bwd_admit Z R o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax PD hRβ
      hy0 M2 (θβ - Δ) θβ hθ2 hβI (by linarith) (2 * Z.Zb R.slope R.am) (by
        have := PD.disp2 θβ (θβ - Δ) hβI hθ2
        rw [show PD.Wt (θβ - Δ) - PD.Wt θβ + (κ : ℝ) * PD.s * (θβ - (θβ - Δ)) =
          PD.Wt (θβ - Δ) - PD.Wt θβ - (κ : ℝ) * PD.s * ((θβ - Δ) - θβ) by ring]
        exact this) hamp2 hmax2 hpc2 hordc2
    rwa [show -(θβ - Δ) = -θβ + Δ by ring] at h
  have hcv1 : gmv1 Z.G i Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M1 ΔW (κ : ℝ) y = PD.Wt (θα + Δ) := by
    unfold gmv1
    rw [htrim, hord', PD.phat, hchi, PD.ΘL, PD.ΥL]
    exact fwdPass_exact (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M1 Δ hΔ ord _ hκ hκ' χ hnorm PD.Wt θα
      (fun ϑ hϑ => hv ϑ (hsub le_rfl (by linarith) ϑ hϑ)) hfwd
  have hcv2 : gmv2 Z.G i j Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M2 ΔW (κ : ℝ) y = PD.Wt (θβ - Δ) := by
    unfold gmv2
    rw [htrim, hord', PD.phat, hchi, PD.ΘR, PD.ΥR]
    exact bwdPass_exact (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M2 Δ hΔ ord _ hκ hκ' χ hnorm PD.Wt θβ
      (fun ϑ hϑ => hv ϑ (hsub (by linarith) le_rfl ϑ hϑ)) hbwd
  have hslopeB : y ∈ gMSlopeBase Z.G i j Z.T Z.L (l3aq C N) (κ : ℝ) := by
    refine ⟨PD.ubase, ?_⟩
    show 0 < (κ : ℝ) * gPhat Z.G i Z.T Z.L (l3aq C N) y
    rw [PD.phat, ← mul_assoc, hκ2, one_mul]; exact hs
  refine ⟨⟨hslopeB, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show gMFwdArgs Z.G i Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) ΔW (κ : ℝ) y ∈ M1.domain
    unfold gMFwdArgs
    rw [htrim, hord', PD.phat, hchi, PD.ΘL, PD.ΥL]
    exact hfwd
  · show gMBwdArgs Z.G i j Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) ΔW (κ : ℝ) y ∈ M2.domain
    unfold gMBwdArgs
    rw [htrim, hord', PD.phat, hchi, PD.ΘR, PD.ΥR]
    exact hbwd
  · show gMCompArgs Z.G i j Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M1 ΔW (κ : ℝ) y ∈ M.domain
    unfold gMCompArgs
    rw [hcv1, htrim, hord', PD.phat, hchi, PD.ΘL, PD.ΘR]
    refine l3_args_admit Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax M
      ord χ (θα + Δ) (PD.Wt (θα + Δ)) (θβ - Δ) (by linarith) PD.s hs PD.s_le
      (lt_of_le_of_lt PD.s_le hmaxM) ?_ ?_ hηM
    · intro i'
      set jj := partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) (.inl i')
      have hmem := partitionEquiv_inl (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) i'
      have h0 := PD.ybound θα hαI jj
      simp only [logTrajProfiles] at h0
      have hrate := left_rate_trim R βmin hβmin PD.s ΔW hs PD.s_le hΔW.le jj hmem
      exact left_amp_rate _ _ _ θα Δ (PD.Wt θα) (PD.Wt (θα + Δ)) ((κ : ℝ) * PD.s)
        (2 * Z.Zb R.slope R.am) Z.y0 R.βmax _ M.amp h0 (PD.disp2 θα (θα + Δ) hαI hθ1)
        hrate (R.β_le _) hy0 (by linarith)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hy0)
          hampM)
    · intro i'
      set jj := partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) (.inr i')
      have hmem := partitionEquiv_inr (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) i'
      have h0 := PD.ybound θβ hβI jj
      simp only [logTrajProfiles] at h0
      have hrate := right_rate_trim R βmin hβmin PD.s ΔW hs PD.s_le hΔW.le jj hmem
      have h2 := right_amp_rate _ _ _ θβ Δ (PD.Wt (θβ - Δ)) (PD.Wt θβ) ((κ : ℝ) * PD.s)
        (2 * Z.Zb R.slope R.am) Z.y0 R.βmax _ h0 (PD.disp2 θβ (θβ - Δ) hβI hθ2) hrate
        (R.β_le _) hy0 (by linarith)
      have h3 := drift_amp_le _ _ _ (θβ - Δ) (PD.Wt (θα + Δ)) (PD.Wt (θβ - Δ))
        ((κ : ℝ) * PD.s * ((θβ - Δ) - (θα + Δ))) _ (2 * Z.Zb R.slope R.am) R.βmax h2
        (PD.disp2 (θα + Δ) (θβ - Δ) hθ1 hθ2) (R.β_le _) hβm
      refine lt_of_le_of_lt h3 ?_
      rw [mul_assoc, ← Real.exp_add]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hy0) hampM
      ring_nf; linarith
  · show gMCheckArgs Z.G i j Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M2 ΔW (κ : ℝ) y ∈ M1.domain
    unfold gMCheckArgs
    rw [hcv2, htrim, hord', PD.phat, hchi, PD.ΘR]
    exact l3_fwd_admit Z R o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax PD hRβ hy0 M1
      (θβ - Δ) θβ hθ2 hβI (by linarith) _ (PD.disp2 (θβ - Δ) θβ hθ2 hβI) hamp1 hmax1 hpc1 hordc1
  · show gTrim Z.G i Z.T Z.L (l3aq C N) ΔW (κ : ℝ) y < Tmax
    rw [htrim]; exact htmax

#print axioms l3_m_base

#print axioms left_rate_trim
#print axioms right_rate_trim

end Hilbert16.TerminalAnnuli
