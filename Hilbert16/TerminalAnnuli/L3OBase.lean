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
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FwdBwd
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3PathData
import Hilbert16.TerminalAnnuli.L3PathEst
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.L3ZeroCommon
import Hilbert16.TerminalAnnuli.LayerAdmit
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.Passages
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Long increasing subarcs of bounded clock ratio lie in the trimmed base

For an increasing piece of an actual path in a cell, longer than two trims
plus the one-rate threshold length, the mixed trims are admitted, their
states are the path states, the fast profiles have decayed by the trims, and
the one-rate main passage is admitted when its parameter block (computed at
the main start) is near the main center.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Displacement between two interior clock values. -/
theorem L3Path.disp2 {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} {Z : L3CellData C N}
    {κ : ℚ} {R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ} {i j : Fin C.count}
    {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ} (PD : L3Path Z R i j V γ α β)
    (θa θb : ℝ)
    (ha : θa ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β))
    (hb : θb ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β)) :
    |PD.Wt θb - PD.Wt θa - (κ : ℝ) * PD.s * (θb - θa)| ≤ 2 * Z.Zb R.slope R.am := by
  have h1 := PD.disp θa ha
  have h2 := PD.disp θb hb
  have e : PD.Wt θb - PD.Wt θa - (κ : ℝ) * PD.s * (θb - θa) =
      (PD.Wt θb - PD.Wt ((C.sign : ℝ) * logClockAlong P V γ α) -
        (κ : ℝ) * PD.s * (θb - (C.sign : ℝ) * logClockAlong P V γ α)) -
      (PD.Wt θa - PD.Wt ((C.sign : ℝ) * logClockAlong P V γ α) -
        (κ : ℝ) * PD.s * (θa - (C.sign : ℝ) * logClockAlong P V γ α)) := by ring
  rw [e]
  calc _ ≤ _ + _ := abs_sub _ _
    _ ≤ Z.Zb R.slope R.am + Z.Zb R.slope R.am := add_le_add h2 h1
    _ = _ := by ring

/-- A decaying left amplitude after a trim. -/
theorem left_amp_after (χj aj βj θ1 Δ v1 v2 q Zd y0 am βm amp : ℝ)
    (hy : |χj * Real.exp (aj * θ1 + βj * v1)| ≤ y0)
    (hz : |v2 - v1 - q * ((θ1 + Δ) - θ1)| ≤ Zd) (hrate : aj + βj * q ≤ -(am / 2))
    (hβ : |βj| ≤ βm) (hΔ : 0 ≤ Δ) (hy0 : 0 ≤ y0) (hZd : 0 ≤ Zd)
    (h : y0 * Real.exp (-(am / 2) * Δ + βm * (2 * Zd)) < amp) :
    |χj * Real.exp (aj * (θ1 + Δ) + βj * v2)| < amp := by
  have h1 := profile_disp_le χj aj βj θ1 (θ1 + Δ) v1 v2 q Zd hz
  refine lt_of_le_of_lt (h1.trans (mul_le_mul hy ?_ (Real.exp_pos _).le hy0)) h
  apply Real.exp_le_exp.mpr
  have e : (aj + βj * q) * (θ1 + Δ - θ1) = (aj + βj * q) * Δ := by ring
  rw [e]
  have h2 : (aj + βj * q) * Δ ≤ -(am / 2) * Δ := mul_le_mul_of_nonneg_right hrate hΔ
  have h3 : |βj| * Zd ≤ βm * (2 * Zd) := by
    have := mul_le_mul_of_nonneg_right hβ hZd
    have hβm : 0 ≤ βm := le_trans (abs_nonneg _) hβ
    nlinarith
  linarith

/-- A drifted right amplitude before a trim. -/
theorem right_amp_before (χj aj βj θ2 Δ v2 v3 q Zd y0 am βm : ℝ)
    (hy : |χj * Real.exp (aj * θ2 + βj * v3)| ≤ y0)
    (hz3 : |v2 - v3 - q * ((θ2 - Δ) - θ2)| ≤ Zd)
    (hrate : am / 2 ≤ aj + βj * q) (hβ : |βj| ≤ βm) (hΔ : 0 ≤ Δ) (hy0 : 0 ≤ y0)
    (hZd : 0 ≤ Zd) :
    |χj * Real.exp (aj * (θ2 - Δ) + βj * v2)| ≤
      y0 * Real.exp (-(am / 2) * Δ + βm * Zd) := by
  have h1 := profile_disp_le χj aj βj θ2 (θ2 - Δ) v3 v2 q Zd hz3
  refine h1.trans (mul_le_mul hy ?_ (Real.exp_pos _).le hy0)
  apply Real.exp_le_exp.mpr
  have e : (aj + βj * q) * (θ2 - Δ - θ2) = -((aj + βj * q) * Δ) := by ring
  rw [e]
  have h2 : (am / 2) * Δ ≤ (aj + βj * q) * Δ := mul_le_mul_of_nonneg_right hrate hΔ
  have h3 : |βj| * Zd ≤ βm * Zd := mul_le_mul_of_nonneg_right hβ hZd
  linarith

set_option maxHeartbeats 1000000 in
/-- Long increasing subarcs of bounded clock ratio lie in the trimmed one-rate base. -/
theorem l3_o_base {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    (hy0 : 0 ≤ Z.y0) {κ : ℚ} (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
    (hRβ : R.βmax = Z.T.βmax)
    (o0r : Space N.factor.ordinaryCount) (ho0r : ‖complexify o0r - Z.T.o0‖ ≤ Z.T.δ / 4) (pc : ℝ)
    (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη) (hρX0 : 0 < ρX)
    (hρη : ρη ≤ Z.T.δ / 4)
    (hρX : ρX * Real.exp (Z.T.βmax * Rz) ≤ min Z.T.r0 Z.T.rF) (hAmax : |pc| + ρη ≤ Amax)
    (M1 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
      hAmax).spec)
    (M2 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
      hAmax).reverse.spec)
    (Δ : ℝ) (hΔ : 0 < Δ) {oL oR : ℕ}
    (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (M : LayerRoom LO.spec) (hLOβ : LO.I.β = N.profiles.statePower)
    (hτL : ∀ i, LO.I.τ (.inl i) ∉ Z.S0 ∧ l3aq C N (LO.I.τ (.inl i)) < 0)
    (hτR : ∀ i, LO.I.τ (.inr (.inl i)) ∉ Z.S0 ∧ ¬ l3aq C N (LO.I.τ (.inr (.inl i))) < 0)
    {i j : Fin C.count} {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ}
    (PD : L3Path Z R i j V γ α β)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2))
    (hamp1 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M1.amp)
    (hamp2 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M2.amp)
    (hmax1 : R.slope < M1.maxSlope) (hmax2 : R.slope < M2.maxSlope)
    (hpc1 : |pc| + R.slope < M1.pSlack) (hpc2 : |pc| + R.slope < M2.pSlack)
    (hordc1 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M1.pSlack)
    (hordc2 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M2.pSlack)
    (hampO : Z.y0 * Real.exp (-(R.am / 2) * Δ + R.βmax * (4 * Z.Zb R.slope R.am)) < M.amp)
    (hlong : (LO.Da : ℝ) * M.thr + 2 * Δ <
      (C.sign : ℝ) * logClockAlong P V γ β - (C.sign : ℝ) * logClockAlong P V γ α)
    (hη : ‖layerPar (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s)
      (fun s' => annulusChiD N (A.parameter V) (LO.I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (LO.I.τ (.inr (.inr s'))) : ℝ) *
            ((C.sign : ℝ) * logClockAlong P V γ α + Δ) +
          ((LO.I.β (LO.I.τ (.inr (.inr s')))) : ℝ) *
            PD.Wt ((C.sign : ℝ) * logClockAlong P V γ α + Δ)))
      ((LO.I.κ : ℝ) * ((κ : ℝ) * PD.s) * (((C.sign : ℝ) * logClockAlong P V γ β - Δ) -
        ((C.sign : ℝ) * logClockAlong P V γ α + Δ))) - LO.parameterCenter‖ < M.pSlack) :
    Fin.append (Z.par V) (endpointPair (γ α) (γ β)) ∈
      gOBase Z.G i j Z.T Z.L (l3aq C N)
        (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax)
        M1 M2 Δ LO M := by
  set p := A.parameter V with hp
  set ord := N.factor.ordinary p with hordd
  set χ := annulusChiD N p with hχ
  set θα := (C.sign : ℝ) * logClockAlong P V γ α with hθα
  set θβ := (C.sign : ℝ) * logClockAlong P V γ β with hθβ
  set y := Fin.append (Z.par V) (endpointPair (γ α) (γ β)) with hydef
  have hord' : gord y = ord := gord_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _
  have hchi : gchi y = χ := gchi_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _
  have hβm : 0 ≤ R.βmax := by rw [hRβ]; exact Z.T.βmax_nonneg
  have hK := Z.T.fastK_nonneg
  have hZb0 : 0 ≤ Z.Zb R.slope R.am := by
    unfold L3CellData.Zb; have := R.am_pos; have := R.slope_nonneg; positivity
  have hthr := M.thr_nonneg
  have hDa : (0 : ℝ) < LO.Da := by exact_mod_cast LO.Da_pos
  have hlen : 2 * Δ < θβ - θα := by nlinarith
  have hI : ∀ {u : ℝ}, θα ≤ u → u ≤ θβ → u ∈ Icc θα θβ := fun h1 h2 => ⟨h1, h2⟩
  have hθ1 : θα + Δ ∈ Icc θα θβ := hI (by linarith) (by linarith)
  have hθ2 : θβ - Δ ∈ Icc θα θβ := hI (by linarith) (by linarith)
  have hαI : θα ∈ Icc θα θβ := hI le_rfl PD.inc.le
  have hβI : θβ ∈ Icc θα θβ := hI PD.inc.le le_rfl
  have hκa := R.κ_abs
  have hκ2 : (κ : ℝ) * κ = 1 := by rcases R.κ_cases with h | h <;> simp [h]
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
  -- the trims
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
  have hcv1 : gov1 Z.G i Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M1 Δ y = PD.Wt (θα + Δ) := by
    unfold gov1
    rw [hord', PD.phat, hchi, PD.ΘL, PD.ΥL]
    exact fwdPass_exact (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M1 Δ hΔ ord _ hκ hκ' χ hnorm PD.Wt θα
      (fun ϑ hϑ => hv ϑ (hsub le_rfl (by linarith) ϑ hϑ)) hfwd
  have hcv2 : gov2 Z.G i j Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M2 Δ y = PD.Wt (θβ - Δ) := by
    unfold gov2
    rw [hord', PD.phat, hchi, PD.ΘR, PD.ΥR]
    exact bwdPass_exact (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M2 Δ hΔ ord _ hκ hκ' χ hnorm PD.Wt θβ
      (fun ϑ hϑ => hv ϑ (hsub (by linarith) le_rfl ϑ hϑ)) hbwd
  refine ⟨⟨PD.ubase, ?_, ?_⟩, ?_, ?_⟩
  · show gOFwd Z.G i Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) Δ y ∈ M1.domain
    unfold gOFwd
    rw [hord', PD.phat, hchi, PD.ΘL, PD.ΥL]
    exact hfwd
  · show gOBwd Z.G i j Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) Δ y ∈ M2.domain
    unfold gOBwd
    rw [hord', PD.phat, hchi, PD.ΘR, PD.ΥR]
    exact hbwd
  · -- the one-rate main passage
    show gOMain Z.G i j Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M1 Δ LO y ∈ M.domain
    unfold gOMain
    rw [hcv1, hord', PD.phat, hchi, PD.ΘL, PD.ΘR]
    have hexpm : ∀ x : ℝ, x ≤ -(R.am / 2) * Δ + R.βmax * (4 * Z.Zb R.slope R.am) →
        Z.y0 * Real.exp x < M.amp := fun x hx =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hy0) hampO
    refine layerArgsFrom_mem LO M (l3aq C N) ord _ χ (θα + Δ) (PD.Wt (θα + Δ)) (θβ - Δ) ?_ ?_ ?_
      hη
    · rw [lt_div_iff₀ hDa]; linarith
    · intro i'
      obtain ⟨hjs, hjneg⟩ := hτL i'
      have hmem : LO.I.τ (.inl i') ∈ l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ := by
        rw [l3LeftSet_mem, ite_cond_eq_false _ _ (eq_false hjs)]; exact hjneg
      have hrate := R.left_fast_rate _ hmem hjs PD.s PD.s_pos.le PD.s_le
      have h0 := PD.ybound θα hαI (LO.I.τ (.inl i'))
      simp only [logTrajProfiles] at h0
      rw [hLOβ]
      exact left_amp_after _ _ _ θα Δ (PD.Wt θα) (PD.Wt (θα + Δ)) ((κ : ℝ) * PD.s)
        (2 * Z.Zb R.slope R.am) Z.y0 R.am R.βmax M.amp h0 (PD.disp2 θα (θα + Δ) hαI hθ1)
        (by linarith) (R.β_le _) hΔ.le hy0 (by linarith)
        (by rw [show R.βmax * (2 * (2 * Z.Zb R.slope R.am)) = R.βmax * (4 * Z.Zb R.slope R.am)
          by ring]; exact hampO)
    · intro i'
      obtain ⟨hjs, hjneg⟩ := hτR i'
      have hmem : LO.I.τ (.inr (.inl i')) ∉ l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ := by
        rw [l3LeftSet_mem, ite_cond_eq_false _ _ (eq_false hjs)]; exact hjneg
      have hrate := R.right_fast_rate _ hmem hjs PD.s PD.s_pos.le PD.s_le
      have h0 := PD.ybound θβ hβI (LO.I.τ (.inr (.inl i')))
      simp only [logTrajProfiles] at h0
      have h2 := right_amp_before _ _ _ θβ Δ (PD.Wt (θβ - Δ)) (PD.Wt θβ)
        ((κ : ℝ) * PD.s) (2 * Z.Zb R.slope R.am) Z.y0 R.am R.βmax h0
        (PD.disp2 θβ (θβ - Δ) hβI hθ2) (by linarith)
        (R.β_le _) hΔ.le hy0 (by linarith)
      have h3 := drift_amp_le _ _ _ (θβ - Δ) (PD.Wt (θα + Δ)) (PD.Wt (θβ - Δ))
        ((κ : ℝ) * PD.s * ((θβ - Δ) - (θα + Δ)))
        (Z.y0 * Real.exp (-(R.am / 2) * Δ + R.βmax * (2 * Z.Zb R.slope R.am)))
        (2 * Z.Zb R.slope R.am) R.βmax h2 (PD.disp2 (θα + Δ) (θβ - Δ) hθ1 hθ2) (R.β_le _) hβm
      rw [hLOβ]
      refine lt_of_le_of_lt h3 ?_
      rw [mul_assoc, ← Real.exp_add]
      exact hexpm _ (by ring_nf; linarith)
  · -- the check passage
    show gOCheck Z.G i j Z.T Z.L (l3aq C N) (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax) M2 Δ y ∈ M1.domain
    unfold gOCheck
    rw [hcv2, hord', PD.phat, hchi, PD.ΘR]
    exact l3_fwd_admit Z R o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax PD hRβ hy0 M1
      (θβ - Δ) θβ hθ2 hβI (by linarith) _ (PD.disp2 (θβ - Δ) θβ hθ2 hβI) hamp1 hmax1 hpc1 hordc1

#print axioms l3_o_base

end Hilbert16.TerminalAnnuli
