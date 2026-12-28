import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenLayerPathZero
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.GenN
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3FwdBwd
import Hilbert16.TerminalAnnuli.L3MBase
import Hilbert16.TerminalAnnuli.L3MixAdmit
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3NZero
import Hilbert16.TerminalAnnuli.L3OBase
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
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LayerTrims
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.Passages
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Long subarcs of small slope lie in the chained mixed base

For an increasing piece of an actual path in a cell, longer than two trims
and two one-rate stretches of clock-ratio length `Δ_W`: the mixed trims are
admitted and exact; the left one-rate stretch is admitted (its clock length
`Δ_W / s` exceeds the one-rate threshold, the fast profiles have decayed
over the trim, the slow ones are its parameters) and exact; the middle mixed
passage is admitted (every profile has decayed over a clock-ratio length at
least `Δ_W` from its own end) and exact; and the last one-rate stretch is
admitted.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A fast right amplitude at an earlier clock is at most its decayed value
at a later admitted clock. -/
theorem right_amp_earlier (χj aj βj θa θb va vb q Zd y0 am βm : ℝ)
    (hy : |χj * Real.exp (aj * θb + βj * vb)| ≤ y0)
    (hz : |va - vb - q * (θa - θb)| ≤ Zd) (hrate : am / 2 ≤ aj + βj * q) (hβ : |βj| ≤ βm)
    (hab : θa ≤ θb) (hy0 : 0 ≤ y0) (hZd : 0 ≤ Zd) :
    |χj * Real.exp (aj * θa + βj * va)| ≤ y0 * Real.exp (-(am / 2) * (θb - θa) + βm * Zd) := by
  have h := right_amp_before χj aj βj θb (θb - θa) va vb q Zd y0 am βm hy
    (by rw [show θb - (θb - θa) = θa by ring]; exact hz) hrate hβ (by linarith) hy0 hZd
  rwa [show θb - (θb - θa) = θa by ring] at h

variable {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
  (hy0 : 0 ≤ Z.y0) {κ : ℚ} (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
  (hRβ : R.βmax = Z.T.βmax) (βmin : ℝ) (hβmin : ∀ j ∈ Z.S0, βmin ≤ |(N.profiles.statePower j : ℝ)|)
  (o0r : Space N.factor.ordinaryCount) (ho0r : ‖complexify o0r - Z.T.o0‖ ≤ Z.T.δ / 4) (pc : ℝ)
  (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη) (hρX0 : 0 < ρX)
  (hρη : ρη ≤ Z.T.δ / 4)
  (hρX : ρX * Real.exp (Z.T.βmax * Rz) ≤ min Z.T.r0 Z.T.rF) (hAmax : |pc| + ρη ≤ Amax)

local notation "DD" =>
  l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax

include hy0 hRβ hβmin in
set_option maxHeartbeats 4000000 in
/-- Long increasing subarcs of small slope lie in the chained mixed base. -/
theorem l3_n_base (M1 : MixedRoom (DD).spec) (M2 : MixedRoom (DD).reverse.spec)
    (M : MixedRoom (DD).spec) (Δ : ℝ) (hΔ : 0 < Δ) (ΔW : ℝ) (hΔW : 0 < ΔW)
    {uL uR oL oR : ℕ}
    (LU : LogLayerData uL uR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (MU : LayerRoom LU.spec) (hFU : LayerFit LU (l3aq C N)) (hLUF : LU.factor = Z.T.flatField)
    (hLUβ : LU.I.β = N.profiles.statePower) (hLUκ : LU.I.κ = κ)
    (hτLU : ∀ i, LU.I.τ (.inl i) ∉ Z.S0 ∧ l3aq C N (LU.I.τ (.inl i)) < 0)
    (hτRU : ∀ i, LU.I.τ (.inr (.inl i)) ∉ Z.S0 ∧ ¬ l3aq C N (LU.I.τ (.inr (.inl i))) < 0)
    (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (MO : LayerRoom LO.spec) (hLOβ : LO.I.β = N.profiles.statePower)
    (hτLO : ∀ i, LO.I.τ (.inl i) ∉ Z.S0 ∧ l3aq C N (LO.I.τ (.inl i)) < 0)
    (hτRO : ∀ i, LO.I.τ (.inr (.inl i)) ∉ Z.S0 ∧ ¬ l3aq C N (LO.I.τ (.inr (.inl i))) < 0)
    {i j : Fin C.count} {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ}
    (PD : L3Path Z R i j V γ α β)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2))
    (hamp1 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M1.amp)
    (hamp2 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M2.amp)
    (hmax1 : R.slope < M1.maxSlope) (hmax2 : R.slope < M2.maxSlope)
    (hpc1 : |pc| + R.slope < M1.pSlack) (hpc2 : |pc| + R.slope < M2.pSlack)
    (hordc1 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M1.pSlack)
    (hordc2 : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M2.pSlack)
    (hampU : Z.y0 * Real.exp (-(R.am / 2) * Δ + R.βmax * (4 * Z.Zb R.slope R.am)) < MU.amp)
    (hampO : Z.y0 * Real.exp (-(R.am / 2) * Δ + R.βmax * (4 * Z.Zb R.slope R.am)) < MO.amp)
    (hampM : Z.y0 * Real.exp (-(min βmin (R.am / 2 / R.slope) * ΔW) +
      R.βmax * (4 * Z.Zb R.slope R.am)) < M.amp)
    (hmaxM : R.slope < M.maxSlope)
    (hηM : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s) :
      Space (N.factor.ordinaryCount + 1)) - Fin.snoc (α := fun _ => ℝ) o0r pc‖ < M.pSlack)
    (hrU : (LU.Da : ℝ) * MU.thr < ΔW / PD.s) (hrO : (LO.Da : ℝ) * MO.thr < ΔW / PD.s)
    (hηU : ‖layerPar (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s)
      (fun s' => annulusChiD N (A.parameter V) (LU.I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (LU.I.τ (.inr (.inr s'))) : ℝ) *
            ((C.sign : ℝ) * logClockAlong P V γ α + Δ) +
          ((LU.I.β (LU.I.τ (.inr (.inr s')))) : ℝ) *
            PD.Wt ((C.sign : ℝ) * logClockAlong P V γ α + Δ)))
      ((LU.I.κ : ℝ) * ((κ : ℝ) * PD.s) * (((C.sign : ℝ) * logClockAlong P V γ α + Δ + ΔW / PD.s) -
        ((C.sign : ℝ) * logClockAlong P V γ α + Δ))) - LU.parameterCenter‖ < MU.pSlack)
    (hηO : ‖layerPar (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s)
      (fun s' => annulusChiD N (A.parameter V) (LO.I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (LO.I.τ (.inr (.inr s'))) : ℝ) *
            ((C.sign : ℝ) * logClockAlong P V γ β - Δ - ΔW / PD.s) +
          ((LO.I.β (LO.I.τ (.inr (.inr s')))) : ℝ) *
            PD.Wt ((C.sign : ℝ) * logClockAlong P V γ β - Δ - ΔW / PD.s)))
      ((LO.I.κ : ℝ) * ((κ : ℝ) * PD.s) * (((C.sign : ℝ) * logClockAlong P V γ β - Δ) -
        ((C.sign : ℝ) * logClockAlong P V γ β - Δ - ΔW / PD.s))) - LO.parameterCenter‖ < MO.pSlack)
    (hlong : 2 * Δ + 2 * (ΔW / PD.s) <
      (C.sign : ℝ) * logClockAlong P V γ β - (C.sign : ℝ) * logClockAlong P V γ α) :
    Fin.append (Z.par V) (endpointPair (γ α) (γ β)) ∈
      gNBase Z.G i j Z.T Z.L (l3aq C N) (DD) M1 M2 Δ LU MU M LO MO ΔW (κ : ℝ) := by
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
    unfold L3CellData.Zb; have := Z.T.fastK_nonneg; have := R.am_pos; have := R.slope_nonneg
    positivity
  have ham := R.am_pos
  have hs := PD.s_pos
  set τ := ΔW / PD.s with hτdef
  have hτ : 0 < τ := div_pos hΔW hs
  have hκa := R.κ_abs
  have hκ2 : (κ : ℝ) * κ = 1 := by rcases R.κ_cases with h | h <;> simp [h]
  have htrim : gTrim Z.G i Z.T Z.L (l3aq C N) ΔW (κ : ℝ) y = τ := by
    unfold gTrim; rw [PD.phat, ← mul_assoc, hκ2, one_mul]
  have hI : ∀ {u : ℝ}, θα ≤ u → u ≤ θβ → u ∈ Icc θα θβ := fun h1 h2 => ⟨h1, h2⟩
  have hθ1 : θα + Δ ∈ Icc θα θβ := hI (by linarith) (by linarith)
  have hθ1' : θα + Δ + τ ∈ Icc θα θβ := hI (by linarith) (by linarith)
  have hθ2' : θβ - Δ - τ ∈ Icc θα θβ := hI (by linarith) (by linarith)
  have hθ2 : θβ - Δ ∈ Icc θα θβ := hI (by linarith) (by linarith)
  have hαI : θα ∈ Icc θα θβ := hI le_rfl PD.inc.le
  have hβI : θβ ∈ Icc θα θβ := hI PD.inc.le le_rfl
  have hκ : ((DD).κ : ℝ) * |(κ : ℝ) * PD.s| = (κ : ℝ) * PD.s := by
    show (κ : ℝ) * _ = _
    rw [abs_mul, hκa, one_mul, abs_of_pos PD.s_pos]
  have hκ' : ((DD).κ : ℝ) * ((κ : ℝ) * PD.s) = |(κ : ℝ) * PD.s| := by
    show (κ : ℝ) * _ = _
    rw [abs_mul, hκa, one_mul, abs_of_pos PD.s_pos, ← mul_assoc, hκ2, one_mul]
  have hκU : (LU.I.κ : ℝ) * |(κ : ℝ) * PD.s| = (κ : ℝ) * PD.s := by
    rw [hLUκ, abs_mul, hκa, one_mul, abs_of_pos PD.s_pos]
  have hnorm : (DD).factor.realValue (Fin.append (Fin.append ord (0 : Space N.profiles.count))
      (fun _ : Fin 1 => (0 : ℝ))) = 1 := Z.T.field_zero_one ord hord
  have hv : ∀ ϑ ∈ Icc θα θβ, HasDerivAt PD.Wt (((κ : ℝ) * PD.s) * (DD).factor.realValue
      (Fin.append (Fin.append ord (logTrajProfiles (DD).a (DD).β χ ϑ (PD.Wt ϑ)))
        (fun _ : Fin 1 => (0 : ℝ)))) ϑ := fun ϑ hϑ => PD.law ϑ hϑ
  have hvU : ∀ ϑ ∈ Icc θα θβ, HasDerivAt PD.Wt (((κ : ℝ) * PD.s) * LU.factor.realValue
      (Fin.append (Fin.append ord (logTrajProfiles (l3aq C N) LU.I.β χ ϑ (PD.Wt ϑ)))
        (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
    intro ϑ hϑ
    rw [hLUF, hLUβ]
    show HasDerivAt (fun θ => Z.T.straightState ord χ (PD.W θ)) (_ * Z.T.flatField.realValue
      (Fin.append (Fin.append ord (logTrajProfiles (l3aq C N) N.profiles.statePower χ ϑ
        (Z.T.straightState ord χ (PD.W ϑ)))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ
    rw [PD.flat ϑ hϑ]
    exact PD.law ϑ hϑ
  have hsub : ∀ {u w : ℝ}, θα ≤ u → w ≤ θβ → ∀ ϑ ∈ Icc u w, ϑ ∈ Icc θα θβ :=
    fun hu hw ϑ hϑ => ⟨hu.trans hϑ.1, hϑ.2.trans hw⟩
  have hexp : ∀ {x y' : ℝ}, x ≤ y' → Z.y0 * Real.exp x ≤ Z.y0 * Real.exp y' := fun h =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hy0
  -- the trims
  have hfwd : argsFrom (DD) ord ((κ : ℝ) * PD.s) χ θα (PD.Wt θα) (θα + Δ) ∈ M1.domain :=
    l3_fwd_admit Z R o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax PD hRβ hy0 M1
      θα (θα + Δ) hαI hθ1 (by linarith) _ (PD.disp2 θα (θα + Δ) hαI hθ1) hamp1 hmax1 hpc1 hordc1
  have hbwd : argsFrom (DD).reverse ord (-((κ : ℝ) * PD.s)) χ (-θβ) (PD.Wt θβ) (-θβ + Δ) ∈
      M2.domain := by
    have h := l3_bwd_admit Z R o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax PD hRβ
      hy0 M2 (θβ - Δ) θβ hθ2 hβI (by linarith) (2 * Z.Zb R.slope R.am) (by
        have := PD.disp2 θβ (θβ - Δ) hβI hθ2
        rw [show PD.Wt (θβ - Δ) - PD.Wt θβ + (κ : ℝ) * PD.s * (θβ - (θβ - Δ)) =
          PD.Wt (θβ - Δ) - PD.Wt θβ - (κ : ℝ) * PD.s * ((θβ - Δ) - θβ) by ring]
        exact this) hamp2 hmax2 hpc2 hordc2
    rwa [show -(θβ - Δ) = -θβ + Δ by ring] at h
  have hcv1 : gov1 Z.G i Z.T Z.L (l3aq C N) (DD) M1 Δ y = PD.Wt (θα + Δ) := by
    unfold gov1
    rw [hord', PD.phat, hchi, PD.ΘL, PD.ΥL]
    exact fwdPass_exact (DD) M1 Δ hΔ ord _ hκ hκ' χ hnorm PD.Wt θα
      (fun ϑ hϑ => hv ϑ (hsub le_rfl (by linarith) ϑ hϑ)) hfwd
  have hslopeB : y ∈ gMSlopeBase Z.G i j Z.T Z.L (l3aq C N) (κ : ℝ) := by
    refine ⟨PD.ubase, ?_⟩
    show 0 < (κ : ℝ) * gPhat Z.G i Z.T Z.L (l3aq C N) y
    rw [PD.phat, ← mul_assoc, hκ2, one_mul]; exact hs
  -- the left one-rate stretch
  have hU : layerArgsFrom LU (l3aq C N) ord ((κ : ℝ) * PD.s) χ (θα + Δ) (PD.Wt (θα + Δ))
      (θα + Δ + τ) ∈ MU.domain := by
    have hDa : (0 : ℝ) < LU.Da := by exact_mod_cast LU.Da_pos
    refine layerArgsFrom_mem LU MU (l3aq C N) ord _ χ (θα + Δ) (PD.Wt (θα + Δ)) (θα + Δ + τ)
      ?_ ?_ ?_ hηU
    · rw [show θα + Δ + τ - (θα + Δ) = τ by ring, lt_div_iff₀ hDa]; linarith
    · intro i'
      obtain ⟨hjs, hjneg⟩ := hτLU i'
      have hmem : LU.I.τ (.inl i') ∈ l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ := by
        rw [l3LeftSet_mem, ite_cond_eq_false _ _ (eq_false hjs)]; exact hjneg
      have hrate := R.left_fast_rate _ hmem hjs PD.s PD.s_pos.le PD.s_le
      have h0 := PD.ybound θα hαI (LU.I.τ (.inl i'))
      simp only [logTrajProfiles] at h0
      rw [hLUβ]
      exact left_amp_after _ _ _ θα Δ (PD.Wt θα) (PD.Wt (θα + Δ)) ((κ : ℝ) * PD.s)
        (2 * Z.Zb R.slope R.am) Z.y0 R.am R.βmax MU.amp h0 (PD.disp2 θα (θα + Δ) hαI hθ1)
        (by linarith) (R.β_le _) hΔ.le hy0 (by linarith)
        (by rw [show R.βmax * (2 * (2 * Z.Zb R.slope R.am)) = R.βmax * (4 * Z.Zb R.slope R.am)
          by ring]; exact hampU)
    · intro i'
      obtain ⟨hjs, hjneg⟩ := hτRU i'
      have hmem : LU.I.τ (.inr (.inl i')) ∉ l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ := by
        rw [l3LeftSet_mem, ite_cond_eq_false _ _ (eq_false hjs)]; exact hjneg
      have hrate := R.right_fast_rate _ hmem hjs PD.s PD.s_pos.le PD.s_le
      have h0 := PD.ybound θβ hβI (LU.I.τ (.inr (.inl i')))
      simp only [logTrajProfiles] at h0
      have h2 := right_amp_earlier _ _ _ (θα + Δ + τ) θβ (PD.Wt (θα + Δ + τ)) (PD.Wt θβ)
        ((κ : ℝ) * PD.s) (2 * Z.Zb R.slope R.am) Z.y0 R.am R.βmax h0
        (PD.disp2 θβ (θα + Δ + τ) hβI hθ1') (by linarith) (R.β_le _) hθ1'.2 hy0 (by linarith)
      have h3 := drift_amp_le _ _ _ (θα + Δ + τ) (PD.Wt (θα + Δ)) (PD.Wt (θα + Δ + τ))
        ((κ : ℝ) * PD.s * ((θα + Δ + τ) - (θα + Δ)))
        (Z.y0 * Real.exp (-(R.am / 2) * (θβ - (θα + Δ + τ)) + R.βmax * (2 * Z.Zb R.slope R.am)))
        (2 * Z.Zb R.slope R.am) R.βmax h2 (PD.disp2 (θα + Δ) (θα + Δ + τ) hθ1 hθ1') (R.β_le _) hβm
      rw [hLUβ]
      refine lt_of_le_of_lt h3 ?_
      rw [mul_assoc, ← Real.exp_add]
      exact lt_of_le_of_lt (hexp (by nlinarith)) hampU
  have hcv3 : gnv3 Z.G i Z.T Z.L (l3aq C N) (DD) M1 Δ LU MU ΔW (κ : ℝ) y = PD.Wt (θα + Δ + τ) := by
    have h := layer_transfer_flat LU MU (l3aq C N) hFU ord ((κ : ℝ) * PD.s) χ hκU PD.Wt (θα + Δ)
      (θα + Δ + τ) (by linarith) (fun ϑ hϑ => hvU ϑ (hsub (by linarith) hθ1'.2 ϑ hϑ)) hU
    unfold gnv3 gNLArgs
    rw [hcv1, htrim, hord', PD.phat, hchi, PD.ΘL, MU.kernel_transfer, h]
    ring
  -- the middle mixed passage
  have hM : argsFrom (DD) ord ((κ : ℝ) * PD.s) χ (θα + Δ + τ) (PD.Wt (θα + Δ + τ)) (θβ - Δ - τ) ∈
      M.domain := by
    refine l3_args_admit Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax M
      ord χ (θα + Δ + τ) (PD.Wt (θα + Δ + τ)) (θβ - Δ - τ) (by linarith) PD.s hs PD.s_le
      (lt_of_le_of_lt PD.s_le hmaxM) ?_ ?_ hηM
    · intro i'
      set jj := partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) (.inl i')
      have hmem := partitionEquiv_inl (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) i'
      have h0 := PD.ybound θα hαI jj
      simp only [logTrajProfiles] at h0
      have hrate := left_rate_trim R βmin hβmin PD.s ΔW hs PD.s_le hΔW.le jj hmem
      have hneg : ((l3aq C N jj : ℝ) + (N.profiles.statePower jj : ℝ) * ((κ : ℝ) * PD.s)) ≤ 0 := by
        by_cases hjs : jj ∈ Z.S0
        · have h1 := (R.left_slow_rate jj hmem hjs PD.s).1
          have h2 := abs_nonneg ((N.profiles.statePower jj : ℚ) : ℝ)
          nlinarith
        · have h1 := R.left_fast_rate jj hmem hjs PD.s hs.le PD.s_le
          linarith
      have hrate' : ((l3aq C N jj : ℝ) + (N.profiles.statePower jj : ℝ) * ((κ : ℝ) * PD.s)) *
          (Δ + τ) ≤ -(min βmin (R.am / 2 / R.slope) * ΔW) := by
        have := mul_le_mul_of_nonpos_left (show τ ≤ Δ + τ by linarith) hneg
        linarith
      have h1 := left_amp_rate _ _ _ θα (Δ + τ) (PD.Wt θα) (PD.Wt (θα + (Δ + τ))) ((κ : ℝ) * PD.s)
        (2 * Z.Zb R.slope R.am) Z.y0 R.βmax _ M.amp h0
        (PD.disp2 θα (θα + (Δ + τ)) hαI (by rw [← add_assoc]; exact hθ1')) hrate' (R.β_le _) hy0
        (by linarith)
        (lt_of_le_of_lt (hexp (by nlinarith)) hampM)
      rwa [show θα + (Δ + τ) = θα + Δ + τ by ring] at h1
    · intro i'
      set jj := partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) (.inr i')
      have hmem := partitionEquiv_inr (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) i'
      have h0 := PD.ybound θβ hβI jj
      simp only [logTrajProfiles] at h0
      have hrate := right_rate_trim R βmin hβmin PD.s ΔW hs PD.s_le hΔW.le jj hmem
      have hpos : 0 ≤ ((l3aq C N jj : ℝ) + (N.profiles.statePower jj : ℝ) * ((κ : ℝ) * PD.s)) := by
        by_cases hjs : jj ∈ Z.S0
        · rw [(R.right_slow_rate jj hmem hjs PD.s).1]
          positivity
        · have h1 := R.right_fast_rate jj hmem hjs PD.s hs.le PD.s_le
          linarith
      have hrate' : min βmin (R.am / 2 / R.slope) * ΔW ≤
          ((l3aq C N jj : ℝ) + (N.profiles.statePower jj : ℝ) * ((κ : ℝ) * PD.s)) * (Δ + τ) := by
        have := mul_le_mul_of_nonneg_left (show τ ≤ Δ + τ by linarith) hpos
        linarith
      have h2 := right_amp_rate _ _ _ θβ (Δ + τ) (PD.Wt (θβ - (Δ + τ))) (PD.Wt θβ) ((κ : ℝ) * PD.s)
        (2 * Z.Zb R.slope R.am) Z.y0 R.βmax _ h0
        (PD.disp2 θβ (θβ - (Δ + τ)) hβI (by rw [show θβ - (Δ + τ) = θβ - Δ - τ by ring]; exact hθ2'))
        hrate' (R.β_le _) hy0 (by linarith)
      rw [show θβ - (Δ + τ) = θβ - Δ - τ by ring] at h2
      have h3 := drift_amp_le _ _ _ (θβ - Δ - τ) (PD.Wt (θα + Δ + τ)) (PD.Wt (θβ - Δ - τ))
        ((κ : ℝ) * PD.s * ((θβ - Δ - τ) - (θα + Δ + τ))) _ (2 * Z.Zb R.slope R.am) R.βmax h2
        (PD.disp2 (θα + Δ + τ) (θβ - Δ - τ) hθ1' hθ2') (R.β_le _) hβm
      refine lt_of_le_of_lt h3 ?_
      rw [mul_assoc, ← Real.exp_add]
      exact lt_of_le_of_lt (hexp (by nlinarith)) hampM
  have hcv4 : gnv4 Z.G i j Z.T Z.L (l3aq C N) (DD) M1 Δ LU MU M ΔW (κ : ℝ) y =
      PD.Wt (θβ - Δ - τ) := by
    have h := argsFrom_transfer (DD) M ord ((κ : ℝ) * PD.s) hκ hκ' χ PD.Wt (θα + Δ + τ)
      (θβ - Δ - τ) (by linarith) (fun ϑ hϑ => hv ϑ (hsub hθ1'.1 hθ2'.2 ϑ hϑ)) hnorm hM
    unfold gnv4 gNMArgs
    rw [hcv3, htrim, hord', PD.phat, hchi, PD.ΘL, PD.ΘR, M.kernel_transfer, h]
    ring
  have hcv2 : gov2 Z.G i j Z.T Z.L (l3aq C N) (DD) M2 Δ y = PD.Wt (θβ - Δ) := by
    unfold gov2
    rw [hord', PD.phat, hchi, PD.ΘR, PD.ΥR]
    exact bwdPass_exact (DD) M2 Δ hΔ ord _ hκ hκ' χ hnorm PD.Wt θβ
      (fun ϑ hϑ => hv ϑ (hsub (by linarith) le_rfl ϑ hϑ)) hbwd
  refine ⟨⟨⟨⟨hslopeB, ?_, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩
  · show gOFwd Z.G i Z.T Z.L (l3aq C N) (DD) Δ y ∈ M1.domain
    unfold gOFwd
    rw [hord', PD.phat, hchi, PD.ΘL, PD.ΥL]
    exact hfwd
  · show gOBwd Z.G i j Z.T Z.L (l3aq C N) (DD) Δ y ∈ M2.domain
    unfold gOBwd
    rw [hord', PD.phat, hchi, PD.ΘR, PD.ΥR]
    exact hbwd
  · show gNLArgs Z.G i Z.T Z.L (l3aq C N) (DD) M1 Δ LU ΔW (κ : ℝ) y ∈ MU.domain
    unfold gNLArgs
    rw [hcv1, htrim, hord', PD.phat, hchi, PD.ΘL]
    exact hU
  · show gNMArgs Z.G i j Z.T Z.L (l3aq C N) (DD) M1 Δ LU MU ΔW (κ : ℝ) y ∈ M.domain
    unfold gNMArgs
    rw [hcv3, htrim, hord', PD.phat, hchi, PD.ΘL, PD.ΘR]
    exact hM
  · -- the last one-rate stretch
    show gNMain Z.G i j Z.T Z.L (l3aq C N) (DD) M1 Δ LU MU M LO ΔW (κ : ℝ) y ∈ MO.domain
    unfold gNMain
    rw [hcv4, htrim, hord', PD.phat, hchi, PD.ΘR]
    have hDa : (0 : ℝ) < LO.Da := by exact_mod_cast LO.Da_pos
    refine layerArgsFrom_mem LO MO (l3aq C N) ord _ χ (θβ - Δ - τ) (PD.Wt (θβ - Δ - τ)) (θβ - Δ)
      ?_ ?_ ?_ hηO
    · rw [show θβ - Δ - (θβ - Δ - τ) = τ by ring, lt_div_iff₀ hDa]; linarith
    · intro i'
      obtain ⟨hjs, hjneg⟩ := hτLO i'
      have hmem : LO.I.τ (.inl i') ∈ l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ := by
        rw [l3LeftSet_mem, ite_cond_eq_false _ _ (eq_false hjs)]; exact hjneg
      have hrate := R.left_fast_rate _ hmem hjs PD.s PD.s_pos.le PD.s_le
      have h0 := PD.ybound θα hαI (LO.I.τ (.inl i'))
      simp only [logTrajProfiles] at h0
      rw [hLOβ]
      have h1 := left_amp_after _ _ _ θα (θβ - Δ - τ - θα) (PD.Wt θα) (PD.Wt (θα + (θβ - Δ - τ - θα)))
        ((κ : ℝ) * PD.s) (2 * Z.Zb R.slope R.am) Z.y0 R.am R.βmax MO.amp h0
        (PD.disp2 θα _ hαI (by rw [show θα + (θβ - Δ - τ - θα) = θβ - Δ - τ by ring]; exact hθ2'))
        (by linarith) (R.β_le _) (by linarith) hy0 (by linarith)
        (lt_of_le_of_lt (hexp (by nlinarith)) hampO)
      rwa [show θα + (θβ - Δ - τ - θα) = θβ - Δ - τ by ring] at h1
    · intro i'
      obtain ⟨hjs, hjneg⟩ := hτRO i'
      have hmem : LO.I.τ (.inr (.inl i')) ∉ l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ := by
        rw [l3LeftSet_mem, ite_cond_eq_false _ _ (eq_false hjs)]; exact hjneg
      have hrate := R.right_fast_rate _ hmem hjs PD.s PD.s_pos.le PD.s_le
      have h0 := PD.ybound θβ hβI (LO.I.τ (.inr (.inl i')))
      simp only [logTrajProfiles] at h0
      have h2 := right_amp_before _ _ _ θβ Δ (PD.Wt (θβ - Δ)) (PD.Wt θβ)
        ((κ : ℝ) * PD.s) (2 * Z.Zb R.slope R.am) Z.y0 R.am R.βmax h0
        (PD.disp2 θβ (θβ - Δ) hβI hθ2) (by linarith) (R.β_le _) hΔ.le hy0 (by linarith)
      have h3 := drift_amp_le _ _ _ (θβ - Δ) (PD.Wt (θβ - Δ - τ)) (PD.Wt (θβ - Δ))
        ((κ : ℝ) * PD.s * ((θβ - Δ) - (θβ - Δ - τ)))
        (Z.y0 * Real.exp (-(R.am / 2) * Δ + R.βmax * (2 * Z.Zb R.slope R.am)))
        (2 * Z.Zb R.slope R.am) R.βmax h2 (PD.disp2 (θβ - Δ - τ) (θβ - Δ) hθ2' hθ2) (R.β_le _) hβm
      rw [hLOβ]
      refine lt_of_le_of_lt h3 ?_
      rw [mul_assoc, ← Real.exp_add]
      exact lt_of_le_of_lt (hexp (by ring_nf; linarith)) hampO
  · -- the check passage
    show gOCheck Z.G i j Z.T Z.L (l3aq C N) (DD) M2 Δ y ∈ M1.domain
    unfold gOCheck
    rw [hcv2, hord', PD.phat, hchi, PD.ΘR]
    exact l3_fwd_admit Z R o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax PD hRβ hy0 M1
      (θβ - Δ) θβ hθ2 hβI (by linarith) _ (PD.disp2 (θβ - Δ) θβ hθ2 hβI) hamp1 hmax1 hpc1 hordc1

#print axioms l3_n_base

end Hilbert16.TerminalAnnuli
