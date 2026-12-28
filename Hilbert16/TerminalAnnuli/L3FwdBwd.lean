import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3MixAdmit
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3PathData
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Admission of mixed passages of actual paths

On a clock subinterval of an increasing piece of an actual path, the
forward mixed passage from the left end and the backward mixed passage from
the right end are admitted by mixed rooms of the small-slope spec whose
amplitude exceeds the straightened profile bound times the displacement
exponential of the subinterval, with the ordinary parameter near the center.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The straightened path state. -/
def L3Path.Wt {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} {Z : L3CellData C N} {κ : ℚ}
    {R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ} {i j : Fin C.count}
    {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ} (PD : L3Path Z R i j V γ α β)
    (θ : ℝ) : ℝ :=
  Z.T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V)) (PD.W θ)

section

variable {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N) {κ : ℚ}
  (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
  (o0r : Space N.factor.ordinaryCount) (ho0r : ‖complexify o0r - Z.T.o0‖ ≤ Z.T.δ / 4) (pc : ℝ)
  (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη) (hρX0 : 0 < ρX)
  (hρη : ρη ≤ Z.T.δ / 4)
  (hρX : ρX * Real.exp (Z.T.βmax * Rz) ≤ min Z.T.r0 Z.T.rF) (hAmax : |pc| + ρη ≤ Amax)
  {i j : Fin C.count} {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ}
  (PD : L3Path Z R i j V γ α β)

include PD in
/-- Forward mixed passages of actual paths are admitted. -/
theorem l3_fwd_admit (hRβ : R.βmax = Z.T.βmax) (hy0 : 0 ≤ Z.y0)
    (M1 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
      hAmax).spec)
    (θ1 θ2 : ℝ) (h1 : θ1 ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α)
      ((C.sign : ℝ) * logClockAlong P V γ β))
    (h2 : θ2 ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β))
    (h12 : θ1 < θ2) (Zd : ℝ)
    (hz : |PD.Wt θ2 - PD.Wt θ1 - (κ : ℝ) * PD.s * (θ2 - θ1)| ≤ Zd)
    (hamp : Z.y0 * Real.exp (R.βmax * Zd) < M1.amp) (hmax : R.slope < M1.maxSlope)
    (hpc : |pc| + R.slope < M1.pSlack)
    (hordc : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M1.pSlack) :
    argsFrom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax)
      (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s) (annulusChiD N (A.parameter V))
      θ1 (PD.Wt θ1) θ2 ∈ M1.domain := by
  have hβm : 0 ≤ R.βmax := by rw [hRβ]; exact Z.T.βmax_nonneg
  have hZd : 0 ≤ Zd := le_trans (abs_nonneg _) hz
  have hexp1 : Z.y0 ≤ Z.y0 * Real.exp (R.βmax * Zd) := by
    have : 1 ≤ Real.exp (R.βmax * Zd) := Real.one_le_exp (mul_nonneg hβm hZd)
    nlinarith
  refine l3_args_admit Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax M1
    _ _ θ1 (PD.Wt θ1) θ2 h12 PD.s PD.s_pos PD.s_le (lt_of_le_of_lt PD.s_le hmax) ?_ ?_ ?_
  · intro i'
    have := PD.ybound θ1 h1
      (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) (.inl i'))
    simp only [logTrajProfiles] at this
    simp only [L3Path.Wt]
    linarith
  · intro i'
    have h1' := PD.ybound θ2 h2
      (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) (.inr i'))
    simp only [logTrajProfiles] at h1'
    have h2' := drift_amp_le _ _ _ θ2 (PD.Wt θ1) (PD.Wt θ2) ((κ : ℝ) * PD.s * (θ2 - θ1)) Z.y0
      Zd R.βmax h1' hz (R.β_le _) hβm
    linarith
  · have hpS : 0 < M1.pSlack := lt_of_le_of_lt (norm_nonneg _) hordc
    rw [pi_norm_lt_iff hpS]
    intro l
    refine Fin.lastCases ?_ (fun l' => ?_) l
    · simp only [Pi.sub_apply, Fin.snoc_last]
      have hκa := R.κ_abs
      calc ‖(κ : ℝ) * PD.s - pc‖ ≤ |(κ : ℝ) * PD.s| + |pc| := by
            rw [Real.norm_eq_abs]; exact abs_sub _ _
        _ = PD.s + |pc| := by rw [abs_mul, hκa, one_mul, abs_of_pos PD.s_pos]
        _ < M1.pSlack := by linarith [PD.s_le]
    · simp only [Pi.sub_apply, Fin.snoc_castSucc]
      have := norm_le_pi_norm (N.factor.ordinary (A.parameter V) - o0r) l'
      simp only [Pi.sub_apply] at this
      linarith

include PD in
/-- Backward mixed passages of actual paths are admitted. -/
theorem l3_bwd_admit (hRβ : R.βmax = Z.T.βmax) (hy0 : 0 ≤ Z.y0)
    (M2 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
      hAmax).reverse.spec)
    (θ1 θ2 : ℝ) (h1 : θ1 ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α)
      ((C.sign : ℝ) * logClockAlong P V γ β))
    (h2 : θ2 ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β))
    (h12 : θ1 < θ2) (Zd : ℝ)
    (hz : |PD.Wt θ1 - PD.Wt θ2 + (κ : ℝ) * PD.s * (θ2 - θ1)| ≤ Zd)
    (hamp : Z.y0 * Real.exp (R.βmax * Zd) < M2.amp) (hmax : R.slope < M2.maxSlope)
    (hpc : |pc| + R.slope < M2.pSlack)
    (hordc : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M2.pSlack) :
    argsFrom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
      hAmax).reverse (N.factor.ordinary (A.parameter V)) (-((κ : ℝ) * PD.s))
      (annulusChiD N (A.parameter V)) (-θ2) (PD.Wt θ2) (-θ1) ∈ M2.domain := by
  have hβm : 0 ≤ R.βmax := by rw [hRβ]; exact Z.T.βmax_nonneg
  have hZd : 0 ≤ Zd := le_trans (abs_nonneg _) hz
  have hexp1 : Z.y0 ≤ Z.y0 * Real.exp (R.βmax * Zd) := by
    have : 1 ≤ Real.exp (R.βmax * Zd) := Real.one_le_exp (mul_nonneg hβm hZd)
    nlinarith
  refine l3_args_admit_rev Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax
    M2 _ _ (-θ2) (PD.Wt θ2) (-θ1) (by linarith) PD.s PD.s_pos PD.s_le
    (lt_of_le_of_lt PD.s_le hmax) ?_ ?_ ?_
  · intro i'
    have := PD.ybound θ2 h2
      (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) (.inr i'))
    simp only [logTrajProfiles] at this
    have e : (-((l3aq C N (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ)
        (.inr i')) : ℚ) : ℝ)) * -θ2 = ((l3aq C N (partitionEquiv (l3LeftSet Z.S0 (l3aq C N)
        N.profiles.statePower κ) (.inr i')) : ℚ) : ℝ) * θ2 := by ring
    simp only [L3Path.Wt]
    rw [e]
    linarith
  · intro i'
    have h1' := PD.ybound θ1 h1
      (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) (.inl i'))
    simp only [logTrajProfiles] at h1'
    have h2' := drift_amp_le _ _ _ θ1 (PD.Wt θ2) (PD.Wt θ1)
      (-((κ : ℝ) * PD.s * (θ2 - θ1))) Z.y0 Zd R.βmax h1'
      (by rw [show PD.Wt θ1 - PD.Wt θ2 - -((κ : ℝ) * PD.s * (θ2 - θ1)) =
          PD.Wt θ1 - PD.Wt θ2 + (κ : ℝ) * PD.s * (θ2 - θ1) by ring]; exact hz)
      (R.β_le _) hβm
    have e : (-((l3aq C N (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ)
        (.inl i')) : ℚ) : ℝ)) * -θ1 +
        (N.profiles.statePower (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ)
          (.inl i')) : ℝ) * PD.Wt θ2 +
        (N.profiles.statePower (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ)
          (.inl i')) : ℝ) * (-((κ : ℝ) * PD.s) * (-θ1 - -θ2)) =
        ((l3aq C N (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ)
          (.inl i')) : ℚ) : ℝ) * θ1 +
        (N.profiles.statePower (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ)
          (.inl i')) : ℝ) * PD.Wt θ2 +
        (N.profiles.statePower (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ)
          (.inl i')) : ℝ) * (-((κ : ℝ) * PD.s * (θ2 - θ1))) := by ring
    rw [e]
    linarith
  · have hpS : 0 < M2.pSlack := lt_of_le_of_lt (norm_nonneg _) hordc
    rw [pi_norm_lt_iff hpS]
    intro l
    refine Fin.lastCases ?_ (fun l' => ?_) l
    · simp only [Pi.sub_apply, Fin.snoc_last, ampFlip]
      have hκa := R.κ_abs
      calc ‖-((κ : ℝ) * PD.s) - -pc‖ ≤ |(κ : ℝ) * PD.s| + |pc| := by
            rw [Real.norm_eq_abs, show -((κ : ℝ) * PD.s) - -pc = -((κ : ℝ) * PD.s - pc) by ring,
              abs_neg]
            exact abs_sub _ _
        _ = PD.s + |pc| := by rw [abs_mul, hκa, one_mul, abs_of_pos PD.s_pos]
        _ < M2.pSlack := by linarith [PD.s_le]
    · simp only [Pi.sub_apply, Fin.snoc_castSucc, ampFlip]
      have := norm_le_pi_norm (N.factor.ordinary (A.parameter V) - o0r) l'
      simp only [Pi.sub_apply] at this
      linarith

#print axioms l3_fwd_admit
#print axioms l3_bwd_admit

end

end Hilbert16.TerminalAnnuli
