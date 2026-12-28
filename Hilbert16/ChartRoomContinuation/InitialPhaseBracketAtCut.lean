import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialNormalizedContourRoot
import Hilbert16.ChartRoomContinuation.InitialPhaseLevelsAtCut
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The phase bracket at the prescribed cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- The two intermediate phase targets remain strictly ordered at the cut.
The strict margin follows from the quadratic rate bound.
Source: `02-flags.tex:288–295,581–634`. -/
theorem initialSetup_intermediate_levels_at_cut
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H) (j : Fin m) :
    Real.arccos (T.level j 1 T.S0) < Real.arccos (T.level j 2 T.S0) := by
  let f := P.referenceLog j T.S0
  let rate := P.rate j T.S0
  have rateContinuous := (rate_continuous P j).continuousAt (x := T.S0)
  have fContinuous := (refLog_continuous P j).continuousAt (x := T.S0)
  have rateFloor : 50 ≤ rate := initialContinuousAt_le_at_right_endpoint (S := T.S0)
    (f := fun _ => 50) (g := P.rate j) continuousAt_const rateContinuous
    (fun _ late => T.rate_ge_50 late j)
  have ratePositive : 0 < rate := by linarith only [rateFloor]
  have fFloor : 100 ≤ f := initialContinuousAt_le_at_right_endpoint (S := T.S0)
    (f := fun _ => 100) (g := P.referenceLog j) continuousAt_const fContinuous
    (fun _ late => (T.reg late).f_ge j)
  have fOne : 1 ≤ f := by linarith only [fFloor]
  have fPositive : 0 < f := zero_lt_one.trans_le fOne
  have epsPositive := T.ε_pos j
  have squareBound : rate ≤ T.ε j * f ^ 2 / 2000 :=
    initialContinuousAt_le_at_right_endpoint (S := T.S0) (f := P.rate j)
      (g := fun u => T.ε j * P.referenceLog j u ^ 2 / 2000) rateContinuous
      ((continuousAt_const.mul (fContinuous.pow 2)).div_const _)
      (fun _ late => T.rate_le_sq late j)
  have cubic : f ^ 2 ≤ f ^ 3 := pow_le_pow_right₀ fOne (by decide)
  have powLower : f ^ 3 ≤ f ^ (T.K + 1) := by
    have exponent : (3 : ℝ) ≤ T.K + 1 := by linarith [T.hK2]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le fOne (by simpa using exponent)
  have powPositive : 0 < f ^ (T.K + 1) := Real.rpow_pos_of_pos fPositive _
  have levelOne : T.level j 1 T.S0 = T.ε j / (2 * rate) := rfl
  have levelTwo : T.level j 2 T.S0 = 1 / (32 * f ^ (T.K + 1)) := rfl
  have order : T.level j 2 T.S0 < T.level j 1 T.S0 := by
    rw [levelOne, levelTwo, div_lt_div_iff₀ (by positivity) (by positivity)]
    have bound := mul_le_mul_of_nonneg_left (cubic.trans powLower) epsPositive.le
    nlinarith only [squareBound, bound, mul_pos epsPositive powPositive]
  have maxLevel : T.level j 1 T.S0 ≤ 1 / 100 := by
    rw [levelOne, div_le_div_iff₀ (by positivity) (by norm_num)]
    have small : 2000 * T.ε j ≤ rate := initialContinuousAt_le_at_right_endpoint (S := T.S0)
      (f := fun _ => 2000 * T.ε j) (g := P.rate j) continuousAt_const rateContinuous
      (fun _ late => T.join_le_rate late j j)
    linarith only [small, ratePositive]
  apply Real.arccos_lt_arccos
  · rw [levelTwo]
    exact (by norm_num : (-1 : ℝ) ≤ 0).trans (by positivity)
  · exact order
  · exact maxLevel.trans (by norm_num)

/-- A cut point in the closed height range lies in the slit plane of the
band logarithm. The uniform forward real-part margin extends to the cut.
Source: `02-flags.tex:338–364,581–634`. -/
theorem initialSetup_cut_slit
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) (cutRate : 0 < P.rate j T.S0)
    (cutDomain : ∀ t ∈ Icc (0 : ℝ) (2 / P.rate j T.S0), atHeight sign T.S0 t ∈ (D sign j).domain)
    {t : ℝ} (height : t ∈ Icc (0 : ℝ) (2 / P.rate j T.S0)) :
    lg (D sign j) sign j T.S0 t ∈ Complex.slitPlane := by
  let a := t * P.rate j T.S0
  have aNonnegative : 0 ≤ a := mul_nonneg height.1 cutRate.le
  have aBound : a ≤ 2 := (le_div_iff₀ cutRate).mp height.2
  let v (u : ℝ) := a / P.rate j u
  have atCut : v T.S0 = t := mul_div_cancel_right₀ t cutRate.ne'
  have contV : ContinuousAt v T.S0 :=
    continuousAt_const.div (rate_continuous P j).continuousAt cutRate.ne'
  have hDom : atHeight sign T.S0 (v T.S0) ∈ (D sign j).domain := by
    rw [atCut]
    exact cutDomain t height
  have continuousLog : ContinuousAt (fun u => rl (D sign j) sign j u (v u)) T.S0 := by
    exact Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp' (f := fun u : ℝ => (u, v u)) (x := T.S0)
        (lg_continuousAt₂ (D sign j) sign j hDom) (continuous_id.continuousAt.prodMk contV))
  have bound : 99 ≤ rl (D sign j) sign j T.S0 (v T.S0) :=
    initialContinuousAt_le_at_right_endpoint (S := T.S0) (f := fun _ => 99)
      (g := fun u => rl (D sign j) sign j u (v u)) continuousAt_const continuousLog (fun u late => by
      have positive := (T.reg late).rate_pos' j
      apply rl_ge (T.reg late) T.hw sign j
      rw [abs_of_nonneg (div_nonneg aNonnegative positive.le)]
      exact div_le_div_of_nonneg_right aBound positive.le)
  rw [atCut] at bound
  rw [Complex.mem_slitPlane_iff]
  exact Or.inl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 99) bound)

/-- Continuous extensions of adjacent intermediate phase contours have
strictly ordered endpoints. Their phase values are already distinct there.
Source: `02-flags.tex:288–295,581–634`. -/
theorem initialSetup_cut_contours_ordered
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {lo hi : ℝ → ℝ} (loContinuous : Continuous lo)
    (hiContinuous : Continuous hi)
    (loEq : ∀ u, T.S0 < u → lo u = T.lroot sign j 1 u)
    (hiEq : ∀ u, T.S0 < u → hi u = T.lroot sign j 2 u)
    (loTarget : th (D sign j) sign j T.S0 (lo T.S0) = Real.arccos (T.level j 1 T.S0))
    (hiTarget : th (D sign j) sign j T.S0 (hi T.S0) = Real.arccos (T.level j 2 T.S0)) :
    lo T.S0 < hi T.S0 := by
  have weak : lo T.S0 ≤ hi T.S0 := initialContinuousAt_le_at_right_endpoint (S := T.S0)
    loContinuous.continuousAt hiContinuous.continuousAt (fun u late => by
      rw [loEq u late, hiEq u late]
      exact (T.lroot_lt sign j (show (1 : Fin 4) < 2 by decide) late).le)
  apply lt_of_le_of_ne weak
  intro eq
  have strict := initialSetup_intermediate_levels_at_cut T j
  rw [← loTarget, ← hiTarget, eq] at strict
  exact (lt_irrefl _ strict)

#print axioms initialSetup_intermediate_levels_at_cut
#print axioms initialSetup_cut_slit
#print axioms initialSetup_cut_contours_ordered

end Hilbert16.FramePolynomial.ChartRoomAssembly
