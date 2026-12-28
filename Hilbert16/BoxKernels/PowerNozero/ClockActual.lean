import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.Bounds
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.PowerNozero.ClockCover
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.ClockPath
import Hilbert16.BoxKernels.PowerNozero.ClockSet
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Actual power-clock passage arguments

The packed arguments of the power-clock passage between two times of an
actual path of a nozero box, with clock ratio in a fixed range, lie in the
compact argument set; the reversed passage is the passage between the same
times in the other order.
Source: 10-terminal.tex:143-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (N : TerminalBoxForm P ε)

/-- The ordinary-and-profile block of a factor argument keeps the room. -/
theorem factor_args_head_lt {k r : ℕ} {c : ComplexSpace (k + r + 1)} {R : ℝ} {A' : Space k}
    {X : Space r} {z : ℝ}
    (h : complexify (Fin.append (Fin.append A' X) (fun _ : Fin 1 => z)) ∈ ball c R) :
    ‖complexify (Fin.append A' X) - (fun i => c (Fin.castAdd 1 i))‖ < R ∧
    ‖((z : ℝ) : ℂ) - c (Fin.last _)‖ < R := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) (mem_ball_iff_norm.mp h)
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hR] at h
  refine ⟨(pi_norm_lt_iff hR).mpr fun i => ?_, ?_⟩
  · have := h (Fin.castAdd 1 i)
    simpa [complexify, Fin.append_left] using this
  · have := h (Fin.last _)
    have e : (Fin.last (k + r)) = Fin.natAdd (k + r) (0 : Fin 1) := rfl
    rw [e] at this ⊢
    simpa [complexify, Fin.append_right] using this

/-- The power-clock ratio between two times is an exponential of the clock
logarithm change. -/
theorem powerClock_ratio (V : PolynomialVectorField) (γ : ℝ → Plane) (t₁ t₂ : ℝ)
    (hB : 0 < N.amplitude (A.parameter V)) (h₁ : 0 < (chartAlong P V γ t₁).1)
    (h₂ : 0 < (chartAlong P V γ t₂).1) :
    powerClockAlong N V γ t₂ / powerClockAlong N V γ t₁ =
      Real.exp ((N.clockPower : ℝ) * (Real.log (chartAlong P V γ t₂).1 -
        Real.log (chartAlong P V γ t₁).1)) := by
  unfold powerClockAlong
  rw [Real.rpow_eq_pow, Real.rpow_eq_pow, Real.rpow_def_of_pos h₁, Real.rpow_def_of_pos h₂,
    mul_sub, Real.exp_sub]
  have : Real.exp (Real.log (chartAlong P V γ t₁).1 * (N.clockPower : ℝ)) ≠ 0 :=
    (Real.exp_pos _).ne'
  have hB0 : N.amplitude (A.parameter V) ≠ 0 := hB.ne'
  field_simp

variable (hlam : N.clockPower ≠ 0)
  (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
  (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
  (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)

include hlam hV hγ hreg in
/-- Actual passage arguments with a bounded increment of the power clock lie
in the compact argument set. -/
theorem actual_mem_clockSet_inc (inc0 : ℝ)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂) (Λ : ℝ)
    (hinc : |powerClockAlong N V γ t₂ - powerClockAlong N V γ t₁| ≤ inc0)
    (hΛ : |(N.clockPower : ℝ) * (Real.log (chartAlong P V γ t₂).1 -
      Real.log (chartAlong P V γ t₁).1)| ≤ Λ) :
    Fin.append (clockAt N V γ t₁ t₂) (fun _ : Fin 1 => (chartAlong P V γ t₁).2) ∈
      clockSet N inc0 Λ := by
  set p := A.parameter V with hp
  have hτpos : ∀ s ∈ Icc α β, 0 < (chartAlong P V γ s).1 := fun s hs =>
    P.positive_clock _ (hreg s hs)
  have hB : 0 < N.amplitude p := by
    have := N.amplitude_positive _ (hreg t₁ h₁)
    rwa [append_castAdd_param] at this
  have hroom : ∀ s ∈ Icc α β, complexify (N.factor.arguments p
      (N.profiles.value p (chartAlong P V γ s).1 1) (chartAlong P V γ s).2) ∈
        ball N.factor.center N.factor.radius := by
    intro s hs
    have h := N.room _ (hreg s hs)
    rw [append_castAdd_param] at h
    exact h
  refine ⟨?_, ?_, fun u hu => ?_, ?_⟩
  · simp only [blk1_append, clockAt, cpInc_clockPar]
    exact hinc
  · -- the ratio
    simp only [blk1_append, clockAt, cpRatio_clockPar]
    rw [powerClock_ratio N V γ t₁ t₂ hB (hτpos t₁ h₁) (hτpos t₂ h₂)]
    have h := abs_le.mp hΛ
    exact ⟨Real.exp_le_exp.mpr (by linarith [h.1]), Real.exp_le_exp.mpr h.2⟩
  · -- the profiles
    obtain ⟨s, hs, hX⟩ := clock_profiles_actual N hlam V hV γ α β hγ hreg h₁ h₂ hne u hu
    simp only [blk1_append, clockAt, cpRatio_clockPar, cpStart_clockPar, cpOrd_clockPar]
    have hμ : boxμ N = fun j => (N.profiles.clockPower j : ℝ) / N.clockPower := rfl
    rw [hμ, hX]
    exact (factor_args_head_lt (hroom s hs)).1.le
  · -- the start state
    simp only [blk2_append]
    exact (factor_args_head_lt (hroom t₁ h₁)).2.le

include hlam hV hγ hreg in
/-- On a nozero box the power clock moves by at most `2 ε |λ| / m` along a
passage. -/
theorem nozero_clock_increment {m : ℝ} (hm : 0 < m) (center : Space a → ℝ)
    (hcen : ∀ x ∈ P.region,
      |(P.coordinate x).2 - center (fun i => x (Fin.castAdd 2 i))| < ε ∧
      m ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) :
    |powerClockAlong N V γ t₂ - powerClockAlong N V γ t₁| ≤ 2 * ε * |(N.clockPower : ℝ)| / m := by
  set p := A.parameter V with hp
  have hcen' : ∀ s ∈ Icc α β, |(chartAlong P V γ s).2 - center p| < ε ∧
      m ≤ |N.factor.value p (N.profiles.value p (chartAlong P V γ s).1 1)
        (chartAlong P V γ s).2| := by
    intro s hs
    have h := hcen _ (hreg s hs)
    rw [append_castAdd_param] at h
    exact h
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) (hcen' t₁ h₁).1.le
  rcases eq_or_ne t₁ t₂ with heq | hne
  · rw [heq, sub_self, abs_zero]; positivity
  have hinc := clock_increment_le N hlam V hV γ α β hγ hreg (fun s hs => (hcen' s hs).2) h₁ h₂ hne
  have hz : |(chartAlong P V γ t₂).2 - (chartAlong P V γ t₁).2| < 2 * ε := by
    have a1 := (hcen' t₁ h₁).1
    have a2 := (hcen' t₂ h₂).1
    calc |(chartAlong P V γ t₂).2 - (chartAlong P V γ t₁).2|
        ≤ |(chartAlong P V γ t₂).2 - center p| + |center p - (chartAlong P V γ t₁).2| :=
          abs_sub_le _ _ _
      _ < ε + ε := by rw [abs_sub_comm (center p)]; exact add_lt_add a2 a1
      _ = 2 * ε := by ring
  rw [le_div_iff₀ hm]
  have hl := abs_nonneg (N.clockPower : ℝ)
  nlinarith

include hlam hV hγ hreg in
/-- Actual passage arguments lie in the compact argument set. -/
theorem actual_mem_clockSet {m : ℝ} (hm : 0 < m) (center : Space a → ℝ)
    (hcen : ∀ x ∈ P.region,
      |(P.coordinate x).2 - center (fun i => x (Fin.castAdd 2 i))| < ε ∧
      m ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂) (Λ : ℝ)
    (hΛ : |(N.clockPower : ℝ) * (Real.log (chartAlong P V γ t₂).1 -
      Real.log (chartAlong P V γ t₁).1)| ≤ Λ) :
    Fin.append (clockAt N V γ t₁ t₂) (fun _ : Fin 1 => (chartAlong P V γ t₁).2) ∈
      clockSet N (2 * ε * |(N.clockPower : ℝ)| / m) Λ :=
  actual_mem_clockSet_inc N hlam V hV γ α β hγ hreg _ h₁ h₂ hne Λ
    (nozero_clock_increment N hlam V hV γ α β hγ hreg hm center hcen h₁ h₂) hΛ

/-- The reversed power-clock passage between two times is the passage in the
other order. -/
theorem clockAt_rev (C : ClockFlowData N.profiles.count N.factor.ordinaryCount)
    (hCμ : C.μ = boxμ N) (hlam' : N.clockPower ≠ 0) {t₁ t₂ : ℝ}
    (hB : 0 < N.amplitude (A.parameter V)) (h₁ : 0 < (chartAlong P V γ t₁).1)
    (h₂ : 0 < (chartAlong P V γ t₂).1) :
    C.rev (clockAt N V γ t₁ t₂) = clockAt N V γ t₂ t₁ := by
  have hlam'' : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hlam'
  have hv₁ : 0 < powerClockAlong N V γ t₁ := mul_pos hB (Real.rpow_pos_of_pos h₁ _)
  have hv₂ : 0 < powerClockAlong N V γ t₂ := mul_pos hB (Real.rpow_pos_of_pos h₂ _)
  simp only [ClockFlowData.rev, clockAt, cpInc_clockPar, cpRatio_clockPar, cpStart_clockPar,
    cpOrd_clockPar]
  congr 1
  · ring
  · field_simp
  · funext j
    rw [hCμ]
    simp only [boxμ, ScalarProfiles.value, Real.rpow_eq_pow, Real.one_rpow, mul_one]
    unfold powerClockAlong
    simp only [Real.rpow_eq_pow]
    rw [mul_div_mul_left _ _ hB.ne', ← Real.div_rpow h₂.le h₁.le,
      ← Real.rpow_mul (div_pos h₂ h₁).le, mul_div_cancel₀ _ hlam'', Real.div_rpow h₂.le h₁.le]
    have : (chartAlong P V γ t₁).1 ^ (N.profiles.clockPower j : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos h₁ _).ne'
    field_simp

#print axioms actual_mem_clockSet
#print axioms clockAt_rev

end Hilbert16.BoxKernels
