import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Constants of the residual drift

The frame fixes the smallest nonzero state power `bmin`, the total clock
power `amax`, the Lipschitz constant `L = 4 B / room` of the factor on its
room, the weight threshold `Cw = 8 amax / bmin + 1`, the tolerance
`η₀ = min (1/4) (room/4)` and the drift constant `Kz`. Along a curve the
realized profiles are `X_j = χ_j T^{a_j} u^{b_j}`.
Source: 10-terminal.tex:96-130,486-495.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)

/-- The minimum absolute value of nonzero state powers in the frame. -/
def frameBmin (F : TerminalAnalyticFrame) : ℝ :=
  let S := (F.profilePowers.filter (fun q => q.2 ≠ 0)).image (fun q => |q.2|)
  if h : S.Nonempty then ((S.min' h : ℚ) : ℝ) else 1

theorem frameBmin_pos (F : TerminalAnalyticFrame) : 0 < frameBmin F := by
  dsimp [frameBmin]
  split_ifs with h
  · have hmem := Finset.min'_mem _ h
    simp only [Finset.mem_image, Finset.mem_filter] at hmem
    obtain ⟨q, ⟨_, hq2⟩, heq⟩ := hmem
    rw [← heq]
    have hpos : (0 : ℚ) < |q.2| := abs_pos.mpr hq2
    exact Rat.cast_pos.mpr hpos
  · exact Real.zero_lt_one

/-- The sum of absolute values of clock powers in the frame. -/
def frameAmax (F : TerminalAnalyticFrame) : ℝ :=
  ∑ q ∈ F.profilePowers, |(q.1 : ℝ)|

theorem frameAmax_nonneg (F : TerminalAnalyticFrame) : 0 ≤ frameAmax F :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The Lipschitz constant of the factor on the room ball. -/
def frameL (F : TerminalAnalyticFrame) : ℝ :=
  4 * F.analyticBound / F.room

theorem frameL_pos (F : TerminalAnalyticFrame) : 0 < frameL F := by
  dsimp [frameL]
  exact div_pos (mul_pos (by norm_num) F.analyticBound_positive) F.room_positive

/-- The weight threshold ensuring fast profiles are dominated by state dynamics. -/
def frameCw (F : TerminalAnalyticFrame) : ℝ :=
  8 * frameAmax F / frameBmin F + 1

theorem frameCw_pos (F : TerminalAnalyticFrame) : 0 < frameCw F := by
  have hb := frameBmin_pos F
  have ha := frameAmax_nonneg F
  have hnonneg : 0 ≤ 8 * frameAmax F / frameBmin F := div_nonneg (by linarith) hb.le
  dsimp [frameCw]
  linarith

/-- The tolerance threshold ensuring factor near 1 and argument within room. -/
def frameEta0 (F : TerminalAnalyticFrame) : ℝ :=
  min (1 / 4) (F.room / 4)

theorem frameEta0_pos (F : TerminalAnalyticFrame) : 0 < frameEta0 F := by
  have := F.room_positive
  exact lt_min (by norm_num) (by positivity)

/-- The drift constant bounding the residual growth. -/
def frameKz (F : TerminalAnalyticFrame) : ℝ :=
  8 * frameL F * (F.profileCountBound + 1) / frameBmin F + 1

theorem frameKz_pos (F : TerminalAnalyticFrame) : 0 < frameKz F := by
  have hL := frameL_pos F
  have hb := frameBmin_pos F
  have hpos : 0 < 8 * frameL F * (F.profileCountBound + 1) / frameBmin F := by
    refine div_pos (mul_pos (mul_pos (by norm_num) hL) ?_) hb
    positivity
  dsimp [frameKz]
  linarith

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem abs_clockPower_le_frameAmax {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusData P ε) {F : TerminalAnalyticFrame} (hfit : N.FitsFrame F) (j : Fin N.profiles.count) :
    |(N.profiles.clockPower j : ℝ)| ≤ frameAmax F := by
  have hmem : (N.profiles.clockPower j, N.profiles.statePower j) ∈ F.profilePowers :=
    hfit.1.2 j
  dsimp [frameAmax]
  exact Finset.single_le_sum (f := fun q => |(q.1 : ℝ)|) (fun _ _ => abs_nonneg _) hmem

theorem frameBmin_le_abs_statePower {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusData P ε) {F : TerminalAnalyticFrame} (hfit : N.FitsFrame F) (j : Fin N.profiles.count)
    (hj : N.profiles.statePower j ≠ 0) :
    frameBmin F ≤ |(N.profiles.statePower j : ℝ)| := by
  have hmem : (N.profiles.clockPower j, N.profiles.statePower j) ∈ F.profilePowers :=
    hfit.1.2 j
  dsimp [frameBmin]
  split_ifs with h
  · have hSmem : |N.profiles.statePower j| ∈ (F.profilePowers.filter (fun q => q.2 ≠ 0)).image (fun q => |q.2|) := by
      simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨(N.profiles.clockPower j, N.profiles.statePower j), ⟨hmem, hj⟩, rfl⟩
    have hle := Finset.min'_le _ _ hSmem
    exact_mod_cast hle
  · exfalso
    apply h
    simp only [Finset.Nonempty, Finset.mem_image, Finset.mem_filter]
    exact ⟨|N.profiles.statePower j|, (N.profiles.clockPower j, N.profiles.statePower j), ⟨hmem, hj⟩, rfl⟩

/-- At the reference time `s₀`, the residual `zAt` vanishes if `wAt ≠ 0`. -/
theorem zAt_self {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
    {V : PolynomialVectorField} {curve : ℝ → Plane} (s₀ : ℝ) (hw : Rd.wAt V curve s₀ ≠ 0) :
    Rd.zAt V curve s₀ s₀ = 0 := by
  dsimp [AnnularResidual.zAt]
  rw [div_self hw, Real.log_one]
  ring

/-- The realized profiles `X(s)` along a curve. -/
def pathProf {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε) (V : PolynomialVectorField)
    (curve : ℝ → Plane) (s : ℝ) : Space N.profiles.count :=
  N.profiles.value (A.parameter V) (chartAlong P V curve s).1 (chartAlong P V curve s).2

/-- The sum of the moduli of the fast realized profiles (nonzero state power). -/
def fastMass {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε) (V : PolynomialVectorField)
    (curve : ℝ → Plane) (s : ℝ) : ℝ :=
  ∑ j, if N.profiles.statePower j ≠ 0 then |pathProf N V curve s j| else 0

end Hilbert16.PowerAnnuli
