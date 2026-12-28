import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.PowerAnnuli.OrdinaryBall
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.PowerAnnuli.UnitDefinable
import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Data of the near-root box of the power-swap annulus

For annulus data `DU = k T F(O, X)` (time power one, state power zero) with
`k > 0`, put `z = U/(kT)`. Then `z_{log T} = F(O, X) - z`, and on the
diagonal the profiles `X_j = χ_j T^{a_j} U^{β_j}` read
`X_j = Y_j z^{β_j}` with pure-time monomials `Y_j = χ_j k^{β_j} T^{a_j + β_j}`.
Profiles with `a_j + β_j = 0` are time-free and become ordinary arguments.
Near `z = 1` this is a box with zero time exponent, amplitude one and the
factor `G(ω', χ', Y, z) = F(ω'/s₀, (Y + χ') z^β, 0) - z`; the ordinary block
is rescaled by `s₀` so that one complex ball of the frame radius contains
every realized argument. This file records the raw data of that box.
Source: 10-terminal.tex:196-252, 404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- Points with positive amplitude and `|log(kT/U)| < ρ₀`. -/
def nearRootSet (N : AnnulusData P ε) (ρ₀ : ℝ) : Set (Space (a + 2)) :=
  {x | 0 < N.amplitude (fun j => x (Fin.castAdd 2 j)) ∧ |Real.log (swapRatio N x)| < ρ₀}

/-- The state scale `kT`. -/
def nearRootScale (N : AnnulusData P ε) : Space a → ℝ → ℝ := fun p τ => N.amplitude p * τ

/-- The time rate `a_j + β_j` of a profile on the diagonal. -/
def nrRate (N : AnnulusData P ε) (j : Fin N.profiles.count) : ℚ :=
  N.profiles.clockPower j + N.profiles.statePower j

/-- The diagonal coefficient `χ_j k^{β_j}`. -/
def nrCoef (N : AnnulusData P ε) (j : Fin N.profiles.count) (p : Space a) : ℝ :=
  N.profiles.coefficient j p * Real.rpow (N.amplitude p) (N.profiles.statePower j : ℝ)

/-- The pure-time profiles of the box; time-free ones are replaced by zero
profiles of rate one. -/
def nearRootProfiles (N : AnnulusData P ε) : ScalarProfiles a where
  count := N.profiles.count
  coefficient j p := if nrRate N j = 0 then 0 else nrCoef N j p
  clockPower j := if nrRate N j = 0 then 1 else nrRate N j
  statePower _ := 0
  nonconstant j := Or.inl (by split_ifs with h <;> simp_all)

/-- The size of the ordinary block of the box. -/
abbrev nrOrdCount (N : AnnulusData P ε) : ℕ := N.factor.ordinaryCount + N.profiles.count

/-- The ordinary block of the box: the rescaled ordinary arguments and the
time-free diagonal profiles. -/
def nearRootOrdinary (N : AnnulusData P ε) (s₀ : ℝ) (p : Space a) : Space (nrOrdCount N) :=
  Fin.append (s₀ • N.factor.ordinary p) (fun j => if nrRate N j = 0 then nrCoef N j p else 0)

/-- The annulus factor argument `(ω'/s₀, (Y + χ') z^β, 0)` of a box argument
`(ω', χ', Y, z)`. -/
def nearRootArg (N : AnnulusData P ε) (s₀ : ℝ)
    (w : ComplexSpace (nrOrdCount N + N.profiles.count + 1)) :
    ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) :=
  Fin.append (Fin.append ((s₀⁻¹ : ℂ) • fun i => argOrdC w (Fin.castAdd N.profiles.count i))
    (fun j => (argProfC w j + argOrdC w (Fin.natAdd N.factor.ordinaryCount j)) *
      w (Fin.last _) ^ (((N.profiles.statePower j : ℝ)) : ℂ)))
    (fun _ : Fin 1 => (0 : ℂ))

/-- The domain of the box factor. -/
def nearRootDomain (N : AnnulusData P ε) (s₀ : ℝ) :
    Set (ComplexSpace (nrOrdCount N + N.profiles.count + 1)) :=
  {w | w (Fin.last _) ∈ ball (1 : ℂ) (1 / 2) ∧ nearRootArg N s₀ w ∈ N.factor.field.domain}

/-- The box factor `G(w) = F(nearRootArg w) - z`. -/
def nearRootValue (N : AnnulusData P ε) (s₀ : ℝ)
    (w : ComplexSpace (nrOrdCount N + N.profiles.count + 1)) : ℂ :=
  N.factor.field.value (nearRootArg N s₀ w) - w (Fin.last _)

/-- The center of the box factor ball: rescaled ordinary center, zero
profiles, state one. -/
def nearRootCenter (N : AnnulusData P ε) (s₀ : ℝ) (c : ComplexSpace N.factor.ordinaryCount) :
    ComplexSpace (nrOrdCount N + N.profiles.count + 1) :=
  Fin.append (Fin.append (Fin.append ((s₀ : ℂ) • c) (0 : ComplexSpace N.profiles.count))
    (0 : ComplexSpace N.profiles.count)) (fun _ : Fin 1 => (1 : ℂ))

/-- A bound for the state exponents of a frame. -/
def nrExp (F : TerminalAnalyticFrame) : ℝ := ∑ q ∈ F.profilePowers, |(q.2 : ℝ)|

theorem nrExp_nonneg (F : TerminalAnalyticFrame) : 0 ≤ nrExp F :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_nrExp (F : TerminalAnalyticFrame) {q : ℚ × ℚ} (hq : q ∈ F.profilePowers) :
    |(q.2 : ℝ)| ≤ nrExp F :=
  Finset.single_le_sum (f := fun q : ℚ × ℚ => |(q.2 : ℝ)|) (fun _ _ => abs_nonneg _) hq

/-- The radius of the near-root box factor ball fixed by the frame. -/
def nrRoom (F : TerminalAnalyticFrame) : ℝ :=
  min (1 / 8) (F.room / (64 * (F.analyticBound + 1) * Real.exp (nrExp F)))

theorem nrRoom_pos (F : TerminalAnalyticFrame) : 0 < nrRoom F := by
  have := F.room_positive
  have := F.analyticBound_positive
  exact lt_min (by norm_num) (by positivity)

/-- The frame of the near-root boxes. -/
def nearRootFrame (F : TerminalAnalyticFrame) : TerminalAnalyticFrame where
  clockPowers := {0}
  statePowers := {0}
  profilePowers := insert (1, 0) (F.profilePowers.image fun q => (q.1 + q.2, 0))
  profileCountBound := F.profileCountBound
  argumentCountBound := F.argumentCountBound + F.profileCountBound
  analyticBound := F.analyticBound + 2
  analyticBound_positive := by linarith [F.analyticBound_positive]
  room := nrRoom F
  room_positive := nrRoom_pos F
  regularMargin := 1 / 2
  regularMargin_positive := by norm_num
  rateMargin := F.rateMargin
  rateMargin_positive := F.rateMargin_positive

end Hilbert16.PowerAnnuli
