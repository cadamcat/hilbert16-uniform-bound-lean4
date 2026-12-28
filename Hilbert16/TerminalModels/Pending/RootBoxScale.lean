import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.TerminalModels.BoxNormalizationBasic
import Hilbert16.TerminalModels.Pending.RootSlopeBounds
import Hilbert16.TerminalModels.Pending.SliceChoice
/-! # The state slope of a simple-root box at definably chosen points -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/- Proof sketch. Take `σ₀, σ₁` from `exists_definable_slice_pair Q`,
`xᵢ p = Fin.append p (σᵢ p)`, and
`κ p = (boxFactorAt N (x₁ p) - boxFactorAt N (x₀ p)) /
  ((Q.coordinate (x₁ p)).2 - (Q.coordinate (x₀ p)).2)`, `r p = 1 / |κ p|`.
For `x ∈ Q.region` both `xᵢ (p x)` are realized with parameters `p x`
(`Fin.append_left`), equal clocks and different states, so
`root_slope_bounds` gives `m / 2 ≤ |κ| ≤ 8B / F.room`, i.e.
`F.room / (8B) ≤ r ≤ 2 / m`. Definability: with
`S y = Q.scalar (p y) (Q.coordinate y)` (`actual_scalar_definable`) and the
common clock `τ = (Q.coordinate (x₀ (p x))).1 > 0`, `N.identity` at both points
gives `S (xᵢ) = a τ^λ boxFactorAt N xᵢ` with `a = N.amplitude (p x) > 0`, so
`a / r = a |κ| = |S (x₁) - S (x₀)| / (τ ^ λ * |z₁ - z₀|)` on the region. The
maps `x ↦ xᵢ (p x)` have definable coordinates on the region and map it into
itself (`GloballySubanalyticOn.comp`); then `globallySubanalyticOn_sub`,
`globallySubanalyticOn_abs`, `globallySubanalyticOn_rpow_rat`,
`globallySubanalyticOn_mul`, `globallySubanalyticOn_div`,
`globallySubanalyticOn_eqOn`. -/
/-- A simple-root box at a tolerance below `boxScaleTolerance` has a
parameter multiplier, the inverse state slope of its factor between two
definably chosen realized points of each parameter fiber, that lies in a range
fixed by the frame and makes the divided amplitude globally subanalytic.
Source: 09-subdivision.tex:50–67,365–401. -/
theorem exists_definable_root_scale {Q : ScalarIdentityPiece A} {η : ℝ}
    {F : TerminalAnalyticFrame} (N : TerminalBoxForm Q η) (hfactor : N.factor.FitsFrame F)
    (hη : η ≤ boxScaleTolerance F) (root : Space a → Space N.profiles.count → ℝ)
    (hroot : ∀ x ∈ Q.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (Q.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
      F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
      |(Q.coordinate x).2 - root p X| < η ∧
      N.factor.value p 0 (root p 0) = 0 ∧
      F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) :
    ∃ r : Space a → ℝ,
      (∀ x ∈ Q.region, F.room / (8 * F.analyticBound) ≤ r (fun i => x (Fin.castAdd 2 i)) ∧
        r (fun i => x (Fin.castAdd 2 i)) ≤ 2 / F.regularMargin) ∧
      GloballySubanalyticOn Q.region
        (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i)) / r (fun i => x (Fin.castAdd 2 i))) := by
  obtain ⟨σ₀, σ₁, hσ₀, hσ₁, hfiber⟩ := exists_definable_slice_pair Q
  let param : Space (a + 2) → Space a := fun x i => x (Fin.castAdd 2 i)
  let xOf (σ : Space a → Space 2) (p : Space a) : Space (a + 2) := Fin.append p (σ p)
  let sectionOf (σ : Space a → Space 2) (x : Space (a + 2)) : Space (a + 2) :=
    xOf σ (param x)
  let κ : Space a → ℝ := fun p =>
    (boxFactorAt N (xOf σ₁ p) - boxFactorAt N (xOf σ₀ p)) /
      ((Q.coordinate (xOf σ₁ p)).2 - (Q.coordinate (xOf σ₀ p)).2)
  let r : Space a → ℝ := fun p => 1 / |κ p|
  have hsec (σ : Space a → Space 2)
      (hσ : ∀ i, GloballySubanalyticOn univ (fun p => σ p i)) (j : Fin (a + 2)) :
      GloballySubanalyticOn Q.region (fun x => sectionOf σ x j) := by
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa only [sectionOf, xOf, param, Fin.append_left] using
        GloballySubanalyticOn.coordinate Q.region_definable (Fin.castAdd 2 i)
    · intro i
      have hpull : GloballySubanalyticOn Q.region (fun x => σ (param x) i) :=
        (hσ i).comp Q.region_definable param
          (fun k => by
            simpa only [param] using
              GloballySubanalyticOn.coordinate Q.region_definable (Fin.castAdd 2 k))
          (fun _ _ => trivial)
      simpa only [sectionOf, xOf, Fin.append_right] using hpull
  refine ⟨r, ?bounds, ?definable⟩
  · intro x hx
    let p : Space a := param x
    have hmem₀ : xOf σ₀ p ∈ Q.region := (hfiber x hx).1
    have hmem₁ : xOf σ₁ p ∈ Q.region := (hfiber x hx).2.1
    have hτeq : (Q.coordinate (xOf σ₀ p)).1 = (Q.coordinate (xOf σ₁ p)).1 :=
      (hfiber x hx).2.2.1
    have hzne : (Q.coordinate (xOf σ₀ p)).2 ≠ (Q.coordinate (xOf σ₁ p)).2 :=
      (hfiber x hx).2.2.2
    have hp : (fun i => (xOf σ₀ p) (Fin.castAdd 2 i)) =
        (fun i => (xOf σ₁ p) (Fin.castAdd 2 i)) := by
      ext i
      simp only [xOf, Fin.append_left]
    have hslope := root_slope_bounds N hfactor hη root hroot hmem₀ hmem₁ hp hτeq hzne
    have hκpos : 0 < |κ p| :=
      lt_of_lt_of_le (div_pos F.regularMargin_positive two_pos) hslope.1
    have hhalfpos : 0 < F.regularMargin / 2 := div_pos F.regularMargin_positive two_pos
    constructor
    · simpa only [r, one_div_div] using one_div_le_one_div_of_le hκpos hslope.2
    · simpa only [r, one_div_div] using one_div_le_one_div_of_le hhalfpos hslope.1
  · let scalarAt : Space (a + 2) → ℝ := fun y => Q.scalar (param y) (Q.coordinate y)
    have hscalar : GloballySubanalyticOn Q.region scalarAt := by
      simpa only [scalarAt, param] using
        ScalarIdentityPiece.actual_scalar_definable Q
    have hId (y : Space (a + 2)) (hy : y ∈ Q.region) :
        scalarAt y = N.amplitude (param y) *
          Real.rpow (Q.coordinate y).1 (N.clockPower : ℝ) * boxFactorAt N y := by
      simpa [scalarAt, param, boxFactorAt, Prod.mk.eta] using N.identity y hy
    have hS₀ : GloballySubanalyticOn Q.region (fun x => scalarAt (sectionOf σ₀ x)) :=
      hscalar.comp Q.region_definable (sectionOf σ₀) (hsec σ₀ hσ₀)
        (fun x hx => (hfiber x hx).1)
    have hS₁ : GloballySubanalyticOn Q.region (fun x => scalarAt (sectionOf σ₁ x)) :=
      hscalar.comp Q.region_definable (sectionOf σ₁) (hsec σ₁ hσ₁)
        (fun x hx => (hfiber x hx).2.1)
    have hscalarDiff : GloballySubanalyticOn Q.region
        (fun x => scalarAt (sectionOf σ₁ x) - scalarAt (sectionOf σ₀ x)) := by
      simpa only [one_mul] using globallySubanalyticOn_signed_sub hS₁ hS₀ (1 : ℝ)
    have hnum := globallySubanalyticOn_abs hscalarDiff
    have hclock : GloballySubanalyticOn Q.region (fun y => (Q.coordinate y).1) := by
      simpa using Q.coordinate_definable 0
    have hstate : GloballySubanalyticOn Q.region (fun y => (Q.coordinate y).2) := by
      simpa using Q.coordinate_definable 1
    have hτ : GloballySubanalyticOn Q.region
        (fun x => (Q.coordinate (sectionOf σ₀ x)).1) :=
      hclock.comp Q.region_definable (sectionOf σ₀) (hsec σ₀ hσ₀)
        (fun x hx => (hfiber x hx).1)
    have hz₀ : GloballySubanalyticOn Q.region
        (fun x => (Q.coordinate (sectionOf σ₀ x)).2) :=
      hstate.comp Q.region_definable (sectionOf σ₀) (hsec σ₀ hσ₀)
        (fun x hx => (hfiber x hx).1)
    have hz₁ : GloballySubanalyticOn Q.region
        (fun x => (Q.coordinate (sectionOf σ₁ x)).2) :=
      hstate.comp Q.region_definable (sectionOf σ₁) (hsec σ₁ hσ₁)
        (fun x hx => (hfiber x hx).2.1)
    have hstateDiff : GloballySubanalyticOn Q.region
        (fun x => (Q.coordinate (sectionOf σ₁ x)).2 -
          (Q.coordinate (sectionOf σ₀ x)).2) := by
      simpa only [one_mul] using globallySubanalyticOn_signed_sub hz₁ hz₀ (1 : ℝ)
    have hstateAbs := globallySubanalyticOn_abs hstateDiff
    have hτpow := globallySubanalyticOn_rpow_rat hτ
      (fun x hx => (Q.positive_clock (sectionOf σ₀ x) ((hfiber x hx).1)).le) N.clockPower
    have hden := globallySubanalyticOn_mul hτpow hstateAbs
    have hquot := globallySubanalyticOn_div hnum hden
    apply globallySubanalyticOn_eqOn hquot
    intro x hx
    let p : Space a := param x
    have hmem₀ : sectionOf σ₀ x ∈ Q.region := (hfiber x hx).1
    have hmem₁ : sectionOf σ₁ x ∈ Q.region := (hfiber x hx).2.1
    have hp₀ : param (sectionOf σ₀ x) = p := by
      ext i
      simp only [sectionOf, xOf, param, p, Fin.append_left]
    have hp₁ : param (sectionOf σ₁ x) = p := by
      ext i
      simp only [sectionOf, xOf, param, p, Fin.append_left]
    have hτeq : (Q.coordinate (sectionOf σ₀ x)).1 =
        (Q.coordinate (sectionOf σ₁ x)).1 := (hfiber x hx).2.2.1
    have hS₀eq := hId (sectionOf σ₀ x) hmem₀
    have hS₁eq := hId (sectionOf σ₁ x) hmem₁
    rw [hp₀] at hS₀eq
    rw [hp₁, ← hτeq] at hS₁eq
    set amp : ℝ := N.amplitude p
    set pow : ℝ := Real.rpow (Q.coordinate (sectionOf σ₀ x)).1 (N.clockPower : ℝ)
    set f0 : ℝ := boxFactorAt N (sectionOf σ₀ x)
    set f1 : ℝ := boxFactorAt N (sectionOf σ₁ x)
    set dz : ℝ := (Q.coordinate (sectionOf σ₁ x)).2 - (Q.coordinate (sectionOf σ₀ x)).2
    have hamp_pos : 0 < amp := by
      dsimp only [amp]
      rw [← hp₀]
      exact N.amplitude_positive (sectionOf σ₀ x) hmem₀
    have hpow_pos : 0 < pow := Real.rpow_pos_of_pos (Q.positive_clock _ hmem₀) _
    have hdiff : scalarAt (sectionOf σ₁ x) - scalarAt (sectionOf σ₀ x) =
        amp * pow * (f1 - f0) := by
      rw [hS₀eq, hS₁eq]
      exact (mul_sub (amp * pow) f1 f0).symm
    have habs : |scalarAt (sectionOf σ₁ x) - scalarAt (sectionOf σ₀ x)| =
        amp * pow * |f1 - f0| := by
      rw [hdiff, abs_mul, abs_mul, abs_of_pos hamp_pos, abs_of_pos hpow_pos]
    have htarget : N.amplitude p / r p =
        |scalarAt (sectionOf σ₁ x) - scalarAt (sectionOf σ₀ x)| / (pow * |dz|) := by
      have hκabs : |κ p| = |f1 - f0| / |dz| := by
        simp only [κ, sectionOf, xOf, p, f0, f1, dz, abs_div]
      calc N.amplitude p / r p
          = amp * |κ p| := by
              simp only [r, amp, div_div_eq_mul_div, div_one]
        _ = amp * (|f1 - f0| / |dz|) := by rw [hκabs]
        _ = (amp * |f1 - f0|) / |dz| := by rw [mul_div_assoc]
        _ = (pow * (amp * |f1 - f0|)) / (pow * |dz|) := by
              rw [← mul_div_mul_left _ _ hpow_pos.ne']
        _ = (amp * pow * |f1 - f0|) / (pow * |dz|) := by
              rw [mul_left_comm pow amp |f1 - f0|, mul_assoc]
        _ = |scalarAt (sectionOf σ₁ x) - scalarAt (sectionOf σ₀ x)| / (pow * |dz|) := by
              rw [habs]
    simpa only [param, p, scalarAt, pow, dz] using htarget.symm

end Hilbert16.TerminalModels
