import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.TerminalModels.BoxNormalizationBasic
import Hilbert16.TerminalModels.Pending.DefinableChoice
/-! # The size of a nozero box factor at a definably chosen realized point -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- On the piece, the factor is the real part of a bounded holomorphic value. -/
private theorem abs_boxFactorAt_le_fieldBound {Q : ScalarIdentityPiece A} {η : ℝ}
    (N : TerminalBoxForm Q η) {x : Space (a + 2)} (hx : x ∈ Q.region) :
    |boxFactorAt N x| ≤ N.factor.field.bound := by
  have hinner :
      complexify (N.factor.arguments (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (Q.coordinate x).1 1)
        (Q.coordinate x).2) ∈ ball N.factor.center (2 * N.factor.radius) :=
    ball_subset_ball (by linarith [N.factor.radius_positive]) (N.room x hx)
  have hdom := N.factor.larger_room hinner
  have hnorm := N.factor.field.bounded _ hdom
  rw [boxFactorAt, ScalarFactor.value, BoundedAnalyticField.realValue]
  exact (Complex.abs_re_le_norm _).trans hnorm

/- Proof sketch. `exists_definable_choice Q.region_definable` (with `n = a`,
`m = 2`) gives `σ : Space a → Space 2` with definable coordinates and
`Fin.append p (σ p) ∈ Q.region` whenever the fiber of `p` is nonempty. Put
`x₀ p = Fin.append p (σ p)`; for `x ∈ Q.region`, `x = Fin.append (p x) (rest)`
(`Fin.append_castAdd_natAdd`), so `x₀ (p x) ∈ Q.region` and its parameters are
`p x` (`Fin.append_left`). Let `r p = 1 / |boxFactorAt N (x₀ p)|`. Bounds:
`F.regularMargin ≤ |boxFactorAt N (x₀ p)|` by `hlower`, and
`|boxFactorAt N y| ≤ N.factor.field.bound ≤ F.analyticBound` for `y` in the
region (`realValue` is a real part, `N.room` puts the argument in the ball,
`N.factor.larger_room` in the domain, `field.bounded`). Definability: on the
region, `N.amplitude (p x) / r (p x) = |S (x₀ (p x))| / τ₀ ^ λ` with
`S y = Q.scalar (p y) (Q.coordinate y)` (`actual_scalar_definable`) and
`τ₀ = (Q.coordinate (x₀ (p x))).1 > 0` (`positive_clock`), by `N.identity` at
`x₀ (p x)` and `N.amplitude_positive`. The map `x ↦ x₀ (p x)` has definable
coordinates on the region (parameter coordinates and `σ` composed with them)
and maps the region into itself: `GloballySubanalyticOn.comp`, then
`globallySubanalyticOn_rpow_rat`, `globallySubanalyticOn_abs`,
`globallySubanalyticOn_div`, `globallySubanalyticOn_eqOn`. -/
/-- A nozero box has a parameter multiplier, the inverse size of its factor at
a definably chosen realized point of the parameter fiber, that lies in a range
fixed by the frame and makes the divided amplitude globally subanalytic.
Source: 09-subdivision.tex:50–67,365–401. -/
theorem exists_definable_nozero_scale {Q : ScalarIdentityPiece A} {η : ℝ}
    {F : TerminalAnalyticFrame} (N : TerminalBoxForm Q η) (hfactor : N.factor.FitsFrame F)
    (hlower : ∀ x ∈ Q.region, F.regularMargin ≤ |boxFactorAt N x|) :
    ∃ r : Space a → ℝ,
      (∀ x ∈ Q.region, 1 / F.analyticBound ≤ r (fun i => x (Fin.castAdd 2 i)) ∧
        r (fun i => x (Fin.castAdd 2 i)) ≤ 1 / F.regularMargin) ∧
      GloballySubanalyticOn Q.region
        (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i)) / r (fun i => x (Fin.castAdd 2 i))) := by
  obtain ⟨σ, hσdef, hσ⟩ :=
    exists_definable_choice (n := a) (m := 2) Q.region_definable
  let pOf : Space (a + 2) → Space a := fun x i => x (Fin.castAdd 2 i)
  let x₀ : Space a → Space (a + 2) := fun p => Fin.append p (σ p)
  let chosen : Space (a + 2) → Space (a + 2) := fun x => x₀ (pOf x)
  let r : Space a → ℝ := fun p => 1 / |boxFactorAt N (x₀ p)|
  have hchosen_mem : MapsTo chosen Q.region Q.region := by
    intro x hx
    have happ : Fin.append (pOf x) (fun j => x (Fin.natAdd a j)) = x :=
      Fin.append_castAdd_natAdd (m := a) (n := 2) (f := x)
    exact hσ (pOf x) (fun j => x (Fin.natAdd a j)) (by rwa [happ])
  have hchosen_coord (i : Fin (a + 2)) :
      GloballySubanalyticOn Q.region (fun x => chosen x i) := by
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · simpa only [chosen, x₀, pOf, Fin.append_left] using
        GloballySubanalyticOn.coordinate Q.region_definable (Fin.castAdd 2 j)
    · have hpull := GloballySubanalyticOn.comp (hσdef k) Q.region_definable pOf
        (fun j => GloballySubanalyticOn.coordinate Q.region_definable (Fin.castAdd 2 j))
        (fun _ _ => mem_univ _)
      simpa only [chosen, x₀, pOf, Fin.append_right] using hpull
  have hfieldBound : N.factor.field.bound ≤ F.analyticBound := by
    unfold ScalarFactor.FitsFrame at hfactor
    exact hfactor.2.1
  refine ⟨r, ?_, ?_⟩
  · intro x hx
    have hy : chosen x ∈ Q.region := hchosen_mem hx
    have hrdef : r (pOf x) = 1 / |boxFactorAt N (chosen x)| := rfl
    have hpos : 0 < |boxFactorAt N (chosen x)| :=
      lt_of_lt_of_le F.regularMargin_positive (hlower (chosen x) hy)
    have hup : |boxFactorAt N (chosen x)| ≤ F.analyticBound :=
      (abs_boxFactorAt_le_fieldBound N hy).trans hfieldBound
    refine ⟨?_, ?_⟩
    · rw [hrdef, one_div, one_div]
      exact (inv_le_inv₀ F.analyticBound_positive hpos).mpr hup
    · rw [hrdef, one_div, one_div]
      exact (inv_le_inv₀ hpos F.regularMargin_positive).mpr (hlower (chosen x) hy)
  · have hS := ScalarIdentityPiece.actual_scalar_definable Q
    have hSchosen :=
      GloballySubanalyticOn.comp hS Q.region_definable chosen hchosen_coord hchosen_mem
    have hclock : GloballySubanalyticOn Q.region (fun x => (Q.coordinate x).1) := by
      simpa using Q.coordinate_definable 0
    have hτ :=
      GloballySubanalyticOn.comp hclock Q.region_definable chosen hchosen_coord hchosen_mem
    have hτnonneg : ∀ x ∈ Q.region, 0 ≤ (Q.coordinate (chosen x)).1 :=
      fun x hx => (Q.positive_clock (chosen x) (hchosen_mem hx)).le
    have hpow := globallySubanalyticOn_rpow_rat hτ hτnonneg N.clockPower
    have hdiv := globallySubanalyticOn_div (globallySubanalyticOn_abs hSchosen) hpow
    refine globallySubanalyticOn_eqOn hdiv ?_
    intro x hx
    have hy : chosen x ∈ Q.region := hchosen_mem hx
    have hp : (fun j => chosen x (Fin.castAdd 2 j)) = pOf x := by
      funext j
      simp [chosen, x₀, pOf, Fin.append_left]
    have hid := N.identity (chosen x) hy
    dsimp only at hid
    simp_rw [hp] at hid
    have hf : boxFactorAt N (chosen x) =
        N.factor.value (pOf x)
          (N.profiles.value (pOf x) (Q.coordinate (chosen x)).1 1)
          (Q.coordinate (chosen x)).2 := by
      simp_rw [boxFactorAt, hp]
    rw [← hf] at hid
    have hposA : 0 < N.amplitude (pOf x) := by
      simpa [hp] using N.amplitude_positive (chosen x) hy
    have hτ0 : 0 < (Q.coordinate (chosen x)).1 := Q.positive_clock (chosen x) hy
    have hrpow : 0 < Real.rpow (Q.coordinate (chosen x)).1 (N.clockPower : ℝ) :=
      Real.rpow_pos_of_pos hτ0 _
    have habs : |Q.scalar (pOf x) (Q.coordinate (chosen x))| =
        N.amplitude (pOf x) *
          Real.rpow (Q.coordinate (chosen x)).1 (N.clockPower : ℝ) *
            |boxFactorAt N (chosen x)| := by
      rw [hid, abs_mul, abs_mul, abs_of_pos hposA, abs_of_pos hrpow]
    have hrearr : |Q.scalar (pOf x) (Q.coordinate (chosen x))| =
        N.amplitude (pOf x) * |boxFactorAt N (chosen x)| *
          Real.rpow (Q.coordinate (chosen x)).1 (N.clockPower : ℝ) := by
      rw [habs, mul_right_comm]
    have hrdef : r (pOf x) = 1 / |boxFactorAt N (chosen x)| := rfl
    change |Q.scalar (fun j => chosen x (Fin.castAdd 2 j)) (Q.coordinate (chosen x))| /
        Real.rpow (Q.coordinate (chosen x)).1 (N.clockPower : ℝ) =
      N.amplitude (pOf x) / r (pOf x)
    rw [hp]
    calc |Q.scalar (pOf x) (Q.coordinate (chosen x))| /
          Real.rpow (Q.coordinate (chosen x)).1 (N.clockPower : ℝ)
        = (N.amplitude (pOf x) * |boxFactorAt N (chosen x)| *
            Real.rpow (Q.coordinate (chosen x)).1 (N.clockPower : ℝ)) /
            Real.rpow (Q.coordinate (chosen x)).1 (N.clockPower : ℝ) := by
          rw [hrearr]
      _ = N.amplitude (pOf x) * |boxFactorAt N (chosen x)| :=
          mul_div_cancel_right₀ _ (ne_of_gt hrpow)
      _ = N.amplitude (pOf x) / (1 / |boxFactorAt N (chosen x)|) := by
          rw [div_eq_mul_inv, inv_div, div_one]
      _ = N.amplitude (pOf x) / r (pOf x) := by
          rw [← hrdef]

end Hilbert16.TerminalModels
