import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalModels.AffineStatePieces
import Hilbert16.TerminalModels.RescaledRootFields
import Hilbert16.TerminalModels.RootShellBoxes
/-! # Shell boxes fit a fixed analytic frame

A shell box reuses the profiles, clock power and argument counts of its
parent box; its analytic bound and room come from the rescaled factor, and
its regular margin from the shell lower bound. One frame with those
constants fits every shell.
Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A shell box fits any frame that already fits the profile powers and
counts of the parent box, with room for the rescaled bound and the shell
margin. -/
theorem shellBox_fitsFrame {Q : ScalarIdentityPiece A} {θ : ℝ}
    (M : TerminalBoxForm Q θ)
    (R0 : ComplexSpace M.factor.ordinaryCount → ℂ)
    (c₀ : ComplexSpace M.factor.ordinaryCount)
    {r : ℝ} (hr : 0 < r)
    (hR0an : AnalyticOnNhd ℂ R0 (ball c₀ (2 * r)))
    (hR0room : ∀ β ∈ ball c₀ (2 * r), factorArgs β (0 : ComplexSpace M.profiles.count)
      (R0 β) ∈ ball M.factor.center (3 / 2 * M.factor.radius))
    (hR0zero : ∀ β ∈ ball c₀ (2 * r),
      M.factor.field.value (factorArgs β (0 : ComplexSpace M.profiles.count) (R0 β)) = 0)
    (hR0real : ∀ β : Space M.factor.ordinaryCount, complexify β ∈ ball c₀ (2 * r) →
      (R0 (complexify β)).im = 0)
    {σ W : ℝ} (hσ : 0 < σ) (w0 : ℝ) (hw0 : |w0| ≤ W)
    (hsmall : σ * (W + 2 * r) ≤ M.factor.radius / 8)
    (D : AffineStateDomain Q (shellCenter M.factor.ordinary R0))
    {η : ℝ} (hηr : η ≤ r)
    (hprof : ∀ x ∈ D.region, ∀ j,
      |M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1 j| < σ * η)
    (hbase : ∀ x ∈ D.region,
      complexify (M.factor.ordinary (fun i => x (Fin.castAdd 2 i))) ∈ ball c₀ r)
    (hslab : ∀ x ∈ D.region, |((Q.coordinate x).2 -
      shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))) / σ - w0| < η)
    {c' : ℝ} (hc' : 0 < c')
    (hlower : ∀ x ∈ (affineStatePiece Q (shellCenter M.factor.ordinary R0) hσ D).region,
      c' * σ ≤ |M.factor.value (fun i => x (Fin.castAdd 2 i))
        (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)
        (Q.coordinate x).2|)
    (F : TerminalAnalyticFrame)
    (hcount : M.factor.ordinaryCount + M.profiles.count + 1 ≤ F.argumentCountBound)
    (hbound : 8 * M.factor.field.bound / M.factor.radius * (W + 2 * r) ≤ F.analyticBound)
    (hroom : F.room ≤ r)
    (hmargin : F.regularMargin ≤ c')
    (hprofCount : M.profiles.count ≤ F.profileCountBound)
    (hprofPow : ∀ j, (M.profiles.clockPower j, M.profiles.statePower j) ∈
      F.profilePowers)
    (hclock : M.clockPower ∈ F.clockPowers) :
    (shellBox M R0 c₀ hr hR0an hR0room hR0zero hR0real hσ w0 hw0 hsmall
      D hηr hprof hbase hslab hc' hlower).FitsFrame F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show M.profiles.FitsFrame F
    exact ⟨hprofCount, hprofPow⟩
  · show (shellFactor M.factor.ordinary M.factor.field M.factor.center
      M.factor.radius_positive M.factor.larger_room R0 c₀ hr hR0an hR0room hR0zero
      hR0real hσ w0 hw0 hsmall).FitsFrame F
    exact ⟨hcount, hbound, hroom⟩
  · show M.clockPower ∈ F.clockPowers
    exact hclock
  · refine Or.inl ⟨fun _ => w0, fun x hx => ?_⟩
    constructor
    · show |((Q.coordinate x).2 -
        shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))) / σ -
        w0| < η
      exact hslab x hx
    · have hp : complexify (M.factor.ordinary (fun i => x (Fin.castAdd 2 i))) ∈
        ball c₀ (2 * r) :=
        ball_subset_ball (by linarith) (hbase x hx)
      have hval := shellFactor_value_at M R0 c₀ hr hR0an hR0room hR0zero hR0real
        hσ w0 hw0 hsmall _ hp (Q.coordinate x).1 (Q.coordinate x).2
      have hlow := hlower x hx
      have hle : c' ≤ |M.factor.value (fun i => x (Fin.castAdd 2 i))
          (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)
          (Q.coordinate x).2| / σ := (le_div_iff₀ hσ).mpr hlow
      refine hmargin.trans ?_
      show c' ≤ |(shellFactor M.factor.ordinary M.factor.field M.factor.center
        M.factor.radius_positive M.factor.larger_room R0 c₀ hr hR0an hR0room
        hR0zero hR0real hσ w0 hw0 hsmall).value
        (fun i => x (Fin.castAdd 2 i))
        ((scaledProfiles M.profiles σ).value (fun i => x (Fin.castAdd 2 i))
          (Q.coordinate x).1 1)
        (((Q.coordinate x).2 -
          shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))) / σ)|
      rw [scaledProfiles_value]
      rw [hval, abs_div, abs_of_pos hσ]
      exact hle

end Hilbert16.TerminalModels
