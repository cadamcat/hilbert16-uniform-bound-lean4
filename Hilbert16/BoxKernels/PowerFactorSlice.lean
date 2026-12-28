import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.PowerEqualEndAnchor
import Hilbert16.BoxKernels.PowerEqualEndCover
import Hilbert16.BoxKernels.PowerLetter
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
/-!
# Equal-end letters over the doubled factor ball

At one parameter point the factor is analytic on the profile-state pairs
whose full argument lies in the doubled factor ball. That open slice is the domain
of the equal-end anchor cover, so the letters no longer ask for a separate
analyticity hypothesis. A subarc at the same parameter point is covered
when its left chart pair lies in the supplied compact anchor and its
chart clocks are close.
Source: 09-subdivision.tex:69–76,233–254; 10-terminal.tex:180–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision Set Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Profile-state pairs whose factor argument lies in the doubled factor ball.
The doubled ball is the domain on which the factor field is defined
(`larger_room`); the spare `radius` of room around the `room` ball is what
the origin transverse program consumes. -/
def powerFactorSlice {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) :
    Set (Space N.profiles.count × ℝ) :=
  (fun Y : Space N.profiles.count × ℝ =>
    complexify (N.factor.arguments p Y.1 Y.2)) ⁻¹'
      ball N.factor.center (2 * N.factor.radius)

theorem powerFactorArgument_analytic {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (Y : Space N.profiles.count × ℝ) :
    AnalyticAt ℝ (fun W : Space N.profiles.count × ℝ =>
      N.factor.arguments p W.1 W.2) Y := by
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [ScalarFactor.arguments, Fin.append_left]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact analyticAt_const
    · simp only [Fin.append_right]
      exact ((ContinuousLinearMap.proj j : Space N.profiles.count →L[ℝ] ℝ).analyticAt
        Y.1).comp analyticAt_fst
  · simp only [ScalarFactor.arguments, Fin.append_right]
    exact analyticAt_snd

theorem isOpen_powerFactorSlice {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) :
    IsOpen (powerFactorSlice N p) := by
  have hcont : Continuous (fun Y : Space N.profiles.count × ℝ =>
      complexify (N.factor.arguments p Y.1 Y.2)) :=
    continuous_iff_continuousAt.mpr fun Y =>
      ((complexify_real_analytic _ _).comp
        (powerFactorArgument_analytic N p Y)).continuousAt
  simpa [powerFactorSlice] using isOpen_ball.preimage hcont

theorem powerFactorSlice_analytic {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) :
    AnalyticOnNhd ℝ (fun Y => N.factor.value p Y.1 Y.2) (powerFactorSlice N p) := by
  intro Y hY
  have hdom : complexify (N.factor.arguments p Y.1 Y.2) ∈ N.factor.field.domain :=
    N.factor.larger_room (by simpa [powerFactorSlice] using hY)
  have hreal : AnalyticAt ℝ
      (fun W => N.factor.field.realValue (N.factor.arguments p W.1 W.2)) Y :=
    AnalyticAt.comp (f := fun W : Space N.profiles.count × ℝ =>
        N.factor.arguments p W.1 W.2) (x := Y)
      (boundedField_realValue_analytic N.factor.field _ hdom)
      (powerFactorArgument_analytic N p Y)
  simpa [ScalarFactor.value] using hreal

/-- Finitely many equal-end letters cover subarcs whose left chart pair lies
in a compact anchor and whose factor argument at that pair lies in the factor
ball. The letters and the thickening radius are chosen before the subarc. -/
theorem exists_finite_power_equal_end_letter_of_factor_anchor
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    (anchor : Set (ℝ × ℝ)) (hAnchor : IsCompact anchor)
    (hbase : ∀ uz ∈ anchor,
      complexify (N.factor.arguments p
        (fun j => N.profiles.coefficient j p *
          Real.exp ((N.profiles.clockPower j : ℝ) * uz.1))
        uz.2) ∈ ball N.factor.center N.factor.radius) :
    let exponent : Fin N.profiles.count → ℝ := fun j => (N.profiles.clockPower j : ℝ)
    let lam : ℝ := (N.clockPower : ℝ)
    let g : Space N.profiles.count × ℝ → ℝ := fun Y => N.factor.value p Y.1 Y.2
    let coefficient : PolynomialVectorField → Space N.profiles.count :=
      fun _ j => N.profiles.coefficient j p
    let amplitude : PolynomialVectorField → ℝ := fun _ => N.amplitude p
    let equalEndSet : Set (Space (N.profiles.count + 4)) :=
      powerEqualEndAnchor (fun j => N.profiles.coefficient j p) (N.amplitude p) '' anchor
    ∃ (δ : ℝ) (_hδ : 0 < δ)
      (chart : ∀ q : equalEndSet, PowerEqualEndKernelChart lam exponent g q.1)
      (t : Finset equalEndSet) (L : equalEndSet → TerminalLetter),
      (∀ q, L q = powerEqualEndLetter (chart q).kernel q.1 (chart q).radius
        (chart q).radius_pos (chart q).domain_eq (chart q).extension
        coefficient amplitude) ∧
      thickening δ equalEndSet ⊆ ⋃ c ∈ t, ball c.1 ((chart c).radius / 2) ∧
      ∀ {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
        (subarc : ScalarSubarc P V curve start finish)
        (hparam : A.parameter V = p)
        (hleft : (Real.log (endpointChartClock (P := P) p leftEndpoint
            (endpointPair (curve start) (curve finish))),
          endpointChartState (P := P) p leftEndpoint
            (endpointPair (curve start) (curve finish))) ∈ anchor)
        (hgap : |Real.log (endpointChartClock (P := P) p rightEndpoint
            (endpointPair (curve start) (curve finish))) -
          Real.log (endpointChartClock (P := P) p leftEndpoint
            (endpointPair (curve start) (curve finish)))| < δ)
        (chartRoom : Set (Space 4)) (hchartOpen : IsOpen chartRoom)
        (heChart : endpointPair (curve start) (curve finish) ∈ chartRoom)
        (hclockL : ∀ y ∈ chartRoom, y 0 = endpointChartClock (P := P) p leftEndpoint y)
        (hstateL : ∀ y ∈ chartRoom, y 1 = endpointChartState (P := P) p leftEndpoint y)
        (hclockR : ∀ y ∈ chartRoom, y 2 = endpointChartClock (P := P) p rightEndpoint y)
        (hstateR : ∀ y ∈ chartRoom, y 3 = endpointChartState (P := P) p rightEndpoint y),
        ∃ c ∈ t, Nonempty (TerminalSubarc (L c) V curve start finish) := by
  have hbaseSlice : ∀ uz ∈ anchor,
      ((fun j => N.profiles.coefficient j p *
          Real.exp ((N.profiles.clockPower j : ℝ) * uz.1), uz.2) ∈
        powerFactorSlice N p) := by
    intro uz huz
    have hmem := hbase uz huz
    have hsub : ball N.factor.center N.factor.radius ⊆
        ball N.factor.center (2 * N.factor.radius) :=
      ball_subset_ball (by linarith [N.factor.radius_positive])
    simpa [powerFactorSlice] using hsub hmem
  exact exists_finite_power_equal_end_letter_of_anchor N p anchor hAnchor
    (powerFactorSlice N p) (isOpen_powerFactorSlice N p)
    (powerFactorSlice_analytic N p) hbaseSlice

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.powerFactorArgument_analytic
#print axioms Hilbert16.BoxKernels.isOpen_powerFactorSlice
#print axioms Hilbert16.BoxKernels.powerFactorSlice_analytic
#print axioms Hilbert16.BoxKernels.exists_finite_power_equal_end_letter_of_factor_anchor
