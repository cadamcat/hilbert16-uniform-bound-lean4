import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.PowerEqualEndCover
import Hilbert16.BoxKernels.PowerEqualEndLogGap
import Hilbert16.BoxKernels.PowerEqualEndNear
import Hilbert16.BoxKernels.PowerLetter
import Hilbert16.BoxKernels.PowerTransferGap
import Hilbert16.Challenge
/-!
# Equal-end letters from a compact anchor set

At one parameter point the coefficient block and the amplitude are fixed.
A compact set of pairs `(start logarithm, chart state)` therefore produces a
compact family of equal-end clock-power arguments. The finite equal-end cover
of that family selects its letters before the subarc. A subarc at the same
parameter point is covered when its left chart logarithm and state land in
the anchor set and the two chart-clock logarithms differ by less than the
thickening radius.
Source: 10-terminal.tex:180–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

variable {r : ℕ}

/-- Equal-end clock-power argument with fixed coefficients and amplitude. -/
def powerEqualEndAnchor (c : Space r) (b : ℝ) (uz : ℝ × ℝ) : Space (r + 4) :=
  Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c b) uz.1) uz.1) uz.2

theorem continuous_powerEqualEndAnchor (c : Space r) (b : ℝ) :
    Continuous (powerEqualEndAnchor c b) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun i3 => ?_) i
  · exact continuous_snd.congr fun uz => by simp [powerEqualEndAnchor]
  · refine Fin.lastCases ?_ (fun i2 => ?_) i3
    · exact continuous_fst.congr fun uz => by simp [powerEqualEndAnchor]
    · refine Fin.lastCases ?_ (fun i1 => ?_) i2
      · exact continuous_fst.congr fun uz => by simp [powerEqualEndAnchor]
      · refine Fin.lastCases ?_ (fun j => ?_) i1
        · exact (continuous_const : Continuous fun _ : ℝ × ℝ => b).congr
            fun uz => by simp [powerEqualEndAnchor]
        · exact (continuous_const : Continuous fun _ : ℝ × ℝ => c j).congr
            fun uz => by simp [powerEqualEndAnchor]

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem powerEqualEndProjection_endpointPowerArgument
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (y : Space 4) :
    powerEqualEndProjection (endpointPowerArgument N p y) =
      powerEqualEndAnchor (fun j => N.profiles.coefficient j p) (N.amplitude p)
        (Real.log (endpointChartClock (P := P) p leftEndpoint y),
          endpointChartState (P := P) p leftEndpoint y) := by
  let q := endpointPowerArgument N p y
  have hinit : Fin.init q =
      Fin.snoc (Fin.snoc (Fin.snoc
        (fun j => N.profiles.coefficient j p) (N.amplitude p))
        (Real.log (endpointChartClock (P := P) p leftEndpoint y)))
        (Real.log (endpointChartClock (P := P) p rightEndpoint y)) := by
    simp [q, endpointPowerArgument]
  have hcoeff : passageCoeff (Fin.init q) = fun j => N.profiles.coefficient j p := by
    rw [hinit]
    funext j
    simp
  have hslope : passageSlope (Fin.init q) = N.amplitude p := by
    rw [hinit]
    simp
  have hstart : passageStart (Fin.init q) =
      Real.log (endpointChartClock (P := P) p leftEndpoint y) := by
    rw [hinit]
    simp
  have hstate : q (Fin.last (N.profiles.count + 3)) =
      endpointChartState (P := P) p leftEndpoint y := by
    simp [q, endpointPowerArgument]
  simp [powerEqualEndProjection, powerEqualEndAnchor, q, hcoeff, hslope, hstart, hstate]

/-- Finitely many equal-end letters cover subarcs whose left chart logarithm
and state lie in a compact anchor set and whose chart clocks are close. The
letters and the thickening radius are chosen before the subarc. -/
theorem exists_finite_power_equal_end_letter_of_anchor
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    (anchor : Set (ℝ × ℝ)) (hAnchor : IsCompact anchor)
    (Dg : Set (Space N.profiles.count × ℝ)) (hDg : IsOpen Dg)
    (hg : AnalyticOnNhd ℝ (fun Y => N.factor.value p Y.1 Y.2) Dg)
    (hbase : ∀ uz ∈ anchor,
      ((fun j => N.profiles.coefficient j p *
          Real.exp ((N.profiles.clockPower j : ℝ) * uz.1), uz.2) ∈ Dg)) :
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
  intro exponent lam g coefficient amplitude equalEndSet
  have hKimg : IsCompact equalEndSet := by
    simpa [equalEndSet] using
      hAnchor.image (continuous_powerEqualEndAnchor
        (fun j => N.profiles.coefficient j p) (N.amplitude p))
  have hequal : ∀ q ∈ equalEndSet,
      passageFinish (Fin.init q) = passageStart (Fin.init q) := by
    intro q hq
    simp only [equalEndSet, mem_image] at hq
    obtain ⟨uz, -, rfl⟩ := hq
    simp [powerEqualEndAnchor]
  have hanchorSet : ∀ q ∈ equalEndSet,
      ((fun j => passageCoeff (Fin.init q) j *
          Real.exp ((N.profiles.clockPower j : ℝ) * passageStart (Fin.init q)),
        q (Fin.last (N.profiles.count + 3))) ∈ Dg) := by
    intro q hq
    simp only [equalEndSet, mem_image] at hq
    obtain ⟨uz, huz, rfl⟩ := hq
    simpa [powerEqualEndAnchor] using hbase uz huz
  obtain ⟨δ, hδ, chart, t, L, hL, hthick, hsub⟩ :=
    exists_finite_power_equal_end_letter_of_log_gap N p equalEndSet hKimg Dg hDg hg
      hequal hanchorSet
  refine ⟨δ, hδ, chart, t, L, hL, hthick, ?_⟩
  intro V curve start finish subarc hparam hleft hgap chartRoom hchartOpen heChart
    hclockL hstateL hclockR hstateR
  have hproj : powerEqualEndProjection (endpointPowerArgument N p
      (endpointPair (curve start) (curve finish))) ∈ equalEndSet := by
    simp only [powerEqualEndProjection_endpointPowerArgument, equalEndSet]
    exact mem_image_of_mem _ hleft
  exact hsub subarc hparam hproj hgap chartRoom hchartOpen heChart
    hclockL hstateL hclockR hstateR

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.continuous_powerEqualEndAnchor
#print axioms Hilbert16.BoxKernels.powerEqualEndProjection_endpointPowerArgument
#print axioms Hilbert16.BoxKernels.exists_finite_power_equal_end_letter_of_anchor
