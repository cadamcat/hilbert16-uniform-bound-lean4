import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Actual
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Pending.KargsActual
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Pending.PointMem
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Spec
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Subarc
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Damped additive letters at actual endpoints

At an actual subarc whose endpoint arguments lie in the letter's balls, the
letter point is admitted when the damped additive point of the passage is
admitted by the room and its outer ratio is close to `1`.
Source: 10-terminal.tex:281–330.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace NzAddData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} (G : NzAddData Fm hlam)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- The letter point of an actual subarc with admitted damped additive point is
admitted. -/
theorem base_of_actual (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hi : Fin.append (L0.param V) (planeCoordinates (curve start)) ∈ (L0.chart i).graph.base)
    (hj : Fin.append (L0.param V) (planeCoordinates (curve finish)) ∈ (L0.chart j).graph.base)
    (hbL : boxArg N (A.parameter V) (chartAlong P V curve start) ∈ ball G.cL G.ρL)
    (hsL : boxArg N (A.parameter V) (chartAlong P V curve start) ∈ Fm.suppDom)
    (hbR : boxArg N (A.parameter V) (chartAlong P V curve finish) ∈ ball G.cR G.ρR)
    (hsS : Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp)
    (hsF : Fin.append (A.parameter V) (planeCoordinates (curve finish)) ∈ Fm.supp)
    (hX : Fm.addPointAt V curve (if G.lowLeft then start else finish)
      (if G.lowLeft then finish else start) (if G.fwd then start else finish) ∈ G.M.domain)
    (hrat : |Fm.outerAt V curve (if G.lowLeft then start else finish)
      (if G.lowLeft then finish else start) /
      Fm.actionAt V curve (if G.lowLeft then finish else start) - 1| < 1 / 2) :
    Fin.append (letterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      G.base L0 i j := by
  have hV := h.degree
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hregS := h.admissible start hst
  have hregF := h.admissible finish hfi
  set xl := Fin.append (letterParam L0 N V) (endpointPair (curve start) (curve finish)) with hxl
  obtain ⟨hAL, hAR⟩ := argL_actual L0 i j V hV curve start finish hregS hregF hi hj
  obtain ⟨r1, r2, r3, r4⟩ := reads_letter L0 i j V hV curve start finish hregS hregF hi hj
  have hτL := rdClockL_letter L0 N V i (curve start) (curve finish) hV hregS hi
  have hτR := rdClockR_letter L0 N V j (curve start) (curve finish) hV hregF hj
  have hB : 0 < N.amplitude (A.parameter V) := by
    have := N.amplitude_positive _ hregS
    simpa using this
  have hpre : xl ∈ G.pre L0 i j := by
    refine ⟨⟨(chartSet_letter_iff L0 N V i j _ _).mpr ⟨hi, hj⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hτL]; exact P.positive_clock _ hregS
    · rw [hτR]; exact P.positive_clock _ hregF
    · rw [hAL]; exact ⟨hbL, hsL⟩
    · rw [hAR]; exact hbR
    · show 0 < rdB L0 N.profiles.count N.factor.ordinaryCount xl
      rw [rdB_letter]; exact hB
  have sL : 0 < G.σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V curve start)) := by
    have := G.signL L0 i j hpre; rwa [hAL] at this
  have sR : 0 < G.σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V curve finish)) := by
    have := G.signR L0 i j hpre; rwa [hAR] at this
  set tq := if G.lowLeft then start else finish with htq
  set tp := if G.lowLeft then finish else start with htp
  set ti := if G.fwd then start else finish with hti
  have hq : Fin.append (A.parameter V) (planeCoordinates (curve tq)) ∈ Fm.supp := by
    rw [htq]; split_ifs <;> assumption
  have hp : Fin.append (A.parameter V) (planeCoordinates (curve tp)) ∈ Fm.supp := by
    rw [htp]; split_ifs <;> assumption
  have hii : Fin.append (A.parameter V) (planeCoordinates (curve ti)) ∈ Fm.supp := by
    rw [hti]; split_ifs <;> assumption
  have sq : 0 < G.σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tq)) := by
    rw [htq]; split_ifs <;> assumption
  have sp : 0 < G.σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tp)) := by
    rw [htp]; split_ifs <;> assumption
  obtain ⟨hk, hph⟩ := nzKargs_actual Fm G.hσ V curve hq hp hii sq sp
  have hkargs : G.kargs L0 i j xl = Fm.addPointAt V curve tq tp ti := by
    rw [← hk]
    unfold kargs
    rw [rdB_letter, rdC_letter, rdO_letter, r1, r2, r3, r4, htq, htp, hti]
    cases G.lowLeft <;> cases G.fwd <;> rfl
  have hhi : G.actHi L0 i j xl = Fm.actionAt V curve tp := by
    rw [← hph]
    unfold actHi
    rw [rdB_letter, rdC_letter, rdO_letter, r1, r2, r3, r4, htp]
    cases G.lowLeft <;> rfl
  have hQ : G.outerVal L0 i j xl = Fm.outerAt V curve tq tp := by
    have e1 : addOuter (G.kargs L0 i j xl) = G.outerVal L0 i j xl := by
      unfold kargs nzKargs
      exact (addPoint_blocks _ _ _ _ _ _).2.1
    have e2 : addOuter (Fm.addPointAt V curve tq tp ti) = Fm.outerAt V curve tq tp :=
      (addPoint_blocks _ _ _ _ _ _).2.1
    rw [← e1, hkargs, e2]
  refine ⟨⟨hpre, ?_⟩, ?_⟩
  · show |G.outerVal L0 i j xl / G.actHi L0 i j xl - 1| < 1 / 2
    rw [hQ, hhi]; exact hrat
  · show G.kargs L0 i j xl ∈ G.M.domain
    rw [hkargs]; exact hX

end NzAddData

end Hilbert16.BoxKernels
