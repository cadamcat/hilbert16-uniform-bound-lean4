import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Actual
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Subarc
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Actual
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Path
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Small
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalModels.ComplexActionField
/-!
# Ordinary letters at actual endpoints

At an actual subarc whose endpoint arguments lie in the letter's balls, the
letter point is admitted when the stable point of the passage lies in the
kernel ball, its outer ratio is close to `1`, the inner action is the smaller
one and the length is positive.
Source: 10-terminal.tex:331–349.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace NzOrdData

open NzAddData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} (G : NzOrdData Fm hlam)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- The letter point of an actual subarc with stable point in the kernel ball is admitted. -/
theorem base_of_actual (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hi : Fin.append (L0.param V) (planeCoordinates (curve start)) ∈ (L0.chart i).graph.base)
    (hj : Fin.append (L0.param V) (planeCoordinates (curve finish)) ∈ (L0.chart j).graph.base)
    (hbL : boxArg N (A.parameter V) (chartAlong P V curve start) ∈ ball G.cL G.ρL)
    (hsL : boxArg N (A.parameter V) (chartAlong P V curve start) ∈ Fm.suppDom)
    (hbR : boxArg N (A.parameter V) (chartAlong P V curve finish) ∈ ball G.cR G.ρR)
    (hsS : Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp)
    (hsF : Fin.append (A.parameter V) (planeCoordinates (curve finish)) ∈ Fm.supp)
    (hX : Fm.stPointAt V curve (if G.lowLeft then start else finish)
      (if G.lowLeft then finish else start) (if G.fwd then start else finish) ∈ G.kernel.domain)
    (hlt : Fm.actionAt V curve (if G.lowLeft then start else finish) <
      Fm.actionAt V curve (if G.lowLeft then finish else start))
    (hSpos : 0 < Fm.outerAt V curve (if G.lowLeft then start else finish)
      (if G.lowLeft then finish else start) - Fm.actionAt V curve (if G.lowLeft then start else finish))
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
  obtain ⟨hk, hql, hph⟩ := stKargs_actual Fm G.hσ V curve hq hp hii sq sp
  have hkargs : G.kargs L0 i j xl = Fm.stPointAt V curve tq tp ti := by
    rw [← hk]
    unfold kargs
    rw [rdB_letter, rdC_letter, rdO_letter, r1, r2, r3, r4, htq, htp, hti]
    cases G.lowLeft <;> cases G.fwd <;> rfl
  have hhi : G.actHi L0 i j xl = Fm.actionAt V curve tp := by
    rw [← hph]
    unfold actHi
    rw [rdB_letter, rdC_letter, rdO_letter, r1, r2, r3, r4, htp]
    cases G.lowLeft <;> rfl
  have hlo : G.actLo L0 i j xl = Fm.actionAt V curve tq := by
    rw [← hql]
    unfold actLo
    rw [rdB_letter, rdC_letter, rdO_letter, r1, r2, r3, r4, htq]
    cases G.lowLeft <;> rfl
  have hQ : G.outerVal L0 i j xl = Fm.outerAt V curve tq tp := by
    have hk1 := (stPoint_init (Fm.outerAt V curve tq tp - Fm.actionAt V curve tq)
      (Fm.vAt V curve ti) (slowActionParameter (N.factor.ordinary (A.parameter V))
        (Fm.ampAt V curve tq tp) (Fm.gammaAt V curve tq / Fm.actionAt V curve tq)
        ((Fm.outerAt V curve tq tp - Fm.actionAt V curve tq) / Fm.actionAt V curve tq))).1
    rw [← Fm.stPointAt_eq] at hk1
    have hk2 : Fin.init (G.kargs L0 i j xl) 0 = G.outerVal L0 i j xl - G.actLo L0 i j xl := by
      unfold kargs stKargs stOfAdd nzKargs
      obtain ⟨b1, b2, -, -, -, -⟩ := addPoint_blocks (s := N.profiles.count + 1)
        (p := N.factor.ordinaryCount) (nzAct Fm G.σ (rdB L0 _ _ xl) (rdC L0 _ _ xl) (rdO L0 _ _ xl)
          (if G.lowLeft then lgL L0 i xl else lgR L0 j xl)
          (if G.lowLeft then zL L0 i xl else zR L0 j xl))
        (nzOuter Fm G.σ (rdB L0 _ _ xl) (rdC L0 _ _ xl) (rdO L0 _ _ xl)
          (if G.lowLeft then lgL L0 i xl else lgR L0 j xl)
          (if G.lowLeft then zL L0 i xl else zR L0 j xl)
          (if G.lowLeft then lgR L0 j xl else lgL L0 i xl)
          (if G.lowLeft then zR L0 j xl else zL L0 i xl)) _ _ _ _
      rw [b1, b2]
      exact (stPoint_init _ _ _).1
    have : G.outerVal L0 i j xl - G.actLo L0 i j xl =
        Fm.outerAt V curve tq tp - Fm.actionAt V curve tq := by
      rw [← hk2, hkargs, hk1]
    rw [hlo] at this
    linarith
  refine ⟨⟨hpre, ?_, ?_, ?_⟩, ?_⟩
  · show |G.outerVal L0 i j xl / G.actHi L0 i j xl - 1| < 1 / 2
    rw [hQ, hhi]; exact hrat
  · show G.actLo L0 i j xl < G.actHi L0 i j xl
    rw [hlo, hhi]; exact hlt
  · show 0 < G.outerVal L0 i j xl - G.actLo L0 i j xl
    rw [hQ, hlo]; exact hSpos
  · show G.kargs L0 i j xl ∈ G.kernel.domain
    rw [hkargs]; exact hX

end NzOrdData

end Hilbert16.BoxKernels
