import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixActual
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixRep
import Hilbert16.BoxKernels.SimpleZero.MixedPath
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.BoxKernels.SimpleZero.Readings
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Damped mixed letters at actual endpoints with small readings

A damped mixed point with positive clock length, positive damping rate,
profile amplitudes and input below the room and its ordinary block within
the parameter slack lies in the room's domain. At an actual subarc whose
endpoint arguments lie in the letter's balls, the letter point is admitted
when the clock length in the letter's direction is positive and the realized
profiles and input state are below the room.
Source: 10-terminal.tex:220–252; 08-mixed.tex:3–65.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- Admission of a damped mixed point by a room. -/
theorem zeroMixedPoint_mem_room (Fm : SimpleZeroForm N) {κ : ℝ}
    {ω0 : Space N.factor.ordinaryCount}
    {hω0 : ∃ x ∈ Fm.supp,
      ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 4}
    (M : DampedRoom (simpleZeroSpec Fm κ ω0 hω0)) {L c : ℝ}
    {Yin Yout : Space N.profiles.count} {vin : ℝ} {ω : Space N.factor.ordinaryCount}
    (hL : 0 < L) (hc : 0 < c) (hYin : ∀ j, |Yin j| < M.amp) (hYout : ∀ j, |Yout j| < M.amp)
    (hv : |vin| < M.inRad) (hω : ‖ω - ω0‖ < M.pSlack) :
    zeroMixedPoint N κ L (c * L) Yin Yout vin ω ∈ M.domain := by
  rw [M.domain_iff rfl 0]
  have hrate : ∀ (c' : ℝ) (j : Fin N.profiles.count),
      (simpleZeroSpec Fm κ ω0 hω0).left.rate c' j = |(N.profiles.clockPower j : ℝ)| ∧
      (simpleZeroSpec Fm κ ω0 hω0).right.rate c' j = |(N.profiles.clockPower j : ℝ)| :=
    fun c' j => ⟨boxRates_rate c' j, boxRates_rate c' j⟩
  have hpos : ∀ j : Fin N.profiles.count, 0 < |(N.profiles.clockPower j : ℝ)| :=
    fun j => abs_pos.mpr (simple_profileRate_ne j)
  have hfast : ∀ j : Fin N.profiles.count, rateLower N / 2 < |(N.profiles.clockPower j : ℝ)| :=
    fun j => by linarith [rateLower_le (N := N) j, rateLower_pos (N := N)]
  have hamp := M.amp_pos
  refine ⟨?_, ?_, fun h => absurd h (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hL
  · simpa using mul_pos hc hL
  · intro j; rw [(hrate _ j).1]; exact hpos j
  · intro j; rw [(hrate _ j).2]; exact hpos j
  · intro j _; rw [(hrate _ j).1]; exact hfast j
  · intro j _; rw [(hrate _ j).2]; exact hfast j
  · rw [zeroMixedPoint_left, pi_norm_lt_iff hamp]
    intro j
    simp only [leftAmpK]
    split_ifs
    · simpa [Real.norm_eq_abs] using hYin j
    · simpa using hamp
  · rw [zeroMixedPoint_right, pi_norm_lt_iff hamp]
    intro j
    simp only [rightAmpK]
    split_ifs
    · simpa using hamp
    · simpa [Real.norm_eq_abs] using hYout j
  · simpa using hv
  · simpa using hω

namespace MixData

variable {Fm : SimpleZeroForm N} (G : MixData Fm)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- The letter point of an actual subarc with small readings is admitted. -/
theorem base_of_actual (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hi : Fin.append (L0.param V) (planeCoordinates (curve start)) ∈ (L0.chart i).graph.base)
    (hj : Fin.append (L0.param V) (planeCoordinates (curve finish)) ∈ (L0.chart j).graph.base)
    (hbL : boxArg N (A.parameter V) (chartAlong P V curve start) ∈ ball G.cL G.ρL)
    (hsL : boxArg N (A.parameter V) (chartAlong P V curve start) ∈ Fm.suppDom)
    (hbR : boxArg N (A.parameter V) (chartAlong P V curve finish) ∈ ball G.cR G.ρR)
    (hlen : 0 < G.κ * (if G.fwd then Fm.clockAt V curve finish - Fm.clockAt V curve start
      else Fm.clockAt V curve start - Fm.clockAt V curve finish))
    (hY : ∀ jj, |Fm.profAt V curve start jj| < G.M.amp ∧ |Fm.profAt V curve finish jj| < G.M.amp)
    (hv : |if G.fwd then Fm.linAt V curve start else Fm.linAt V curve finish| < G.M.inRad)
    (hω : ‖N.factor.ordinary (A.parameter V) - G.ω0‖ < G.M.pSlack) :
    Fin.append (letterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      G.base L0 i j := by
  have hV := h.degree
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hregS := h.admissible start hst
  have hregF := h.admissible finish hfi
  set xl := Fin.append (letterParam L0 N V) (endpointPair (curve start) (curve finish)) with hxl
  have hAL := argL_letter (N := N) L0 i V hV (curve start) (curve finish) hregS hi
  have hAR := argR_letter (N := N) L0 j V hV (curve start) (curve finish) hregF hj
  have hτL := rdClockL_letter L0 N V i (curve start) (curve finish) hV hregS hi
  have hτR := rdClockR_letter L0 N V j (curve start) (curve finish) hV hregF hj
  have hpos : xl ∈ posChartSet L0 i j (r := N.profiles.count) (k := N.factor.ordinaryCount) := by
    refine ⟨(chartSet_letter_iff L0 N V i j _ _).mpr ⟨hi, hj⟩, ?_, ?_⟩
    · rw [hτL]; exact P.positive_clock _ hregS
    · rw [hτR]; exact P.positive_clock _ hregF
  have hbL' : mixArgL N L0 i xl ∈ ball G.cL G.ρL ∩ Fm.suppDom := by
    rw [hAL]; exact ⟨hbL, hsL⟩
  have hbR' : mixArgR N L0 j xl ∈ ball G.cR G.ρR := by rw [hAR]; exact hbR
  refine ⟨⟨hpos, hbL', hbR'⟩, ?_⟩
  have hballL : boxArg N (A.parameter V) (P.coordinate (Fin.append (A.parameter V)
      (planeCoordinates (curve start)))) ∈ ball G.cL (2 * G.ρL) :=
    ball_subset_ball (by linarith [G.ρL_pos]) hbL
  have hballR : boxArg N (A.parameter V) (P.coordinate (Fin.append (A.parameter V)
      (planeCoordinates (curve finish)))) ∈ ball G.cR (2 * G.ρR) :=
    ball_subset_ball (by linarith [G.ρR_pos]) hbR
  have hB : 0 < N.amplitude (A.parameter V) := by
    have := N.amplitude_positive _ hregS
    simpa using this
  have hyS : yOf Fm (fun j => N.profiles.coefficient j (A.parameter V))
      (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).1
      (boxArg N (A.parameter V) (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates (curve start))))) = Fm.profAt V curve start := yOf_actual V curve start
  have hyF : yOf Fm (fun j => N.profiles.coefficient j (A.parameter V))
      (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).1
      (boxArg N (A.parameter V) (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates (curve finish))))) = Fm.profAt V curve finish := yOf_actual V curve finish
  show G.kargs L0 i j xl ∈ G.M.domain
  unfold kargs lenOf argIn argOut tauIn tauOut
  rw [rdB_letter, rdC_letter, rdO_letter]
  cases hf : G.fwd
  · simp only [hf, Bool.false_eq_true, ite_false] at hlen hv ⊢
    rw [hAL, hAR, hτL, hτR]
    rw [mul_assoc (N.amplitude (A.parameter V)) G.s0, G.sign_R _ hballR]
    rw [hyS, hyF]
    have hb0 : Fm.bbar (boxArg N (A.parameter V) (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates (curve finish))))) ≠ 0 :=
      Fm.bbar_ne _ (G.ballR hballR)
    exact zeroMixedPoint_mem_room Fm G.M hlen (mul_pos hB (abs_pos.mpr hb0))
      (fun jj => (hY jj).2) (fun jj => (hY jj).1) hv hω
  · simp only [hf, ite_true] at hlen hv ⊢
    rw [hAL, hAR, hτL, hτR]
    rw [mul_assoc (N.amplitude (A.parameter V)) G.s0, G.sign_L _ hballL]
    rw [hyS, hyF]
    have hb0 : Fm.bbar (boxArg N (A.parameter V) (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates (curve start))))) ≠ 0 :=
      Fm.bbar_ne _ (G.ballL hballL)
    exact zeroMixedPoint_mem_room Fm G.M hlen (mul_pos hB (abs_pos.mpr hb0))
      (fun jj => (hY jj).1) (fun jj => (hY jj).2) hv hω

end MixData

end Hilbert16.BoxKernels
