import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.CompArgs
import Hilbert16.TerminalAnnuli.CompLetter
import Hilbert16.TerminalAnnuli.CompSubarc
import Hilbert16.TerminalAnnuli.L2LogBase
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Trimmed-letter covering of long increasing subarcs

A long subarc with clock-ordered chart values, chart membership, four
admitted passages (forward/backward trims, main kernel, forward check)
and library plus literal system is represented by the trimmed letter.
The analysis feeding the four admissions lives at assembly.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Long increasing subarcs are represented by trimmed letters. -/
theorem comp_cover (C : LogChartAtlas P) (i j : Fin C.count)
    {ε : ℝ} (N : AnnulusForm P ε) (hm : N.statePower = 1) (hc : N.clockPower = 0)
    {nL nR : ℕ} (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec) (Δ : ℝ)
    (hΔ : 0 < Δ) (M : MixedRoom D.spec)
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = N.factor.field)
    (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (sys : TerminalLetterSystem (compPresentation C i j D M1 M2 Δ M))
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (θL vL θR vR : ℝ)
    (hΘL : lΘL i (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) = θL)
    (hΥL : lΥL i (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) = vL)
    (hΘR : lΘR j (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) = θR)
    (hΥR : lΥR j (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) = vR)
    (hchartL : leftPt (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) ∈ C.domain i)
    (hchartR : rightPt (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) ∈ C.domain j)
    (hκ : (D.κ : ℝ) * |signedAmp C N (A.parameter V)| =
      signedAmp C N (A.parameter V))
    (hκ' : (D.κ : ℝ) * signedAmp C N (A.parameter V) =
      |signedAmp C N (A.parameter V)|)
    (hFwd : argsFrom D (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      θL vL (θL + Δ) ∈ M1.domain)
    (hBwd : argsFrom D.reverse (N.factor.ordinary (A.parameter V))
      (-signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      (-θR) vR (-θR + Δ) ∈ M2.domain)
    (hMain : argsFrom D (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      (θL + Δ) (cv1 C i D M1 Δ (Fin.append
        (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
        (endpointPair (curve start) (curve finish)))) (θR - Δ) ∈ M.domain)
    (hCheck : argsFrom D (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      (θR - Δ) (cv2 C j D M2 Δ (Fin.append
        (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
        (endpointPair (curve start) (curve finish)))) θR ∈ M1.domain) :
    Nonempty (TerminalSubarc
      (compLetter C i j D M1 M2 Δ M lib sys N.factor.ordinary (signedAmp C N)
        (annulusChi N)) V curve start finish) := by
  have eFwd : fwdArgsAt C i D Δ (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) = argsFrom D
      (N.factor.ordinary (A.parameter V)) (signedAmp C N (A.parameter V))
      (annulusChi N (A.parameter V)) θL vL (θL + Δ) := by
    simp only [fwdArgsAt, lord_letter, lA0_letter, lchi_letter]
    rw [hΘL, hΥL]
  have eBwd : bwdArgsAt C j D Δ (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) = argsFrom D.reverse
      (N.factor.ordinary (A.parameter V)) (-signedAmp C N (A.parameter V))
      (annulusChi N (A.parameter V)) (-θR) vR (-θR + Δ) := by
    simp only [bwdArgsAt, lord_letter, lA0_letter, lchi_letter]
    rw [hΘR, hΥR]
  have eMain : compArgs C i j D M1 Δ (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) = argsFrom D
      (N.factor.ordinary (A.parameter V)) (signedAmp C N (A.parameter V))
      (annulusChi N (A.parameter V)) (θL + Δ) (cv1 C i D M1 Δ (Fin.append
        (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
        (endpointPair (curve start) (curve finish)))) (θR - Δ) := by
    simp only [compArgs, lord_letter, lA0_letter, lchi_letter]
    rw [hΘL, hΘR]
  have eCheck : checkArgsAt C j D M2 Δ (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) = argsFrom D
      (N.factor.ordinary (A.parameter V)) (signedAmp C N (A.parameter V))
      (annulusChi N (A.parameter V)) (θR - Δ) (cv2 C j D M2 Δ (Fin.append
        (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
        (endpointPair (curve start) (curve finish)))) θR := by
    simp only [checkArgsAt, lord_letter, lA0_letter, lchi_letter]
    rw [hΘR]
  have hfwdL : fwdArgsAt C i D Δ (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) ∈ M1.domain := by
    rw [eFwd]; exact hFwd
  have hbwdL : bwdArgsAt C j D Δ (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) ∈ M2.domain := by
    rw [eBwd]; exact hBwd
  have hmainL : compArgs C i j D M1 Δ (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) ∈ M.domain := by
    rw [eMain]; exact hMain
  have hcheckL : checkArgsAt C j D M2 Δ (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) ∈ M1.domain := by
    rw [eCheck]; exact hCheck
  have hbase : Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish)) ∈
      compBase C i j D M1 M2 Δ M :=
    ⟨⟨⟨hchartL, hchartR⟩, hfwdL, hbwdL⟩, hmainL, hcheckL⟩
  exact comp_terminal_subarc C i j N hm hc D M1 M2 Δ hΔ M hDa hDβ hDF lib sys
    V curve start finish h hκ hκ' hbase

#print axioms comp_cover

end Hilbert16.TerminalAnnuli
