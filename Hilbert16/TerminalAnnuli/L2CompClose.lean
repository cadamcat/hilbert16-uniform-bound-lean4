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
import Hilbert16.TerminalAnnuli.L2ChartValues
import Hilbert16.TerminalAnnuli.L2Charts
import Hilbert16.TerminalAnnuli.L2CompCover
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.Passages
/-!
# Long increasing subarcs are covered modulo analysis hypotheses

Charts come from coverage, chart values from the atlas identity, and the
trimmed letter closes via its four passage admissions plus library and
literal system. Length positivity of the trimmed interval is inside the
main admission itself.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Long increasing subarcs are represented, analysis hypotheses aside. -/
theorem comp_case_closed (C : LogChartAtlas P)
    {ε : ℝ} (N : AnnulusForm P ε) (hm : N.statePower = 1) (hc : N.clockPower = 0)
    {nL nR : ℕ} (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec) (Δ : ℝ)
    (hΔ : 0 < Δ) (M : MixedRoom D.spec)
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = N.factor.field)
    (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (sysC : ∀ i j, TerminalLetterSystem (compPresentation C i j D M1 M2 Δ M))
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (θL vL θR vR : ℝ)
    (hθLdef : θL = (C.sign : ℝ) * Real.log (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve start)))).1)
    (hvLdef : vL = Real.log (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve start)))).2)
    (hθRdef : θR = (C.sign : ℝ) * Real.log (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).1)
    (hvRdef : vR = Real.log (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).2)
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
      (θL + Δ) (fwdPass D M1 Δ (N.factor.ordinary (A.parameter V))
        (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
        θL vL) (θR - Δ) ∈ M.domain)
    (hCheck : argsFrom D (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      (θR - Δ) (bwdPass D M2 Δ (N.factor.ordinary (A.parameter V))
        (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
        θR vR) θR ∈ M1.domain) :
    ∃ i j, Nonempty (TerminalSubarc
      (compLetter C i j D M1 M2 Δ M lib (sysC i j) N.factor.ordinary
        (signedAmp C N) (annulusChi N)) V curve start finish) := by
  obtain ⟨i, j, hci, hcj⟩ := subarc_charts C N.factor.ordinary (signedAmp C N)
    (annulusChi N) V h.degree curve start finish h
  obtain ⟨hΘL, hΥL, hΘR, hΥR⟩ := subarc_chart_values C N.factor.ordinary
    (signedAmp C N) (annulusChi N) V h.degree curve start finish h i j
    hci hcj θL vL θR vR hθLdef hvLdef hθRdef hvRdef
  have cv1_eq : cv1 C i D M1 Δ (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) =
      fwdPass D M1 Δ (N.factor.ordinary (A.parameter V))
        (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
        θL vL := by
    simp only [cv1, lord_letter, lA0_letter, lchi_letter]
    rw [hΘL, hΥL]
  have cv2_eq : cv2 C j D M2 Δ (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) =
      bwdPass D M2 Δ (N.factor.ordinary (A.parameter V))
        (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
        θR vR := by
    simp only [cv2, lord_letter, lA0_letter, lchi_letter]
    rw [hΘR, hΥR]
  have hMain' : argsFrom D (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      (θL + Δ) (cv1 C i D M1 Δ (Fin.append
        (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
        (endpointPair (curve start) (curve finish)))) (θR - Δ) ∈ M.domain := by
    rw [cv1_eq]; exact hMain
  have hCheck' : argsFrom D (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      (θR - Δ) (cv2 C j D M2 Δ (Fin.append
        (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
        (endpointPair (curve start) (curve finish)))) θR ∈ M1.domain := by
    rw [cv2_eq]; exact hCheck
  exact ⟨i, j, comp_cover C i j N hm hc D M1 M2 Δ hΔ M hDa hDβ hDF lib
    (sysC i j) V curve start finish h θL vL θR vR hΘL hΥL hΘR hΥR hci hcj
    hκ hκ' hFwd hBwd hMain' hCheck'⟩

#print axioms comp_case_closed

end Hilbert16.TerminalAnnuli
