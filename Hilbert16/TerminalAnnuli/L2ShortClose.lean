import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.L2ChartValues
import Hilbert16.TerminalAnnuli.L2Charts
import Hilbert16.TerminalAnnuli.L2ShortCover
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ShortLetter
/-!
# Short increasing subarcs are covered modulo analysis hypotheses

Charts come from coverage, chart values from the atlas identity, and the
short letter closes via its base admission plus length. Only passage
admission, signs, room data and the literal system remain for assembly.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Short increasing subarcs are represented, analysis hypotheses aside. -/
theorem short_case_closed (C : LogChartAtlas P)
    {ε : ℝ} (N : AnnulusForm P ε) (hm : N.statePower = 1) (hc : N.clockPower = 0)
    {nL nR : ℕ} (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (Lmax : ℝ)
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = N.factor.field)
    (sys : ∀ i j, TerminalLetterSystem (shortPresentation C i j D M1 Lmax))
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (θL vL θR : ℝ)
    (hθLdef : θL = (C.sign : ℝ) * Real.log (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve start)))).1)
    (hvLdef : vL = Real.log (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve start)))).2)
    (hθRdef : θR = (C.sign : ℝ) * Real.log (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).1)
    (hLT : θL < θR) (hLen : θR - θL < Lmax)
    (hκ : (D.κ : ℝ) * |signedAmp C N (A.parameter V)| =
      signedAmp C N (A.parameter V))
    (hκ' : (D.κ : ℝ) * signedAmp C N (A.parameter V) =
      |signedAmp C N (A.parameter V)|)
    (hdom : argsFrom D (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      θL vL θR ∈ M1.domain) :
    ∃ i j, Nonempty (TerminalSubarc
      (shortLetter C i j D M1 Lmax (sys i j) N.factor.ordinary (signedAmp C N)
        (annulusChi N)) V curve start finish) := by
  obtain ⟨i, j, hci, hcj⟩ := subarc_charts C N.factor.ordinary (signedAmp C N)
    (annulusChi N) V h.degree curve start finish h
  set vR : ℝ := Real.log (P.coordinate
    (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).2 with hvRdef
  obtain ⟨hΘL, hΥL, hΘR, _⟩ := subarc_chart_values C N.factor.ordinary
    (signedAmp C N) (annulusChi N) V h.degree curve start finish h i j
    hci hcj θL vL θR vR hθLdef hvLdef hθRdef hvRdef
  exact ⟨i, j, short_cover C i j N hm hc D M1 Lmax hDa hDβ hDF (sys i j)
    V curve start finish h θL vL θR hLT hLen hΘL hΥL hΘR hci hcj hκ hκ' hdom⟩

#print axioms short_case_closed

end Hilbert16.TerminalAnnuli
