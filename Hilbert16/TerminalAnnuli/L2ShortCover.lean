import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.L2LogBase
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogArgsAnalytic
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ShortLetter
/-!
# Short-letter covering of short increasing subarcs

A short subarc with clock-ordered chart values, chart membership, admitted
passage arguments and a literal system is represented by the short letter.
All analysis (rates, amplitudes, parameters, signs) enters through the
passage-admission hypothesis, proved per cell at assembly.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Short increasing subarcs are represented by short letters. -/
theorem short_cover (C : LogChartAtlas P) (i j : Fin C.count)
    {ε : ℝ} (N : AnnulusForm P ε) (hm : N.statePower = 1) (hc : N.clockPower = 0)
    {nL nR : ℕ} (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (Lmax : ℝ)
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = N.factor.field)
    (sys : TerminalLetterSystem (shortPresentation C i j D M1 Lmax))
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (θL vL θR : ℝ) (hL : θL < θR) (hLen : θR - θL < Lmax)
    (hΘL : lΘL i (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) = θL)
    (hΥL : lΥL i (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) = vL)
    (hΘR : lΘR j (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) = θR)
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
    (hdom : argsFrom D (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      θL vL θR ∈ M1.domain) :
    Nonempty (TerminalSubarc
      (shortLetter C i j D M1 Lmax sys N.factor.ordinary (signedAmp C N)
        (annulusChi N)) V curve start finish) := by
  have hlog : Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish)) ∈ logBase i j D M1 :=
    l2_logbase_mem C i j D M1 N.factor.ordinary (signedAmp C N) (annulusChi N)
      V (endpointPair (curve start) (curve finish)) θL vL θR
      hΘL hΥL hΘR hchartL hchartR hdom
  have hlen : lLen i j (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) < Lmax := by
    show lΘR j (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) -
      lΘL i (Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish))) < Lmax
    rw [hΘL, hΘR]
    exact hLen
  have hshort : Fin.append
      (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish)) ∈
      shortBase C i j D M1 Lmax := ⟨hlog, hlen⟩
  exact short_terminal_subarc C i j Lmax N hm hc D M1 hDa hDβ hDF sys V curve
    start finish h hκ hκ' hshort

#print axioms short_cover

end Hilbert16.TerminalAnnuli
