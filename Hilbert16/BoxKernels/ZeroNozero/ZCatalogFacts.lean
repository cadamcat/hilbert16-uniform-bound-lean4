import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.ZeroNozero.LogActual
import Hilbert16.BoxKernels.ZeroNozero.LogPath
import Hilbert16.BoxKernels.ZeroNozero.ZFamily
import Hilbert16.BoxKernels.ZeroNozero.ZLayerSpec
import Hilbert16.BoxKernels.ZeroNozero.ZLongPres
import Hilbert16.BoxKernels.ZeroNozero.ZLongSubarc
import Hilbert16.BoxKernels.ZeroNozero.ZMainPath
import Hilbert16.BoxKernels.ZeroNozero.ZShortPres
import Hilbert16.BoxKernels.ZeroNozero.ZShortSubarc
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LayerField
/-!
# Letter arguments at actual endpoints, zero time exponent

At actual endpoints over two literal charts, the short arguments are the
logarithmic-clock passage parameter; the trim arguments of a long letter
are the logarithmic-clock passages over the trims, and its kernel arguments
are the one-rate layer point between the trimmed clocks.
Source: 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
variable (N : TerminalBoxForm P ε) (V : PolynomialVectorField) (hV : V.DegreeLE d)
  (γ : ℝ → Plane)

include hV in
theorem zShortArgs_actual {α β : ℝ}
    (hα : Fin.append (A.parameter V) (planeCoordinates (γ α)) ∈ P.region)
    (hβ : Fin.append (A.parameter V) (planeCoordinates (γ β)) ∈ P.region)
    (hdα : Fin.append (L0.param V) (planeCoordinates (γ α)) ∈ (L0.chart i).graph.base)
    (hdβ : Fin.append (L0.param V) (planeCoordinates (γ β)) ∈ (L0.chart j).graph.base) :
    zShortArgs L0 i j N.profiles.clockPower
      (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) =
      Fin.append (logAt N V γ α β) (fun _ : Fin 1 => (chartAlong P V γ α).2) := by
  have hτL := rdClockL_letter L0 N V i (γ α) (γ β) hV hα hdα
  have hzL := rdStateL_letter L0 N V i (γ α) (γ β) hV hα hdα
  have hτR := rdClockR_letter L0 N V j (γ α) (γ β) hV hβ hdβ
  have hτpos : 0 < (chartAlong P V γ α).1 := P.positive_clock _ hα
  simp only [zShortArgs, rdB_letter, rdC_letter, rdO_letter]
  rw [hτL, hzL, hτR]
  exact logArgsT_actual N (A.parameter V) hτpos

variable (G : ZLongData N.profiles.count N.factor.ordinaryCount)

include hV in
theorem zargsF_actual (hGρ : G.ρ = N.profiles.clockPower) {α β t₁ : ℝ}
    (hα : Fin.append (A.parameter V) (planeCoordinates (γ α)) ∈ P.region)
    (hdα : Fin.append (L0.param V) (planeCoordinates (γ α)) ∈ (L0.chart i).graph.base)
    (hl₁ : Real.log (chartAlong P V γ t₁).1 = Real.log (chartAlong P V γ α).1 + G.σ * G.Δ) :
    G.argsF L0 i (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) =
      Fin.append (logAt N V γ α t₁) (fun _ : Fin 1 => (chartAlong P V γ α).2) := by
  have hτL := rdClockL_letter L0 N V i (γ α) (γ β) hV hα hdα
  have hzL := rdStateL_letter L0 N V i (γ α) (γ β) hV hα hdα
  have hτpos : 0 < (chartAlong P V γ α).1 := P.positive_clock _ hα
  simp only [ZLongData.argsF, rdB_letter, rdC_letter, rdO_letter]
  rw [hτL, hzL]
  exact ztrimRaw_actual N G hGρ (A.parameter V) hτpos hl₁

include hV in
theorem zargsB_actual (hGρ : G.ρ = N.profiles.clockPower) {α β t₂ : ℝ}
    (hβ : Fin.append (A.parameter V) (planeCoordinates (γ β)) ∈ P.region)
    (hdβ : Fin.append (L0.param V) (planeCoordinates (γ β)) ∈ (L0.chart j).graph.base)
    (hl₂ : Real.log (chartAlong P V γ t₂).1 = Real.log (chartAlong P V γ β).1 + -(G.σ * G.Δ)) :
    G.argsB L0 j (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) =
      Fin.append (logAt N V γ β t₂) (fun _ : Fin 1 => (chartAlong P V γ β).2) := by
  have hτR := rdClockR_letter L0 N V j (γ α) (γ β) hV hβ hdβ
  have hzR := rdStateR_letter L0 N V j (γ α) (γ β) hV hβ hdβ
  have hτpos : 0 < (chartAlong P V γ β).1 := P.positive_clock _ hβ
  simp only [ZLongData.argsB, rdB_letter, rdC_letter, rdO_letter]
  rw [hτR, hzR]
  exact ztrimRaw_actual N G hGρ (A.parameter V) hτpos hl₂

include hV in
theorem zkargs_actual (hGρ : G.ρ = N.profiles.clockPower) (hσ : G.σ * G.σ = 1)
    {α β : ℝ} {zin : ℝ}
    (hα : Fin.append (A.parameter V) (planeCoordinates (γ α)) ∈ P.region)
    (hβ : Fin.append (A.parameter V) (planeCoordinates (γ β)) ∈ P.region)
    (hdα : Fin.append (L0.param V) (planeCoordinates (γ α)) ∈ (L0.chart i).graph.base)
    (hdβ : Fin.append (L0.param V) (planeCoordinates (γ β)) ∈ (L0.chart j).graph.base)
    (hzin : G.opF.value (G.argsF L0 i (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β)))) =
      zin) :
    G.kargs L0 i j (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) =
      zMainPoint N G.L G.D G.σ (A.parameter V)
        (Real.exp (Real.log (chartAlong P V γ α).1 + G.σ * G.Δ)) zin
        (Real.exp (Real.log (chartAlong P V γ β).1 - G.σ * G.Δ)) := by
  have hτL := rdClockL_letter L0 N V i (γ α) (γ β) hV hα hdα
  have hτR := rdClockR_letter L0 N V j (γ α) (γ β) hV hβ hdβ
  simp only [ZLongData.kargs, rdB_letter, rdC_letter, rdO_letter]
  rw [hzin, hτL, hτR]
  exact zkargRaw_actual N G hGρ hσ (A.parameter V) _ _ _

#print axioms zkargs_actual

end Hilbert16.BoxKernels
