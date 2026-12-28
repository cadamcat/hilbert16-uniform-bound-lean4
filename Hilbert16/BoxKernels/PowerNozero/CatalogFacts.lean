import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.Bounds
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.PowerNozero.CatalogParts
import Hilbert16.BoxKernels.PowerNozero.ClockActual
import Hilbert16.BoxKernels.PowerNozero.ClockPath
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.LongPres
import Hilbert16.BoxKernels.PowerNozero.LongSubarc
import Hilbert16.BoxKernels.PowerNozero.MainPath
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.PowerNozero.ShortSubarc
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LayerField
/-!
# Letter arguments of actual subarcs of nozero boxes

At actual endpoints in the chart bases, the short arguments are the
power-clock passage parameter between the ends with the left state; the trim
arguments of a long letter are the passages over the trims; and on a long
passage the coefficient monomial is small at both ends.
Source: 10-terminal.tex:179-194.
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
theorem shortArgs_actual {α β : ℝ}
    (hα : Fin.append (A.parameter V) (planeCoordinates (γ α)) ∈ P.region)
    (hβ : Fin.append (A.parameter V) (planeCoordinates (γ β)) ∈ P.region)
    (hdα : Fin.append (L0.param V) (planeCoordinates (γ α)) ∈ (L0.chart i).graph.base)
    (hdβ : Fin.append (L0.param V) (planeCoordinates (γ β)) ∈ (L0.chart j).graph.base) :
    shortArgs L0 i j N.clockPower N.profiles.clockPower
      (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) =
      Fin.append (clockAt N V γ α β) (fun _ : Fin 1 => (chartAlong P V γ α).2) := by
  have hτL := rdClockL_letter L0 N V i (γ α) (γ β) hV hα hdα
  have hzL := rdStateL_letter L0 N V i (γ α) (γ β) hV hα hdα
  have hτR := rdClockR_letter L0 N V j (γ α) (γ β) hV hβ hdβ
  have hBpos : 0 < N.amplitude (A.parameter V) := by
    have := N.amplitude_positive _ hα
    rwa [append_castAdd_param] at this
  have hτpos : 0 < (chartAlong P V γ α).1 := P.positive_clock _ hα
  simp only [shortArgs, rdB_letter, rdC_letter, rdO_letter]
  rw [hτL, hzL, hτR]
  exact shortArgsRaw_actual N (A.parameter V) hBpos hτpos

variable (G : LongData N.profiles.count N.factor.ordinaryCount)

include hV in
theorem argsF_actual (hGl : G.lam = N.clockPower) (hGρ : G.ρ = N.profiles.clockPower)
    {α β t₁ : ℝ}
    (hα : Fin.append (A.parameter V) (planeCoordinates (γ α)) ∈ P.region)
    (hdα : Fin.append (L0.param V) (planeCoordinates (γ α)) ∈ (L0.chart i).graph.base)
    (h₁ : 0 < (chartAlong P V γ t₁).1)
    (hl₁ : Real.log (chartAlong P V γ t₁).1 = Real.log (chartAlong P V γ α).1 + G.σ * G.Δ) :
    G.argsF L0 i (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) =
      Fin.append (clockAt N V γ α t₁) (fun _ : Fin 1 => (chartAlong P V γ α).2) := by
  have hτL := rdClockL_letter L0 N V i (γ α) (γ β) hV hα hdα
  have hzL := rdStateL_letter L0 N V i (γ α) (γ β) hV hα hdα
  have hBpos : 0 < N.amplitude (A.parameter V) := by
    have := N.amplitude_positive _ hα
    rwa [append_castAdd_param] at this
  have hτpos : 0 < (chartAlong P V γ α).1 := P.positive_clock _ hα
  have hc : G.cF = Real.exp ((N.clockPower : ℝ) * (G.σ * G.Δ)) := by
    simp only [LongData.cF, hGl]; ring_nf
  simp only [LongData.argsF, rdB_letter, rdC_letter, rdO_letter]
  rw [hτL, hzL, hc]
  exact trimRaw_actual N G hGl hGρ (A.parameter V) hBpos hτpos hl₁ h₁

include hV in
theorem argsB_actual (hGl : G.lam = N.clockPower) (hGρ : G.ρ = N.profiles.clockPower)
    {α β t₂ : ℝ}
    (hβ : Fin.append (A.parameter V) (planeCoordinates (γ β)) ∈ P.region)
    (hdβ : Fin.append (L0.param V) (planeCoordinates (γ β)) ∈ (L0.chart j).graph.base)
    (h₂ : 0 < (chartAlong P V γ t₂).1)
    (hl₂ : Real.log (chartAlong P V γ t₂).1 = Real.log (chartAlong P V γ β).1 + -(G.σ * G.Δ)) :
    G.argsB L0 j (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) =
      Fin.append (clockAt N V γ β t₂) (fun _ : Fin 1 => (chartAlong P V γ β).2) := by
  have hτR := rdClockR_letter L0 N V j (γ α) (γ β) hV hβ hdβ
  have hzR := rdStateR_letter L0 N V j (γ α) (γ β) hV hβ hdβ
  have hBpos : 0 < N.amplitude (A.parameter V) := by
    have := N.amplitude_positive _ hβ
    rwa [append_castAdd_param] at this
  have hτpos : 0 < (chartAlong P V γ β).1 := P.positive_clock _ hβ
  have hc : G.cB = Real.exp ((N.clockPower : ℝ) * (-(G.σ * G.Δ))) := by
    simp only [LongData.cB, hGl]; ring_nf
  simp only [LongData.argsB, rdB_letter, rdC_letter, rdO_letter]
  rw [hτR, hzR, hc]
  exact trimRaw_actual N G hGl hGρ (A.parameter V) hBpos hτpos hl₂ h₂

include hV in
theorem kargs_actual (hGl : G.lam = N.clockPower) (hGρ : G.ρ = N.profiles.clockPower)
    (hσ : G.σ * G.σ = 1) {α β : ℝ} {zin : ℝ}
    (hα : Fin.append (A.parameter V) (planeCoordinates (γ α)) ∈ P.region)
    (hβ : Fin.append (A.parameter V) (planeCoordinates (γ β)) ∈ P.region)
    (hdα : Fin.append (L0.param V) (planeCoordinates (γ α)) ∈ (L0.chart i).graph.base)
    (hdβ : Fin.append (L0.param V) (planeCoordinates (γ β)) ∈ (L0.chart j).graph.base)
    (hzin : G.opF.value (G.argsF L0 i (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β)))) =
      zin) :
    G.kargs L0 i j (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) =
      mainPoint N G.L G.D G.σ (A.parameter V)
        (Real.exp (Real.log (chartAlong P V γ α).1 + G.σ * G.Δ)) zin
        (Real.exp (Real.log (chartAlong P V γ β).1 - G.σ * G.Δ)) := by
  have hτL := rdClockL_letter L0 N V i (γ α) (γ β) hV hα hdα
  have hτR := rdClockR_letter L0 N V j (γ α) (γ β) hV hβ hdβ
  simp only [LongData.kargs, rdB_letter, rdC_letter, rdO_letter]
  rw [hzin, hτL, hτR]
  exact kargRaw_actual N G hGl hGρ hσ (A.parameter V) _ _ _

variable (hlam : N.clockPower ≠ 0) (α β : ℝ)
  (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
  (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)

include hV hγ hreg in
/-- On a long passage with bounded increment of the power clock, the
coefficient monomial is small at both ends. -/
theorem long_endpoint_values_inc (inc0 : ℝ) (hαβ : α < β)
    (hinc : |powerClockAlong N V γ β - powerClockAlong N V γ α| ≤ inc0)
    (hlong : 1 ≤ |(N.clockPower : ℝ) * (Real.log (chartAlong P V γ β).1 -
      Real.log (chartAlong P V γ α).1)|) :
    powerClockAlong N V γ α ≤ 2 * inc0 ∧ powerClockAlong N V γ β ≤ 2 * inc0 := by
  set p := A.parameter V with hp
  have hα : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβ : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hτpos : ∀ s ∈ Icc α β, 0 < (chartAlong P V γ s).1 := fun s hs =>
    P.positive_clock _ (hreg s hs)
  have hB : 0 < N.amplitude p := by
    have := N.amplitude_positive _ (hreg α hα)
    rwa [append_castAdd_param] at this
  have hx : 0 < powerClockAlong N V γ α := mul_pos hB (Real.rpow_pos_of_pos (hτpos α hα) _)
  have hratio := powerClock_ratio N V γ α β hB (hτpos α hα) (hτpos β hβ)
  have hy : powerClockAlong N V γ β = powerClockAlong N V γ α *
      Real.exp ((N.clockPower : ℝ) * (Real.log (chartAlong P V γ β).1 -
        Real.log (chartAlong P V γ α).1)) := by
    rw [← hratio]; field_simp
  obtain ⟨h1, h2⟩ := le_two_abs_sub_of_ratio hx hy hlong
  exact ⟨by linarith, by linarith⟩

include hlam hV hγ hreg in
/-- On a long passage the coefficient monomial is small at both ends. -/
theorem long_endpoint_values {m : ℝ} (hm : 0 < m) (center : Space a → ℝ)
    (hcen : ∀ x ∈ P.region,
      |(P.coordinate x).2 - center (fun i => x (Fin.castAdd 2 i))| < ε ∧
      m ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    (hαβ : α < β)
    (hlong : 1 ≤ |(N.clockPower : ℝ) * (Real.log (chartAlong P V γ β).1 -
      Real.log (chartAlong P V γ α).1)|) :
    powerClockAlong N V γ α ≤ 4 * ε * |(N.clockPower : ℝ)| / m ∧
    powerClockAlong N V γ β ≤ 4 * ε * |(N.clockPower : ℝ)| / m := by
  set p := A.parameter V with hp
  have hα : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβ : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hτpos : ∀ s ∈ Icc α β, 0 < (chartAlong P V γ s).1 := fun s hs =>
    P.positive_clock _ (hreg s hs)
  have hB : 0 < N.amplitude p := by
    have := N.amplitude_positive _ (hreg α hα)
    rwa [append_castAdd_param] at this
  have hcen' : ∀ s ∈ Icc α β, |(chartAlong P V γ s).2 - center p| < ε ∧
      m ≤ |N.factor.value p (N.profiles.value p (chartAlong P V γ s).1 1)
        (chartAlong P V γ s).2| := by
    intro s hs
    have h := hcen _ (hreg s hs)
    rw [append_castAdd_param] at h
    exact h
  have hx : 0 < powerClockAlong N V γ α := mul_pos hB (Real.rpow_pos_of_pos (hτpos α hα) _)
  have hratio := powerClock_ratio N V γ α β hB (hτpos α hα) (hτpos β hβ)
  have hy : powerClockAlong N V γ β = powerClockAlong N V γ α *
      Real.exp ((N.clockPower : ℝ) * (Real.log (chartAlong P V γ β).1 -
        Real.log (chartAlong P V γ α).1)) := by
    rw [← hratio]; field_simp
  obtain ⟨h1, h2⟩ := le_two_abs_sub_of_ratio hx hy hlong
  have hinc := clock_increment_le N hlam V hV γ α β hγ hreg (fun s hs => (hcen' s hs).2) hα hβ
    hαβ.ne
  have hz : |(chartAlong P V γ β).2 - (chartAlong P V γ α).2| < 2 * ε := by
    have a1 := (hcen' α hα).1
    have a2 := (hcen' β hβ).1
    calc |(chartAlong P V γ β).2 - (chartAlong P V γ α).2|
        ≤ |(chartAlong P V γ β).2 - center p| + |center p - (chartAlong P V γ α).2| :=
          abs_sub_le _ _ _
      _ < ε + ε := by rw [abs_sub_comm (center p)]; exact add_lt_add a2 a1
      _ = 2 * ε := by ring
  have hl := abs_nonneg (N.clockPower : ℝ)
  have hd : |powerClockAlong N V γ β - powerClockAlong N V γ α| ≤ 2 * ε * |(N.clockPower : ℝ)| / m := by
    rw [le_div_iff₀ hm]; nlinarith
  constructor
  · calc powerClockAlong N V γ α ≤ 2 * |powerClockAlong N V γ β - powerClockAlong N V γ α| := h1
      _ ≤ 2 * (2 * ε * |(N.clockPower : ℝ)| / m) := by linarith
      _ = 4 * ε * |(N.clockPower : ℝ)| / m := by ring
  · calc powerClockAlong N V γ β ≤ 2 * |powerClockAlong N V γ β - powerClockAlong N V γ α| := h2
      _ ≤ 2 * (2 * ε * |(N.clockPower : ℝ)| / m) := by linarith
      _ = 4 * ε * |(N.clockPower : ℝ)| / m := by ring

#print axioms long_endpoint_values

end Hilbert16.BoxKernels
