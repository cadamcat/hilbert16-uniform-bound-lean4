import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.TerminalModels.ContactBoxForm
import Hilbert16.TerminalModels.ContactBoxRoom
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactChartBoxes
import Hilbert16.TerminalModels.ContactChartPieces
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.TerminalStateBinPieces
/-! # A frame for one contact chart before the later tolerance

The contact width and the chart room are fixed before `η`. The new exponent
is 1, the factor radius is twice the chart room, and the nozero margin is
the value at that fixed width. A later tolerance only chooses a thinner bin
and the state centers.
Source: 09-subdivision.tex:113–146,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A smaller positive bin only improves the scaled nozero margin. -/
theorem contact_margin_le_bin {q width ρ : ℝ} (hwidth : 0 < width) (hρ : 0 < ρ)
    (hle : ρ ≤ width) :
    min (1 : ℝ) ((1 + width) ^ q) ≤ min 1 ((1 + ρ) ^ q) := by
  have h1ρ : (1 : ℝ) ≤ 1 + ρ := by linarith
  have h1w : (1 : ℝ) ≤ 1 + width := by linarith
  by_cases hq : 0 ≤ q
  · rw [min_eq_left (Real.one_le_rpow h1w hq), min_eq_left (Real.one_le_rpow h1ρ hq)]
  · have hq' : q < 0 := lt_of_not_ge hq
    have hρpos : 0 < 1 + ρ := by linarith
    have hpow : (1 + width) ^ q ≤ (1 + ρ) ^ q :=
      Real.rpow_le_rpow_of_nonpos hρpos (by linarith : 1 + ρ ≤ 1 + width) hq'.le
    have hwle : (1 + width) ^ q ≤ 1 := by
      simpa [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h1w hq'.le
    have hρle : (1 + ρ) ^ q ≤ 1 := by
      simpa [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h1ρ hq'.le
    rw [min_eq_right hwle, min_eq_right hρle]
    exact hpow

/-- One supplied contact chart determines a frame before every later tolerance.
State bins of width `η` meet that frame. The ordinary inputs and the profile
coefficients stay globally subanalytic hypotheses. -/
theorem exists_contact_chart_bin_frame {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p)
    (hordinary : ∀ k, GloballySubanalyticOn B (fun p => N.factor.ordinary p k))
    (hcoeff : ∀ j, GloballySubanalyticOn B (fun p => N.profiles.coefficient j p))
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    (chartRoom : ℝ) (hroom : 0 < chartRoom)
    (hball : ball (Fin.snoc chartCenter (0 : ℂ)) (4 * chartRoom) ⊆
      (contactEulerField ((N.clockPower : ℝ) - 1)
        (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
        N.factor.field).domain)
    (width : ℝ) (hwidth : 0 < width)
    (hnozero : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ P.region,
      c₀ ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    ∃ F : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η ∧ ρ ≤ width ∧
        ∃ D : ScalarPieceSubdivision
          (contactChartPiece N hc hcpos ρ hordinary hcoeff chartCenter hroom),
          ∀ k, ∃ center : ℝ,
            (∀ x ∈ (D.piece k).region,
              |((D.piece k).coordinate x).2 - center| < η) ∧
              ∃ N' : TerminalBoxForm (D.piece k) η, N'.FitsFrame F := by
  obtain ⟨c₀, hc₀, hbaseBound⟩ := hnozero
  let qv : ℝ := (N.clockPower : ℝ) - 1
  let margin : ℝ := c₀ * min 1 ((1 + width) ^ qv)
  let F : TerminalAnalyticFrame := {
    clockPowers := {(1 : ℚ)}
    statePowers := ∅
    profilePowers := ({((1 : ℚ), (0 : ℚ))} : Finset (ℚ × ℚ))
    profileCountBound := 1
    argumentCountBound := N.factor.ordinaryCount + N.profiles.count + 2
    analyticBound := 2 * N.factor.field.bound
    analyticBound_positive := mul_pos (by norm_num : (0 : ℝ) < 2) N.factor.field.bound_positive
    room := 2 * chartRoom
    room_positive := mul_pos (by norm_num : (0 : ℝ) < 2) hroom
    regularMargin := margin
    regularMargin_positive := by
      dsimp only [margin, qv]
      exact mul_pos hc₀
        (lt_min one_pos (Real.rpow_pos_of_pos (by linarith) _))
    rateMargin := 1
    rateMargin_positive := by norm_num }
  refine ⟨F, ?_⟩
  intro η hη _hηε
  let ρ : ℝ := min η width
  have hρ0 : 0 < ρ := lt_min hη hwidth
  have hρη : ρ ≤ η := min_le_left _ _
  have hρw : ρ ≤ width := min_le_right _ _
  let Q := contactChartPiece N hc hcpos ρ hordinary hcoeff chartCenter hroom
  obtain ⟨factor, hcount, hradius, hfield, hscalar, hfactorRoom, hnew⟩ :=
    exists_contact_chart_factor_on_piece N hc hcpos chartCenter chartRoom hroom hball
  obtain ⟨c₁, _hc₁, hc₁formula, hvalueBound⟩ := hnew c₀ hc₀ hbaseBound
  have hcoord : Q.coordinate = (contactClockPiece P hc ρ).coordinate := rfl
  have hsc : Q.scalar = (contactClockPiece P hc ρ).scalar := rfl
  let box : TerminalBoxForm Q η := {
    profiles := relativeClockProfile c
    pure_time := fun _ => rfl
    factor := factor
    amplitude := fun p => N.amplitude p * (c p) ^ ((N.clockPower : ℝ) - 1)
    amplitude_positive := fun x hx => by
      rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff chartCenter hroom] at hx
      exact mul_pos (N.amplitude_positive x hx.1.1)
        (Real.rpow_pos_of_pos (hcpos _ hx.1.2.1) _)
    clockPower := 1
    profile_small := fun x hx j => by
      rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff chartCenter hroom] at hx
      rw [hcoord]
      have hsmall := contactClockPiece_small_argument P hc hcpos ρ x hx.1
      rw [relativeClockProfile_value]
      have hpos : 0 < ((contactClockPiece P hc ρ).coordinate x).1 /
          c (fun i => x (Fin.castAdd 2 i)) := hsmall.1
      rw [abs_of_pos hpos]
      exact lt_of_lt_of_le hsmall.2 hρη
    room := fun x hx => by
      rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff chartCenter hroom] at hx
      exact hfactorRoom x hx
    identity := fun x hx => by
      rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff chartCenter hroom] at hx
      rw [hcoord, hsc]
      have hs := hscalar x hx
      dsimp only at hs
      dsimp only
      rw [hs, relativeClockProfile_value, Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one]
      congr 1
    alternative := by
      refine Or.inl ⟨c₁, ?_, fun x hx => ?_⟩
      · rw [hc₁formula hρ0]
        exact mul_pos hc₀
          (lt_min one_pos (Real.rpow_pos_of_pos (by linarith [hρ0]) _))
      · rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff chartCenter hroom] at hx
        exact hvalueBound x hx }
  have hprofiles : box.profiles.FitsFrame F := by
    dsimp only [box, F]
    refine ⟨le_rfl, ?_⟩
    intro j
    simp only [relativeClockProfile]
    exact Finset.mem_singleton_self _
  have hfactor : box.factor.FitsFrame F := by
    dsimp only [box, F]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcount]
      simp only [relativeClockProfile]
      omega
    · rw [hfield]
    · rw [hradius]
  have hclock : box.clockPower ∈ F.clockPowers := by
    dsimp only [box, F]
    exact Finset.mem_singleton_self _
  have hmarginLe : F.regularMargin ≤ c₁ := by
    rw [hc₁formula hρ0]
    dsimp only [F, margin, qv]
    exact mul_le_mul_of_nonneg_left (contact_margin_le_bin hwidth hρ0 hρw) hc₀.le
  have hboxBound : ∀ x ∈ Q.region,
      c₁ ≤ |box.factor.value (fun j => x (Fin.castAdd 2 j))
        (box.profiles.value (fun j => x (Fin.castAdd 2 j)) (Q.coordinate x).1 1)
        (Q.coordinate x).2| := by
    intro x hx
    rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff chartCenter hroom] at hx
    dsimp only [box]
    rw [hcoord]
    exact hvalueBound x hx
  obtain ⟨D, hD⟩ := exists_terminalBox_stateBinSubdivision box hη
  refine ⟨ρ, hρ0, hρη, hρw, D, ?_⟩
  intro k
  obtain ⟨center, hpiece, hclose, -⟩ := hD k
  have hcoordBin : (D.piece k).coordinate = Q.coordinate := by
    rw [hpiece]
    rfl
  have hscalarBin : (D.piece k).scalar = Q.scalar := by
    rw [hpiece]
    rfl
  refine ⟨center, hclose, ?_⟩
  exact ⟨terminalBoxForm_restrict (D.subset k) hcoordBin hscalarBin box,
    terminalBox_subpiece_nozero_fits box (D.subset k) hcoordBin hscalarBin
      hprofiles hfactor hclock (fun _ => center) hclose hmarginLe hboxBound⟩

#print axioms contact_margin_le_bin
#print axioms exists_contact_chart_bin_frame

end Hilbert16.TerminalModels
