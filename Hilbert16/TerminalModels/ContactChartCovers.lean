import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.TerminalModels.TerminalStateBinPieces
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.TerminalModels.ContactChartFrames
/-! # Every contact chart of one bin, under one frame

The contact rooms choose finitely many charts, one width, and one room
before the later tolerance. The frame records exponent 1 and the nozero
margin at that width. A later tolerance only thins the bin and the state
centers. Overlapping charts are kept; density does not ask them to be
disjoint. Source: 09-subdivision.tex:113–146,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem contactClockPiece_hasLiteralChartAtlas {P : ScalarIdentityPiece A}
    {B : Set (Space a)} {c : Space a → ℝ} (hc : GloballySubanalyticOn B c) (ρ : ℝ)
    (hatlas : P.HasLiteralChartAtlas) :
    (contactClockPiece P hc ρ).HasLiteralChartAtlas :=
  hatlas.of_clock_sub (contactClockDomain P hc ρ).subset c
    (fun _ _ => Prod.ext (one_mul _) rfl)

/-- State bins of one contact chart meet a frame that already records
exponent 1, the doubled room, and the nozero margin at the fixed width. -/
theorem contactChart_bins_fit_frame {P : ScalarIdentityPiece A} {ε η ρ : ℝ}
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
    (width : ℝ) (hwidth : 0 < width) (F : TerminalAnalyticFrame) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hbaseBound : ∀ x ∈ P.region,
      c₀ ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    (hclocks : (1 : ℚ) ∈ F.clockPowers) (hprofCount : 1 ≤ F.profileCountBound)
    (hprofPow : ((1 : ℚ), (0 : ℚ)) ∈ F.profilePowers)
    (hargs : N.factor.ordinaryCount + N.profiles.count + 2 ≤ F.argumentCountBound)
    (hanalytic : 2 * N.factor.field.bound ≤ F.analyticBound)
    (hroomF : F.room ≤ 2 * chartRoom)
    (hmargin : F.regularMargin ≤ c₀ * min 1 ((1 + width) ^ ((N.clockPower : ℝ) - 1)))
    (hη : 0 < η) (hρ0 : 0 < ρ) (hρη : ρ ≤ η) (hρw : ρ ≤ width) :
    ∃ D : ScalarPieceSubdivision
        (contactChartPiece N hc hcpos ρ hordinary hcoeff chartCenter hroom),
      ∀ k,
        ((contactClockPiece P hc ρ).HasLiteralChartAtlas → (D.piece k).HasLiteralChartAtlas) ∧
        ∃ center : ℝ,
          (∀ x ∈ (D.piece k).region, |((D.piece k).coordinate x).2 - center| < η) ∧
            ∃ N' : TerminalBoxForm (D.piece k) η, N'.FitsFrame F := by
  let Q := contactChartPiece N hc hcpos ρ hordinary hcoeff chartCenter hroom
  obtain ⟨factor, hcount, hradius, hfield, hscalar, hfactorRoom, hnew⟩ :=
    exists_contact_chart_factor_on_piece (ρ := ρ) N hc hcpos chartCenter chartRoom hroom hball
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
    dsimp only [box]
    refine ⟨?_, ?_⟩
    · simpa only [relativeClockProfile] using hprofCount
    · intro j
      simpa only [relativeClockProfile] using hprofPow
  have hfactor : box.factor.FitsFrame F := by
    dsimp only [box]
    refine ⟨?_, ?_, ?_⟩
    · apply le_trans ?_ hargs
      rw [hcount]
      simp only [relativeClockProfile]
      omega
    · rw [hfield]
      exact hanalytic
    · rw [hradius]
      exact hroomF
  have hclock : box.clockPower ∈ F.clockPowers := by
    dsimp only [box]
    exact hclocks
  have hmarginLe : F.regularMargin ≤ c₁ := by
    rw [hc₁formula hρ0]
    exact le_trans hmargin
      (mul_le_mul_of_nonneg_left (contact_margin_le_bin hwidth hρ0 hρw) hc₀.le)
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
  refine ⟨D, ?_⟩
  intro k
  obtain ⟨center, hpiece, hclose, -⟩ := hD k
  have hcoordBin : (D.piece k).coordinate = Q.coordinate := by
    rw [hpiece]
    rfl
  have hscalarBin : (D.piece k).scalar = Q.scalar := by
    rw [hpiece]
    rfl
  refine ⟨fun hatlas => hatlas.mono (fun x hx => ?_)
    (fun x _ => congrFun (hcoordBin.trans hcoord) x), center, hclose, ?_⟩
  · rw [contactClockPiece_region_eq hc ρ]
    have hxQ := D.subset k hx
    rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff chartCenter hroom] at hxQ
    exact hxQ.1
  · exact ⟨terminalBoxForm_restrict (D.subset k) hcoordBin hscalarBin box,
      terminalBox_subpiece_nozero_fits box (D.subset k) hcoordBin hscalarBin
        hprofiles hfactor hclock (fun _ => center) hclose hmarginLe hboxBound⟩

end Hilbert16.TerminalModels
