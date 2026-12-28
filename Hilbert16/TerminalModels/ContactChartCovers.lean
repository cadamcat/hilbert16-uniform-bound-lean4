import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.TerminalModels.ContactBoxForm
import Hilbert16.TerminalModels.ContactBoxRoom
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactChartBoxes
import Hilbert16.TerminalModels.ContactChartFrames
import Hilbert16.TerminalModels.ContactChartPieces
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.TerminalStateBinPieces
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

/-- Finitely many contact charts, chosen with the room, cover the bin at
every later tolerance. State bins of those charts meet one frame. -/
theorem exists_contact_bin_chart_frame {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p)
    (hordinary : ∀ k, GloballySubanalyticOn B (fun p => N.factor.ordinary p k))
    (hcoeff : ∀ j, GloballySubanalyticOn B (fun p => N.profiles.coefficient j p))
    (hnozero : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ P.region,
      c₀ ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    ∃ F : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η ∧
        ∃ D : ScalarPieceSubdivision (contactClockPiece P hc ρ),
          ∀ k, ∃ center : ℝ,
            (∀ x ∈ (D.piece k).region,
              |((D.piece k).coordinate x).2 - center| < η) ∧
              ∃ N' : TerminalBoxForm (D.piece k) η, N'.FitsFrame F := by
  classical
  obtain ⟨width, room, count, chartCenter, hwidth, -, hroom, hcenters, hcover⟩ :=
    terminalBox_contact_rooms N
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
    room := 2 * room
    room_positive := mul_pos (by norm_num : (0 : ℝ) < 2) hroom
    regularMargin := margin
    regularMargin_positive := by
      dsimp only [margin, qv]
      exact mul_pos hc₀ (lt_min one_pos (Real.rpow_pos_of_pos (by linarith) _))
    rateMargin := 1
    rateMargin_positive := by norm_num }
  refine ⟨F, ?_⟩
  intro η hη _hηε
  let ρ : ℝ := min η width
  have hρ0 : 0 < ρ := lt_min hη hwidth
  have hρη : ρ ≤ η := min_le_left _ _
  have hρw : ρ ≤ width := min_le_right _ _
  let Dchart : ScalarPieceSubdivision (contactClockPiece P hc ρ) := {
    count := count
    piece := fun j =>
      contactChartPiece N hc hcpos ρ hordinary hcoeff (chartCenter j) hroom
    subset := fun j x hx => by
      rw [contactClockPiece_region_eq hc ρ]
      rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff (chartCenter j) hroom] at hx
      exact hx.1
    dense := fun p z hz => by
      rw [contactClockPiece_region_eq hc ρ] at hz
      obtain ⟨j, hj⟩ := contactBin_some_chart (ρ := ρ) (width := width) (room := room)
        N hc hcpos chartCenter hcover hρw (Fin.append p (planeCoordinates z)) hz
      refine mem_iUnion.mpr ⟨j, subset_closure ?_⟩
      rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff (chartCenter j) hroom]
      exact ⟨hz, hj⟩ }
  have hbins (j : Fin count) :
      ∃ E : ScalarPieceSubdivision (Dchart.piece j),
        ∀ k,
          ((contactClockPiece P hc ρ).HasLiteralChartAtlas → (E.piece k).HasLiteralChartAtlas) ∧
          ∃ center : ℝ,
            (∀ x ∈ (E.piece k).region, |((E.piece k).coordinate x).2 - center| < η) ∧
              ∃ N' : TerminalBoxForm (E.piece k) η, N'.FitsFrame F :=
    contactChart_bins_fit_frame N hc hcpos hordinary hcoeff (chartCenter j) room hroom
      (hcenters j).2 width hwidth F c₀ hc₀ hbaseBound
      (by dsimp only [F]; exact Finset.mem_singleton_self (1 : ℚ))
      (by dsimp only [F]; exact le_rfl)
      (by dsimp only [F]; exact Finset.mem_singleton_self ((1 : ℚ), (0 : ℚ)))
      (by dsimp only [F]; exact le_rfl)
      (by dsimp only [F]; exact le_rfl)
      (by dsimp only [F]; exact le_rfl)
      (by dsimp only [F, margin, qv]; exact le_rfl)
      hη hρ0 hρη hρw
  choose E hE using hbins
  let I := (j : Fin count) × Fin (E j).count
  let e := Fintype.equivFin I
  let Qk (k : Fin (Fintype.card I)) := (E (e.symm k).1).piece (e.symm k).2
  refine ⟨ρ, hρ0, hρη, {
    count := Fintype.card I
    piece := Qk
    subset := fun k =>
      ((E (e.symm k).1).subset (e.symm k).2).trans (Dchart.subset (e.symm k).1)
    dense := ?_ }, ?_⟩
  · intro p z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (Dchart.dense p hz)
    obtain ⟨l, hl⟩ := mem_iUnion.mp ((E j).closure_subset p hj)
    refine mem_iUnion.mpr ⟨e ⟨j, l⟩, ?_⟩
    have hQ : Qk (e ⟨j, l⟩) = (E j).piece l :=
      congrArg (fun t : I => (E t.1).piece t.2) (e.symm_apply_apply ⟨j, l⟩)
    change z ∈ closure {w | Fin.append p (planeCoordinates w) ∈ (Qk (e ⟨j, l⟩)).region}
    rwa [hQ]
  · intro k
    obtain ⟨-, center, hclose, hbox⟩ := hE (e.symm k).1 (e.symm k).2
    exact ⟨center, hclose, hbox⟩

#print axioms contactChart_bins_fit_frame
#print axioms exists_contact_bin_chart_frame

end Hilbert16.TerminalModels
