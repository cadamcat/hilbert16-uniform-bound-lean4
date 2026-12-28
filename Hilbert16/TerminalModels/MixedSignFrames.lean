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
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.TerminalModels.ChartClockBounds
import Hilbert16.TerminalModels.ChartClockBoxes
import Hilbert16.TerminalModels.ChartClockFloorFrames
import Hilbert16.TerminalModels.ChartClockFloors
import Hilbert16.TerminalModels.ContactBoxForm
import Hilbert16.TerminalModels.ContactBoxRoom
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactChartCovers
import Hilbert16.TerminalModels.ContactChartPieces
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.JoinedPositiveFrames
import Hilbert16.TerminalModels.MixedSignSmall
import Hilbert16.TerminalModels.RatioClockBands
import Hilbert16.TerminalModels.TerminalFrameMono
import Hilbert16.TerminalModels.TerminalStateBinPieces
/-! # State bins of the mixed-sign all-small cut

The original nozero data determine the frame before any later tolerance.
On the all-small cut, state bins of width `η` place that cut inside the
frame. A contact clock piece, once its ordinary inputs and coefficients are
subanalytic, has chart state bins in a frame that already records exponent `1`.
Source: 09-subdivision.tex:113–146,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- State bins of the all-small cut meet the original nozero frame. The
frame is chosen before the later tolerance. The center may depend on `η`. -/
theorem exists_mixed_sign_small_bin_frame {P : ScalarIdentityPiece A} {ε : ℝ}
    (hε : 0 < ε) (N : TerminalBoxForm P ε) (c : ℝ) (hc : 0 < c)
    (hbound : ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    ∃ F : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε →
      ∃ D : ScalarPieceSubdivision (mixedSignSmallPiece N η), ∀ k, ∃ center : ℝ,
        (∀ x ∈ (D.piece k).region, |((D.piece k).coordinate x).2 - center| < η) ∧
          ∃ N' : TerminalBoxForm (D.piece k) η, N'.FitsFrame F := by
  obtain ⟨F, hprofiles, hfactor, hclock, hmargin⟩ :=
    exists_terminalBox_nozero_frame N c hc
  refine ⟨F, ?_⟩
  intro η hη _hηε
  let Q := mixedSignSmallPiece N η
  let Nη : TerminalBoxForm Q η :=
    terminalBoxForm_shrink_nozero (fun _ hx => hx.1) rfl rfl N
      (fun x hx j => mixedSignSmall_profile_lt hε hη N hx j) ⟨c, hc, hbound⟩
  obtain ⟨D, hD⟩ := exists_terminalBox_stateBinSubdivision Nη hη
  refine ⟨D, ?_⟩
  intro k
  obtain ⟨center, hpiece, hclose, -⟩ := hD k
  have hcoord : (D.piece k).coordinate = Q.coordinate := by
    rw [hpiece]
    rfl
  have hscalar : (D.piece k).scalar = Q.scalar := by
    rw [hpiece]
    rfl
  exact ⟨center, hclose,
    ⟨terminalBoxForm_restrict (D.subset k) hcoord hscalar Nη,
      terminalBox_subpiece_nozero_fits Nη (D.subset k) hcoord hscalar
        hprofiles hfactor hclock (fun _ => center) hclose (le_of_eq hmargin)
        (fun x hx => hbound x hx.1)⟩⟩

/-- Chart state bins of one contact clock piece meet a supplied frame.
The frame already records exponent `1`, the doubled room, and the nozero
margin at the fixed contact width. Ordinary inputs and coefficients are
subanalytic on the baseline's parameter base. -/
theorem exists_contact_clock_bin_frame {P : ScalarIdentityPiece A} {ε η ρ width chartRoom : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p)
    (hordinary : ∀ k, GloballySubanalyticOn B (fun p => N.factor.ordinary p k))
    (hcoeff : ∀ j, GloballySubanalyticOn B (fun p => N.profiles.coefficient j p))
    {nchart : ℕ}
    (chartCenter : Fin nchart →
      ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    (hchartRoom : 0 < chartRoom)
    (hcenters : ∀ j, chartCenter j ∈ closedBall N.factor.center (3 * N.factor.radius / 2) ∧
      ball (Fin.snoc (chartCenter j) (0 : ℂ)) (4 * chartRoom) ⊆
        (contactEulerField ((N.clockPower : ℝ) - 1)
          (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
          N.factor.field).domain)
    (hcover : ∀ y ∈ ball N.factor.center N.factor.radius, ∀ s : ℝ, |s| < width →
      ∃ j, (Fin.snoc (fun k => y k * ((1 + s) ^
          (- boxContactWeight (o := N.factor.ordinaryCount) N.profiles k) : ℝ))
          (s : ℂ) : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1 + 1)) ∈
        ball (Fin.snoc (chartCenter j) (0 : ℂ)) chartRoom)
    (hwidth : 0 < width) (G : TerminalAnalyticFrame) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hbound : ∀ x ∈ P.region,
      c₀ ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    (hclock1 : (1 : ℚ) ∈ G.clockPowers) (hprofBound : 1 ≤ G.profileCountBound)
    (hprofPow : ((1 : ℚ), (0 : ℚ)) ∈ G.profilePowers)
    (hargs : N.factor.ordinaryCount + N.profiles.count + 2 ≤ G.argumentCountBound)
    (hanalytic : 2 * N.factor.field.bound ≤ G.analyticBound)
    (hroomG : G.room ≤ 2 * chartRoom)
    (hmargin : G.regularMargin ≤ c₀ * min 1 ((1 + width) ^ ((N.clockPower : ℝ) - 1)))
    (hη : 0 < η) (hρ0 : 0 < ρ) (hρη : ρ ≤ η) (hρw : ρ ≤ width) :
    ∃ D : ScalarPieceSubdivision (contactClockPiece P hc ρ), ∀ k,
      ((contactClockPiece P hc ρ).HasLiteralChartAtlas → (D.piece k).HasLiteralChartAtlas) ∧
      ∃ center : ℝ,
        (∀ x ∈ (D.piece k).region, |((D.piece k).coordinate x).2 - center| < η) ∧
          ∃ N' : TerminalBoxForm (D.piece k) η, N'.FitsFrame G := by
  classical
  let contactPiece := contactClockPiece P hc ρ
  let Dchart : ScalarPieceSubdivision contactPiece := {
    count := nchart
    piece := fun j =>
      contactChartPiece N hc hcpos ρ hordinary hcoeff (chartCenter j) hchartRoom
    subset := fun j x hx => by
      rw [show contactPiece.region = (contactClockPiece P hc ρ).region from rfl]
      rw [contactClockPiece_region_eq hc ρ]
      rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff
        (chartCenter j) hchartRoom] at hx
      exact hx.1
    dense := fun p z hz => by
      rw [show contactPiece.region = (contactClockPiece P hc ρ).region from rfl] at hz
      rw [contactClockPiece_region_eq hc ρ] at hz
      obtain ⟨j, hj⟩ := contactBin_some_chart (ρ := ρ) (width := width)
        (room := chartRoom) N hc hcpos chartCenter hcover hρw
        (Fin.append p (planeCoordinates z)) hz
      refine mem_iUnion.mpr ⟨j, subset_closure ?_⟩
      rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff
        (chartCenter j) hchartRoom]
      exact ⟨hz, hj⟩ }
  have hbins (j : Fin nchart) :
      ∃ E : ScalarPieceSubdivision (Dchart.piece j), ∀ t,
        ((contactClockPiece P hc ρ).HasLiteralChartAtlas → (E.piece t).HasLiteralChartAtlas) ∧
        ∃ center : ℝ,
          (∀ x ∈ (E.piece t).region, |((E.piece t).coordinate x).2 - center| < η) ∧
            ∃ N' : TerminalBoxForm (E.piece t) η, N'.FitsFrame G :=
    contactChart_bins_fit_frame N hc hcpos hordinary hcoeff
      (chartCenter j) chartRoom hchartRoom (hcenters j).2 width hwidth G c₀ hc₀ hbound
      hclock1 hprofBound hprofPow hargs hanalytic hroomG hmargin
      hη hρ0 hρη hρw
  choose E hE using hbins
  let I := (j : Fin nchart) × Fin (E j).count
  let e := Fintype.equivFin I
  let Qk (t : Fin (Fintype.card I)) := (E (e.symm t).1).piece (e.symm t).2
  refine ⟨{
    count := Fintype.card I
    piece := Qk
    subset := fun t =>
      ((E (e.symm t).1).subset (e.symm t).2).trans (Dchart.subset (e.symm t).1)
    dense := ?_ }, ?_⟩
  · intro p z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (Dchart.dense p hz)
    obtain ⟨l, hl⟩ := mem_iUnion.mp ((E j).closure_subset p hj)
    refine mem_iUnion.mpr ⟨e ⟨j, l⟩, ?_⟩
    have hQ : Qk (e ⟨j, l⟩) = (E j).piece l :=
      congrArg (fun t : I => (E t.1).piece t.2) (e.symm_apply_apply ⟨j, l⟩)
    change z ∈ closure {w | Fin.append p (planeCoordinates w) ∈ (Qk (e ⟨j, l⟩)).region}
    rwa [hQ]
  · intro t
    obtain ⟨hatlas, center, hclose, hbox⟩ := hE (e.symm t).1 (e.symm t).2
    exact ⟨hatlas, center, hclose, hbox⟩

/-- A mixed-sign nozero box meets one frame on a subdivision of the original
piece. The frame is the original data plus the contact exponent `1`, chosen
before the later tolerance. All-small leaves keep the original clock. Contact
leaves use the ceiling when the power is positive and the floor when it is
negative. Ordinary inputs and coefficients are subanalytic on both bases. -/
theorem exists_mixed_sign_nozero_piece_frame {P : ScalarIdentityPiece A} {ε : ℝ}
    (hε : 0 < ε) (N : TerminalBoxForm P ε) (c : ℝ) (hc : 0 < c)
    (hbound : ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    (hne : 0 < N.profiles.count)
    (hordinaryPos : ∀ k, GloballySubanalyticOn (chartClockGoodBase P)
      (fun p => N.factor.ordinary p k))
    (hcoeffPos : ∀ j, GloballySubanalyticOn (chartClockGoodBase P)
      (fun p => N.profiles.coefficient j p))
    (hordinaryNeg : ∀ k, GloballySubanalyticOn (chartClockPositiveFloorBase P)
      (fun p => N.factor.ordinary p k))
    (hcoeffNeg : ∀ j, GloballySubanalyticOn (chartClockPositiveFloorBase P)
      (fun p => N.profiles.coefficient j p)) :
    ∃ G : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε →
      ∃ D : ScalarPieceSubdivision P, ∀ k,
        (P.HasLiteralChartAtlas → (D.piece k).HasLiteralChartAtlas) ∧
        ∃ center : ℝ,
          (∀ x ∈ (D.piece k).region, |((D.piece k).coordinate x).2 - center| < η) ∧
            ∃ N' : TerminalBoxForm (D.piece k) η, N'.FitsFrame G := by
  obtain ⟨width, chartRoom, nchart, chartCenter, hwidth, -, hchartRoom, hcenters, hcoverRooms⟩ :=
    terminalBox_contact_rooms N
  obtain ⟨_F, G, hprofiles, hfactor, hclockF, hmarginEq, hclockSub, hprofSub, hcountSub,
      hargsSub, hanalyticSub, hroomSub, hmarginSub, hclock1, hprofBound, hprofPow,
      hargs, hanalytic, hroomG, hmarginG⟩ :=
    joined_positive_contact_frame N c hc hne width chartRoom hwidth hchartRoom c hc
  refine ⟨G, ?_⟩
  intro η hη hηε
  classical
  let ρ : ℝ := min η width
  have hρ0 : 0 < ρ := lt_min hη hwidth
  have hρη : ρ ≤ η := min_le_left _ _
  have hρw : ρ ≤ width := min_le_right _ _
  let Qsmall := mixedSignSmallPiece N η
  let Nη : TerminalBoxForm Qsmall η :=
    terminalBoxForm_shrink_nozero (fun _ hx => hx.1) rfl rfl N
      (fun x hx j => mixedSignSmall_profile_lt hε hη N hx j) ⟨c, hc, hbound⟩
  obtain ⟨Dsmall, hDsmall⟩ := exists_terminalBox_stateBinSubdivision Nη hη
  have hsmallFit (t : Fin Dsmall.count) :
      (P.HasLiteralChartAtlas → (Dsmall.piece t).HasLiteralChartAtlas) ∧
      ∃ center : ℝ,
        (∀ x ∈ (Dsmall.piece t).region, |((Dsmall.piece t).coordinate x).2 - center| < η) ∧
          ∃ N' : TerminalBoxForm (Dsmall.piece t) η, N'.FitsFrame G := by
    obtain ⟨center, hpiece, hclose, -⟩ := hDsmall t
    have hcoord : (Dsmall.piece t).coordinate = Qsmall.coordinate := by
      rw [hpiece]
      rfl
    have hscalar : (Dsmall.piece t).scalar = Qsmall.scalar := by
      rw [hpiece]
      rfl
    have hfit :
        (terminalBoxForm_restrict (Dsmall.subset t) hcoord hscalar Nη).FitsFrame _F :=
      terminalBox_subpiece_nozero_fits Nη (Dsmall.subset t) hcoord hscalar
        hprofiles hfactor hclockF (fun _ => center) hclose (le_of_eq hmarginEq)
        (fun x hx => hbound x hx.1)
    exact ⟨fun hatlas => hatlas.mono (fun x hx => (Dsmall.subset t hx).1)
        (fun x _ => congrFun hcoord x),
      center, hclose, ⟨terminalBoxForm_restrict (Dsmall.subset t) hcoord hscalar Nη,
      terminalBox_fits_mono hfit hclockSub hprofSub hcountSub hargsSub hanalyticSub
        hroomSub hmarginSub⟩⟩
  let contactParent (j : Fin N.profiles.count) (baseline : ℝ) : ScalarIdentityPiece A :=
    if _ : 0 < (N.profiles.clockPower j : ℝ) then
      contactClockPiece P
        (scaledCeiling_definable (chartClockCeiling_definable P) baseline) ρ
    else
      contactClockPiece P
        (scaledCeiling_definable (chartClockFloor_positive_definable P) baseline) ρ
  have hfamily (j : Fin N.profiles.count) :
      ∃ (q : ℕ) (k : Fin q → ℝ)
        (E : ∀ i, ScalarPieceSubdivision (contactParent j (k i))),
        (∀ i, 0 < k i) ∧
          (∀ i t,
            (P.HasLiteralChartAtlas → ((E i).piece t).HasLiteralChartAtlas) ∧
            ∃ center : ℝ,
              (∀ x ∈ ((E i).piece t).region,
                |(((E i).piece t).coordinate x).2 - center| < η) ∧
                ∃ N' : TerminalBoxForm ((E i).piece t) η, N'.FitsFrame G) ∧
          ∀ x ∈ P.region,
            (0 < (N.profiles.clockPower j : ℝ) →
              chartParameters x ∈ chartClockGoodBase P →
              mixedProfileThreshold ε η (N.profiles.clockPower j) ≤
                chartClock P x / chartClockCeiling P (chartParameters x) →
              chartClock P x / chartClockCeiling P (chartParameters x) ≤ 1 →
              ∃ i, x ∈ (contactParent j (k i)).region) ∧
            ((N.profiles.clockPower j : ℝ) < 0 →
              chartParameters x ∈ chartClockPositiveFloorBase P →
              1 ≤ chartClock P x / chartClockFloor P (chartParameters x) →
              chartClock P x / chartClockFloor P (chartParameters x) ≤
                mixedProfileThreshold ε η (N.profiles.clockPower j) →
              ∃ i, x ∈ (contactParent j (k i)).region) := by
    obtain ⟨q, k, hk, hcov⟩ := exists_mixed_sign_profile_contact hε hη hηε hρ0 N j
    rcases terminalBox_profile_clock_sign N j with hpos | hneg
    · have hbin (i : Fin q) :
          ∃ E : ScalarPieceSubdivision (contactParent j (k i)), ∀ t,
            (P.HasLiteralChartAtlas → (E.piece t).HasLiteralChartAtlas) ∧
            ∃ center : ℝ,
              (∀ x ∈ (E.piece t).region, |((E.piece t).coordinate x).2 - center| < η) ∧
                ∃ N' : TerminalBoxForm (E.piece t) η, N'.FitsFrame G := by
        obtain ⟨D, hD⟩ := exists_contact_clock_bin_frame N
          (scaledCeiling_definable (chartClockCeiling_definable P) (k i))
          (fun p hp => mul_pos (hk i) (chartClockCeiling_pos P hp))
          hordinaryPos hcoeffPos chartCenter hchartRoom hcenters hcoverRooms hwidth G c hc
          hbound hclock1 hprofBound hprofPow hargs hanalytic hroomG hmarginG hη hρ0 hρη hρw
        have hD' : ∃ E : ScalarPieceSubdivision
            (contactClockPiece P
              (scaledCeiling_definable (chartClockCeiling_definable P) (k i)) ρ),
            ∀ t, (P.HasLiteralChartAtlas → (E.piece t).HasLiteralChartAtlas) ∧
              ∃ center : ℝ,
                (∀ x ∈ (E.piece t).region, |((E.piece t).coordinate x).2 - center| < η) ∧
                  ∃ N' : TerminalBoxForm (E.piece t) η, N'.FitsFrame G :=
          ⟨D, fun t => ⟨fun hatlas => (hD t).1 (contactClockPiece_hasLiteralChartAtlas
              (scaledCeiling_definable (chartClockCeiling_definable P) (k i)) ρ hatlas),
            (hD t).2⟩⟩
        have hparent :
            contactClockPiece P
                (scaledCeiling_definable (chartClockCeiling_definable P) (k i)) ρ =
              contactParent j (k i) := by
          simp only [contactParent]
          rw [dite_eq_left hpos]
        rw [hparent] at hD'
        exact hD'
      choose E hE using hbin
      refine ⟨q, k, E, hk, fun i t => hE i t, fun x hx => ⟨?_, ?_⟩⟩
      · intro _ hp hlo hhi
        obtain ⟨i, hi⟩ := (hcov x hx).1 hpos hp hlo hhi
        refine ⟨i, ?_⟩
        have hparent :
            contactParent j (k i) =
              contactClockPiece P
                (scaledCeiling_definable (chartClockCeiling_definable P) (k i)) ρ := by
          simp only [contactParent]
          rw [dite_eq_left hpos]
        rw [hparent]
        exact hi
      · intro hr
        exact absurd hr (lt_asymm hpos)
    · have hbin (i : Fin q) :
          ∃ E : ScalarPieceSubdivision (contactParent j (k i)), ∀ t,
            (P.HasLiteralChartAtlas → (E.piece t).HasLiteralChartAtlas) ∧
            ∃ center : ℝ,
              (∀ x ∈ (E.piece t).region, |((E.piece t).coordinate x).2 - center| < η) ∧
                ∃ N' : TerminalBoxForm (E.piece t) η, N'.FitsFrame G := by
        obtain ⟨D, hD⟩ := exists_contact_clock_bin_frame N
          (scaledCeiling_definable (chartClockFloor_positive_definable P) (k i))
          (fun p hp => mul_pos (hk i) hp.2)
          hordinaryNeg hcoeffNeg chartCenter hchartRoom hcenters hcoverRooms hwidth G c hc
          hbound hclock1 hprofBound hprofPow hargs hanalytic hroomG hmarginG hη hρ0 hρη hρw
        have hD' : ∃ E : ScalarPieceSubdivision
            (contactClockPiece P
              (scaledCeiling_definable (chartClockFloor_positive_definable P) (k i)) ρ),
            ∀ t, (P.HasLiteralChartAtlas → (E.piece t).HasLiteralChartAtlas) ∧
              ∃ center : ℝ,
                (∀ x ∈ (E.piece t).region, |((E.piece t).coordinate x).2 - center| < η) ∧
                  ∃ N' : TerminalBoxForm (E.piece t) η, N'.FitsFrame G :=
          ⟨D, fun t => ⟨fun hatlas => (hD t).1 (contactClockPiece_hasLiteralChartAtlas
              (scaledCeiling_definable (chartClockFloor_positive_definable P) (k i)) ρ hatlas),
            (hD t).2⟩⟩
        have hparent :
            contactClockPiece P
                (scaledCeiling_definable (chartClockFloor_positive_definable P) (k i)) ρ =
              contactParent j (k i) := by
          simp only [contactParent]
          rw [dite_eq_right (lt_asymm hneg)]
        rw [hparent] at hD'
        exact hD'
      choose E hE using hbin
      refine ⟨q, k, E, hk, fun i t => hE i t, fun x hx => ⟨?_, ?_⟩⟩
      · intro hr
        exact absurd hr (lt_asymm hneg)
      · intro _ hp hlo hhi
        obtain ⟨i, hi⟩ := (hcov x hx).2 hneg hp hlo hhi
        refine ⟨i, ?_⟩
        have hparent :
            contactParent j (k i) =
              contactClockPiece P
                (scaledCeiling_definable (chartClockFloor_positive_definable P) (k i)) ρ := by
          simp only [contactParent]
          rw [dite_eq_right (lt_asymm hneg)]
        rw [hparent]
        exact hi
  choose q k E hk hfit hcov using hfamily
  have hparentSub (j : Fin N.profiles.count) (baseline : ℝ) :
      (contactParent j baseline).region ⊆ P.region := by
    intro x hx
    by_cases hpos : 0 < (N.profiles.clockPower j : ℝ)
    · have hpiece :
          contactParent j baseline =
            contactClockPiece P
              (scaledCeiling_definable (chartClockCeiling_definable P) baseline) ρ := by
        simp only [contactParent]
        rw [dite_eq_left hpos]
      rw [hpiece] at hx
      rw [contactClockPiece_region_eq
        (scaledCeiling_definable (chartClockCeiling_definable P) baseline) ρ] at hx
      exact hx.1
    · have hpiece :
          contactParent j baseline =
            contactClockPiece P
              (scaledCeiling_definable (chartClockFloor_positive_definable P) baseline) ρ := by
        simp only [contactParent]
        rw [dite_eq_right hpos]
      rw [hpiece] at hx
      rw [contactClockPiece_region_eq
        (scaledCeiling_definable (chartClockFloor_positive_definable P) baseline) ρ] at hx
      exact hx.1
  let I := Sum (Fin Dsmall.count)
    (Σ j : Fin N.profiles.count, Σ i : Fin (q j), Fin ((E j i).count))
  let e := Fintype.equivFin I
  let pick (s : I) : ScalarIdentityPiece A :=
    match s with
    | Sum.inl t => Dsmall.piece t
    | Sum.inr s => (E s.1 s.2.1).piece s.2.2
  let Qk (t : Fin (Fintype.card I)) : ScalarIdentityPiece A := pick (e.symm t)
  let D : ScalarPieceSubdivision P := {
    count := Fintype.card I
    piece := Qk
    subset := fun t x hx => by
      cases hs : e.symm t with
      | inl s =>
        have hx' : x ∈ (Dsmall.piece s).region := by
          simpa [Qk, pick, hs] using hx
        exact (Dsmall.subset s hx').1
      | inr s =>
        have hx' : x ∈ ((E s.1 s.2.1).piece s.2.2).region := by
          simpa [Qk, pick, hs] using hx
        exact hparentSub s.1 (k s.1 s.2.1) ((E s.1 s.2.1).subset s.2.2 hx')
    dense := fun p z hz => by
      let x := Fin.append p (planeCoordinates z)
      have hxP : x ∈ P.region := hz
      rcases mixedSign_small_or_contact_ratio N hxP with hsmall | ⟨j, hbranch⟩
      · have hxQ : x ∈ Qsmall.region := hsmall
        obtain ⟨t, ht⟩ := mem_iUnion.mp (Dsmall.dense p hxQ)
        refine mem_iUnion.mpr ⟨e (Sum.inl t), ?_⟩
        have hQ : Qk (e (Sum.inl t)) = Dsmall.piece t :=
          congrArg pick (e.symm_apply_apply (Sum.inl t))
        change z ∈ closure {w | Fin.append p (planeCoordinates w) ∈ (Qk (e (Sum.inl t))).region}
        rwa [hQ]
      · rcases hbranch with hpos | hneg
        · obtain ⟨i, hi⟩ :=
            (hcov j x hxP).1 hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2
          obtain ⟨t, ht⟩ := mem_iUnion.mp ((E j i).dense p hi)
          refine mem_iUnion.mpr ⟨e (Sum.inr ⟨j, i, t⟩), ?_⟩
          have hQ : Qk (e (Sum.inr ⟨j, i, t⟩)) = (E j i).piece t :=
            congrArg pick (e.symm_apply_apply (Sum.inr ⟨j, i, t⟩))
          change z ∈ closure
            {w | Fin.append p (planeCoordinates w) ∈ (Qk (e (Sum.inr ⟨j, i, t⟩))).region}
          rwa [hQ]
        · obtain ⟨i, hi⟩ :=
            (hcov j x hxP).2 hneg.1 hneg.2.1 hneg.2.2.1 hneg.2.2.2
          obtain ⟨t, ht⟩ := mem_iUnion.mp ((E j i).dense p hi)
          refine mem_iUnion.mpr ⟨e (Sum.inr ⟨j, i, t⟩), ?_⟩
          have hQ : Qk (e (Sum.inr ⟨j, i, t⟩)) = (E j i).piece t :=
            congrArg pick (e.symm_apply_apply (Sum.inr ⟨j, i, t⟩))
          change z ∈ closure
            {w | Fin.append p (planeCoordinates w) ∈ (Qk (e (Sum.inr ⟨j, i, t⟩))).region}
          rwa [hQ] }
  refine ⟨D, ?_⟩
  intro t
  cases hs : e.symm t with
  | inl s =>
    have hpiece : D.piece t = Dsmall.piece s := congrArg pick hs
    rw [hpiece]
    exact hsmallFit s
  | inr s =>
    have hpiece : D.piece t = (E s.1 s.2.1).piece s.2.2 := congrArg pick hs
    rw [hpiece]
    exact hfit s.1 s.2.1 s.2.2

#print axioms exists_mixed_sign_small_bin_frame
#print axioms exists_contact_clock_bin_frame
#print axioms exists_mixed_sign_nozero_piece_frame

end Hilbert16.TerminalModels
