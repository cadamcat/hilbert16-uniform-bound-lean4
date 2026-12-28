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
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.TerminalModels.ChartClockBounds
import Hilbert16.TerminalModels.ChartClockBoxes
import Hilbert16.TerminalModels.ChartClockFloorFrames
import Hilbert16.TerminalModels.ContactBoxForm
import Hilbert16.TerminalModels.ContactBoxRoom
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactChartCovers
import Hilbert16.TerminalModels.ContactChartPieces
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.RatioClockBands
import Hilbert16.TerminalModels.TerminalFrameMono
import Hilbert16.TerminalModels.TerminalStateBinPieces
/-! # One frame for a positive chart clock

The original nozero data and one contact room determine the frame before any
later tolerance. The frame keeps the original clock power and profile powers,
and it adds the contact exponent `1`. On the bounded base, state bins of the
lower-ratio band and of the contact charts meet that frame. On the unbounded
base the same frame accepts the original box. Ordinary inputs and profile
coefficients stay hypotheses of the contact branch.
Source: 09-subdivision.tex:113–146,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The original nozero frame sits inside the contact frame. Both margins
and the room are the smaller of the two sources, and both exponent lists
are kept. -/
theorem joined_positive_contact_frame {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (c : ℝ) (hc : 0 < c) (hne : 0 < N.profiles.count)
    (width chartRoom : ℝ) (hwidth : 0 < width) (hchartRoom : 0 < chartRoom)
    (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ (F G : TerminalAnalyticFrame),
      N.profiles.FitsFrame F ∧ N.factor.FitsFrame F ∧
        N.clockPower ∈ F.clockPowers ∧ F.regularMargin = c ∧
        F.clockPowers ⊆ G.clockPowers ∧ F.profilePowers ⊆ G.profilePowers ∧
        F.profileCountBound ≤ G.profileCountBound ∧
        F.argumentCountBound ≤ G.argumentCountBound ∧
        F.analyticBound ≤ G.analyticBound ∧
        G.room ≤ F.room ∧ G.regularMargin ≤ F.regularMargin ∧
        (1 : ℚ) ∈ G.clockPowers ∧ 1 ≤ G.profileCountBound ∧
        ((1 : ℚ), (0 : ℚ)) ∈ G.profilePowers ∧
        N.factor.ordinaryCount + N.profiles.count + 2 ≤ G.argumentCountBound ∧
        2 * N.factor.field.bound ≤ G.analyticBound ∧
        G.room ≤ 2 * chartRoom ∧
        G.regularMargin ≤
          c₀ * min 1 ((1 + width) ^ ((N.clockPower : ℝ) - 1)) := by
  let qv : ℝ := (N.clockPower : ℝ) - 1
  let contactMargin : ℝ := c₀ * min 1 ((1 + width) ^ qv)
  let powers := (Finset.univ : Finset (Fin N.profiles.count)).image
    fun j => (N.profiles.clockPower j, N.profiles.statePower j)
  let F : TerminalAnalyticFrame := {
    clockPowers := {N.clockPower}
    statePowers := ∅
    profilePowers := powers
    profileCountBound := N.profiles.count
    argumentCountBound := N.factor.ordinaryCount + N.profiles.count + 1
    analyticBound := N.factor.field.bound
    analyticBound_positive := N.factor.field.bound_positive
    room := N.factor.radius
    room_positive := N.factor.radius_positive
    regularMargin := c
    regularMargin_positive := hc
    rateMargin := 1
    rateMargin_positive := by norm_num }
  let G : TerminalAnalyticFrame := {
    clockPowers := {N.clockPower} ∪ {(1 : ℚ)}
    statePowers := ∅
    profilePowers := powers ∪ {((1 : ℚ), (0 : ℚ))}
    profileCountBound := N.profiles.count
    argumentCountBound := N.factor.ordinaryCount + N.profiles.count + 2
    analyticBound := 2 * N.factor.field.bound
    analyticBound_positive :=
      mul_pos (by norm_num : (0 : ℝ) < 2) N.factor.field.bound_positive
    room := min N.factor.radius (2 * chartRoom)
    room_positive := lt_min N.factor.radius_positive
      (mul_pos (by norm_num : (0 : ℝ) < 2) hchartRoom)
    regularMargin := min c contactMargin
    regularMargin_positive := by
      dsimp only [contactMargin, qv]
      exact lt_min hc
        (mul_pos hc₀ (lt_min one_pos (Real.rpow_pos_of_pos (by linarith) _)))
    rateMargin := 1
    rateMargin_positive := by norm_num }
  have hprofiles : N.profiles.FitsFrame F := by
    refine ⟨le_rfl, ?_⟩
    intro j
    show (N.profiles.clockPower j, N.profiles.statePower j) ∈ powers
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hfactor : N.factor.FitsFrame F := ⟨le_rfl, le_rfl, le_rfl⟩
  have hclockF : N.clockPower ∈ F.clockPowers := Finset.mem_singleton_self _
  have hmarginEq : F.regularMargin = c := rfl
  have hclockSub : F.clockPowers ⊆ G.clockPowers := by
    show ({N.clockPower} : Finset ℚ) ⊆ {N.clockPower} ∪ {(1 : ℚ)}
    intro x hx
    exact Finset.mem_union_left _ hx
  have hprofSub : F.profilePowers ⊆ G.profilePowers := by
    show powers ⊆ powers ∪ {((1 : ℚ), (0 : ℚ))}
    intro x hx
    exact Finset.mem_union_left _ hx
  have hcountSub : F.profileCountBound ≤ G.profileCountBound := le_rfl
  have hargsSub : F.argumentCountBound ≤ G.argumentCountBound := by
    show N.factor.ordinaryCount + N.profiles.count + 1 ≤
      N.factor.ordinaryCount + N.profiles.count + 2
    omega
  have hanalyticSub : F.analyticBound ≤ G.analyticBound := by
    show N.factor.field.bound ≤ 2 * N.factor.field.bound
    exact le_mul_of_one_le_left N.factor.field.bound_positive.le (by norm_num : (1 : ℝ) ≤ 2)
  have hroomSub : G.room ≤ F.room := by
    show min N.factor.radius (2 * chartRoom) ≤ N.factor.radius
    exact min_le_left _ _
  have hmarginSub : G.regularMargin ≤ F.regularMargin := by
    show min c contactMargin ≤ c
    exact min_le_left _ _
  have hclock1 : (1 : ℚ) ∈ G.clockPowers := by
    show (1 : ℚ) ∈ {N.clockPower} ∪ {(1 : ℚ)}
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hprofBound : 1 ≤ G.profileCountBound := by
    show 1 ≤ N.profiles.count
    exact Nat.succ_le_of_lt hne
  have hprofPow : ((1 : ℚ), (0 : ℚ)) ∈ G.profilePowers := by
    show ((1 : ℚ), (0 : ℚ)) ∈ powers ∪ {((1 : ℚ), (0 : ℚ))}
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hargs : N.factor.ordinaryCount + N.profiles.count + 2 ≤
      G.argumentCountBound := le_rfl
  have hanalytic : 2 * N.factor.field.bound ≤ G.analyticBound := le_rfl
  have hroomG : G.room ≤ 2 * chartRoom := by
    show min N.factor.radius (2 * chartRoom) ≤ 2 * chartRoom
    exact min_le_right _ _
  have hmarginG : G.regularMargin ≤
      c₀ * min 1 ((1 + width) ^ ((N.clockPower : ℝ) - 1)) := by
    show min c contactMargin ≤ contactMargin
    exact min_le_right _ _
  exact ⟨F, G, hprofiles, hfactor, hclockF, hmarginEq, hclockSub, hprofSub,
    hcountSub, hargsSub, hanalyticSub, hroomSub, hmarginSub, hclock1, hprofBound,
    hprofPow, hargs, hanalytic, hroomG, hmarginG⟩

/-- Positive pure-time profiles meet one frame on the bounded chart clock and
on the unbounded chart clock. Contact charts use the supplied ordinary inputs
and coefficients. -/
theorem exists_positive_chart_clock_joined_frame {P : ScalarIdentityPiece A} {ε : ℝ}
    (hε : 0 < ε) (N : TerminalBoxForm P ε)
    (hpos : ∀ j, 0 < (N.profiles.clockPower j : ℝ))
    (c : ℝ) (hc : 0 < c)
    (hbound : ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    (hne : 0 < N.profiles.count)
    (hordinary : ∀ k, GloballySubanalyticOn (chartClockGoodBase P)
      (fun p => N.factor.ordinary p k))
    (hcoeff : ∀ j, GloballySubanalyticOn (chartClockGoodBase P)
      (fun p => N.profiles.coefficient j p)) :
    ∃ G : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε →
      (∃ D : ScalarPieceSubdivision
          (chartParameterPiece P (chartClockGoodBase_definable P)),
        ∀ k, ∃ center : ℝ,
          (∀ x ∈ (D.piece k).region, |((D.piece k).coordinate x).2 - center| < η) ∧
            ∃ N' : TerminalBoxForm (D.piece k) η, N'.FitsFrame G) ∧
      (∃ D : ScalarPieceSubdivision
          (chartParameterPiece P (chartClockUnboundedBase_definable P)),
        ∀ k, ∃ center : ℝ,
          (∀ x ∈ (D.piece k).region, |((D.piece k).coordinate x).2 - center| < η) ∧
            ∃ N' : TerminalBoxForm (D.piece k) η, N'.FitsFrame G) := by
  classical
  obtain ⟨width, chartRoom, nchart, chartCenter, hwidth, -, hchartRoom, hcenters, hcover⟩ :=
    terminalBox_contact_rooms N
  obtain ⟨F, G, hprofiles, hfactor, hclockF, hmarginEq, hclockSub, hprofSub, hcountSub,
      hargsSub, hanalyticSub, hroomSub, hmarginSub, hclock1, hprofBound, hprofPow,
      hargs, hanalytic, hroomG, hmarginG⟩ :=
    joined_positive_contact_frame N c hc hne width chartRoom hwidth hchartRoom c hc
  refine ⟨G, ?_⟩
  intro η hη _hηε
  obtain ⟨θ, hθ0, hθ⟩ := exists_positive_profile_ratio N.profiles hε hη hne
  let ρ : ℝ := min η width
  have hρ0 : 0 < ρ := lt_min hη hwidth
  have hρη : ρ ≤ η := min_le_left _ _
  have hρw : ρ ≤ width := min_le_right _ _
  obtain ⟨q, k, hk, hcoverClock⟩ := exists_ceiling_contact_cover_le P
    (chartClockCeiling_definable P) (fun p hp => chartClockCeiling_pos P hp)
    (θ := θ) (ρ := ρ) hθ0 hρ0
  let Qgood := chartParameterPiece P (chartClockGoodBase_definable P)
  let ratioPiece := ratioClockPiece P (chartClockCeiling_definable P) 0 θ
  let baseline (i : Fin q) :=
    scaledCeiling_definable (chartClockCeiling_definable P) (k i)
  let contactPiece (i : Fin q) := contactClockPiece P (baseline i) ρ
  have hratioBins :
      ∃ E : ScalarPieceSubdivision ratioPiece, ∀ t, ∃ center : ℝ,
        (∀ x ∈ (E.piece t).region, |((E.piece t).coordinate x).2 - center| < η) ∧
          ∃ N' : TerminalBoxForm (E.piece t) η, N'.FitsFrame G := by
    let Nlo : TerminalBoxForm ratioPiece η :=
      terminalBoxForm_shrink_nozero (fun _ hx => hx.1) rfl rfl N
        (fun x hx j => terminalBox_profiles_small_on_ratio hε hη N hpos
          (chartClockCeiling_definable P) (fun p hp => chartClockCeiling_pos P hp)
          (fun p hp j => terminalBox_chartClock_profile_bound N hpos hp j) hθ x hx j)
        ⟨c, hc, hbound⟩
    obtain ⟨D, hD⟩ := exists_terminalBox_stateBinSubdivision Nlo hη
    refine ⟨D, ?_⟩
    intro t
    obtain ⟨center, hpiece, hclose, -⟩ := hD t
    have hcoord : (D.piece t).coordinate = ratioPiece.coordinate := by
      rw [hpiece]
      rfl
    have hscalar : (D.piece t).scalar = ratioPiece.scalar := by
      rw [hpiece]
      rfl
    have hfit : (terminalBoxForm_restrict (D.subset t) hcoord hscalar Nlo).FitsFrame F :=
      terminalBox_subpiece_nozero_fits Nlo (D.subset t) hcoord hscalar
        hprofiles hfactor hclockF (fun _ => center) hclose (le_of_eq hmarginEq)
        (fun x hx => hbound x hx.1)
    exact ⟨center, ⟨hclose, ⟨terminalBoxForm_restrict (D.subset t) hcoord hscalar Nlo,
      terminalBox_fits_mono hfit hclockSub hprofSub hcountSub hargsSub hanalyticSub
        hroomSub hmarginSub⟩⟩⟩
  have hcontactBins (i : Fin q) :
      ∃ E : ScalarPieceSubdivision (contactPiece i), ∀ t, ∃ center : ℝ,
        (∀ x ∈ (E.piece t).region, |((E.piece t).coordinate x).2 - center| < η) ∧
          ∃ N' : TerminalBoxForm (E.piece t) η, N'.FitsFrame G := by
    have hbasePos : ∀ p ∈ chartClockGoodBase P, 0 < k i * chartClockCeiling P p :=
      fun p hp => mul_pos (hk i) (chartClockCeiling_pos P hp)
    let Dchart : ScalarPieceSubdivision (contactPiece i) := {
      count := nchart
      piece := fun j =>
        contactChartPiece N (baseline i) hbasePos ρ hordinary hcoeff
          (chartCenter j) hchartRoom
      subset := fun j x hx => by
        rw [show (contactPiece i).region =
          (contactClockPiece P (baseline i) ρ).region from rfl]
        rw [contactClockPiece_region_eq (baseline i) ρ]
        rw [contactChartPiece_region N (baseline i) hbasePos ρ hordinary hcoeff
          (chartCenter j) hchartRoom] at hx
        exact hx.1
      dense := fun p z hz => by
        rw [show (contactPiece i).region =
          (contactClockPiece P (baseline i) ρ).region from rfl] at hz
        rw [contactClockPiece_region_eq (baseline i) ρ] at hz
        obtain ⟨j, hj⟩ := contactBin_some_chart (ρ := ρ) (width := width)
          (room := chartRoom) N (baseline i) hbasePos chartCenter hcover hρw
          (Fin.append p (planeCoordinates z)) hz
        refine mem_iUnion.mpr ⟨j, subset_closure ?_⟩
        rw [contactChartPiece_region N (baseline i) hbasePos ρ hordinary hcoeff
          (chartCenter j) hchartRoom]
        exact ⟨hz, hj⟩ }
    have hbins (j : Fin nchart) :
        ∃ E : ScalarPieceSubdivision (Dchart.piece j), ∀ t,
          ((contactClockPiece P (baseline i) ρ).HasLiteralChartAtlas →
            (E.piece t).HasLiteralChartAtlas) ∧
          ∃ center : ℝ,
            (∀ x ∈ (E.piece t).region, |((E.piece t).coordinate x).2 - center| < η) ∧
              ∃ N' : TerminalBoxForm (E.piece t) η, N'.FitsFrame G :=
      contactChart_bins_fit_frame N (baseline i) hbasePos hordinary hcoeff
        (chartCenter j) chartRoom hchartRoom (hcenters j).2 width hwidth G c hc hbound
        hclock1 hprofBound hprofPow hargs hanalytic hroomG hmarginG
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
      obtain ⟨-, center, hclose, hbox⟩ := hE (e.symm t).1 (e.symm t).2
      exact ⟨center, hclose, hbox⟩
  let clockPiece (j : Fin (q + 1)) : ScalarIdentityPiece A :=
    Fin.cases (motive := fun _ => ScalarIdentityPiece A) ratioPiece contactPiece j
  let Dclock : ScalarPieceSubdivision Qgood := {
    count := q + 1
    piece := clockPiece
    subset := fun j => by
      refine Fin.cases ?_ (fun i => ?_) j
      · intro x hx
        rw [show Qgood.region = chartParameterRegion P (chartClockGoodBase P) from rfl]
        refine ⟨hx.1, ?_⟩
        unfold chartParameters
        exact hx.2.1
      · intro x hx
        have hpiece : clockPiece i.succ = contactPiece i := by
          simp [clockPiece, contactPiece, Fin.cases_succ]
        rw [hpiece] at hx
        rw [contactClockPiece_region_eq (baseline i) ρ] at hx
        change x ∈ Qgood.region
        rw [show Qgood.region = chartParameterRegion P (chartClockGoodBase P) from rfl]
        refine ⟨hx.1, ?_⟩
        unfold chartParameters
        exact hx.2.1
    dense := fun p z hz => by
      let x := Fin.append p (planeCoordinates z)
      have hxP : x ∈ P.region := by
        rw [show Qgood.region = chartParameterRegion P (chartClockGoodBase P) from rfl] at hz
        exact hz.1
      have hp : chartParameters x ∈ chartClockGoodBase P := by
        rw [show Qgood.region = chartParameterRegion P (chartClockGoodBase P) from rfl] at hz
        exact hz.2
      have hfun : (fun i : Fin a => x (Fin.castAdd 2 i)) = p := by
        funext i
        simp [x, Fin.append_left]
      have hpp : p ∈ chartClockGoodBase P := by
        unfold chartParameters at hp
        simpa [hfun] using hp
      have hτ : 0 < (P.coordinate x).1 := P.positive_clock x hxP
      have hg : 0 < chartClockCeiling P p := chartClockCeiling_pos P hpp
      have hle : (P.coordinate x).1 ≤ chartClockCeiling P p := by
        have hclock := chartClock_le_ceiling P hxP hp
        unfold chartClock chartParameters at hclock
        simpa [hfun] using hclock
      have hratioLe : (P.coordinate x).1 / chartClockCeiling P p ≤ 1 :=
        (div_le_one hg).mpr hle
      by_cases hlt : (P.coordinate x).1 / chartClockCeiling P p < θ
      · refine mem_iUnion.mpr ⟨⟨0, Nat.succ_pos q⟩, subset_closure ?_⟩
        have hreg : x ∈ ratioClockRegion P (chartClockGoodBase P)
            (chartClockCeiling P) 0 θ := by
          refine ⟨hxP, ?_, ?_, ?_⟩
          · unfold chartParameters at hp
            exact hp
          · simpa [zero_mul] using hτ
          · rw [hfun]
            exact (div_lt_iff₀ hg).mp hlt
        change x ∈ (clockPiece ⟨0, Nat.succ_pos q⟩).region
        have hpiece : clockPiece ⟨0, Nat.succ_pos q⟩ = ratioPiece := by
          simp [clockPiece, ratioPiece, Fin.cases_zero]
        rw [hpiece]
        simpa [ratioPiece, ratioClockPiece, restrictScalarPiece] using hreg
      · have hlo : θ ≤ (P.coordinate x).1 / chartClockCeiling P p := not_lt.mp hlt
        have hpfun : (fun i => x (Fin.castAdd 2 i)) ∈ chartClockGoodBase P := by
          unfold chartParameters at hp
          exact hp
        have hratioLe' :
            (P.coordinate x).1 / chartClockCeiling P (fun i => x (Fin.castAdd 2 i)) ≤ 1 := by
          simpa [hfun] using hratioLe
        have hlo' :
            θ ≤ (P.coordinate x).1 / chartClockCeiling P (fun i => x (Fin.castAdd 2 i)) := by
          simpa [hfun] using hlo
        obtain ⟨i, hi⟩ := hcoverClock x hxP hpfun hlo' hratioLe'
        refine mem_iUnion.mpr ⟨i.succ, subset_closure ?_⟩
        change x ∈ (clockPiece i.succ).region
        have hpiece : clockPiece i.succ = contactPiece i := by
          simp [clockPiece, contactPiece, Fin.cases_succ]
        rw [hpiece]
        exact hi }
  have hchildren (j : Fin (q + 1)) :
      ∃ E : ScalarPieceSubdivision (clockPiece j), ∀ t, ∃ center : ℝ,
        (∀ x ∈ (E.piece t).region, |((E.piece t).coordinate x).2 - center| < η) ∧
          ∃ N' : TerminalBoxForm (E.piece t) η, N'.FitsFrame G := by
    refine Fin.cases ?_ (fun i => ?_) j
    · have h0 : clockPiece 0 = ratioPiece := by
        simp [clockPiece, ratioPiece, Fin.cases_zero]
      rw [h0]
      exact hratioBins
    · have hs : clockPiece i.succ = contactPiece i := by
        simp [clockPiece, contactPiece, Fin.cases_succ]
      rw [hs]
      exact hcontactBins i
  choose Echild hEchild using hchildren
  let I := (j : Fin (q + 1)) × Fin (Echild j).count
  let e := Fintype.equivFin I
  let Qk (t : Fin (Fintype.card I)) := (Echild (e.symm t).1).piece (e.symm t).2
  have hgood :
      ∃ D : ScalarPieceSubdivision Qgood, ∀ t, ∃ center : ℝ,
        (∀ x ∈ (D.piece t).region, |((D.piece t).coordinate x).2 - center| < η) ∧
          ∃ N' : TerminalBoxForm (D.piece t) η, N'.FitsFrame G := by
    refine ⟨{
      count := Fintype.card I
      piece := Qk
      subset := fun t =>
        ((Echild (e.symm t).1).subset (e.symm t).2).trans (Dclock.subset (e.symm t).1)
      dense := ?_ }, ?_⟩
    · intro p z hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp (Dclock.dense p hz)
      obtain ⟨l, hl⟩ := mem_iUnion.mp ((Echild j).closure_subset p hj)
      refine mem_iUnion.mpr ⟨e ⟨j, l⟩, ?_⟩
      have hQ : Qk (e ⟨j, l⟩) = (Echild j).piece l :=
        congrArg (fun t : I => (Echild t.1).piece t.2) (e.symm_apply_apply ⟨j, l⟩)
      change z ∈ closure {w | Fin.append p (planeCoordinates w) ∈ (Qk (e ⟨j, l⟩)).region}
      rwa [hQ]
    · intro t
      obtain ⟨center, hclose, hbox⟩ := hEchild (e.symm t).1 (e.symm t).2
      exact ⟨center, hclose, hbox⟩
  have hunbounded :
      ∃ D : ScalarPieceSubdivision
          (chartParameterPiece P (chartClockUnboundedBase_definable P)),
        ∀ t, ∃ center : ℝ,
          (∀ x ∈ (D.piece t).region, |((D.piece t).coordinate x).2 - center| < η) ∧
            ∃ N' : TerminalBoxForm (D.piece t) η, N'.FitsFrame G := by
    let Qu := chartParameterPiece P (chartClockUnboundedBase_definable P)
    let Nu : TerminalBoxForm Qu η :=
      terminalBoxForm_shrink_nozero (fun _ hx => hx.1) rfl rfl N
        (fun x hx j => by
          rw [terminalBox_profile_zero_on_unbounded N hpos hx.2 j, abs_zero]
          exact hη)
        ⟨c, hc, hbound⟩
    obtain ⟨D, hD⟩ := exists_terminalBox_stateBinSubdivision Nu hη
    refine ⟨D, ?_⟩
    intro t
    obtain ⟨center, hpiece, hclose, -⟩ := hD t
    have hcoord : (D.piece t).coordinate = Qu.coordinate := by
      rw [hpiece]
      rfl
    have hscalar : (D.piece t).scalar = Qu.scalar := by
      rw [hpiece]
      rfl
    have hfit : (terminalBoxForm_restrict (D.subset t) hcoord hscalar Nu).FitsFrame F :=
      terminalBox_subpiece_nozero_fits Nu (D.subset t) hcoord hscalar
        hprofiles hfactor hclockF (fun _ => center) hclose (le_of_eq hmarginEq)
        (fun x hx => hbound x hx.1)
    exact ⟨center, ⟨hclose, ⟨terminalBoxForm_restrict (D.subset t) hcoord hscalar Nu,
      terminalBox_fits_mono hfit hclockSub hprofSub hcountSub hargsSub hanalyticSub
        hroomSub hmarginSub⟩⟩⟩
  exact ⟨hgood, hunbounded⟩

#print axioms joined_positive_contact_frame
#print axioms exists_positive_chart_clock_joined_frame

end Hilbert16.TerminalModels
