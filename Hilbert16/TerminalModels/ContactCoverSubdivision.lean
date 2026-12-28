import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.TerminalModels.ChartClockBounds
import Hilbert16.TerminalModels.ChartClockFloors
import Hilbert16.TerminalModels.ContactBoxForm
import Hilbert16.TerminalModels.ContactBoxRoom
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactChartPieces
import Hilbert16.TerminalModels.MixedSignFrames
import Hilbert16.TerminalModels.MixedSignSmall
import Hilbert16.TerminalModels.RatioClockBands
/-! # The all-small cut and the contact charts cover a terminal box

For a smallness `θ` and a bin width `ρ`, a terminal box with definable
parameter-only data is subdivided into the cut where all profiles are below
`θ` (the clock is kept) and contact charts: relative contact bins measured
from the fiber's clock ceiling or floor, cut by pre-chosen chart balls of the
rescaled arguments. Any property of pieces that holds on refinements of the
all-small cut and of every contact chart holds on a refinement of the box.
Source: 09-subdivision.tex:115–145.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Subdivisions of all contact charts of one contact clock piece assemble
into a subdivision of that piece. -/
theorem contactClock_subdivision_of_charts {P : ScalarIdentityPiece A} {ε ρ width room : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p)
    (hordinary : ∀ k, GloballySubanalyticOn B (fun p => N.factor.ordinary p k))
    (hcoeff : ∀ j, GloballySubanalyticOn B (fun p => N.profiles.coefficient j p))
    {nchart : ℕ}
    (chartCenter : Fin nchart →
      ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    (hroom : 0 < room)
    (hcover : ∀ y ∈ ball N.factor.center N.factor.radius, ∀ s : ℝ, |s| < width →
      ∃ j, (Fin.snoc (fun k => y k * ((1 + s) ^
          (- boxContactWeight (o := N.factor.ordinaryCount) N.profiles k) : ℝ))
          (s : ℂ) : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1 + 1)) ∈
        ball (Fin.snoc (chartCenter j) (0 : ℂ)) room)
    (hρw : ρ ≤ width) (Φ : ScalarIdentityPiece A → Prop)
    (hchart : ∀ j, ∃ D : ScalarPieceSubdivision
      (contactChartPiece N hc hcpos ρ hordinary hcoeff (chartCenter j) hroom),
      ∀ k, Φ (D.piece k)) :
    ∃ D : ScalarPieceSubdivision (contactClockPiece P hc ρ), ∀ k, Φ (D.piece k) := by
  classical
  choose E hE using hchart
  let I := (j : Fin nchart) × Fin (E j).count
  let e := Fintype.equivFin I
  let Qk (t : Fin (Fintype.card I)) := (E (e.symm t).1).piece (e.symm t).2
  refine ⟨{
    count := Fintype.card I
    piece := Qk
    subset := fun t x hx => by
      have h1 := (E (e.symm t).1).subset (e.symm t).2 hx
      rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff _ hroom] at h1
      rw [contactClockPiece_region_eq hc ρ]
      exact h1.1
    dense := ?_ }, fun t => hE (e.symm t).1 (e.symm t).2⟩
  intro p z hz
  rw [contactClockPiece_region_eq hc ρ] at hz
  obtain ⟨j, hj⟩ := contactBin_some_chart (ρ := ρ) (width := width) (room := room) N hc hcpos
    chartCenter hcover hρw (Fin.append p (planeCoordinates z)) hz
  have hzj : z ∈ {w : Plane | Fin.append p (planeCoordinates w) ∈
      (contactChartPiece N hc hcpos ρ hordinary hcoeff (chartCenter j) hroom).region} := by
    show Fin.append p (planeCoordinates z) ∈ contactChartRegion N hc ρ (chartCenter j) room
    exact ⟨hz, hj⟩
  obtain ⟨l, hl⟩ := mem_iUnion.mp ((E j).dense p hzj)
  refine mem_iUnion.mpr ⟨e ⟨j, l⟩, ?_⟩
  have hQ : Qk (e ⟨j, l⟩) = (E j).piece l :=
    congrArg (fun t : I => (E t.1).piece t.2) (e.symm_apply_apply ⟨j, l⟩)
  change z ∈ closure {w | Fin.append p (planeCoordinates w) ∈ (Qk (e ⟨j, l⟩)).region}
  rwa [hQ]

/-- The all-small cut at `θ` and the contact charts of width `ρ` cover a
terminal box with definable parameter-only data: properties of pieces that
hold on refinements of each assemble to a refinement of the box.
Source: 09-subdivision.tex:115–145. -/
theorem exists_contact_cover_subdivision {P : ScalarIdentityPiece A} {ε θ ρ width room : ℝ}
    (hε : 0 < ε) (hθ : 0 < θ) (hθε : θ ≤ ε) (hρ0 : 0 < ρ) (hρw : ρ ≤ width)
    (N : TerminalBoxForm P ε)
    (hordinary : ∀ k, GloballySubanalyticOn univ (fun p => N.factor.ordinary p k))
    (hcoeff : ∀ j, GloballySubanalyticOn univ (fun p => N.profiles.coefficient j p))
    {nchart : ℕ}
    (chartCenter : Fin nchart →
      ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    (hroom : 0 < room)
    (hcover : ∀ y ∈ ball N.factor.center N.factor.radius, ∀ s : ℝ, |s| < width →
      ∃ j, (Fin.snoc (fun k => y k * ((1 + s) ^
          (- boxContactWeight (o := N.factor.ordinaryCount) N.profiles k) : ℝ))
          (s : ℂ) : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1 + 1)) ∈
        ball (Fin.snoc (chartCenter j) (0 : ℂ)) room)
    (Φ : ScalarIdentityPiece A → Prop)
    (hsmall : ∃ D : ScalarPieceSubdivision (mixedSignSmallPiece N θ), ∀ k, Φ (D.piece k))
    (hcontact : ∀ {B : Set (Space a)} {c : Space a → ℝ} (hc : GloballySubanalyticOn B c)
      (hcpos : ∀ p ∈ B, 0 < c p)
      (hord : ∀ k, GloballySubanalyticOn B (fun p => N.factor.ordinary p k))
      (hcoef : ∀ j, GloballySubanalyticOn B (fun p => N.profiles.coefficient j p))
      (j : Fin nchart), ∃ D : ScalarPieceSubdivision
        (contactChartPiece N hc hcpos ρ hord hcoef (chartCenter j) hroom),
        ∀ k, Φ (D.piece k)) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, Φ (D.piece k) := by
  classical
  obtain ⟨Dsmall, hDsmall⟩ := hsmall
  have hordG : ∀ k, GloballySubanalyticOn (chartClockGoodBase P)
      (fun p => N.factor.ordinary p k) := fun k =>
    globallySubanalyticOn_mono (hordinary k) (chartClockGoodBase_definable P) (subset_univ _)
  have hcoefG : ∀ j, GloballySubanalyticOn (chartClockGoodBase P)
      (fun p => N.profiles.coefficient j p) := fun j =>
    globallySubanalyticOn_mono (hcoeff j) (chartClockGoodBase_definable P) (subset_univ _)
  have hordF : ∀ k, GloballySubanalyticOn (chartClockPositiveFloorBase P)
      (fun p => N.factor.ordinary p k) := fun k =>
    globallySubanalyticOn_mono (hordinary k) (chartClockPositiveFloorBase_definable P)
      (subset_univ _)
  have hcoefF : ∀ j, GloballySubanalyticOn (chartClockPositiveFloorBase P)
      (fun p => N.profiles.coefficient j p) := fun j =>
    globallySubanalyticOn_mono (hcoeff j) (chartClockPositiveFloorBase_definable P)
      (subset_univ _)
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
        (∀ i, 0 < k i) ∧ (∀ i t, Φ ((E i).piece t)) ∧
          ∀ x ∈ P.region,
            (0 < (N.profiles.clockPower j : ℝ) →
              chartParameters x ∈ chartClockGoodBase P →
              mixedProfileThreshold ε θ (N.profiles.clockPower j) ≤
                chartClock P x / chartClockCeiling P (chartParameters x) →
              chartClock P x / chartClockCeiling P (chartParameters x) ≤ 1 →
              ∃ i, x ∈ (contactParent j (k i)).region) ∧
            ((N.profiles.clockPower j : ℝ) < 0 →
              chartParameters x ∈ chartClockPositiveFloorBase P →
              1 ≤ chartClock P x / chartClockFloor P (chartParameters x) →
              chartClock P x / chartClockFloor P (chartParameters x) ≤
                mixedProfileThreshold ε θ (N.profiles.clockPower j) →
              ∃ i, x ∈ (contactParent j (k i)).region) := by
    obtain ⟨q, k, hk, hcov⟩ := exists_mixed_sign_profile_contact hε hθ hθε hρ0 N j
    rcases terminalBox_profile_clock_sign N j with hpos | hneg
    · have hbin (i : Fin q) :
          ∃ E : ScalarPieceSubdivision (contactParent j (k i)), ∀ t, Φ (E.piece t) := by
        have hD := contactClock_subdivision_of_charts N
          (scaledCeiling_definable (chartClockCeiling_definable P) (k i))
          (fun p hp => mul_pos (hk i) (chartClockCeiling_pos P hp))
          hordG hcoefG chartCenter hroom hcover hρw Φ (hcontact _ _ hordG hcoefG)
        have hparent :
            contactClockPiece P
                (scaledCeiling_definable (chartClockCeiling_definable P) (k i)) ρ =
              contactParent j (k i) := by
          simp only [contactParent]
          rw [dite_eq_left hpos]
        rw [hparent] at hD
        exact hD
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
          ∃ E : ScalarPieceSubdivision (contactParent j (k i)), ∀ t, Φ (E.piece t) := by
        have hD := contactClock_subdivision_of_charts N
          (scaledCeiling_definable (chartClockFloor_positive_definable P) (k i))
          (fun p hp => mul_pos (hk i) hp.2)
          hordF hcoefF chartCenter hroom hcover hρw Φ (hcontact _ _ hordF hcoefF)
        have hparent :
            contactClockPiece P
                (scaledCeiling_definable (chartClockFloor_positive_definable P) (k i)) ρ =
              contactParent j (k i) := by
          simp only [contactParent]
          rw [dite_eq_right (lt_asymm hneg)]
        rw [hparent] at hD
        exact hD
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
      rcases mixedSign_small_or_contact_ratio (η := θ) N hxP with hsmall | ⟨j, hbranch⟩
      · have hxQ : x ∈ (mixedSignSmallPiece N θ).region := hsmall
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
    exact hDsmall s
  | inr s =>
    have hpiece : D.piece t = (E s.1 s.2.1).piece s.2.2 := congrArg pick hs
    rw [hpiece]
    exact hfit s.1 s.2.1 s.2.2

end Hilbert16.TerminalModels
