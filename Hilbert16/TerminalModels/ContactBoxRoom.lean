import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.TerminalModels.ContactAnalyticFields
import Hilbert16.TerminalModels.ContactBoxFactor
import Hilbert16.TerminalModels.ContactBoxForm
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactClockPowers
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.ContactFactorRooms
import Hilbert16.TerminalModels.OriginalContactRooms
/-! # Contact-bin arguments inside a pre-chosen chart room

The relative clock on a contact bin is `θ / baseline`. Multiplying the old
factor argument by `(1 + θ / baseline) ^ (-weight)` recovers the
baseline-scaled tuple, with that relative clock in the last slot. This is
the tuple the contact rooms place in a chart chosen before the later
tolerance. A positive old factor bound remains positive after multiplication
by the relative-clock power.
Source: 09-subdivision.tex:130–146,384–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem contact_weight_scale {n : ℕ} (base weight : Fin n → ℝ) (baseline θ : ℝ)
    (hbase : 0 < baseline) (hθ : 0 < θ) (k : Fin n) :
    base k * (baseline + θ) ^ weight k * (1 + θ / baseline) ^ (-weight k) =
      base k * baseline ^ weight k := by
  have hs : 0 < 1 + θ / baseline := by
    have hdiv : 0 < θ / baseline := div_pos hθ hbase
    linarith
  have hpow := contact_profile_power_identity (base k) (weight k) baseline θ hbase hθ
  rw [hpow]
  have hcancel :
      (1 + θ / baseline) ^ weight k * (1 + θ / baseline) ^ (-weight k) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  calc
    (base k * baseline ^ weight k) * (1 + θ / baseline) ^ weight k *
        (1 + θ / baseline) ^ (-weight k) =
        (base k * baseline ^ weight k) *
          ((1 + θ / baseline) ^ weight k * (1 + θ / baseline) ^ (-weight k)) := by
      rw [mul_assoc]
    _ = base k * baseline ^ weight k := by
      rw [hcancel, mul_one]

/-- On `(0, ρ)` the power `(1 + s) ^ q` stays at least the smaller endpoint
value. The endpoint depends on `q` and `ρ` only. -/
theorem relativeClock_power_lower (q ρ s : ℝ) (hs0 : 0 < s) (hsρ : s < ρ) :
    min 1 ((1 + ρ) ^ q) ≤ (1 + s) ^ q := by
  have h1s : (1 : ℝ) ≤ 1 + s := by linarith
  have h1ρ : 0 < 1 + ρ := by linarith
  by_cases hq : 0 ≤ q
  · exact (min_le_left _ _).trans (Real.one_le_rpow h1s hq)
  · have hq' : q < 0 := lt_of_not_ge hq
    have hbase : 0 < 1 + s := by linarith
    have hlt : 1 + s < 1 + ρ := by linarith [h1ρ]
    exact (min_le_right _ _).trans
      (le_of_lt (Real.rpow_lt_rpow_of_neg hbase hlt hq'))

theorem complexify_contact_snoc {n : ℕ} (v : Space n) (s : ℝ) (r : Fin n → ℝ) :
    complexify (Fin.snoc (fun k => v k * (1 + s) ^ (-r k)) s) =
      (Fin.snoc (fun k => (v k : ℂ) * ((1 + s) ^ (-r k) : ℝ)) (s : ℂ) :
        ComplexSpace (n + 1)) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [complexify, Fin.snoc_last]
  · intro k
    simp only [complexify, Fin.snoc_castSucc, Complex.ofReal_mul]

theorem swapLastTwoReal_involutive {n : ℕ} (x : Space (n + 1 + 1)) :
    swapLastTwoReal n (swapLastTwoReal n x) = x := by
  ext i
  simp only [swapLastTwoReal, swapLastTwoIndex_involutive]

theorem contact_euler_baseline_ratio {n : ℕ} (q : ℝ) (weight : Fin n → ℝ)
    (g : BoundedAnalyticField n) (base : Fin n → ℝ) (baseline θ : ℝ)
    (hbase : 0 < baseline) (hθ : 0 < θ) :
    (contactEulerField q weight g).realValue
        (Fin.snoc (fun j => base j * baseline ^ weight j) (θ / baseline)) =
      (1 + θ / baseline) ^ q *
        g.realValue (fun j => base j * (baseline + θ) ^ weight j) := by
  have hs : 0 < 1 + θ / baseline := by
    have hdiv : 0 < θ / baseline := div_pos hθ hbase
    linarith
  have hlast : 0 < 1 +
      ((Fin.snoc (fun j => base j * baseline ^ weight j) (θ / baseline) : Space (n + 1))
        (Fin.last n)) := by
    rw [Fin.snoc_last]
    exact hs
  have hmap : contactRealArgumentMap weight
      (Fin.snoc (fun j => base j * baseline ^ weight j) (θ / baseline)) =
        fun j => base j * (baseline + θ) ^ weight j := by
    ext j
    simp only [contactRealArgumentMap, Fin.snoc_castSucc, Fin.snoc_last]
    exact (contact_profile_power_identity (base j) (weight j) baseline θ hbase hθ).symm
  rw [contactEulerField_real_value _ _ _ _ hlast, hmap, Fin.snoc_last]

/-- The old factor argument, rescaled by the contact weight, with the
relative clock last. -/
def contactBinImage {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    {B : Set (Space a)} (c : Space a → ℝ) (hc : GloballySubanalyticOn B c) (ρ : ℝ)
    (x : Space (a + 2)) :
    Space (N.factor.ordinaryCount + N.profiles.count + 1 + 1) :=
  Fin.snoc (fun k =>
    (N.factor.arguments (fun i => x (Fin.castAdd 2 i))
      (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)
      (P.coordinate x).2) k *
      (1 + ((contactClockPiece P hc ρ).coordinate x).1 /
          c (fun i => x (Fin.castAdd 2 i))) ^
        (- boxContactWeight (o := N.factor.ordinaryCount) N.profiles k))
    (((contactClockPiece P hc ρ).coordinate x).1 /
      c (fun i => x (Fin.castAdd 2 i)))

theorem contactBinImage_eq_baseline {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p) (ρ : ℝ)
    (x : Space (a + 2)) (hx : x ∈ contactBinRegion P B c ρ) :
    contactBinImage N c hc ρ x =
      Fin.snoc (fun j =>
        boxContactBase N.profiles
          (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
          (fun k => N.profiles.coefficient k (fun i => x (Fin.castAdd 2 i)))
          (P.coordinate x).2 j *
          c (fun i => x (Fin.castAdd 2 i)) ^
            (boxContactWeight (o := N.factor.ordinaryCount) N.profiles j))
        (((contactClockPiece P hc ρ).coordinate x).1 /
          c (fun i => x (Fin.castAdd 2 i))) := by
  let p := fun i : Fin a => x (Fin.castAdd 2 i)
  have hbase : 0 < c p := hcpos p hx.2.1
  have hθ : 0 < ((contactClockPiece P hc ρ).coordinate x).1 :=
    (contactClockPiece P hc ρ).positive_clock x hx
  have hdiff : ((contactClockPiece P hc ρ).coordinate x).1 =
      (P.coordinate x).1 - c p := by
    simp only [contactClockPiece, clockChangePiece, clockChangeCoordinate, signedClock, one_mul, p]
  have hsum : c p + ((contactClockPiece P hc ρ).coordinate x).1 = (P.coordinate x).1 := by
    rw [hdiff]
    ring
  have hp : (fun i : Fin a => x (Fin.castAdd 2 i)) = p := by
    dsimp only [p]
  unfold contactBinImage
  congr 1
  ext k
  rw [hp, ScalarFactor.arguments]
  have harg := box_arguments_eq_weighted N.profiles N.pure_time (N.factor.ordinary p) p
    (P.coordinate x).1 (P.coordinate x).2
  rw [congr_fun harg k, ← hsum]
  exact contact_weight_scale
    (boxContactBase N.profiles (N.factor.ordinary p)
      (fun j => N.profiles.coefficient j p) (P.coordinate x).2)
    (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
    (c p) ((contactClockPiece P hc ρ).coordinate x).1 hbase hθ k

/-- The original factor room fixes the contact charts and one width before
any later tolerance. -/
theorem terminalBox_contact_rooms {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) :
    ∃ (width room : ℝ) (count : ℕ)
      (chartCenter : Fin count →
        ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1)),
      0 < width ∧ width ≤ (1 / 2 : ℝ) ∧ 0 < room ∧
      (∀ j, chartCenter j ∈ closedBall N.factor.center (3 * N.factor.radius / 2) ∧
        ball (Fin.snoc (chartCenter j) (0 : ℂ)) (4 * room) ⊆
          (contactEulerField ((N.clockPower : ℝ) - 1)
            (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
            N.factor.field).domain) ∧
      ∀ y ∈ ball N.factor.center N.factor.radius, ∀ s : ℝ, |s| < width →
        ∃ j, (Fin.snoc (fun k => y k * ((1 + s) ^
            (- boxContactWeight (o := N.factor.ordinaryCount) N.profiles k) : ℝ))
            (s : ℂ) : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1 + 1)) ∈
          ball (Fin.snoc (chartCenter j) (0 : ℂ)) room := by
  obtain ⟨width, room, count, chartCenter, hwidth, hhalf, hroom, hcenters, hcover⟩ :=
    original_contact_uniform_rooms ((N.clockPower : ℝ) - 1)
      (boxContactWeight (o := N.factor.ordinaryCount) N.profiles) N.factor.field
      N.factor.center N.factor.radius N.factor.radius_positive N.factor.larger_room
  exact ⟨width, room, count, chartCenter, hwidth, hhalf, hroom, hcenters, hcover⟩

theorem contactBin_some_chart {P : ScalarIdentityPiece A} {ε ρ width room : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p)
    {count : ℕ}
    (chartCenter : Fin count → ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    (hcover : ∀ y ∈ ball N.factor.center N.factor.radius, ∀ s : ℝ, |s| < width →
      ∃ j, (Fin.snoc (fun k => y k * ((1 + s) ^
          (- boxContactWeight (o := N.factor.ordinaryCount) N.profiles k) : ℝ))
          (s : ℂ) : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1 + 1)) ∈
        ball (Fin.snoc (chartCenter j) (0 : ℂ)) room)
    (hρ : ρ ≤ width) (x : Space (a + 2)) (hx : x ∈ contactBinRegion P B c ρ) :
    ∃ j, complexify (contactBinImage N c hc ρ x) ∈
      ball (Fin.snoc (chartCenter j) (0 : ℂ)) room := by
  have hsmall := contactClockPiece_small_argument P hc hcpos ρ x hx
  have hs : |((contactClockPiece P hc ρ).coordinate x).1 /
      c (fun i => x (Fin.castAdd 2 i))| < width := by
    rw [abs_of_pos hsmall.1]
    exact lt_of_lt_of_le hsmall.2 hρ
  obtain ⟨j, hj⟩ := hcover _
    (N.room x hx.1) _
    hs
  refine ⟨j, ?_⟩
  unfold contactBinImage
  rw [complexify_contact_snoc]
  exact hj

/-- One pre-chosen contact chart is a scalar factor on the bin. Its ball
contains every rescaled argument that lands in the chart, and a positive
old factor bound stays positive after the relative-clock power. -/
theorem exists_contact_chart_factor {P : ScalarIdentityPiece A} {ε ρ : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p)
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    (room : ℝ) (hroom : 0 < room)
    (hball : ball (Fin.snoc chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField ((N.clockPower : ℝ) - 1)
        (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
        N.factor.field).domain)
    (hchart : ∀ x ∈ contactBinRegion P B c ρ,
      complexify (contactBinImage N c hc ρ x) ∈ ball (Fin.snoc chartCenter (0 : ℂ)) room)
    (hnozero : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ P.region,
      c₀ ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    ∃ factor : ScalarFactor a 1,
      factor.radius = 2 * room ∧
      factor.field.bound = 2 * N.factor.field.bound ∧
      (∀ x ∈ contactBinRegion P B c ρ,
        let Q := contactClockPiece P hc ρ
        let p := fun i : Fin a => x (Fin.castAdd 2 i)
        let baseline := c p
        let θ := (Q.coordinate x).1
        let z := (Q.coordinate x).2
        Q.scalar p (θ, z) =
          (N.amplitude p * baseline ^ ((N.clockPower : ℝ) - 1)) * θ *
            factor.value p (fun _ : Fin 1 => θ / baseline) z) ∧
      (∀ x ∈ contactBinRegion P B c ρ,
        complexify (factor.arguments (fun j => x (Fin.castAdd 2 j))
          ((relativeClockProfile c).value (fun j => x (Fin.castAdd 2 j))
            ((contactClockPiece P hc ρ).coordinate x).1 1)
          ((contactClockPiece P hc ρ).coordinate x).2) ∈
          ball factor.center factor.radius) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x ∈ contactBinRegion P B c ρ,
        c₁ ≤ |factor.value (fun j => x (Fin.castAdd 2 j))
          ((relativeClockProfile c).value (fun j => x (Fin.castAdd 2 j))
            ((contactClockPiece P hc ρ).coordinate x).1 1)
          ((contactClockPiece P hc ρ).coordinate x).2|) := by
  let m := N.factor.ordinaryCount + N.profiles.count
  let weight := boxContactWeight (o := N.factor.ordinaryCount) N.profiles
  let qv : ℝ := (N.clockPower : ℝ) - 1
  let ordinary : Space a → Space m := fun p₀ k =>
    boxContactBase N.profiles (N.factor.ordinary p₀)
      (fun j => N.profiles.coefficient j p₀) 0 k.castSucc *
      (c p₀) ^ (weight k.castSucc)
  let factor : ScalarFactor a 1 :=
    { ordinaryCount := m
      ordinary := ordinary
      center := swapLastTwoCLM m (Fin.snoc chartCenter (0 : ℂ))
      radius := 2 * room
      radius_positive := mul_pos (by norm_num : (0 : ℝ) < 2) hroom
      field := contactFactorField (o := m) (p := 0) qv weight N.factor.field
      larger_room := by
        intro z hz
        apply contactFactorField_chart_room (o := m) (p := 0) qv weight N.factor.field
          chartCenter room hroom hball
        change dist z (swapLastTwoCLM m (Fin.snoc chartCenter (0 : ℂ))) < 2 * (2 * room) at hz
        rw [show (2 : ℝ) * (2 * room) = 4 * room by ring] at hz
        exact hz }
  have hvalue : ∀ (p₀ : Space a) (clock state : ℝ),
      factor.value p₀ (fun _ : Fin 1 => clock) state =
        (contactEulerField qv weight N.factor.field).realValue
          (Fin.snoc (fun j =>
            boxContactBase N.profiles (N.factor.ordinary p₀)
              (fun k => N.profiles.coefficient k p₀) state j * (c p₀) ^ (weight j))
            clock) := by
    intro p₀ clock state
    rw [← snoc_elim0 clock, ScalarFactor.value, ScalarFactor.arguments,
      factorOrderedArgument_eq_append,
      contactFactorField_argument_value (o := m) (p := 0) qv weight N.factor.field
        (factor.ordinary p₀) (Fin.elim0 : Fin 0 → ℝ) clock state]
    have hfo : factor.ordinary p₀ =
        fun k => boxContactBase N.profiles (N.factor.ordinary p₀)
          (fun j => N.profiles.coefficient j p₀) 0 k.castSucc *
          (c p₀) ^ (weight k.castSucc) := by
      dsimp only [factor, ordinary]
    rw [hfo]
    exact congrArg (contactEulerField qv weight N.factor.field).realValue
      (contactOrdered_box_baseline N.profiles (N.factor.ordinary p₀)
        (fun j => N.profiles.coefficient j p₀) state (c p₀) clock)
  have hargs : ∀ (p₀ : Space a) (clock state : ℝ),
      factor.arguments p₀ (fun _ : Fin 1 => clock) state =
        swapLastTwoReal m
          (Fin.snoc (fun j =>
            boxContactBase N.profiles (N.factor.ordinary p₀)
              (fun k => N.profiles.coefficient k p₀) state j * (c p₀) ^ (weight j))
            clock) := by
    intro p₀ clock state
    rw [← snoc_elim0 clock, ScalarFactor.arguments, factorOrderedArgument_eq_append]
    rw [← swapLastTwoReal_involutive
      (factorOrderedArgument (factor.ordinary p₀) (Fin.elim0 : Fin 0 → ℝ) clock state)]
    rw [swapLastTwoReal_factor_argument (factor.ordinary p₀) (Fin.elim0 : Fin 0 → ℝ) clock state]
    have hfo : factor.ordinary p₀ =
        fun k => boxContactBase N.profiles (N.factor.ordinary p₀)
          (fun j => N.profiles.coefficient j p₀) 0 k.castSucc *
          (c p₀) ^ (weight k.castSucc) := by
      dsimp only [factor, ordinary]
    rw [hfo]
    exact congrArg (swapLastTwoReal m)
      (contactOrdered_box_baseline N.profiles (N.factor.ordinary p₀)
        (fun j => N.profiles.coefficient j p₀) state (c p₀) clock)
  refine ⟨factor, rfl, rfl, ?_, ?_, ?_⟩
  · intro x hx Q p baseline θ z
    have heuler := contactClock_box_euler N hc hcpos ρ x hx
    dsimp only at heuler
    have hQ : contactClockPiece P hc ρ = Q := by
      dsimp only [Q]
    have hp : (fun i : Fin a => x (Fin.castAdd 2 i)) = p := by
      dsimp only [p]
    have hbase : c (fun i : Fin a => x (Fin.castAdd 2 i)) = baseline := by
      dsimp only [baseline, p]
    have hθ : (Q.coordinate x).1 = θ := by
      dsimp only [θ]
    have hz : (Q.coordinate x).2 = z := by
      dsimp only [z]
    rw [hQ, hp, hbase, hθ, hz] at heuler
    rw [heuler]
    dsimp only [qv, weight] at hvalue
    rw [hvalue p (θ / baseline) z]
  · intro x hx
    rw [relativeClockProfile_value]
    have hz : ((contactClockPiece P hc ρ).coordinate x).2 = (P.coordinate x).2 := by
      simp only [contactClockPiece, clockChangePiece, clockChangeCoordinate, signedClock]
    rw [hz]
    have himage := contactBinImage_eq_baseline N hc hcpos ρ x hx
    have harg := hargs (fun i => x (Fin.castAdd 2 i))
      (((contactClockPiece P hc ρ).coordinate x).1 / c (fun i => x (Fin.castAdd 2 i)))
      (P.coordinate x).2
    rw [← himage] at harg
    rw [harg, ← swapLastTwo_complexify, mem_ball, swapLastTwo_dist]
    have hpt := hchart x hx
    rw [mem_ball] at hpt
    dsimp only [factor] at hpt ⊢
    exact lt_of_lt_of_le hpt (by linarith)
  · obtain ⟨c₀, hc₀, hbound⟩ := hnozero
    by_cases hρ : 0 < ρ
    · refine ⟨c₀ * min 1 ((1 + ρ) ^ ((N.clockPower : ℝ) - 1)), ?_, ?_⟩
      · exact mul_pos hc₀
          (lt_min one_pos (Real.rpow_pos_of_pos (by linarith [hρ]) _))
      · intro x hx
        rw [relativeClockProfile_value]
        have hz : ((contactClockPiece P hc ρ).coordinate x).2 = (P.coordinate x).2 := by
          simp only [contactClockPiece, clockChangePiece, clockChangeCoordinate, signedClock]
        rw [hz]
        let p := fun i : Fin a => x (Fin.castAdd 2 i)
        have hp : (fun i : Fin a => x (Fin.castAdd 2 i)) = p := by
          dsimp only [p]
        have hbase : 0 < c p := hcpos p hx.2.1
        have hθ : 0 < ((contactClockPiece P hc ρ).coordinate x).1 :=
          (contactClockPiece P hc ρ).positive_clock x hx
        have hdiff : ((contactClockPiece P hc ρ).coordinate x).1 =
            (P.coordinate x).1 - c p := by
          rw [← hp]
          simp only [contactClockPiece, clockChangePiece, clockChangeCoordinate, signedClock,
            one_mul]
        have hsum : c p + ((contactClockPiece P hc ρ).coordinate x).1 =
            (P.coordinate x).1 := by
          rw [hdiff]
          ring
        have hsmall := contactClockPiece_small_argument P hc hcpos ρ x hx
        rw [hp] at hsmall
        rw [hp]
        dsimp only [qv, weight] at hvalue
        rw [hvalue p (((contactClockPiece P hc ρ).coordinate x).1 / c p) (P.coordinate x).2]
        rw [contact_euler_baseline_ratio ((N.clockPower : ℝ) - 1)
          (boxContactWeight (o := N.factor.ordinaryCount) N.profiles) N.factor.field
          (boxContactBase N.profiles (N.factor.ordinary p)
            (fun j => N.profiles.coefficient j p) (P.coordinate x).2)
          (c p) ((contactClockPiece P hc ρ).coordinate x).1 hbase hθ, hsum]
        have hweighted := box_arguments_eq_weighted N.profiles N.pure_time
          (N.factor.ordinary p) p (P.coordinate x).1 (P.coordinate x).2
        rw [← hweighted]
        have hvalold : N.factor.field.realValue
            (Fin.append (Fin.append (N.factor.ordinary p)
              (N.profiles.value p (P.coordinate x).1 1))
              (fun _ : Fin 1 => (P.coordinate x).2)) =
            N.factor.value p (N.profiles.value p (P.coordinate x).1 1)
              (P.coordinate x).2 := rfl
        rw [hvalold, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (by linarith [hsmall.1]) _)]
        have hpow := relativeClock_power_lower ((N.clockPower : ℝ) - 1) ρ
          (((contactClockPiece P hc ρ).coordinate x).1 / c p) hsmall.1 hsmall.2
        have hold := hbound x hx.1
        rw [hp] at hold
        calc
          c₀ * min 1 ((1 + ρ) ^ ((N.clockPower : ℝ) - 1))
              ≤ c₀ * ((1 + ((contactClockPiece P hc ρ).coordinate x).1 / c p) ^
                  ((N.clockPower : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hpow hc₀.le
          _ = ((1 + ((contactClockPiece P hc ρ).coordinate x).1 / c p) ^
                ((N.clockPower : ℝ) - 1)) * c₀ := mul_comm _ _
          _ ≤ ((1 + ((contactClockPiece P hc ρ).coordinate x).1 / c p) ^
                ((N.clockPower : ℝ) - 1)) *
              |N.factor.value p (N.profiles.value p (P.coordinate x).1 1)
                (P.coordinate x).2| :=
            mul_le_mul_of_nonneg_left hold
              (Real.rpow_pos_of_pos (by linarith [hsmall.1]) _).le
    · refine ⟨c₀, hc₀, fun x hx => ?_⟩
      have hsmall := contactClockPiece_small_argument P hc hcpos ρ x hx
      exact absurd (lt_trans hsmall.1 hsmall.2) hρ

theorem contactClock_terminal_box_of_chart {P : ScalarIdentityPiece A} {ε η ρ : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p) (hρη : ρ ≤ η)
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    (room : ℝ) (hroom : 0 < room)
    (hball : ball (Fin.snoc chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField ((N.clockPower : ℝ) - 1)
        (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
        N.factor.field).domain)
    (hchart : ∀ x ∈ contactBinRegion P B c ρ,
      complexify (contactBinImage N c hc ρ x) ∈ ball (Fin.snoc chartCenter (0 : ℂ)) room)
    (hnozero : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ P.region,
      c₀ ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    Nonempty (TerminalBoxForm (contactClockPiece P hc ρ) η) := by
  obtain ⟨factor, _, _, hscalar, hfactorRoom, hnew⟩ :=
    exists_contact_chart_factor N hc hcpos chartCenter room hroom hball hchart hnozero
  exact ⟨contactClock_terminal_box N hc hcpos hρη factor hscalar hfactorRoom hnew⟩

#print axioms contact_weight_scale
#print axioms relativeClock_power_lower
#print axioms complexify_contact_snoc
#print axioms swapLastTwoReal_involutive
#print axioms contact_euler_baseline_ratio
#print axioms contactBinImage_eq_baseline
#print axioms terminalBox_contact_rooms
#print axioms contactBin_some_chart
#print axioms exists_contact_chart_factor
#print axioms contactClock_terminal_box_of_chart

end Hilbert16.TerminalModels
