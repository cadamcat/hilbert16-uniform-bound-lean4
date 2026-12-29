import Hilbert16.TerminalModels.ContactBoxForm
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

end Hilbert16.TerminalModels
