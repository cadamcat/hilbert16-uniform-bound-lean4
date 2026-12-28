import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.TerminalModels.ChartClockBoxes
import Hilbert16.TerminalModels.ContactBoxRoom
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.ContactRootFactor
import Hilbert16.TerminalModels.RootChartCover
import Hilbert16.TerminalModels.RpowLipschitz
/-! # Geometry of contact bins of a terminal box

On a contact bin of relative width at most `1/2`, the realized profiles are
the baseline profiles times `(1 + s) ^ q` at the relative clock `s`; the
baseline profiles are bounded by the box tolerance times `2 ^ |q|`, so moving
the relative clock moves the profiles by at most a fixed constant times the
clock change.
Source: 09-subdivision.tex:115–145.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem dist_le_dist_snoc {m : ℕ} (u v : ComplexSpace m) (s t : ℂ) :
    dist u v ≤ dist (Fin.snoc u s : ComplexSpace (m + 1)) (Fin.snoc v t) := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  have h := dist_le_pi_dist (Fin.snoc u s : ComplexSpace (m + 1)) (Fin.snoc v t) i.castSucc
  simpa [Fin.snoc_castSucc] using h

theorem dist_snoc_le_max {m : ℕ} (u v : ComplexSpace m) (s t : ℂ) :
    dist (Fin.snoc u s : ComplexSpace (m + 1)) (Fin.snoc v t) ≤ max (dist u v) (dist s t) := by
  rw [dist_pi_le_iff (le_max_of_le_left dist_nonneg)]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact le_max_right _ _
  · simp only [Fin.snoc_castSucc]; exact (dist_le_pi_dist u v j).trans (le_max_left _ _)

/-- The drift constant of the profiles along the relative clock. -/
def profileDrift {a : ℕ} (X : ScalarProfiles a) (ε : ℝ) : ℝ :=
  ε * ∑ j, |(X.clockPower j : ℝ)| * 2 ^ |(X.clockPower j : ℝ)| * 2 ^ |(X.clockPower j : ℝ) - 1|

theorem profileDrift_nonneg {a : ℕ} (X : ScalarProfiles a) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ profileDrift X ε := by
  unfold profileDrift
  exact mul_nonneg hε (Finset.sum_nonneg fun j _ => by positivity)

/-- Profiles at the clocks `c (1 + s)` and `c (1 + t)` differ by at most the
drift constant times `|s - t|`, once the baseline profiles are bounded by the
tolerance times `2 ^ |q|`. -/
theorem profile_value_shift {a : ℕ} (X : ScalarProfiles a) (hpure : ∀ j, X.statePower j = 0)
    (p : Space a) {c s : ℝ} (hc : 0 < c) (hs : 0 < 1 + s) (j : Fin X.count) :
    X.value p (c * (1 + s)) 1 j = X.value p c 1 j * (1 + s) ^ (X.clockPower j : ℝ) := by
  rw [pureTime_profile_eq X hpure, pureTime_profile_eq X hpure, Real.mul_rpow hc.le hs.le]
  ring

theorem profile_drift_le {a : ℕ} (X : ScalarProfiles a) (hpure : ∀ j, X.statePower j = 0)
    (p : Space a) {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε)
    (hbase : ∀ j, |X.value p c 1 j| ≤ ε * 2 ^ |(X.clockPower j : ℝ)|)
    {s t : ℝ} (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖complexify (X.value p (c * (1 + s)) 1) - complexify (X.value p (c * (1 + t)) 1)‖ ≤
      profileDrift X ε * |s - t| := by
  have hs1 : 0 < 1 + s := by linarith [hs.1]
  have ht1 : 0 < 1 + t := by linarith [ht.1]
  have hD := profileDrift_nonneg X hε
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  simp only [Pi.sub_apply, complexify]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    profile_value_shift X hpure p hc hs1, profile_value_shift X hpure p hc ht1, ← mul_sub,
    abs_mul]
  have hl := one_add_rpow_lipschitz (X.clockPower j : ℝ) hs ht
  have hterm : |(X.clockPower j : ℝ)| * 2 ^ |(X.clockPower j : ℝ)| *
      2 ^ |(X.clockPower j : ℝ) - 1| ≤
      ∑ k, |(X.clockPower k : ℝ)| * 2 ^ |(X.clockPower k : ℝ)| * 2 ^ |(X.clockPower k : ℝ) - 1| :=
    Finset.single_le_sum (f := fun k => |(X.clockPower k : ℝ)| * 2 ^ |(X.clockPower k : ℝ)| *
      2 ^ |(X.clockPower k : ℝ) - 1|) (fun k _ => by positivity) (Finset.mem_univ j)
  calc |X.value p c 1 j| * |(1 + s) ^ (X.clockPower j : ℝ) - (1 + t) ^ (X.clockPower j : ℝ)|
      ≤ (ε * 2 ^ |(X.clockPower j : ℝ)|) *
        (|(X.clockPower j : ℝ)| * 2 ^ |(X.clockPower j : ℝ) - 1| * |s - t|) :=
        mul_le_mul (hbase j) hl (abs_nonneg _) (by positivity)
    _ = ε * (|(X.clockPower j : ℝ)| * 2 ^ |(X.clockPower j : ℝ)| *
        2 ^ |(X.clockPower j : ℝ) - 1|) * |s - t| := by ring
    _ ≤ profileDrift X ε * |s - t| := by
        unfold profileDrift
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm hε) (abs_nonneg _)

/-- On a contact bin of width at most `1/2` the baseline profiles are bounded
by the box tolerance times `2 ^ |q|`. -/
theorem contact_baseline_profile_bound {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ} {ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    {x : Space (a + 2)} (hx : x ∈ contactBinRegion P B c ρ) (hcp : 0 < c (fun i => x (Fin.castAdd 2 i)))
    (j : Fin N.profiles.count) :
    |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (c (fun i => x (Fin.castAdd 2 i))) 1 j| ≤
      ε * 2 ^ |(N.profiles.clockPower j : ℝ)| := by
  set p := fun i => x (Fin.castAdd 2 i)
  set Y := ((P.coordinate x).1 - c p) / c p with hY
  have hY0 : 0 < Y := div_pos (sub_pos.mpr hx.2.2.1) hcp
  have hY1 : Y < ρ := by
    rw [hY, div_lt_iff₀ hcp]
    linarith [hx.2.2.2]
  have hYI : Y ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hτ : c p * (1 + Y) = (P.coordinate x).1 := by
    rw [hY]; field_simp; ring
  have hsmall := N.profile_small x hx.1 j
  rw [← hτ, profile_value_shift N.profiles N.pure_time p hcp (by linarith), abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)] at hsmall
  have hlow := one_add_rpow_ge_half_pow (N.profiles.clockPower j : ℝ) hYI
  have hpos : 0 < (1 / 2 : ℝ) ^ |(N.profiles.clockPower j : ℝ)| := by positivity
  have h2 : (2 : ℝ) ^ |(N.profiles.clockPower j : ℝ)| * (1 / 2) ^ |(N.profiles.clockPower j : ℝ)|
      = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h1 : |N.profiles.value p (c p) 1 j| * (1 / 2) ^ |(N.profiles.clockPower j : ℝ)| ≤ ε :=
    (mul_le_mul_of_nonneg_left hlow (abs_nonneg _)).trans hsmall.le
  have h2' : 0 ≤ (2 : ℝ) ^ |(N.profiles.clockPower j : ℝ)| := by positivity
  calc |N.profiles.value p (c p) 1 j|
      = |N.profiles.value p (c p) 1 j| * (1 / 2) ^ |(N.profiles.clockPower j : ℝ)| *
        2 ^ |(N.profiles.clockPower j : ℝ)| := by rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ _), h2, mul_one]
    _ ≤ ε * 2 ^ |(N.profiles.clockPower j : ℝ)| := mul_le_mul_of_nonneg_right h1 h2'

theorem complexify_snoc {n : ℕ} (v : Space n) (s : ℝ) :
    complexify (Fin.snoc v s : Space (n + 1)) = Fin.snoc (complexify v) (s : ℂ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [complexify]
  · simp [complexify]

/-- The rescaled contact image of a bin point is the baseline joint argument
at the realized state, followed by the relative clock. -/
theorem contactBinImage_complexify {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p) (ρ : ℝ)
    (x : Space (a + 2)) (hx : x ∈ contactBinRegion P B c ρ) :
    complexify (contactBinImage N c hc ρ x) =
      Fin.snoc (jointArgs (complexify (Fin.append (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
          (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (c (fun i => x (Fin.castAdd 2 i))) 1)))
          ((P.coordinate x).2 : ℂ))
        ((((contactClockPiece P hc ρ).coordinate x).1 / c (fun i => x (Fin.castAdd 2 i)) : ℝ) :
          ℂ) := by
  rw [contactBinImage_eq_baseline N hc hcpos ρ x hx,
    ← box_arguments_eq_weighted N.profiles N.pure_time, complexify_snoc, complexify_jointArgs]

theorem contactClock_coordinate {P : ScalarIdentityPiece A} {B : Set (Space a)}
    {c : Space a → ℝ} (hc : GloballySubanalyticOn B c) (ρ : ℝ) (x : Space (a + 2)) :
    ((contactClockPiece P hc ρ).coordinate x).1 =
        (P.coordinate x).1 - c (fun i => x (Fin.castAdd 2 i)) ∧
      ((contactClockPiece P hc ρ).coordinate x).2 = (P.coordinate x).2 := by
  constructor <;>
    simp [contactClockPiece, clockChangePiece, clockChangeCoordinate, signedClock]

/-- The contact scalar identity with the explicit contact chart factor. -/
theorem contactChartFactor_scalar {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p) (ρ : ℝ)
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    {room : ℝ} (hroom : 0 < room)
    (hball : ball (Fin.snoc chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField ((N.clockPower : ℝ) - 1)
        (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
        N.factor.field).domain)
    (x : Space (a + 2)) (hx : x ∈ contactBinRegion P B c ρ) :
    (contactClockPiece P hc ρ).scalar (fun i => x (Fin.castAdd 2 i))
        (((contactClockPiece P hc ρ).coordinate x).1, ((contactClockPiece P hc ρ).coordinate x).2) =
      (N.amplitude (fun i => x (Fin.castAdd 2 i)) *
          c (fun i => x (Fin.castAdd 2 i)) ^ ((N.clockPower : ℝ) - 1)) *
        ((contactClockPiece P hc ρ).coordinate x).1 *
        (contactChartFactor N c chartCenter hroom hball).value (fun i => x (Fin.castAdd 2 i))
          (fun _ : Fin 1 => ((contactClockPiece P hc ρ).coordinate x).1 /
            c (fun i => x (Fin.castAdd 2 i)))
          ((contactClockPiece P hc ρ).coordinate x).2 := by
  have h := contactClock_box_euler N hc hcpos ρ x hx
  dsimp only at h
  rw [h, contactChartFactor_value_euler]

end Hilbert16.TerminalModels
