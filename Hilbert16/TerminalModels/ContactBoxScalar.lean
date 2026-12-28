import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.SignedClock
import Hilbert16.TerminalModels.ChartClockBoxes
import Hilbert16.TerminalModels.ContactEulerFields
/-! # Euler scalar on a contact chart of a terminal box

Ordinary inputs and the state have weight zero. Each pure-time profile has
its old clock exponent as weight. The contact clock change then multiplies
the scalar by the ratio of the new clock to the old clock, and that product
is the Euler field of leading time exponent one.
Source: 09-subdivision.tex:130–146,384–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Weights of a terminal-box argument: zero on ordinary inputs and on the
state, and the pure-time exponent on each profile. -/
def boxContactWeight {a o : ℕ} (X : ScalarProfiles a) : Fin (o + X.count + 1) → ℝ :=
  fun i =>
    Fin.addCases
      (fun i' : Fin (o + X.count) =>
        Fin.addCases (fun _ : Fin o => (0 : ℝ)) (fun j : Fin X.count => (X.clockPower j : ℝ)) i')
      (fun _ : Fin 1 => (0 : ℝ))
      i

/-- Baseline data of a terminal-box argument: ordinary inputs, profile
coefficients, and the state. The clock has not yet been inserted. -/
def boxContactBase {a o : ℕ} (X : ScalarProfiles a) (ordinary : Space o)
    (coefficient : Fin X.count → ℝ) (z : ℝ) : Fin (o + X.count + 1) → ℝ :=
  fun i =>
    Fin.addCases
      (fun i' : Fin (o + X.count) =>
        Fin.addCases (fun k : Fin o => ordinary k) (fun j => coefficient j) i')
      (fun _ : Fin 1 => z)
      i

theorem box_arguments_eq_weighted {a o : ℕ} (X : ScalarProfiles a)
    (hpure : ∀ j, X.statePower j = 0) (ordinary : Space o) (p : Space a)
    (τ z : ℝ) :
    Fin.append (Fin.append ordinary (X.value p τ 1)) (fun _ : Fin 1 => z) =
      fun i => boxContactBase X ordinary (fun j => X.coefficient j p) z i *
        τ ^ (boxContactWeight (o := o) X i) := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro i'
    refine Fin.addCases ?_ ?_ i'
    · intro k
      simp only [Fin.append_left, boxContactBase, boxContactWeight, Fin.addCases_left,
        Real.rpow_zero, mul_one]
    · intro j
      simp only [Fin.append_left, Fin.append_right, boxContactBase, boxContactWeight,
        Fin.addCases_left, Fin.addCases_right, pureTime_profile_eq X hpure p τ j]
  · intro k
    simp only [Fin.append_right, boxContactBase, boxContactWeight, Fin.addCases_right,
      Real.rpow_zero, mul_one]

/-- On a contact bin the changed scalar is the Euler field of exponent one.
The new amplitude is the old amplitude times the baseline to the old exponent
minus one, and the new clock is the distance to the baseline. -/
theorem contactClock_box_euler {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p) (ρ : ℝ)
    (x : Space (a + 2)) (hx : x ∈ contactBinRegion P B c ρ) :
    let Q := contactClockPiece P hc ρ
    let p := fun i : Fin a => x (Fin.castAdd 2 i)
    let baseline := c p
    let θ := (Q.coordinate x).1
    let z := (Q.coordinate x).2
    let τ := (P.coordinate x).1
    Q.scalar p (θ, z) =
      (N.amplitude p * baseline ^ ((N.clockPower : ℝ) - 1)) * θ *
        (contactEulerField ((N.clockPower : ℝ) - 1)
          (boxContactWeight (o := N.factor.ordinaryCount) N.profiles) N.factor.field).realValue
          (Fin.snoc (fun j =>
            boxContactBase N.profiles (N.factor.ordinary p)
              (fun k => N.profiles.coefficient k p) z j *
              baseline ^ (boxContactWeight (o := N.factor.ordinaryCount) N.profiles j))
            (θ / baseline)) := by
  intro Q p baseline θ z τ
  have hbase : 0 < baseline := hcpos p hx.2.1
  have hθ : 0 < θ := Q.positive_clock x hx
  have hdiff : θ = τ - baseline := by
    simp only [Q, contactClockPiece, clockChangePiece, clockChangeCoordinate, signedClock,
      one_mul, θ, τ, baseline, p]
  have hsum : baseline + θ = τ := by
    rw [hdiff]
    ring
  have hscalar : Q.scalar p (θ, z) = θ / τ * P.scalar p (τ, z) := by
    have hpair : (θ, z) = Q.coordinate x := Prod.ext rfl rfl
    rw [hpair]
    have hsigned : Q.coordinate x = signedClock baseline 1 (τ, z) := by
      simp only [Q, contactClockPiece, clockChangePiece, clockChangeCoordinate, signedClock,
        one_mul, baseline, p, τ, z]
    rw [hsigned]
    have hchange := clockChangePiece_scalar P c (Or.inl rfl) (contactClockDomain P hc ρ)
      p (τ, z)
    simpa [Q, contactClockPiece, hdiff, baseline, τ] using hchange
  have hz : (Q.coordinate x).2 = (P.coordinate x).2 := by
    simp only [Q, contactClockPiece, clockChangePiece, clockChangeCoordinate, signedClock]
  have hid := N.identity x hx.1
  dsimp only at hid
  have hp : (fun j : Fin a => x (Fin.castAdd 2 j)) = p := by
    dsimp only [p]
  have hτdef : (P.coordinate x).1 = τ := by
    dsimp only [τ]
  have hz' : (P.coordinate x).2 = z := by
    rw [← hz]
  rw [hp, hτdef, hz'] at hid
  simp only [Real.rpow_eq_pow] at hid
  rw [hscalar, hid, ScalarFactor.value]
  have harg := box_arguments_eq_weighted N.profiles N.pure_time (N.factor.ordinary p) p τ z
  rw [ScalarFactor.arguments, harg]
  have hmul : θ / τ * (N.amplitude p * τ ^ (N.clockPower : ℝ) *
      N.factor.field.realValue (fun i =>
        boxContactBase N.profiles (N.factor.ordinary p)
          (fun k => N.profiles.coefficient k p) z i *
          τ ^ (boxContactWeight (o := N.factor.ordinaryCount) N.profiles i))) =
      θ / (baseline + θ) * N.amplitude p * (baseline + θ) ^ (N.clockPower : ℝ) *
        N.factor.field.realValue (fun i =>
          boxContactBase N.profiles (N.factor.ordinary p)
            (fun k => N.profiles.coefficient k p) z i *
            (baseline + θ) ^ (boxContactWeight (o := N.factor.ordinaryCount) N.profiles i)) := by
    rw [hsum]
    calc
      θ / τ * (N.amplitude p * τ ^ (N.clockPower : ℝ) *
          N.factor.field.realValue (fun i =>
            boxContactBase N.profiles (N.factor.ordinary p)
              (fun k => N.profiles.coefficient k p) z i *
              τ ^ (boxContactWeight (o := N.factor.ordinaryCount) N.profiles i))) =
          θ / τ * (N.amplitude p * τ ^ (N.clockPower : ℝ)) *
            N.factor.field.realValue (fun i =>
              boxContactBase N.profiles (N.factor.ordinary p)
                (fun k => N.profiles.coefficient k p) z i *
                τ ^ (boxContactWeight (o := N.factor.ordinaryCount) N.profiles i)) := by
        rw [← mul_assoc]
      _ = θ / τ * N.amplitude p * τ ^ (N.clockPower : ℝ) *
          N.factor.field.realValue (fun i =>
            boxContactBase N.profiles (N.factor.ordinary p)
              (fun k => N.profiles.coefficient k p) z i *
              τ ^ (boxContactWeight (o := N.factor.ordinaryCount) N.profiles i)) := by
        rw [← mul_assoc]
  rw [hmul]
  exact contact_euler_source_identity (N.amplitude p) (N.clockPower : ℝ) baseline θ
    (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
    (boxContactBase N.profiles (N.factor.ordinary p) (fun k => N.profiles.coefficient k p) z)
    N.factor.field hbase hθ

#print axioms box_arguments_eq_weighted
#print axioms contactClock_box_euler

end Hilbert16.TerminalModels
