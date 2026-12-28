import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.TerminalModels.ContactBoxFactor
import Hilbert16.TerminalModels.ContactBoxForm
import Hilbert16.TerminalModels.ContactBoxRoom
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactChartPieces
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.ContactFactorRooms
/-! # Nozero terminal box on one contact chart

The chart piece is the part of a contact bin whose rescaled argument lies in
one pre-chosen chart. The Euler factor is the factor of a whole-bin chart.
Its ball and the scaled nozero bound are checked on this piece only.
Source: 09-subdivision.tex:130–146,384–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The contact Euler factor on the points of one chart. The scalar identity
and the nozero bound use only the contact bin; the factor ball uses the chart. -/
theorem exists_contact_chart_factor_on_piece {P : ScalarIdentityPiece A} {ε ρ : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p)
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    (room : ℝ) (hroom : 0 < room)
    (hball : ball (Fin.snoc chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField ((N.clockPower : ℝ) - 1)
        (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
        N.factor.field).domain) :
    ∃ factor : ScalarFactor a 1,
      factor.ordinaryCount = N.factor.ordinaryCount + N.profiles.count ∧
      factor.radius = 2 * room ∧
      factor.field.bound = 2 * N.factor.field.bound ∧
      (∀ x ∈ contactChartRegion N hc ρ chartCenter room,
        let Q := contactClockPiece P hc ρ
        let p := fun i : Fin a => x (Fin.castAdd 2 i)
        let baseline := c p
        let θ := (Q.coordinate x).1
        let z := (Q.coordinate x).2
        Q.scalar p (θ, z) =
          (N.amplitude p * baseline ^ ((N.clockPower : ℝ) - 1)) * θ *
            factor.value p (fun _ : Fin 1 => θ / baseline) z) ∧
      (∀ x ∈ contactChartRegion N hc ρ chartCenter room,
        complexify (factor.arguments (fun j => x (Fin.castAdd 2 j))
          ((relativeClockProfile c).value (fun j => x (Fin.castAdd 2 j))
            ((contactClockPiece P hc ρ).coordinate x).1 1)
          ((contactClockPiece P hc ρ).coordinate x).2) ∈
          ball factor.center factor.radius) ∧
      (∀ c₀ : ℝ, 0 < c₀ →
        (∀ x ∈ P.region,
          c₀ ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
            (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
            (P.coordinate x).2|) →
        ∃ c₁ : ℝ, 0 < c₁ ∧
          (0 < ρ → c₁ = c₀ * min 1 ((1 + ρ) ^ ((N.clockPower : ℝ) - 1))) ∧
          ∀ x ∈ contactChartRegion N hc ρ chartCenter room,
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
  refine ⟨factor, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro x hx Q p baseline θ z
    have hx := hx.1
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
    have hchartpt := hx.2
    have hx := hx.1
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
    rw [mem_ball] at hchartpt
    dsimp only [factor] at hchartpt ⊢
    exact lt_of_lt_of_le hchartpt (by linarith)
  · intro c₀ hc₀ hbound
    by_cases hρ : 0 < ρ
    · refine ⟨c₀ * min 1 ((1 + ρ) ^ ((N.clockPower : ℝ) - 1)), ?_, ?_, ?_⟩
      · exact mul_pos hc₀
          (lt_min one_pos (Real.rpow_pos_of_pos (by linarith [hρ]) _))
      · intro _
        rfl
      · intro x hx
        have hx := hx.1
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
    · refine ⟨c₀, hc₀, ?_, ?_⟩
      · intro hρ'
        exact absurd hρ' hρ
      · intro x hx
        have hx := hx.1
        have hsmall := contactClockPiece_small_argument P hc hcpos ρ x hx
        exact absurd (lt_trans hsmall.1 hsmall.2) hρ

/-- One chart piece of a nozero box is a nozero terminal box at tolerance `η`
once the bin width is at most `η`. -/
theorem contactChart_terminal_box {P : ScalarIdentityPiece A} {ε η ρ : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p) (hρη : ρ ≤ η)
    (hordinary : ∀ k, GloballySubanalyticOn B (fun p => N.factor.ordinary p k))
    (hcoeff : ∀ j, GloballySubanalyticOn B (fun p => N.profiles.coefficient j p))
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    {room : ℝ} (hroom : 0 < room)
    (hball : ball (Fin.snoc chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField ((N.clockPower : ℝ) - 1)
        (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
        N.factor.field).domain)
    (hnozero : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ P.region,
      c₀ ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    Nonempty (TerminalBoxForm
      (contactChartPiece N hc hcpos ρ hordinary hcoeff chartCenter hroom) η) := by
  obtain ⟨factor, _, _, _, hscalar, hfactorRoom, hnew⟩ :=
    exists_contact_chart_factor_on_piece N hc hcpos chartCenter room hroom hball
  have hcoord :
      (contactChartPiece N hc hcpos ρ hordinary hcoeff chartCenter hroom).coordinate =
        (contactClockPiece P hc ρ).coordinate := rfl
  have hsc :
      (contactChartPiece N hc hcpos ρ hordinary hcoeff chartCenter hroom).scalar =
        (contactClockPiece P hc ρ).scalar := rfl
  exact ⟨{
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
      obtain ⟨c₀, hc₀, hbound⟩ := hnozero
      obtain ⟨c₁, hc₁, _, hvalueBound⟩ := hnew c₀ hc₀ hbound
      refine Or.inl ⟨c₁, hc₁, fun x hx => ?_⟩
      rw [contactChartPiece_region N hc hcpos ρ hordinary hcoeff chartCenter hroom] at hx
      exact hvalueBound x hx
  }⟩

#print axioms exists_contact_chart_factor_on_piece
#print axioms contactChart_terminal_box

end Hilbert16.TerminalModels
