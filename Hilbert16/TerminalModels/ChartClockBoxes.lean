import Mathlib.Data.Finset.Max
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalModels.ChartClockBounds
import Hilbert16.TerminalModels.RatioClockBands
import Hilbert16.TerminalModels.TerminalTolerance
/-! # Nozero boxes under a chart-clock ceiling

A nozero terminal box keeps its factor, amplitude, and clock exponent on a
coordinate-preserving subpiece. When every pure-time profile power is
positive, the lower-ratio band under a subanalytic ceiling makes those
profiles smaller than a later tolerance. On parameters whose chart clock is
unbounded the same profiles vanish, so the box already meets every later
tolerance. The simple-root gap is not changed by either cut.
Source: 09-subdivision.tex:113–146,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Finset
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A nozero box passes to a coordinate-preserving subpiece at a tolerance
that already controls every profile. The lower bound does not use the
tolerance. Source: 09-subdivision.tex:365–401. -/
def terminalBoxForm_shrink_nozero {P Q : ScalarIdentityPiece A} {ε η : ℝ}
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (N : TerminalBoxForm P ε)
    (hsmall : ∀ x ∈ Q.region, ∀ j,
      |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| < η)
    (hnozero : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    TerminalBoxForm Q η where
  profiles := N.profiles
  pure_time := N.pure_time
  factor := N.factor
  amplitude := N.amplitude
  amplitude_positive := fun x hx => N.amplitude_positive x (hsub hx)
  clockPower := N.clockPower
  profile_small := fun x hx j => by
    rw [hcoord]
    exact hsmall x hx j
  room := fun x hx => by
    rw [hcoord]
    exact N.room x (hsub hx)
  identity := fun x hx => by
    rw [hcoord, hscalar]
    exact N.identity x (hsub hx)
  alternative := by
    obtain ⟨c, hc, hbound⟩ := hnozero
    refine Or.inl ⟨c, hc, fun x hx => ?_⟩
    rw [hcoord]
    exact hbound x (hsub hx)

/-- With no profiles, a nozero box meets every tolerance on the same piece.
Source: 09-subdivision.tex:384–390. -/
theorem terminalBox_nozero_without_profiles {P : ScalarIdentityPiece A} {ε η : ℝ}
    (N : TerminalBoxForm P ε) (hcount : N.profiles.count = 0)
    (hnozero : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    Nonempty (TerminalBoxForm P η) := by
  refine ⟨terminalBoxForm_shrink_nozero (fun _ hx => hx) rfl rfl N ?_ hnozero⟩
  intro _ _ j
  exact (Fin.cast hcount j).elim0

theorem pureTime_profile_eq {a : ℕ} (X : ScalarProfiles a)
    (hpure : ∀ j, X.statePower j = 0) (p : Space a) (τ : ℝ) (j) :
    X.value p τ 1 j = X.coefficient j p * τ ^ (X.clockPower j : ℝ) := by
  unfold ScalarProfiles.value
  rw [hpure j]
  simp only [Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one]

/-- The strictest positive-power ratio that forces every profile below `η`. -/
theorem exists_positive_profile_ratio {a : ℕ} (X : ScalarProfiles a) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hne : 0 < X.count) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ j, θ ≤ (η / ε) ^ (X.clockPower j : ℝ)⁻¹ := by
  have hfin : (univ : Finset (Fin X.count)).Nonempty := ⟨⟨0, hne⟩, mem_univ _⟩
  obtain ⟨j0, -, hmin⟩ := exists_min_image univ
    (fun j => (η / ε) ^ (X.clockPower j : ℝ)⁻¹) hfin
  refine ⟨(η / ε) ^ (X.clockPower j0 : ℝ)⁻¹, smallness_ratio_pos hε hη, ?_⟩
  intro j
  exact hmin j (mem_univ j)

theorem terminalBox_profiles_small_on_ratio {P : ScalarIdentityPiece A} {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (N : TerminalBoxForm P ε)
    (hpos : ∀ j, 0 < (N.profiles.clockPower j : ℝ))
    {B : Set (Space a)} {g : Space a → ℝ} (hg : GloballySubanalyticOn B g)
    (hgp : ∀ p ∈ B, 0 < g p)
    (hceil : ∀ p ∈ B, ∀ j,
      |N.profiles.coefficient j p| * g p ^ (N.profiles.clockPower j : ℝ) ≤ ε)
    {θ : ℝ} (hθ : ∀ j, θ ≤ (η / ε) ^ (N.profiles.clockPower j : ℝ)⁻¹)
    (x : Space (a + 2)) (hx : x ∈ (ratioClockPiece P hg 0 θ).region) (j) :
    |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| < η := by
  let p := fun i : Fin a => x (Fin.castAdd 2 i)
  have hp : p ∈ B := hx.2.1
  have hτ0 : 0 < (P.coordinate x).1 := P.positive_clock x hx.1
  have hg0 : 0 < g p := hgp p hp
  have hτ : (P.coordinate x).1 <
      (η / ε) ^ (N.profiles.clockPower j : ℝ)⁻¹ * g p := by
    exact lt_of_lt_of_le hx.2.2.2
      (mul_le_mul_of_nonneg_right (hθ j) (le_of_lt hg0))
  have hmono := monomial_small_on_lower_ratio (b := N.profiles.coefficient j p)
    (g := g p) (r := (N.profiles.clockPower j : ℝ)) (hpos j) hg0 hε hη
    (hceil p hp j) hτ0 hτ
  rw [pureTime_profile_eq N.profiles N.pure_time p (P.coordinate x).1 j, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (le_of_lt hτ0) _)]
  exact hmono

/-- Positive pure-time profiles of a nozero box drop below `η` on one
lower-ratio band. The threshold is at most `1` whenever `η ≤ ε`. -/
theorem exists_nozero_box_on_positive_ratio {P : ScalarIdentityPiece A} {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε) (N : TerminalBoxForm P ε)
    (hpos : ∀ j, 0 < (N.profiles.clockPower j : ℝ))
    {B : Set (Space a)} {g : Space a → ℝ} (hg : GloballySubanalyticOn B g)
    (hgp : ∀ p ∈ B, 0 < g p)
    (hceil : ∀ p ∈ B, ∀ j,
      |N.profiles.coefficient j p| * g p ^ (N.profiles.clockPower j : ℝ) ≤ ε)
    (hnozero : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    (hne : 0 < N.profiles.count) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      Nonempty (TerminalBoxForm (ratioClockPiece P hg 0 θ) η) := by
  obtain ⟨θ, hθ0, hθ⟩ := exists_positive_profile_ratio N.profiles hε hη hne
  have hθ1 : θ ≤ 1 :=
    le_trans (hθ ⟨0, hne⟩) (smallness_ratio_le_one hε hη hηε (hpos ⟨0, hne⟩))
  refine ⟨θ, hθ0, hθ1, ⟨terminalBoxForm_shrink_nozero (fun _ hx => hx.1) rfl rfl N
    (fun x hx j => terminalBox_profiles_small_on_ratio hε hη N hpos hg hgp hceil hθ x hx j)
    hnozero⟩⟩

theorem terminalBox_profile_monomial {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (y : Space (a + 2)) (j) :
    N.profiles.value (fun i => y (Fin.castAdd 2 i)) (P.coordinate y).1 1 j =
      N.profiles.coefficient j (chartParameters y) *
        chartClock P y ^ (N.profiles.clockPower j : ℝ) := by
  unfold chartParameters chartClock
  exact pureTime_profile_eq N.profiles N.pure_time
    (fun i => y (Fin.castAdd 2 i)) (P.coordinate y).1 j

theorem terminalBox_chartClock_profile_bound {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpos : ∀ j, 0 < (N.profiles.clockPower j : ℝ))
    {p : Space a} (hp : p ∈ chartClockGoodBase P) (j) :
    |N.profiles.coefficient j p| *
      chartClockCeiling P p ^ (N.profiles.clockPower j : ℝ) ≤ ε := by
  apply chartClockCeiling_monomial_le P (N.profiles.coefficient j) (hpos j)
  · intro y hy
    have hs := N.profile_small y hy j
    have hnonneg : 0 ≤ chartClock P y ^ (N.profiles.clockPower j : ℝ) := by
      unfold chartClock
      exact Real.rpow_nonneg (le_of_lt (P.positive_clock y hy)) _
    rw [terminalBox_profile_monomial N y j, abs_mul, abs_of_nonneg hnonneg] at hs
    exact hs
  · exact hp

theorem terminalBox_profile_zero_on_unbounded {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpos : ∀ j, 0 < (N.profiles.clockPower j : ℝ))
    {x : Space (a + 2)}
    (hp : chartParameters x ∈ chartClockUnboundedBase P) (j) :
    N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j = 0 := by
  have hsmall : ∀ y ∈ P.region,
      |N.profiles.coefficient j (chartParameters y)| *
        chartClock P y ^ (N.profiles.clockPower j : ℝ) < ε := by
    intro y hy
    have hs := N.profile_small y hy j
    have hnonneg : 0 ≤ chartClock P y ^ (N.profiles.clockPower j : ℝ) := by
      unfold chartClock
      exact Real.rpow_nonneg (le_of_lt (P.positive_clock y hy)) _
    rw [terminalBox_profile_monomial N y j, abs_mul, abs_of_nonneg hnonneg] at hs
    exact hs
  have hb := monomial_vanish_on_unbounded_chart_clock P (N.profiles.coefficient j)
    (hpos j) hsmall hp
  rw [terminalBox_profile_monomial N x j, hb, zero_mul]

/-- On the bounded chart-clock base, one lower-ratio band carries the nozero
box at the later tolerance. Source: 09-subdivision.tex:113–146,365–401. -/
theorem exists_nozero_box_on_chart_ratio {P : ScalarIdentityPiece A} {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε) (N : TerminalBoxForm P ε)
    (hpos : ∀ j, 0 < (N.profiles.clockPower j : ℝ))
    (hnozero : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    (hne : 0 < N.profiles.count) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      Nonempty (TerminalBoxForm
        (ratioClockPiece P (chartClockCeiling_definable P) 0 θ) η) :=
  exists_nozero_box_on_positive_ratio hε hη hηε N hpos (chartClockCeiling_definable P)
    (fun _ hp => chartClockCeiling_pos P hp)
    (fun _ hp j => terminalBox_chartClock_profile_bound N hpos hp j) hnozero hne

/-- Where the chart clock is unbounded, every positive profile is zero, so
the nozero box meets the later tolerance without a clock cut. -/
theorem nozero_box_on_unbounded_chart {P : ScalarIdentityPiece A} {ε η : ℝ}
    (N : TerminalBoxForm P ε) (hpos : ∀ j, 0 < (N.profiles.clockPower j : ℝ))
    (hη : 0 < η)
    (hnozero : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    Nonempty (TerminalBoxForm
      (chartParameterPiece P (chartClockUnboundedBase_definable P)) η) := by
  refine ⟨terminalBoxForm_shrink_nozero (fun _ hx => hx.1) rfl rfl N ?_ hnozero⟩
  intro x hx j
  rw [terminalBox_profile_zero_on_unbounded N hpos hx.2 j, abs_zero]
  exact hη

#print axioms pureTime_profile_eq
#print axioms terminalBoxForm_shrink_nozero
#print axioms terminalBox_nozero_without_profiles
#print axioms exists_positive_profile_ratio
#print axioms terminalBox_profiles_small_on_ratio
#print axioms exists_nozero_box_on_positive_ratio
#print axioms terminalBox_chartClock_profile_bound
#print axioms terminalBox_profile_zero_on_unbounded
#print axioms exists_nozero_box_on_chart_ratio
#print axioms nozero_box_on_unbounded_chart

end Hilbert16.TerminalModels
