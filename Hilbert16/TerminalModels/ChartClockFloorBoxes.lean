import Mathlib.Data.Finset.Max
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalModels.ChartClockBounds
import Hilbert16.TerminalModels.ChartClockBoxes
import Hilbert16.TerminalModels.ChartClockFloors
import Hilbert16.TerminalModels.RatioClockBands
/-! # Nozero boxes under a chart-clock floor

A negative pure-time profile is at most `ε` at a positive chart-clock floor.
The strictest later tolerance is the largest ratio `(η / ε) ^ (1 / r)`.
Above that multiple of the floor every such profile is smaller than `η`, so
the nozero box restricts. Where the floor is zero the coefficient vanishes,
and the box already meets every later tolerance. The simple-root gap is not
changed by either cut.
Source: 09-subdivision.tex:113–146,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint Finset
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem smallness_ratio_ge_one {η ε r : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hle : η ≤ ε) (hr : r < 0) : 1 ≤ (η / ε) ^ r⁻¹ :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hη hε)
    ((div_le_one hε).mpr hle) (inv_nonpos.mpr (le_of_lt hr))

/-- The strictest negative-power ratio that forces every profile below `η`. -/
theorem exists_negative_profile_ratio {a : ℕ} (X : ScalarProfiles a) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hne : 0 < X.count) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ j, (η / ε) ^ (X.clockPower j : ℝ)⁻¹ ≤ θ := by
  have hfin : (univ : Finset (Fin X.count)).Nonempty := ⟨⟨0, hne⟩, mem_univ _⟩
  obtain ⟨j0, -, hmax⟩ := exists_max_image univ
    (fun j => (η / ε) ^ (X.clockPower j : ℝ)⁻¹) hfin
  refine ⟨(η / ε) ^ (X.clockPower j0 : ℝ)⁻¹, smallness_ratio_pos hε hη, ?_⟩
  intro j
  exact hmax j (mem_univ j)

theorem terminalBox_profiles_small_on_upper {P : ScalarIdentityPiece A} {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (N : TerminalBoxForm P ε)
    (hneg : ∀ j, (N.profiles.clockPower j : ℝ) < 0)
    {B : Set (Space a)} {f : Space a → ℝ} (hf : GloballySubanalyticOn B f)
    (hfp : ∀ p ∈ B, 0 < f p)
    (hfloor : ∀ p ∈ B, ∀ j,
      |N.profiles.coefficient j p| * f p ^ (N.profiles.clockPower j : ℝ) ≤ ε)
    {θ : ℝ} (hθ : ∀ j, (η / ε) ^ (N.profiles.clockPower j : ℝ)⁻¹ ≤ θ)
    (x : Space (a + 2)) (hx : x ∈ (upperClockPiece P hf θ).region) (j) :
    |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| < η := by
  let p := fun i : Fin a => x (Fin.castAdd 2 i)
  have hp : p ∈ B := hx.2.1
  have hτ0 : 0 < (P.coordinate x).1 := P.positive_clock x hx.1
  have hf0 : 0 < f p := hfp p hp
  have hτ : (η / ε) ^ (N.profiles.clockPower j : ℝ)⁻¹ * f p < (P.coordinate x).1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hθ j) (le_of_lt hf0)) hx.2.2
  have hmono := monomial_small_on_upper_ratio (b := N.profiles.coefficient j p)
    (f := f p) (r := (N.profiles.clockPower j : ℝ)) (hneg j) hf0 hε hη
    (hfloor p hp j) hτ
  rw [pureTime_profile_eq N.profiles N.pure_time p (P.coordinate x).1 j, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (le_of_lt hτ0) _)]
  exact hmono

/-- Negative pure-time profiles of a nozero box drop below `η` on one
upper-ratio band. The threshold is at least `1` whenever `η ≤ ε`. -/
theorem exists_nozero_box_on_negative_ratio {P : ScalarIdentityPiece A} {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε) (N : TerminalBoxForm P ε)
    (hneg : ∀ j, (N.profiles.clockPower j : ℝ) < 0)
    {B : Set (Space a)} {f : Space a → ℝ} (hf : GloballySubanalyticOn B f)
    (hfp : ∀ p ∈ B, 0 < f p)
    (hfloor : ∀ p ∈ B, ∀ j,
      |N.profiles.coefficient j p| * f p ^ (N.profiles.clockPower j : ℝ) ≤ ε)
    (hnozero : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    (hne : 0 < N.profiles.count) :
    ∃ θ : ℝ, 0 < θ ∧ 1 ≤ θ ∧
      Nonempty (TerminalBoxForm (upperClockPiece P hf θ) η) := by
  obtain ⟨θ, hθ0, hθ⟩ := exists_negative_profile_ratio N.profiles hε hη hne
  have hθ1 : 1 ≤ θ :=
    le_trans (smallness_ratio_ge_one hε hη hηε (hneg ⟨0, hne⟩)) (hθ ⟨0, hne⟩)
  refine ⟨θ, hθ0, hθ1, ⟨terminalBoxForm_shrink_nozero (fun _ hx => hx.1) rfl rfl N
    (fun x hx j => terminalBox_profiles_small_on_upper hε hη N hneg hf hfp hfloor hθ x hx j)
    hnozero⟩⟩

theorem terminalBox_chartClock_negative_profile_bound {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hneg : ∀ j, (N.profiles.clockPower j : ℝ) < 0)
    {p : Space a} (hp : p ∈ chartClockPositiveFloorBase P) (j) :
    |N.profiles.coefficient j p| *
      chartClockFloor P p ^ (N.profiles.clockPower j : ℝ) ≤ ε := by
  apply chartClockFloor_monomial_le P (N.profiles.coefficient j) (hneg j)
  · intro y hy
    have hs := N.profile_small y hy j
    have hnonneg : 0 ≤ chartClock P y ^ (N.profiles.clockPower j : ℝ) := by
      unfold chartClock
      exact Real.rpow_nonneg (le_of_lt (P.positive_clock y hy)) _
    rw [terminalBox_profile_monomial N y j, abs_mul, abs_of_nonneg hnonneg] at hs
    exact hs
  · exact hp

/-- On the positive chart-clock floor, one upper-ratio band carries the nozero
box at the later tolerance. Source: 09-subdivision.tex:113–146,365–401. -/
theorem exists_nozero_box_on_chart_upper {P : ScalarIdentityPiece A} {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε) (N : TerminalBoxForm P ε)
    (hneg : ∀ j, (N.profiles.clockPower j : ℝ) < 0)
    (hnozero : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    (hne : 0 < N.profiles.count) :
    ∃ θ : ℝ, 0 < θ ∧ 1 ≤ θ ∧
      Nonempty (TerminalBoxForm
        (upperClockPiece P (chartClockFloor_positive_definable P) θ) η) :=
  exists_nozero_box_on_negative_ratio hε hη hηε N hneg
    (chartClockFloor_positive_definable P) (fun _ hp => hp.2)
    (fun _ hp j => terminalBox_chartClock_negative_profile_bound N hneg hp j) hnozero hne

def chartClockZeroFloorBase (P : ScalarIdentityPiece A) : Set (Space a) :=
  negClockGoodBase P \ chartClockPositiveFloorBase P

theorem chartClockZeroFloorBase_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (chartClockZeroFloorBase P) := by
  convert (negClockGoodBase_definable P).inter
      (chartClockPositiveFloorBase_definable P).compl using 1
  ext p
  simp only [chartClockZeroFloorBase, mem_sdiff, mem_inter_iff, mem_compl_iff]

theorem chartClockFloor_zero_of_mem (P : ScalarIdentityPiece A) {p : Space a}
    (hp : p ∈ chartClockZeroFloorBase P) : chartClockFloor P p = 0 := by
  have hbase : p ∈ negClockGoodBase P := hp.1
  have hnn := chartClockFloor_nonneg P hbase
  have hnot : ¬ 0 < chartClockFloor P p := by
    intro hlt
    exact hp.2 ⟨hbase, hlt⟩
  exact le_antisymm (le_of_not_gt hnot) hnn

theorem terminalBox_profile_zero_on_zero_floor {P : ScalarIdentityPiece A} {ε : ℝ}
    (hε : 0 < ε) (N : TerminalBoxForm P ε)
    (hneg : ∀ j, (N.profiles.clockPower j : ℝ) < 0)
    {x : Space (a + 2)}
    (hp : chartParameters x ∈ chartClockZeroFloorBase P) (j) :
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
  have hb := chartClock_vanish_on_zero_floor P (N.profiles.coefficient j)
    (hneg j) hε hsmall hp.1 (chartClockFloor_zero_of_mem P hp)
  rw [terminalBox_profile_monomial N x j, hb, zero_mul]

/-- Where the chart-clock floor is zero, every negative profile vanishes, so
the nozero box meets the later tolerance without a clock cut. -/
theorem nozero_box_on_zero_chart_floor {P : ScalarIdentityPiece A} {ε η : ℝ}
    (hε : 0 < ε) (N : TerminalBoxForm P ε)
    (hneg : ∀ j, (N.profiles.clockPower j : ℝ) < 0) (hη : 0 < η)
    (hnozero : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    Nonempty (TerminalBoxForm
      (chartParameterPiece P (chartClockZeroFloorBase_definable P)) η) := by
  refine ⟨terminalBoxForm_shrink_nozero (fun _ hx => hx.1) rfl rfl N ?_ hnozero⟩
  intro x hx j
  rw [terminalBox_profile_zero_on_zero_floor hε N hneg hx.2 j, abs_zero]
  exact hη

#print axioms smallness_ratio_ge_one
#print axioms exists_negative_profile_ratio
#print axioms terminalBox_profiles_small_on_upper
#print axioms exists_nozero_box_on_negative_ratio
#print axioms terminalBox_chartClock_negative_profile_bound
#print axioms exists_nozero_box_on_chart_upper
#print axioms chartClockZeroFloorBase_definable
#print axioms chartClockFloor_zero_of_mem
#print axioms terminalBox_profile_zero_on_zero_floor
#print axioms nozero_box_on_zero_chart_floor

end Hilbert16.TerminalModels
