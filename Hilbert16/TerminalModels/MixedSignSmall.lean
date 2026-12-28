import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.ChartClockBaseSplit
import Hilbert16.TerminalModels.ChartClockBounds
import Hilbert16.TerminalModels.ChartClockBoxes
import Hilbert16.TerminalModels.ChartClockFloorBoxes
import Hilbert16.TerminalModels.ChartClockFloorContactCover
import Hilbert16.TerminalModels.ChartClockFloors
import Hilbert16.TerminalModels.ContactBoxForm
import Hilbert16.TerminalModels.RatioClockBands
/-! # All-small cut for mixed pure-time signs

One ratio cannot serve a positive power and a negative power. Each profile
uses its own threshold. A positive power is small on the unbounded chart
clock, and under its ratio of the ceiling. A negative power is small on the
zero floor, and above its ratio of the positive floor. The finite
intersection keeps the original clock and meets a later tolerance. Together
with the contact bins of exponent one, that cut subdivides the original
piece. A positive power uses the ceiling, and a negative power uses the
floor.
Source: 09-subdivision.tex:113–146,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.ScalarSubdivision Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A pure-time profile has a nonzero clock exponent. -/
theorem terminalBox_profile_clock_sign {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (j : Fin N.profiles.count) :
    0 < (N.profiles.clockPower j : ℝ) ∨ (N.profiles.clockPower j : ℝ) < 0 := by
  have hclock : N.profiles.clockPower j ≠ 0 := by
    rcases N.profiles.nonconstant j with h | h
    · exact h
    · exact absurd (N.pure_time j) h
  rcases lt_trichotomy (N.profiles.clockPower j) 0 with hlt | heq | hgt
  · right
    rw [← Rat.cast_zero]
    exact (Rat.cast_lt).mpr hlt
  · exact absurd heq hclock
  · exact Or.inl (Rat.cast_pos.mpr hgt)

def mixedProfileThreshold (ε η : ℝ) (r : ℚ) : ℝ :=
  (η / ε) ^ (r : ℝ)⁻¹

/-- Points where profile `j` is forced below the later tolerance. -/
def mixedProfileSmallRegion {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (η : ℝ) (j : Fin N.profiles.count) :
    Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧
    ((0 < (N.profiles.clockPower j : ℝ) ∧
        (chartParameters x ∈ chartClockUnboundedBase P ∨
          chartParameters x ∈ chartClockGoodBase P ∧
            chartClock P x < mixedProfileThreshold ε η (N.profiles.clockPower j) *
              chartClockCeiling P (chartParameters x))) ∨
      ((N.profiles.clockPower j : ℝ) < 0 ∧
        (chartParameters x ∈ chartClockZeroFloorBase P ∨
          chartParameters x ∈ chartClockPositiveFloorBase P ∧
            mixedProfileThreshold ε η (N.profiles.clockPower j) *
              chartClockFloor P (chartParameters x) < chartClock P x)))}

theorem mixedProfileSmallRegion_positive {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (η : ℝ) (j : Fin N.profiles.count)
    (hpos : 0 < (N.profiles.clockPower j : ℝ)) :
    mixedProfileSmallRegion N η j =
      chartParameterRegion P (chartClockUnboundedBase P) ∪
        ratioClockRegion P (chartClockGoodBase P) (chartClockCeiling P) 0
          (mixedProfileThreshold ε η (N.profiles.clockPower j)) := by
  ext x
  simp only [mixedProfileSmallRegion, chartParameterRegion, ratioClockRegion,
    mixedProfileThreshold, chartClock, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨hxreg, hbranch⟩
    rcases hbranch with ⟨-, hunb | ⟨hgood, hclock⟩⟩ | ⟨hneg, -⟩
    · exact Or.inl ⟨hxreg, hunb⟩
    · refine Or.inr ⟨hxreg, hgood, ?_, hclock⟩
      rw [zero_mul]
      exact P.positive_clock x hxreg
    · exact absurd hneg (lt_asymm hpos)
  · rintro (⟨hxreg, hunb⟩ | ⟨hxreg, hgood, -, hclock⟩)
    · exact ⟨hxreg, Or.inl ⟨hpos, Or.inl hunb⟩⟩
    · exact ⟨hxreg, Or.inl ⟨hpos, Or.inr ⟨hgood, hclock⟩⟩⟩

theorem mixedProfileSmallRegion_negative {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (η : ℝ) (j : Fin N.profiles.count)
    (hneg : (N.profiles.clockPower j : ℝ) < 0) :
    mixedProfileSmallRegion N η j =
      chartParameterRegion P (chartClockZeroFloorBase P) ∪
        upperClockRegion P (chartClockPositiveFloorBase P) (chartClockFloor P)
          (mixedProfileThreshold ε η (N.profiles.clockPower j)) := by
  ext x
  simp only [mixedProfileSmallRegion, chartParameterRegion, upperClockRegion,
    mixedProfileThreshold, chartClock, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨hxreg, hbranch⟩
    rcases hbranch with ⟨hpos, -⟩ | ⟨-, hzero | ⟨hfloor, hclock⟩⟩
    · exact absurd hpos (lt_asymm hneg)
    · exact Or.inl ⟨hxreg, hzero⟩
    · exact Or.inr ⟨hxreg, hfloor, hclock⟩
  · rintro (⟨hxreg, hzero⟩ | ⟨hxreg, hfloor, hclock⟩)
    · exact ⟨hxreg, Or.inr ⟨hneg, Or.inl hzero⟩⟩
    · exact ⟨hxreg, Or.inr ⟨hneg, Or.inr ⟨hfloor, hclock⟩⟩⟩

theorem mixedProfileSmallRegion_definable {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (η : ℝ) (j : Fin N.profiles.count) :
    GloballySubanalytic (mixedProfileSmallRegion N η j) := by
  rcases terminalBox_profile_clock_sign N j with hpos | hneg
  · rw [mixedProfileSmallRegion_positive N η j hpos]
    exact globallySubanalytic_union
      (chartParameterRegion_definable P (chartClockUnboundedBase_definable P))
      (ratioClockRegion_definable P (chartClockCeiling_definable P) 0
        (mixedProfileThreshold ε η (N.profiles.clockPower j)))
  · rw [mixedProfileSmallRegion_negative N η j hneg]
    exact globallySubanalytic_union
      (chartParameterRegion_definable P (chartClockZeroFloorBase_definable P))
      (upperClockRegion_definable P (chartClockFloor_positive_definable P)
        (mixedProfileThreshold ε η (N.profiles.clockPower j)))

theorem mixedProfileSmallRegion_fiber_open {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (η : ℝ) (j : Fin N.profiles.count) (p : Space a) :
    IsOpen {z : Plane |
      Fin.append p (planeCoordinates z) ∈ mixedProfileSmallRegion N η j} := by
  rcases terminalBox_profile_clock_sign N j with hpos | hneg
  · rw [mixedProfileSmallRegion_positive N η j hpos]
    convert (chartParameterRegion_fiber_open P (chartClockUnboundedBase P) p).union
        (ratioClockRegion_fiber_open P (chartClockGoodBase P) (chartClockCeiling P) 0
          (mixedProfileThreshold ε η (N.profiles.clockPower j)) p) using 1
    ext z
    simp only [mem_union, mem_ofPred_eq]
  · rw [mixedProfileSmallRegion_negative N η j hneg]
    convert (chartParameterRegion_fiber_open P (chartClockZeroFloorBase P) p).union
        (upperClockRegion_fiber_open P (chartClockPositiveFloorBase P)
          (chartClockFloor P)
          (mixedProfileThreshold ε η (N.profiles.clockPower j)) p) using 1
    ext z
    simp only [mem_union, mem_ofPred_eq]

/-- Parameters where every pure-time profile is small at the later tolerance. -/
def mixedSignSmallRegion {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (η : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ ∀ j, x ∈ mixedProfileSmallRegion N η j}

theorem mixedSignSmallRegion_definable {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (η : ℝ) :
    GloballySubanalytic (mixedSignSmallRegion N η) := by
  have hforall := globallySubanalytic_forall_fin
    (fun j => mixedProfileSmallRegion N η j)
    (fun j => mixedProfileSmallRegion_definable N η j)
  convert P.region_definable.inter hforall using 1
  ext x
  simp only [mixedSignSmallRegion, mem_inter_iff, mem_ofPred_eq]

private theorem isOpen_iInter_fin {m : ℕ} (s : Fin m → Set Plane)
    (h : ∀ j, IsOpen (s j)) : IsOpen (⋂ j, s j) := by
  induction m with
  | zero =>
    have hempty : (⋂ j, s j) = (univ : Set Plane) := by
      ext z
      simp [iInter_of_empty]
    rw [hempty]
    exact isOpen_univ
  | succ m ih =>
    have hinit : IsOpen (⋂ j : Fin m, s j.castSucc) :=
      ih (fun j => s j.castSucc) (fun j => h j.castSucc)
    have heq : (⋂ j, s j) = (⋂ j : Fin m, s j.castSucc) ∩ s (Fin.last m) := by
      ext z
      simp only [mem_inter_iff, mem_iInter]
      constructor
      · intro hz
        exact ⟨fun j => hz j.castSucc, hz (Fin.last m)⟩
      · intro hz j
        exact Fin.lastCases hz.2 (fun k => hz.1 k) j
    rw [heq]
    exact hinit.inter (h (Fin.last m))

theorem mixedSignSmallRegion_fiber_open {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (η : ℝ) (p : Space a) :
    IsOpen {z : Plane |
      Fin.append p (planeCoordinates z) ∈ mixedSignSmallRegion N η} := by
  let s : Fin N.profiles.count → Set Plane := fun j =>
    {z | Fin.append p (planeCoordinates z) ∈ mixedProfileSmallRegion N η j}
  have hs : IsOpen (⋂ j, s j) :=
    isOpen_iInter_fin s (fun j => mixedProfileSmallRegion_fiber_open N η j p)
  convert (P.region_fiber_open p).inter hs using 1
  ext z
  simp only [mixedSignSmallRegion, s, mem_inter_iff, mem_iInter, mem_ofPred_eq]

def mixedSignSmallPiece {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (η : ℝ) : ScalarIdentityPiece A :=
  restrictScalarPiece P (mixedSignSmallRegion N η) (fun _ hx => hx.1)
    (mixedSignSmallRegion_fiber_open N η)
    (mixedSignSmallRegion_definable N η)

theorem terminalBox_profile_clock_small {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (j : Fin N.profiles.count) {y : Space (a + 2)}
    (hy : y ∈ P.region) :
    |N.profiles.coefficient j (chartParameters y)| *
      chartClock P y ^ (N.profiles.clockPower j : ℝ) < ε := by
  have hs := N.profile_small y hy j
  have hnonneg : 0 ≤ chartClock P y ^ (N.profiles.clockPower j : ℝ) := by
    unfold chartClock
    exact Real.rpow_nonneg (le_of_lt (P.positive_clock y hy)) _
  rw [terminalBox_profile_monomial N y j, abs_mul, abs_of_nonneg hnonneg] at hs
  exact hs

theorem terminalBox_one_profile_zero_on_unbounded {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (j : Fin N.profiles.count)
    (hpos : 0 < (N.profiles.clockPower j : ℝ)) {x : Space (a + 2)}
    (hp : chartParameters x ∈ chartClockUnboundedBase P) :
    N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j = 0 := by
  have hb := monomial_vanish_on_unbounded_chart_clock P (N.profiles.coefficient j) hpos
    (fun y hy => terminalBox_profile_clock_small N j hy) hp
  rw [terminalBox_profile_monomial N x j, hb, zero_mul]

theorem terminalBox_one_profile_zero_on_zero_floor {P : ScalarIdentityPiece A} {ε : ℝ}
    (hε : 0 < ε) (N : TerminalBoxForm P ε) (j : Fin N.profiles.count)
    (hneg : (N.profiles.clockPower j : ℝ) < 0) {x : Space (a + 2)}
    (hp : chartParameters x ∈ chartClockZeroFloorBase P) :
    N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j = 0 := by
  have hb := chartClock_vanish_on_zero_floor P (N.profiles.coefficient j) hneg hε
    (fun y hy => terminalBox_profile_clock_small N j hy) hp.1
    (chartClockFloor_zero_of_mem P hp)
  rw [terminalBox_profile_monomial N x j, hb, zero_mul]

theorem mixedSignSmall_profile_lt {P : ScalarIdentityPiece A} {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (N : TerminalBoxForm P ε) {x : Space (a + 2)}
    (hx : x ∈ mixedSignSmallRegion N η) (j : Fin N.profiles.count) :
    |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| < η := by
  rcases terminalBox_profile_clock_sign N j with hpos | hneg
  · have hj : x ∈ mixedProfileSmallRegion N η j := hx.2 j
    rw [mixedProfileSmallRegion_positive N η j hpos, mem_union] at hj
    rcases hj with hunb | hratio
    · simp only [chartParameterRegion, mem_ofPred_eq] at hunb
      rw [terminalBox_one_profile_zero_on_unbounded N j hpos hunb.2, abs_zero]
      exact hη
    · simp only [ratioClockRegion, mixedProfileThreshold, mem_ofPred_eq] at hratio
      have hg0 : 0 < chartClockCeiling P (fun i => x (Fin.castAdd 2 i)) :=
        chartClockCeiling_pos P hratio.2.1
      have hτ0 : 0 < (P.coordinate x).1 := P.positive_clock x hratio.1
      have hbound := chartClockCeiling_monomial_le P (N.profiles.coefficient j) hpos
        (fun y hy => terminalBox_profile_clock_small N j hy) hratio.2.1
      have hmono := monomial_small_on_lower_ratio hpos hg0 hε hη hbound hτ0 hratio.2.2.2
      have hnonneg : 0 ≤ chartClock P x ^ (N.profiles.clockPower j : ℝ) := by
        unfold chartClock
        exact Real.rpow_nonneg (le_of_lt hτ0) _
      rw [terminalBox_profile_monomial N x j, abs_mul, abs_of_nonneg hnonneg]
      unfold chartClock chartParameters
      exact hmono
  · have hj : x ∈ mixedProfileSmallRegion N η j := hx.2 j
    rw [mixedProfileSmallRegion_negative N η j hneg, mem_union] at hj
    rcases hj with hzero | hupper
    · simp only [chartParameterRegion, mem_ofPred_eq] at hzero
      rw [terminalBox_one_profile_zero_on_zero_floor hε N j hneg hzero.2, abs_zero]
      exact hη
    · simp only [upperClockRegion, mixedProfileThreshold, mem_ofPred_eq] at hupper
      have hf0 : 0 < chartClockFloor P (fun i => x (Fin.castAdd 2 i)) := hupper.2.1.2
      have hbound := chartClockFloor_monomial_le P (N.profiles.coefficient j) hneg
        (fun y hy => terminalBox_profile_clock_small N j hy) hupper.2.1
      have hmono := monomial_small_on_upper_ratio hneg hf0 hε hη hbound hupper.2.2
      have hτ0 : 0 < (P.coordinate x).1 := P.positive_clock x hupper.1
      have hnonneg : 0 ≤ chartClock P x ^ (N.profiles.clockPower j : ℝ) := by
        unfold chartClock
        exact Real.rpow_nonneg (le_of_lt hτ0) _
      rw [terminalBox_profile_monomial N x j, abs_mul, abs_of_nonneg hnonneg]
      unfold chartClock chartParameters
      exact hmono

/-- The all-small intersection carries the nozero box at the later tolerance.
The original clock exponents stay in place. -/
theorem exists_mixed_sign_small_box {P : ScalarIdentityPiece A} {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (N : TerminalBoxForm P ε)
    (hnozero : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    Nonempty (TerminalBoxForm (mixedSignSmallPiece N η) η) := by
  refine ⟨terminalBoxForm_shrink_nozero (fun _ hx => hx.1) rfl rfl N
    (fun x hx j => mixedSignSmall_profile_lt hε hη N hx j) hnozero⟩

/-- A realized point is all-small, or one profile has its clock ratio in the
contact interval of its ceiling or its floor. Source: 09-subdivision.tex:113–146. -/
theorem mixedSign_small_or_contact_ratio {P : ScalarIdentityPiece A} {ε η : ℝ}
    (N : TerminalBoxForm P ε) {x : Space (a + 2)} (hx : x ∈ P.region) :
    x ∈ mixedSignSmallRegion N η ∨
      ∃ j : Fin N.profiles.count,
        (0 < (N.profiles.clockPower j : ℝ) ∧
            chartParameters x ∈ chartClockGoodBase P ∧
            mixedProfileThreshold ε η (N.profiles.clockPower j) ≤
              chartClock P x / chartClockCeiling P (chartParameters x) ∧
            chartClock P x / chartClockCeiling P (chartParameters x) ≤ 1) ∨
          ((N.profiles.clockPower j : ℝ) < 0 ∧
            chartParameters x ∈ chartClockPositiveFloorBase P ∧
            1 ≤ chartClock P x / chartClockFloor P (chartParameters x) ∧
            chartClock P x / chartClockFloor P (chartParameters x) ≤
              mixedProfileThreshold ε η (N.profiles.clockPower j)) := by
  by_cases hsmall : x ∈ mixedSignSmallRegion N η
  · exact Or.inl hsmall
  · right
    have hex : ∃ j, ¬ x ∈ mixedProfileSmallRegion N η j := by
      by_contra hnone
      have hall : ∀ j, x ∈ mixedProfileSmallRegion N η j := by
        intro j
        by_contra hj
        exact hnone ⟨j, hj⟩
      exact hsmall ⟨hx, hall⟩
    obtain ⟨j, hj⟩ := hex
    rcases terminalBox_profile_clock_sign N j with hpos | hneg
    · refine ⟨j, Or.inl ?_⟩
      rw [mixedProfileSmallRegion_positive N η j hpos, mem_union, not_or] at hj
      have hpnot : chartParameters x ∉ chartClockUnboundedBase P := by
        intro hp
        exact hj.1 ⟨hx, hp⟩
      have hpgood : chartParameters x ∈ chartClockGoodBase P := by
        rcases chartClock_good_or_unbounded P hx with hgood | hunb
        · exact hgood
        · exact absurd hunb hpnot
      have hge : mixedProfileThreshold ε η (N.profiles.clockPower j) *
          chartClockCeiling P (chartParameters x) ≤ chartClock P x := by
        apply le_of_not_gt
        intro hlt
        apply hj.2
        refine ⟨hx, hpgood, ?_, hlt⟩
        rw [zero_mul]
        exact P.positive_clock x hx
      have hg0 : 0 < chartClockCeiling P (chartParameters x) :=
        chartClockCeiling_pos P hpgood
      have hle : chartClock P x ≤ chartClockCeiling P (chartParameters x) :=
        chartClock_le_ceiling P hx hpgood
      exact ⟨hpos, hpgood, (le_div_iff₀ hg0).mpr hge, (div_le_one hg0).mpr hle⟩
    · refine ⟨j, Or.inr ?_⟩
      rw [mixedProfileSmallRegion_negative N η j hneg, mem_union, not_or] at hj
      have hpnot : chartParameters x ∉ chartClockZeroFloorBase P := by
        intro hp
        exact hj.1 ⟨hx, hp⟩
      have hpfloor : chartParameters x ∈ chartClockPositiveFloorBase P := by
        rcases chartClock_positive_floor_or_zero P hx with hfloor | hzero
        · exact hfloor
        · exact absurd hzero hpnot
      have hle : chartClock P x ≤
          mixedProfileThreshold ε η (N.profiles.clockPower j) *
            chartClockFloor P (chartParameters x) := by
        apply le_of_not_gt
        intro hlt
        exact hj.2 ⟨hx, hpfloor, hlt⟩
      have hge : chartClockFloor P (chartParameters x) ≤ chartClock P x :=
        chartClock_ge_floor P hx hpfloor.1
      have hf0 : 0 < chartClockFloor P (chartParameters x) := hpfloor.2
      exact ⟨hneg, hpfloor, (one_le_div hf0).mpr hge,
        (div_le_iff₀ hf0).mpr (by simpa [mul_comm] using hle)⟩

/-- Each profile has finitely many contact bins for its own nonsmall ratio.
A positive power uses the ceiling. A negative power uses the floor. The bin
count depends on the later tolerance; the new clock exponent is `1`.
Source: 09-subdivision.tex:113–146. -/
theorem exists_mixed_sign_profile_contact {P : ScalarIdentityPiece A} {ε η ρ : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε) (hρ : 0 < ρ)
    (N : TerminalBoxForm P ε) (j : Fin N.profiles.count) :
    ∃ q : ℕ, ∃ k : Fin q → ℝ, (∀ i, 0 < k i) ∧
      ∀ x ∈ P.region,
        (0 < (N.profiles.clockPower j : ℝ) →
          chartParameters x ∈ chartClockGoodBase P →
          mixedProfileThreshold ε η (N.profiles.clockPower j) ≤
            chartClock P x / chartClockCeiling P (chartParameters x) →
          chartClock P x / chartClockCeiling P (chartParameters x) ≤ 1 →
          ∃ i, x ∈ (contactClockPiece P
            (scaledCeiling_definable (chartClockCeiling_definable P) (k i)) ρ).region) ∧
        ((N.profiles.clockPower j : ℝ) < 0 →
          chartParameters x ∈ chartClockPositiveFloorBase P →
          1 ≤ chartClock P x / chartClockFloor P (chartParameters x) →
          chartClock P x / chartClockFloor P (chartParameters x) ≤
            mixedProfileThreshold ε η (N.profiles.clockPower j) →
          ∃ i, x ∈ (contactClockPiece P
            (scaledCeiling_definable (chartClockFloor_positive_definable P) (k i)) ρ).region) := by
  rcases terminalBox_profile_clock_sign N j with hpos | hneg
  · obtain ⟨q, k, hk, hcov⟩ := exists_ceiling_contact_cover_le P
      (chartClockCeiling_definable P) (fun p hp => chartClockCeiling_pos P hp)
      (θ := mixedProfileThreshold ε η (N.profiles.clockPower j))
      (smallness_ratio_pos hε hη) hρ
    refine ⟨q, k, hk, fun x hx => ⟨?_, ?_⟩⟩
    · intro _ hp hlo hhi
      unfold chartParameters at hp
      unfold chartClock at hlo hhi
      exact hcov x hx hp hlo hhi
    · intro hr
      exact absurd hr (lt_asymm hpos)
  · obtain ⟨q, k, hk, hcov⟩ := exists_floor_contact_cover_ge P
      (chartClockFloor_positive_definable P) (fun p hp => hp.2)
      (smallness_ratio_ge_one hε hη hηε hneg) hρ
    refine ⟨q, k, hk, fun x hx => ⟨?_, ?_⟩⟩
    · intro hr
      exact absurd hr (lt_asymm hneg)
    · intro _ hp hlo hhi
      unfold chartParameters at hp
      unfold chartClock at hlo hhi
      exact hcov x hx hp hlo hhi

/-- The original piece splits into the all-small cut and the contact bins of
each nonsmall profile. A positive power uses the ceiling. A negative power
uses the floor. Overlap is allowed. The bin count depends on the later
tolerance; the new clock exponent is `1`.
Source: 09-subdivision.tex:113–146. -/
theorem exists_mixed_sign_small_contact_subdivision
    {P : ScalarIdentityPiece A} {ε η ρ : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε) (hρ : 0 < ρ)
    (N : TerminalBoxForm P ε) :
    ∃ (q : Fin N.profiles.count → ℕ) (k : ∀ j, Fin (q j) → ℝ)
      (D : ScalarPieceSubdivision P),
      (∀ j (i : Fin (q j)), 0 < k j i) ∧
        ∃ e : Sum Unit (Σ j : Fin N.profiles.count, Fin (q j)) ≃ Fin D.count,
          D.piece (e (Sum.inl ())) = mixedSignSmallPiece N η ∧
            ∀ (j : Fin N.profiles.count) (i : Fin (q j)),
              (0 < (N.profiles.clockPower j : ℝ) →
                D.piece (e (Sum.inr ⟨j, i⟩)) = contactClockPiece P
                  (scaledCeiling_definable (chartClockCeiling_definable P) (k j i)) ρ) ∧
              ((N.profiles.clockPower j : ℝ) < 0 →
                D.piece (e (Sum.inr ⟨j, i⟩)) = contactClockPiece P
                  (scaledCeiling_definable (chartClockFloor_positive_definable P)
                    (k j i)) ρ) := by
  classical
  choose q k hrest using fun j =>
    exists_mixed_sign_profile_contact hε hη hηε hρ N j
  let I := Sum Unit (Σ j : Fin N.profiles.count, Fin (q j))
  let e := Fintype.equivFin I
  let contactAt (j : Fin N.profiles.count) (i : Fin (q j)) : ScalarIdentityPiece A :=
    if _ : 0 < (N.profiles.clockPower j : ℝ) then
      contactClockPiece P
        (scaledCeiling_definable (chartClockCeiling_definable P) (k j i)) ρ
    else
      contactClockPiece P
        (scaledCeiling_definable (chartClockFloor_positive_definable P) (k j i)) ρ
  let pick (s : I) : ScalarIdentityPiece A :=
    match s with
    | Sum.inl _ => mixedSignSmallPiece N η
    | Sum.inr s => contactAt s.1 s.2
  let Qk (t : Fin (Fintype.card I)) : ScalarIdentityPiece A := pick (e.symm t)
  have hpieceEq (j : Fin N.profiles.count) (i : Fin (q j)) :
      (0 < (N.profiles.clockPower j : ℝ) →
        contactAt j i = contactClockPiece P
          (scaledCeiling_definable (chartClockCeiling_definable P) (k j i)) ρ) ∧
      (¬ 0 < (N.profiles.clockPower j : ℝ) →
        contactAt j i = contactClockPiece P
          (scaledCeiling_definable (chartClockFloor_positive_definable P) (k j i)) ρ) := by
    constructor
    · intro hpos
      simp only [contactAt]
      rw [dite_eq_left hpos]
    · intro hnot
      simp only [contactAt]
      rw [dite_eq_right hnot]
  let D : ScalarPieceSubdivision P := {
    count := Fintype.card I
    piece := Qk
    subset := fun t x hx => by
      cases hs : e.symm t with
      | inl _ =>
        have hx' : x ∈ (mixedSignSmallPiece N η).region := by
          simpa [Qk, pick, hs] using hx
        exact hx'.1
      | inr s =>
        have hx' : x ∈ (contactAt s.1 s.2).region := by
          simpa [Qk, pick, hs] using hx
        by_cases hpos : 0 < (N.profiles.clockPower s.1 : ℝ)
        · rw [(hpieceEq s.1 s.2).1 hpos,
            contactClockPiece_region_eq
              (scaledCeiling_definable (chartClockCeiling_definable P) (k s.1 s.2)) ρ] at hx'
          exact hx'.1
        · rw [(hpieceEq s.1 s.2).2 hpos,
            contactClockPiece_region_eq
              (scaledCeiling_definable (chartClockFloor_positive_definable P)
                (k s.1 s.2)) ρ] at hx'
          exact hx'.1
    dense := fun p z hz => by
      let x := Fin.append p (planeCoordinates z)
      have hxP : x ∈ P.region := hz
      rcases mixedSign_small_or_contact_ratio N hxP with hsmall | ⟨j, hbranch⟩
      · refine mem_iUnion.mpr ⟨e (Sum.inl ()), subset_closure ?_⟩
        have hQ : Qk (e (Sum.inl ())) = mixedSignSmallPiece N η :=
          congrArg pick (e.symm_apply_apply (Sum.inl ()))
        change x ∈ (Qk (e (Sum.inl ()))).region
        rw [hQ]
        exact hsmall
      · rcases hbranch with hpos | hneg
        · obtain ⟨i, hi⟩ :=
            ((hrest j).2 x hxP).1 hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2
          refine mem_iUnion.mpr ⟨e (Sum.inr ⟨j, i⟩), subset_closure ?_⟩
          have hQ : Qk (e (Sum.inr ⟨j, i⟩)) = contactAt j i :=
            congrArg pick (e.symm_apply_apply (Sum.inr ⟨j, i⟩))
          change x ∈ (Qk (e (Sum.inr ⟨j, i⟩))).region
          rw [hQ, (hpieceEq j i).1 hpos.1]
          exact hi
        · obtain ⟨i, hi⟩ :=
            ((hrest j).2 x hxP).2 hneg.1 hneg.2.1 hneg.2.2.1 hneg.2.2.2
          refine mem_iUnion.mpr ⟨e (Sum.inr ⟨j, i⟩), subset_closure ?_⟩
          have hQ : Qk (e (Sum.inr ⟨j, i⟩)) = contactAt j i :=
            congrArg pick (e.symm_apply_apply (Sum.inr ⟨j, i⟩))
          change x ∈ (Qk (e (Sum.inr ⟨j, i⟩))).region
          rw [hQ, (hpieceEq j i).2 (lt_asymm hneg.1)]
          exact hi }
  refine ⟨q, k, D, fun j i => (hrest j).1 i, e, ?_, ?_⟩
  · exact congrArg pick (e.symm_apply_apply (Sum.inl ()))
  · intro j i
    constructor
    · intro hpos
      have hQ : D.piece (e (Sum.inr ⟨j, i⟩)) = contactAt j i :=
        congrArg pick (e.symm_apply_apply (Sum.inr ⟨j, i⟩))
      rw [hQ]
      exact (hpieceEq j i).1 hpos
    · intro hneg
      have hQ : D.piece (e (Sum.inr ⟨j, i⟩)) = contactAt j i :=
        congrArg pick (e.symm_apply_apply (Sum.inr ⟨j, i⟩))
      rw [hQ]
      exact (hpieceEq j i).2 (lt_asymm hneg)

#print axioms terminalBox_profile_clock_sign
#print axioms mixedProfileSmallRegion_positive
#print axioms mixedProfileSmallRegion_negative
#print axioms mixedProfileSmallRegion_definable
#print axioms mixedProfileSmallRegion_fiber_open
#print axioms mixedSignSmallRegion_definable
#print axioms mixedSignSmallRegion_fiber_open
#print axioms mixedSignSmallPiece
#print axioms terminalBox_profile_clock_small
#print axioms terminalBox_one_profile_zero_on_unbounded
#print axioms terminalBox_one_profile_zero_on_zero_floor
#print axioms mixedSignSmall_profile_lt
#print axioms exists_mixed_sign_small_box
#print axioms mixedSign_small_or_contact_ratio
#print axioms exists_mixed_sign_profile_contact
#print axioms exists_mixed_sign_small_contact_subdivision

end Hilbert16.TerminalModels
