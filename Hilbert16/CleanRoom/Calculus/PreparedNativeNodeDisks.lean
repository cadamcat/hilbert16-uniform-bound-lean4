import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedExponentialDisk
import Hilbert16.CleanRoom.Calculus.PreparedNativeNodeDiskStep
/-! # Common complex disks of the prepared native logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- Descend through the whole flag using the actual free and dependent
rules. The common constants and finite disk order are chosen before
the selected native path or the evaluation column.
Source: `02-flags.tex:289–364,409–424,426–467,508–552`. -/
theorem nativeNodeDisks (F : FlagSignature m k) {width M : ℝ} (widthPositive : 0 < width) :
    ∃ (floor C : ℝ) (power : ℕ), 0 < floor ∧ Real.exp 1 ≤ C ∧ 1 ≤ power ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (A : FlagSequence F) (q : ℕ) (B : ℝ) (η : Fin k → ℝ),
        (∀ l, GlobalFreeNodeRule A q P B η l) → P.start < P.anchor - B →
        ∀ u : ℝ, P.anchor - B ≤ u → D.domain = interpolationStrip width →
          (∀ l, AnalyticOnNhd ℂ (D.logarithm l) D.domain) →
          (∀ l, D.background u l = (P.referenceBackground u l : ℂ)) →
          (∀ z ∈ D.domain, ∀ l, ‖D.background z l‖ ≤ M) →
          (∀ l, floor ≤ P.referenceLog l u) →
          (∀ l j, l < j → floor ≤ P.referenceLog l u - P.referenceLog j u) →
          (∀ i c, LeadingChild F i c → F.coefficient i c * P.scale c u / 4 ≤ P.referenceLog i u) →
          ∀ i z, z ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog i u)) ^ power) →
            ‖D.logarithm i z‖ ≤ C * P.referenceLog i u := by
  suffices suffix : ∀ depth : ℕ, ∃ (floor C : ℝ) (power : ℕ), 1 ≤ floor ∧ Real.exp 1 ≤ C ∧ 1 ≤ power ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (A : FlagSequence F) (q : ℕ) (B : ℝ) (η : Fin k → ℝ),
        (∀ l, GlobalFreeNodeRule A q P B η l) → P.start < P.anchor - B →
        ∀ u : ℝ, P.anchor - B ≤ u → D.domain = interpolationStrip width →
          (∀ l, AnalyticOnNhd ℂ (D.logarithm l) D.domain) →
          (∀ l, D.background u l = (P.referenceBackground u l : ℂ)) →
          (∀ z ∈ D.domain, ∀ l, ‖D.background z l‖ ≤ M) →
          (∀ l, floor ≤ P.referenceLog l u) →
          (∀ l j, l < j → floor ≤ P.referenceLog l u - P.referenceLog j u) →
          (∀ i c, LeadingChild F i c → F.coefficient i c * P.scale c u / 4 ≤ P.referenceLog i u) →
          ∀ i, m - i.val ≤ depth →
          ∀ z ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog i u)) ^ power),
            ‖D.logarithm i z‖ ≤ C * P.referenceLog i u by
    obtain ⟨floor, C, power, positive, Cpositive, powerPositive, serve⟩ := suffix m
    refine ⟨floor, C, power, zero_lt_one.trans_le positive, Cpositive, powerPositive, ?_⟩
    intro P D A q B η rules backstep u forward domain analytic realBackground bg rows gaps lead i z hz
    exact serve P D A q B η rules backstep u forward domain analytic realBackground bg rows gaps lead i
      (Nat.sub_le _ _) z hz
  intro depth
  induction depth with
  | zero =>
    refine ⟨1, Real.exp 1, 1, le_rfl, le_rfl, le_rfl, ?_⟩
    intro P D A q B η rules backstep u forward domain analytic realBackground bg rows gaps lead i depth z hz
    exact (by have := i.isLt; omega : False).elim
  | succ depth ih =>
    obtain ⟨floor, C, power, floorOne, Cpositive, powerPositive, older⟩ := ih
    obtain ⟨newFloor, newC, _, grow, addRow⟩ :=
      nativeNodeDisk_step F (M := M) widthPositive Cpositive power powerPositive
    refine ⟨max floor newFloor, newC, power + 2 * m + 3,
      floorOne.trans (le_max_left _ _), Cpositive.trans grow, by omega, ?_⟩
    intro P D A q B η rules backstep u forward domain analytic realBackground bg rows gaps lead i bounded z hz
    have oldRows (l : Fin m) : floor ≤ P.referenceLog l u := (le_max_left _ _).trans (rows l)
    have oldGaps (l j : Fin m) (order : l < j) : floor ≤ P.referenceLog l u - P.referenceLog j u :=
      (le_max_left _ _).trans (gaps l j order)
    have prev := older P D A q B η rules backstep u forward domain analytic realBackground bg oldRows oldGaps lead
    by_cases previous : m - i.val ≤ depth
    · have valueOne := floorOne.trans (oldRows i)
      have fit := preparedLogDisk_mono (u : ℂ) valueOne le_rfl
        (show power ≤ power + 2 * m + 3 by omega) hz
      exact (prev i previous z fit).trans (mul_le_mul_of_nonneg_right grow (zero_le_one.trans valueOne))
    · have after (l : Fin m) (later : i < l) : m - l.val ≤ depth := by
        have := Fin.lt_def.mp later
        have := l.isLt
        omega
      exact addRow P D A q B η rules backstep u i forward domain analytic realBackground bg
        (fun l => (le_max_right _ _).trans (rows l)) (fun l j order => (le_max_right _ _).trans (gaps l j order))
        (lead i) (fun l h => prev l (after l h)) z hz

#print axioms nativeNodeDisks

end Hilbert16.CleanRoom
