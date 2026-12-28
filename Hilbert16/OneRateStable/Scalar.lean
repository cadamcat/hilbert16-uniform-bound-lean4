import Mathlib.Analysis.SpecificLimits.Basic
import Hilbert16.OneRateStable.Arrays
import Hilbert16.OneRateStable.Pending.FactorialConvolution
/-!
# The scalar Gevrey recursion

A sequence obeying the fiber-summed majorant recursion of the stable
normalization is bounded by `ρ L ^ n n!`. The Gevrey class is closed under
Cauchy products because the factorial sequence is closed up to the constant
three; the slow derivative costs a factor linear in the order, which `L n`
absorbs.
-/

noncomputable section

namespace Hilbert16.OneRateStable

open Finset
open scoped ENNReal

/-- The Gevrey-1 sequence `ρ L ^ n n!`. -/
def gevreySeq (ρ L : ℝ) (n : ℕ) : ℝ := ρ * L ^ n * n.factorial

theorem gevreySeq_nonneg {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (n : ℕ) : 0 ≤ gevreySeq ρ L n := by
  unfold gevreySeq
  positivity

theorem sum_range_factorial_mul_le (j : ℕ) :
    ∑ r ∈ range (j + 1), ((r.factorial : ℝ) * (j - r).factorial) ≤ 3 * j.factorial := by
  have h := sum_antidiagonal_factorial_mul_le j
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => a.factorial * b.factorial)] at h
  exact_mod_cast h

/-- Powers of the Gevrey sequence. -/
theorem pow1_gevreySeq_le {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 1 ≤ L) (r n : ℕ) :
    pow1 (gevreySeq ρ L) r n ≤ (3 * ρ) ^ r * (L ^ n * n.factorial) := by
  have hL0 : 0 ≤ L := by linarith
  induction r generalizing n with
  | zero =>
    simp only [pow1_zero, unit1, pow_zero, one_mul]
    split_ifs with h
    · subst h
      simp
    · positivity
  | succ r ih =>
    simp only [pow1_succ, conv1]
    calc ∑ p ∈ antidiagonal n, gevreySeq ρ L p.1 * pow1 (gevreySeq ρ L) r p.2
        ≤ ∑ p ∈ antidiagonal n, gevreySeq ρ L p.1 * ((3 * ρ) ^ r * (L ^ p.2 * p.2.factorial)) := by
          gcongr with p _
          · exact gevreySeq_nonneg hρ hL0 _
          · exact ih p.2
      _ = (3 * ρ) ^ r * ρ * L ^ n *
          ∑ p ∈ antidiagonal n, ((p.1.factorial : ℝ) * p.2.factorial) := by
          rw [mul_sum]
          refine sum_congr rfl fun p hp => ?_
          rw [mem_antidiagonal] at hp
          unfold gevreySeq
          rw [← hp, pow_add]
          ring
      _ ≤ (3 * ρ) ^ r * ρ * L ^ n * (3 * n.factorial) := by
          gcongr
          exact_mod_cast sum_antidiagonal_factorial_mul_le n
      _ = _ := by ring

theorem succ_mul_pow_le_half_pow (k : ℕ) : ((k : ℝ) + 1) * (3 / 16) ^ k ≤ (1 / 2) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have hk : (0 : ℝ) ≤ k := by positivity
    have hpow : (0 : ℝ) ≤ (3 / 16) ^ k := by positivity
    calc ((k : ℝ) + 1 + 1) * (3 / 16) ^ (k + 1)
        = (3 / 16) * (((k : ℝ) + 2) * (3 / 16) ^ k) := by ring
      _ ≤ (3 / 16) * (2 * (((k : ℝ) + 1) * (3 / 16) ^ k)) := by
          have h : ((k : ℝ) + 2) * (3 / 16) ^ k ≤ 2 * (((k : ℝ) + 1) * (3 / 16) ^ k) := by
            nlinarith
          exact mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ (3 / 16) * (2 * (1 / 2) ^ k) := by gcongr
      _ ≤ (1 / 2) ^ (k + 1) := by
          rw [pow_succ]
          nlinarith [show (0 : ℝ) ≤ (1 / 2) ^ k by positivity]

theorem ofReal_half : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

theorem ofReal_mul_half_pow {c : ℝ} (hc : 0 ≤ c) (r : ℕ) :
    ENNReal.ofReal (c * (1 / 2) ^ r) = ENNReal.ofReal c * (2⁻¹ : ℝ≥0∞) ^ r := by
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow (by norm_num), ofReal_half]

theorem tsum_ofReal_mul_half_pow (c : ℝ) :
    ∑' r : ℕ, ENNReal.ofReal c * (2⁻¹ : ℝ≥0∞) ^ r = 2 * ENNReal.ofReal c := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]

/-- The fiber-summed majorant recursion of the stable normalization has Gevrey-1
solutions, with the explicit constant `L = 6 + 44 D M / R'` and radius `R' / 16`. -/
theorem gevrey_of_recursion {D M R' : ℝ} (hD : 0 < D) (hM : 0 < M) (hR : 0 < R')
    {a β : ℕ → ℝ≥0∞} (h0 : a 0 ≤ ENNReal.ofReal (R' / 16))
    (hβ : ∀ r, β r ≤ ∑' k : ℕ, ENNReal.ofReal ((k + 1) * M / R' ^ (k + 1)) * pow1 a k r)
    (hstep : ∀ j : ℕ, a (j + 1) ≤ ENNReal.ofReal (3 * (j + 2)) * a j +
      2 * ENNReal.ofReal D * ∑ r ∈ range (j + 1), β r * a (j - r) +
      ENNReal.ofReal D * ∑' r : ℕ, ENNReal.ofReal (M / R' ^ r) * pow1 a r j) :
    (∀ j, a j ≤ ENNReal.ofReal (gevreySeq (R' / 16) (6 + 44 * D * M / R') j)) ∧
      ∀ r, β r ≤ 2 * ENNReal.ofReal (M / R' *
        ((6 + 44 * D * M / R') ^ r * r.factorial)) := by
  set ρ := R' / 16 with hρdef
  set L := 6 + 44 * D * M / R' with hLdef
  have hρ : 0 < ρ := by positivity
  have hL1 : 1 ≤ L := by
    have : 0 ≤ 44 * D * M / R' := by positivity
    linarith
  have hL0 : 0 ≤ L := by linarith
  -- powers of `a` below a level where the Gevrey bound is known
  have hpow : ∀ n, (∀ k ≤ n, a k ≤ ENNReal.ofReal (gevreySeq ρ L k)) → ∀ r,
      pow1 a r n ≤ ENNReal.ofReal ((3 * ρ) ^ r * (L ^ n * n.factorial)) := by
    intro n hn r
    calc pow1 a r n ≤ pow1 (fun k => ENNReal.ofReal (gevreySeq ρ L k)) r n := pow1_mono hn r
      _ = ENNReal.ofReal (pow1 (gevreySeq ρ L) r n) :=
          pow1_ofReal (fun k => gevreySeq_nonneg hρ.le hL0 k) r n
      _ ≤ _ := ENNReal.ofReal_le_ofReal (pow1_gevreySeq_le hρ.le hL1 r n)
  have hratio : 3 * ρ / R' = 3 / 16 := by rw [hρdef]; field_simp
  -- the forcing sum
  have hforce : ∀ n, (∀ k ≤ n, a k ≤ ENNReal.ofReal (gevreySeq ρ L k)) →
      ∑' r : ℕ, ENNReal.ofReal (M / R' ^ r) * pow1 a r n ≤
        2 * ENNReal.ofReal (M * (L ^ n * n.factorial)) := by
    intro n hn
    rw [← tsum_ofReal_mul_half_pow]
    refine ENNReal.tsum_le_tsum fun r => ?_
    calc ENNReal.ofReal (M / R' ^ r) * pow1 a r n
        ≤ ENNReal.ofReal (M / R' ^ r) * ENNReal.ofReal ((3 * ρ) ^ r * (L ^ n * n.factorial)) := by
          gcongr
          exact hpow n hn r
      _ = ENNReal.ofReal (M * (L ^ n * n.factorial) * (3 / 16) ^ r) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← hratio, div_pow]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal (M * (L ^ n * n.factorial) * (1 / 2) ^ r) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (by positivity))
      _ = _ := ofReal_mul_half_pow (by positivity) r
  -- the slope sum
  have hslope : ∀ n, (∀ k ≤ n, a k ≤ ENNReal.ofReal (gevreySeq ρ L k)) →
      β n ≤ 2 * ENNReal.ofReal (M / R' * (L ^ n * n.factorial)) := by
    intro n hn
    refine (hβ n).trans ?_
    rw [← tsum_ofReal_mul_half_pow]
    refine ENNReal.tsum_le_tsum fun k => ?_
    calc ENNReal.ofReal ((k + 1) * M / R' ^ (k + 1)) * pow1 a k n
        ≤ ENNReal.ofReal ((k + 1) * M / R' ^ (k + 1)) *
          ENNReal.ofReal ((3 * ρ) ^ k * (L ^ n * n.factorial)) := by
          gcongr
          exact hpow n hn k
      _ = ENNReal.ofReal (M / R' * (L ^ n * n.factorial) * (((k : ℝ) + 1) * (3 / 16) ^ k)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← hratio, div_pow]
          congr 1
          field_simp
          ring
      _ ≤ ENNReal.ofReal (M / R' * (L ^ n * n.factorial) * (1 / 2) ^ k) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (succ_mul_pow_le_half_pow k)
            (by positivity))
      _ = _ := ofReal_mul_half_pow (by positivity) k
  -- the Gevrey bound by induction
  have hgev : ∀ j, ∀ k ≤ j, a k ≤ ENNReal.ofReal (gevreySeq ρ L k) := by
    intro j
    induction j with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      simpa [gevreySeq] using h0
    | succ j ih =>
      intro k hk
      rcases Nat.lt_or_ge k (j + 1) with hkj | hkj
      · exact ih k (by omega)
      obtain rfl : k = j + 1 := by omega
      set E : ℕ → ℝ := fun n => L ^ n * n.factorial with hE
      have hE0 : ∀ n, 0 ≤ E n := fun n => by positivity
      have e1 : ENNReal.ofReal (3 * (j + 2)) * a j ≤
          ENNReal.ofReal (3 * (j + 2) * (ρ * E j)) := by
        rw [ENNReal.ofReal_mul (p := 3 * ((j : ℝ) + 2)) (by positivity)]
        gcongr
        simpa [gevreySeq, hE, mul_assoc] using ih j le_rfl
      have e2 : ∑ r ∈ range (j + 1), β r * a (j - r) ≤
          ENNReal.ofReal (∑ r ∈ range (j + 1), 2 * (M / R') * E r * (ρ * E (j - r))) := by
        have hnn : ∀ i ∈ range (j + 1), 0 ≤ 2 * (M / R') * E i * (ρ * E (j - i)) := by
          intro i _
          have h1 := hE0 i
          have h2 := hE0 (j - i)
          positivity
        rw [ENNReal.ofReal_sum_of_nonneg hnn]
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have h1 := hE0 i
        calc β i * a (j - i) ≤ (2 * ENNReal.ofReal (M / R' * E i)) *
              ENNReal.ofReal (ρ * E (j - i)) := by
              gcongr
              · exact hslope i (fun k hk => ih k (hk.trans hij))
              · simpa [gevreySeq, hE, mul_assoc] using ih (j - i) (Nat.sub_le j i)
          _ = _ := by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
      have e3 := hforce j ih
      have hsumE : ∑ r ∈ range (j + 1), 2 * (M / R') * E r * (ρ * E (j - r)) ≤
          2 * (M / R') * ρ * (3 * E j) := by
        have hfac := sum_range_factorial_mul_le j
        calc ∑ r ∈ range (j + 1), 2 * (M / R') * E r * (ρ * E (j - r))
            = 2 * (M / R') * ρ * L ^ j *
              ∑ r ∈ range (j + 1), ((r.factorial : ℝ) * (j - r).factorial) := by
              rw [mul_sum]
              refine sum_congr rfl fun r hr => ?_
              have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
              have hpowj : L ^ j = L ^ r * L ^ (j - r) := by
                rw [← pow_add, Nat.add_sub_cancel' hrj]
              simp only [hE]
              rw [hpowj]
              ring
          _ ≤ 2 * (M / R') * ρ * L ^ j * (3 * j.factorial) := by gcongr
          _ = _ := by simp only [hE]; ring
      have hfinal : 3 * ((j : ℝ) + 2) * (ρ * E j) +
          2 * D * (2 * (M / R') * ρ * (3 * E j)) + D * (2 * (M * E j)) ≤
          gevreySeq ρ L (j + 1) := by
        have hEj : gevreySeq ρ L (j + 1) = ρ * E j * (L * (j + 1)) := by
          simp only [gevreySeq, hE, Nat.factorial_succ]
          push_cast
          ring
        rw [hEj]
        have hEj0 := hE0 j
        have hj : (0 : ℝ) ≤ j := by positivity
        have hDMR : 0 ≤ D * (M / R') := by positivity
        have hkey : 3 * ((j : ℝ) + 2) + 44 * (D * (M / R')) ≤ L * (j + 1) := by
          rw [hLdef]
          have : 44 * D * M / R' = 44 * (D * (M / R')) := by ring
          rw [this]
          nlinarith
        calc 3 * ((j : ℝ) + 2) * (ρ * E j) + 2 * D * (2 * (M / R') * ρ * (3 * E j)) +
            D * (2 * (M * E j))
            = ρ * E j * (3 * ((j : ℝ) + 2) + 12 * (D * (M / R'))) + 2 * D * M * E j := by ring
          _ = ρ * E j * (3 * ((j : ℝ) + 2) + 44 * (D * (M / R'))) := by
              have h2 : 2 * D * M * E j = ρ * E j * (32 * (D * (M / R'))) := by
                rw [hρdef]
                field_simp
                ring
              rw [h2]
              ring
          _ ≤ ρ * E j * (L * (j + 1)) := by gcongr
      calc a (j + 1) ≤ ENNReal.ofReal (3 * (j + 2)) * a j +
            2 * ENNReal.ofReal D * ∑ r ∈ range (j + 1), β r * a (j - r) +
            ENNReal.ofReal D * ∑' r : ℕ, ENNReal.ofReal (M / R' ^ r) * pow1 a r j := hstep j
        _ ≤ ENNReal.ofReal (3 * (j + 2) * (ρ * E j)) +
            2 * ENNReal.ofReal D * ENNReal.ofReal (2 * (M / R') * ρ * (3 * E j)) +
            ENNReal.ofReal D * (2 * ENNReal.ofReal (M * E j)) := by
            gcongr
            exact e2.trans (ENNReal.ofReal_le_ofReal hsumE)
        _ = ENNReal.ofReal (3 * ((j : ℝ) + 2) * (ρ * E j) +
            2 * D * (2 * (M / R') * ρ * (3 * E j)) + D * (2 * (M * E j))) := by
            have h1 : 0 ≤ 3 * ((j : ℝ) + 2) * (ρ * E j) := by have := hE0 j; positivity
            have h2 : 0 ≤ 2 * D * (2 * (M / R') * ρ * (3 * E j)) := by
              have := hE0 j; positivity
            have h3 : 0 ≤ D * (2 * (M * E j)) := by have := hE0 j; positivity
            have hY : ENNReal.ofReal (2 * D * (2 * (M / R') * ρ * (3 * E j))) =
                2 * ENNReal.ofReal D * ENNReal.ofReal (2 * (M / R') * ρ * (3 * E j)) := by
              rw [ENNReal.ofReal_mul (p := 2 * D) (by positivity),
                ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
            have hZ : ENNReal.ofReal (D * (2 * (M * E j))) =
                ENNReal.ofReal D * (2 * ENNReal.ofReal (M * E j)) := by
              rw [ENNReal.ofReal_mul (p := D) hD.le, ENNReal.ofReal_mul (p := 2) (by norm_num),
                ENNReal.ofReal_ofNat]
            rw [ENNReal.ofReal_add (by positivity) h3, ENNReal.ofReal_add h1 h2, hY, hZ]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hfinal
  exact ⟨fun j => hgev j j le_rfl, fun r => hslope r (fun k _ => hgev k k le_rfl)⟩

end Hilbert16.OneRateStable
