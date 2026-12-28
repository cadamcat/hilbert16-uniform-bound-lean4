import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.TerminalModels.AnnulusBandWindows
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusStrips
/-! # Windows of clock and state from generator windows

Two non-parallel generators between `δ/2` and `ε` pin the clock and the
state within a ratio depending only on `ε / δ`; one generator pins the clock
(pure-time generator) or its weighted state.
Source: 09-subdivision.tex:233–254.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem gen_abs_eq {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) (j : Fin N.profiles.count) :
    |annulusGen N x j| / |N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i))| =
      (P.coordinate x).1 ^ (N.profiles.clockPower j : ℝ) *
        (P.coordinate x).2 ^ (N.profiles.statePower j : ℝ) ∨
      N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)) = 0 := by
  by_cases hb : N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)) = 0
  · exact Or.inr hb
  left
  have hτ := P.positive_clock x hx
  have hz := N.positive_state x hx
  simp only [annulusGen, ScalarProfiles.value, abs_mul, Real.rpow_eq_pow,
    abs_of_pos (Real.rpow_pos_of_pos hτ _), abs_of_pos (Real.rpow_pos_of_pos hz _)]
  field_simp

/-- The window of a definable function of the form `(c / |b p|)`. -/
def bWin (c : ℝ) (b : Space a → ℝ) (p : Space a) : ℝ := c / |b p|

theorem bWin_definable (c : ℝ) {b : Space a → ℝ} (hb : GloballySubanalyticOn univ b) :
    GloballySubanalyticOn univ (bWin c b) :=
  globallySubanalyticOn_div (GloballySubanalyticOn.const (globallySubanalytic_univ a) c)
    (globallySubanalyticOn_abs hb)

theorem mlow_bWin_definable {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') {b : Space a → ℝ}
    (hb : GloballySubanalyticOn univ b) (α : ℚ) :
    GloballySubanalyticOn univ (fun p => mlow (bWin c b p) (bWin c' b p) (α : ℝ)) := by
  by_cases hα : 0 ≤ (α : ℝ)
  · have h := globallySubanalyticOn_rpow_rat (bWin_definable c hb)
      (fun p _ => div_nonneg hc (abs_nonneg _)) α
    simpa only [mlow, hα, ↓reduceIte, Real.rpow_eq_pow] using h
  · have h := globallySubanalyticOn_rpow_rat (bWin_definable c' hb)
      (fun p _ => div_nonneg hc' (abs_nonneg _)) α
    simpa only [mlow, hα, ↓reduceIte, Real.rpow_eq_pow] using h

theorem monomial_pow_mul {τ z : ℝ} (hτ : 0 < τ) (hz : 0 < z) (a1 s1 a2 s2 c1 c2 : ℝ) :
    (τ ^ a1 * z ^ s1) ^ c1 * (τ ^ a2 * z ^ s2) ^ c2 =
      τ ^ (a1 * c1 + a2 * c2) * z ^ (s1 * c1 + s2 * c2) := by
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hτ.le, ← Real.rpow_mul hz.le, ← Real.rpow_mul hτ.le, ← Real.rpow_mul hz.le,
    Real.rpow_add hτ, Real.rpow_add hz]
  ring

/-- Exponents of the clock and the state in terms of two non-parallel generators. -/
def cellExp {r : ℕ} (cp sp : Fin r → ℚ) (j k : Fin r) : Fin 4 → ℚ := fun i =>
  let D := cp j * sp k - cp k * sp j
  ![sp k / D, -sp j / D, -cp k / D, cp j / D] i

/-- The clock window of a cell of two generators. -/
def cellTau {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (δ : ℝ)
    (j k : Fin N.profiles.count) (p : Space a) : ℝ :=
  mlow (bWin (δ / 2) (N.profiles.coefficient j) p) (bWin ε (N.profiles.coefficient j) p)
      (cellExp N.profiles.clockPower N.profiles.statePower j k 0 : ℝ) *
    mlow (bWin (δ / 2) (N.profiles.coefficient k) p) (bWin ε (N.profiles.coefficient k) p)
      (cellExp N.profiles.clockPower N.profiles.statePower j k 1 : ℝ)

/-- The state window of a cell of two generators. -/
def cellZ {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (δ : ℝ)
    (j k : Fin N.profiles.count) (p : Space a) : ℝ :=
  mlow (bWin (δ / 2) (N.profiles.coefficient j) p) (bWin ε (N.profiles.coefficient j) p)
      (cellExp N.profiles.clockPower N.profiles.statePower j k 2 : ℝ) *
    mlow (bWin (δ / 2) (N.profiles.coefficient k) p) (bWin ε (N.profiles.coefficient k) p)
      (cellExp N.profiles.clockPower N.profiles.statePower j k 3 : ℝ)

/-- The ratio of a cell of two generators. -/
def cellRatio {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (δ : ℝ)
    (j k : Fin N.profiles.count) : ℝ :=
  (2 * ε / δ) ^ ∑ i, |(cellExp N.profiles.clockPower N.profiles.statePower j k i : ℝ)|

theorem gen_window {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) {δ : ℝ} (hδ : 0 < δ) (j : Fin N.profiles.count)
    (hj : δ / 2 < |annulusGen N x j|) :
    0 < |N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i))| ∧
    bWin (δ / 2) (N.profiles.coefficient j) (fun i => x (Fin.castAdd 2 i)) ≤
      (P.coordinate x).1 ^ (N.profiles.clockPower j : ℝ) *
        (P.coordinate x).2 ^ (N.profiles.statePower j : ℝ) ∧
    (P.coordinate x).1 ^ (N.profiles.clockPower j : ℝ) *
        (P.coordinate x).2 ^ (N.profiles.statePower j : ℝ) ≤
      bWin ε (N.profiles.coefficient j) (fun i => x (Fin.castAdd 2 i)) ∧
    bWin ε (N.profiles.coefficient j) (fun i => x (Fin.castAdd 2 i)) /
      bWin (δ / 2) (N.profiles.coefficient j) (fun i => x (Fin.castAdd 2 i)) = 2 * ε / δ := by
  have hXε := (N.bounds x hx).1 j
  rcases gen_abs_eq N hx j with h | h
  · have hb : 0 < |N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i))| := by
      rcases eq_or_lt_of_le (abs_nonneg (N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i))))
        with h0 | h0
      · rw [← h0, div_zero] at h
        have : (0 : ℝ) < (P.coordinate x).1 ^ (N.profiles.clockPower j : ℝ) *
            (P.coordinate x).2 ^ (N.profiles.statePower j : ℝ) :=
          mul_pos (Real.rpow_pos_of_pos (P.positive_clock x hx) _)
            (Real.rpow_pos_of_pos (N.positive_state x hx) _)
        linarith
      · exact h0
    refine ⟨hb, ?_, ?_, ?_⟩
    · rw [← h, bWin]; exact div_le_div_of_nonneg_right hj.le hb.le
    · rw [← h, bWin]; exact div_le_div_of_nonneg_right hXε.le hb.le
    · simp only [bWin]; field_simp
  · exfalso
    have : annulusGen N x j = 0 := by simp [annulusGen, ScalarProfiles.value, h]
    rw [this, abs_zero] at hj; linarith

theorem cell_window {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (j k : Fin N.profiles.count)
    (hD : N.profiles.clockPower j * N.profiles.statePower k -
      N.profiles.clockPower k * N.profiles.statePower j ≠ 0)
    (hj : δ / 2 < |annulusGen N x j|) (hk : δ / 2 < |annulusGen N x k|) :
    CellBounds P (cellRatio N δ j k) (cellTau N δ j k) (cellZ N δ j k) x := by
  obtain ⟨hbj, hj1, hj2, hjr⟩ := gen_window N hx hδ j hj
  obtain ⟨hbk, hk1, hk2, hkr⟩ := gen_window N hx hδ k hk
  set p : Space a := fun i => x (Fin.castAdd 2 i)
  set τ := (P.coordinate x).1
  set z := (P.coordinate x).2
  have hτ : 0 < τ := P.positive_clock x hx
  have hz : 0 < z := N.positive_state x hx
  set e : Fin 4 → ℝ := fun i => (cellExp N.profiles.clockPower N.profiles.statePower j k i : ℝ)
  have hA1 : 0 < bWin (δ / 2) (N.profiles.coefficient j) p := div_pos (by positivity) hbj
  have hA2 : 0 < bWin (δ / 2) (N.profiles.coefficient k) p := div_pos (by positivity) hbk
  have hB1 : 0 < bWin ε (N.profiles.coefficient j) p := lt_of_lt_of_le hA1 (hj1.trans hj2)
  have hB2 : 0 < bWin ε (N.profiles.coefficient k) p := lt_of_lt_of_le hA2 (hk1.trans hk2)
  have hDR : ((N.profiles.clockPower j : ℝ) * N.profiles.statePower k -
      N.profiles.clockPower k * N.profiles.statePower j) ≠ 0 := by exact_mod_cast hD
  have he : ∀ i, e i = (cellExp N.profiles.clockPower N.profiles.statePower j k i : ℝ) :=
    fun _ => rfl
  have e0 : e 0 = (N.profiles.statePower k : ℝ) / ((N.profiles.clockPower j : ℝ) *
      N.profiles.statePower k - N.profiles.clockPower k * N.profiles.statePower j) := by
    simp [e, cellExp]
  have e1 : e 1 = -(N.profiles.statePower j : ℝ) / ((N.profiles.clockPower j : ℝ) *
      N.profiles.statePower k - N.profiles.clockPower k * N.profiles.statePower j) := by
    simp [e, cellExp]
  have e2 : e 2 = -(N.profiles.clockPower k : ℝ) / ((N.profiles.clockPower j : ℝ) *
      N.profiles.statePower k - N.profiles.clockPower k * N.profiles.statePower j) := by
    simp [e, cellExp]
  have e3 : e 3 = (N.profiles.clockPower j : ℝ) / ((N.profiles.clockPower j : ℝ) *
      N.profiles.statePower k - N.profiles.clockPower k * N.profiles.statePower j) := by
    simp [e, cellExp]
  have hτeq : (τ ^ (N.profiles.clockPower j : ℝ) * z ^ (N.profiles.statePower j : ℝ)) ^ e 0 *
      (τ ^ (N.profiles.clockPower k : ℝ) * z ^ (N.profiles.statePower k : ℝ)) ^ e 1 = τ := by
    rw [monomial_pow_mul hτ hz]
    have h1 : (N.profiles.clockPower j : ℝ) * e 0 + N.profiles.clockPower k * e 1 = 1 := by
      rw [e0, e1, ← div_self hDR]; ring
    have h2 : (N.profiles.statePower j : ℝ) * e 0 + N.profiles.statePower k * e 1 = 0 := by
      rw [e0, e1]; field_simp; ring
    rw [h1, h2, Real.rpow_one, Real.rpow_zero, mul_one]
  have hzeq : (τ ^ (N.profiles.clockPower j : ℝ) * z ^ (N.profiles.statePower j : ℝ)) ^ e 2 *
      (τ ^ (N.profiles.clockPower k : ℝ) * z ^ (N.profiles.statePower k : ℝ)) ^ e 3 = z := by
    rw [monomial_pow_mul hτ hz]
    have h1 : (N.profiles.clockPower j : ℝ) * e 2 + N.profiles.clockPower k * e 3 = 0 := by
      rw [e2, e3]; field_simp; ring
    have h2 : (N.profiles.statePower j : ℝ) * e 2 + N.profiles.statePower k * e 3 = 1 := by
      rw [e2, e3, ← div_self hDR]; ring
    rw [h1, h2, Real.rpow_one, Real.rpow_zero, one_mul]
  have hw : ∀ i, mlow (bWin (δ / 2) (N.profiles.coefficient j) p)
      (bWin ε (N.profiles.coefficient j) p) (e i) ≤
      (τ ^ (N.profiles.clockPower j : ℝ) * z ^ (N.profiles.statePower j : ℝ)) ^ e i ∧
      (τ ^ (N.profiles.clockPower j : ℝ) * z ^ (N.profiles.statePower j : ℝ)) ^ e i ≤
      (2 * ε / δ) ^ |e i| * mlow (bWin (δ / 2) (N.profiles.coefficient j) p)
        (bWin ε (N.profiles.coefficient j) p) (e i) := fun i => by
    have := rpow_window hA1 hj1 hj2 (e i); rwa [hjr] at this
  have hw' : ∀ i, mlow (bWin (δ / 2) (N.profiles.coefficient k) p)
      (bWin ε (N.profiles.coefficient k) p) (e i) ≤
      (τ ^ (N.profiles.clockPower k : ℝ) * z ^ (N.profiles.statePower k : ℝ)) ^ e i ∧
      (τ ^ (N.profiles.clockPower k : ℝ) * z ^ (N.profiles.statePower k : ℝ)) ^ e i ≤
      (2 * ε / δ) ^ |e i| * mlow (bWin (δ / 2) (N.profiles.coefficient k) p)
        (bWin ε (N.profiles.coefficient k) p) (e i) := fun i => by
    have := rpow_window hA2 hk1 hk2 (e i); rwa [hkr] at this
  have hτw := window_mul (mlow_pos hA1 hB1) (mlow_pos hA2 hB2) (hw 0) (hw' 1)
  have hzw := window_mul (mlow_pos hA1 hB1) (mlow_pos hA2 hB2) (hw 2) (hw' 3)
  rw [hτeq] at hτw
  rw [hzeq] at hzw
  have hbase : 1 ≤ 2 * ε / δ := by rw [le_div_iff₀ hδ]; linarith
  have hsum : ∑ i, |e i| = |e 0| + |e 1| + |e 2| + |e 3| := by
    rw [Fin.sum_univ_four]
  have hR1 : (2 * ε / δ) ^ |e 0| * (2 * ε / δ) ^ |e 1| ≤ cellRatio N δ j k := by
    rw [← Real.rpow_add (by linarith)]
    unfold cellRatio
    rw [show (∑ i, |(cellExp N.profiles.clockPower N.profiles.statePower j k i : ℝ)|) =
      ∑ i, |e i| from rfl, hsum]
    exact Real.rpow_le_rpow_of_exponent_le hbase (by
      have := abs_nonneg (e 2); have := abs_nonneg (e 3); linarith)
  have hR2 : (2 * ε / δ) ^ |e 2| * (2 * ε / δ) ^ |e 3| ≤ cellRatio N δ j k := by
    rw [← Real.rpow_add (by linarith)]
    unfold cellRatio
    rw [show (∑ i, |(cellExp N.profiles.clockPower N.profiles.statePower j k i : ℝ)|) =
      ∑ i, |e i| from rfl, hsum]
    exact Real.rpow_le_rpow_of_exponent_le hbase (by
      have := abs_nonneg (e 0); have := abs_nonneg (e 1); linarith)
  have hτ0 : 0 < cellTau N δ j k p := mul_pos (mlow_pos hA1 hB1) (mlow_pos hA2 hB2)
  have hz0 : 0 < cellZ N δ j k p := mul_pos (mlow_pos hA1 hB1) (mlow_pos hA2 hB2)
  exact ⟨hτ0, hz0, hτw.1, hτw.2.trans (mul_le_mul_of_nonneg_right hR1 hτ0.le), hzw.1,
    hzw.2.trans (mul_le_mul_of_nonneg_right hR2 hz0.le)⟩

theorem cellTau_definable {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 ≤ ε) (N : AnnulusForm P ε)
    (hN : N.Regular) {δ : ℝ} (hδ : 0 ≤ δ) (j k : Fin N.profiles.count) :
    GloballySubanalyticOn univ (cellTau N δ j k) :=
  globallySubanalyticOn_mul (mlow_bWin_definable (by positivity) hε (hN.2.1 j) _)
    (mlow_bWin_definable (by positivity) hε (hN.2.1 k) _)

theorem cellZ_definable {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 ≤ ε) (N : AnnulusForm P ε)
    (hN : N.Regular) {δ : ℝ} (hδ : 0 ≤ δ) (j k : Fin N.profiles.count) :
    GloballySubanalyticOn univ (cellZ N δ j k) :=
  globallySubanalyticOn_mul (mlow_bWin_definable (by positivity) hε (hN.2.1 j) _)
    (mlow_bWin_definable (by positivity) hε (hN.2.1 k) _)

/-- The window of the variable pinned by one generator, from `x1^(1/e)`. -/
def stripLow {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (δ : ℝ)
    (j : Fin N.profiles.count) (e : ℚ) (p : Space a) : ℝ :=
  mlow (bWin (δ / 2) (N.profiles.coefficient j) p) (bWin ε (N.profiles.coefficient j) p)
    ((1 / e : ℚ) : ℝ)

theorem stripLow_definable {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 ≤ ε) (N : AnnulusForm P ε)
    (hN : N.Regular) {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin N.profiles.count) (e : ℚ) :
    GloballySubanalyticOn univ (stripLow N δ j e) :=
  mlow_bWin_definable (by positivity) hε (hN.2.1 j) _

/-- A generator not small pins the variable `v` with `v ^ e = τ^a z^s`. -/
theorem strip_window {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (j : Fin N.profiles.count) (hj : δ / 2 < |annulusGen N x j|) {e : ℚ} (he : e ≠ 0) {v : ℝ}
    (hv : 0 < v) (hve : v ^ (e : ℝ) = (P.coordinate x).1 ^ (N.profiles.clockPower j : ℝ) *
      (P.coordinate x).2 ^ (N.profiles.statePower j : ℝ)) :
    0 < stripLow N δ j e (fun i => x (Fin.castAdd 2 i)) ∧
      stripLow N δ j e (fun i => x (Fin.castAdd 2 i)) ≤ v ∧
      v ≤ (2 * ε / δ) ^ |((1 / e : ℚ) : ℝ)| * stripLow N δ j e (fun i => x (Fin.castAdd 2 i)) := by
  obtain ⟨hbj, hj1, hj2, hjr⟩ := gen_window N hx hδ j hj
  have hA1 : 0 < bWin (δ / 2) (N.profiles.coefficient j) (fun i => x (Fin.castAdd 2 i)) :=
    div_pos (by positivity) hbj
  have hB1 := lt_of_lt_of_le hA1 (hj1.trans hj2)
  have hw := rpow_window hA1 hj1 hj2 ((1 / e : ℚ) : ℝ)
  rw [hjr, ← hve, ← Real.rpow_mul hv.le] at hw
  have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he
  have h1 : (e : ℝ) * ((1 / e : ℚ) : ℝ) = 1 := by push_cast; field_simp
  rw [h1, Real.rpow_one] at hw
  exact ⟨mlow_pos hA1 hB1, hw⟩

end Hilbert16.TerminalModels
