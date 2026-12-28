import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.TerminalModels.AnnulusBandCells
import Hilbert16.TerminalModels.AnnulusBandWindows
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusGrid
import Hilbert16.TerminalModels.AnnulusRootZone
import Hilbert16.TerminalModels.AnnulusSmallPart
import Hilbert16.TerminalModels.AnnulusWeightBin
/-! # Bounded cells of the resonance zone

Near the state-rate resonance the monomial `τ^λ z^(m-1)` is pinned by the
rate, and a generator not parallel to the resonant weight that is not small
is a second, independent pinned monomial: together they pin the clock and
the state. The state rate is a definable, fiberwise continuous function.
Source: 09-subdivision.tex:233–254,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Two independent monomial windows pin the clock and the state. -/
theorem mono_window {τ z a1 s1 a2 s2 A1 B1 A2 B2 : ℝ} (hτ : 0 < τ) (hz : 0 < z)
    (hD : a1 * s2 - a2 * s1 ≠ 0) (hA1 : 0 < A1) (hA2 : 0 < A2)
    (h1 : A1 ≤ τ ^ a1 * z ^ s1) (h1' : τ ^ a1 * z ^ s1 ≤ B1)
    (h2 : A2 ≤ τ ^ a2 * z ^ s2) (h2' : τ ^ a2 * z ^ s2 ≤ B2) :
    mlow A1 B1 (s2 / (a1 * s2 - a2 * s1)) * mlow A2 B2 (-s1 / (a1 * s2 - a2 * s1)) ≤ τ ∧
    τ ≤ ((B1 / A1) ^ |s2 / (a1 * s2 - a2 * s1)| * (B2 / A2) ^ |-s1 / (a1 * s2 - a2 * s1)|) *
      (mlow A1 B1 (s2 / (a1 * s2 - a2 * s1)) * mlow A2 B2 (-s1 / (a1 * s2 - a2 * s1))) ∧
    mlow A1 B1 (-a2 / (a1 * s2 - a2 * s1)) * mlow A2 B2 (a1 / (a1 * s2 - a2 * s1)) ≤ z ∧
    z ≤ ((B1 / A1) ^ |-a2 / (a1 * s2 - a2 * s1)| * (B2 / A2) ^ |a1 / (a1 * s2 - a2 * s1)|) *
      (mlow A1 B1 (-a2 / (a1 * s2 - a2 * s1)) * mlow A2 B2 (a1 / (a1 * s2 - a2 * s1))) := by
  set D := a1 * s2 - a2 * s1
  have hτeq : (τ ^ a1 * z ^ s1) ^ (s2 / D) * (τ ^ a2 * z ^ s2) ^ (-s1 / D) = τ := by
    rw [monomial_pow_mul hτ hz]
    have e1 : a1 * (s2 / D) + a2 * (-s1 / D) = 1 := by rw [← div_self hD]; ring
    have e2 : s1 * (s2 / D) + s2 * (-s1 / D) = 0 := by ring
    rw [e1, e2, Real.rpow_one, Real.rpow_zero, mul_one]
  have hzeq : (τ ^ a1 * z ^ s1) ^ (-a2 / D) * (τ ^ a2 * z ^ s2) ^ (a1 / D) = z := by
    rw [monomial_pow_mul hτ hz]
    have e1 : a1 * (-a2 / D) + a2 * (a1 / D) = 0 := by ring
    have e2 : s1 * (-a2 / D) + s2 * (a1 / D) = 1 := by rw [← div_self hD]; ring
    rw [e1, e2, Real.rpow_one, Real.rpow_zero, one_mul]
  have hB1 : 0 < B1 := lt_of_lt_of_le hA1 (h1.trans h1')
  have hB2 : 0 < B2 := lt_of_lt_of_le hA2 (h2.trans h2')
  have w1 := fun α => rpow_window hA1 h1 h1' α
  have w2 := fun α => rpow_window hA2 h2 h2' α
  have hτw := window_mul (mlow_pos hA1 hB1) (mlow_pos hA2 hB2) (w1 (s2 / D)) (w2 (-s1 / D))
  have hzw := window_mul (mlow_pos hA1 hB1) (mlow_pos hA2 hB2) (w1 (-a2 / D)) (w2 (a1 / D))
  rw [hτeq] at hτw
  rw [hzeq] at hzw
  exact ⟨hτw.1, hτw.2, hzw.1, hzw.2⟩

/-- The state rate equals the scalar over the state. -/
theorem annulusStateRate_eq_div {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    annulusStateRate N x =
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) / (P.coordinate x).2 := by
  rw [scalar_eq_state_mul_rate N hx]
  have hz := N.positive_state x hx
  field_simp

theorem annulusStateRate_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) :
    GloballySubanalyticOn P.region (annulusStateRate N) :=
  (globallySubanalyticOn_div (Hilbert16.ScalarSubdivision.ScalarIdentityPiece.actual_scalar_definable P) (coordinate_snd_definable P)).congr
    (fun x hx => (annulusStateRate_eq_div N hx).symm)

theorem annulusStateRate_continuousOn {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (p : Space a) :
    ContinuousOn (fun z : Plane => annulusStateRate N (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  intro z hz
  have hc := (P.coordinate_analytic p z hz).continuousAt
  have hτ := P.positive_clock _ hz
  have hzz := N.positive_state _ hz
  have hp : (fun i => (Fin.append p (planeCoordinates z) : Space (a + 2)) (Fin.castAdd 2 i)) = p :=
    by funext i; simp [Fin.append_left]
  -- the factor along the fiber
  set g : Plane → Space (N.factor.ordinaryCount + N.profiles.count + 1) := fun w =>
    N.factor.arguments p (N.profiles.value p
      (P.coordinate (Fin.append p (planeCoordinates w))).1
      (P.coordinate (Fin.append p (planeCoordinates w))).2) 0
  have hgc : ContinuousAt g z := by
    have hX : ContinuousAt (fun w : Plane => N.profiles.value p
        (P.coordinate (Fin.append p (planeCoordinates w))).1
        (P.coordinate (Fin.append p (planeCoordinates w))).2) z := by
      refine continuousAt_pi.2 fun j => ?_
      have := (annulusProfile_fiber_continuousOn N p j).continuousAt
        ((P.region_fiber_open p).mem_nhds hz)
      exact this
    refine continuousAt_pi.2 fun i => ?_
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simp only [g, ScalarFactor.arguments, Fin.append_left]; exact continuousAt_const
      | right j =>
        simp only [g, ScalarFactor.arguments, Fin.append_left, Fin.append_right]
        exact continuousAt_pi.1 hX j
    | right i => simp only [g, ScalarFactor.arguments, Fin.append_right]; exact continuousAt_const
  obtain ⟨-, hroom, -⟩ := N.bounds _ hz
  rw [hp] at hroom
  have hdom : complexify (g z) ∈ N.factor.field.domain :=
    N.factor.larger_room (ball_subset_ball (by linarith [N.factor.radius_positive]) hroom)
  have hcx : Continuous (fun y : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      complexify y) := continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hcg : ContinuousAt (fun w : Plane => complexify (g w)) z :=
    hcx.continuousAt.comp (f := g) hgc
  have hFv : ContinuousAt (fun w : Plane => N.factor.field.value (complexify (g w))) z :=
    ContinuousAt.comp (g := N.factor.field.value) (N.factor.field.analytic _ hdom).continuousAt hcg
  have hF : ContinuousAt (fun w : Plane => N.factor.field.realValue (g w)) z :=
    Complex.continuous_re.continuousAt.comp hFv
  have : (fun w : Plane => annulusStateRate N (Fin.append p (planeCoordinates w))) =ᶠ[nhds z]
      fun w => N.amplitude p * Real.rpow (P.coordinate (Fin.append p (planeCoordinates w))).1
        (N.clockPower : ℝ) * (P.coordinate (Fin.append p (planeCoordinates w))).2 ^
        (N.statePower - 1) * N.factor.field.realValue (g w) := by
    filter_upwards [(P.region_fiber_open p).mem_nhds hz] with w hw
    simp only [annulusStateRate, Fin.append_left, g]
    rfl
  refine (ContinuousAt.congr ?_ this.symm).continuousWithinAt
  refine ((continuousAt_const.mul (hc.fst.rpow_const (Or.inl hτ.ne'))).mul
    (hc.snd.zpow₀ _ (Or.inl hzz.ne'))).mul hF

/-- Exponents of the clock and state from the rate monomial and generator `k`. -/
def zoneExp {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (k : Fin N.profiles.count) :
    Fin 4 → ℚ := fun i =>
  let a1 := N.clockPower
  let s1 : ℚ := (N.statePower : ℚ) - 1
  let a2 := N.profiles.clockPower k
  let s2 := N.profiles.statePower k
  let D := a1 * s2 - a2 * s1
  ![s2 / D, -s1 / D, -a2 / D, a1 / D] i

def zoneTau {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (δ₀ : ℝ)
    (k : Fin N.profiles.count) (p : Space a) : ℝ :=
  mlow (bWin (2 / 5 * |annulusResonantRate N|) N.amplitude p)
      (bWin (2 * |annulusResonantRate N|) N.amplitude p) (zoneExp N k 0 : ℝ) *
    mlow (bWin (δ₀ / 2) (N.profiles.coefficient k) p) (bWin ε (N.profiles.coefficient k) p)
      (zoneExp N k 1 : ℝ)

def zoneZ {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (δ₀ : ℝ)
    (k : Fin N.profiles.count) (p : Space a) : ℝ :=
  mlow (bWin (2 / 5 * |annulusResonantRate N|) N.amplitude p)
      (bWin (2 * |annulusResonantRate N|) N.amplitude p) (zoneExp N k 2 : ℝ) *
    mlow (bWin (δ₀ / 2) (N.profiles.coefficient k) p) (bWin ε (N.profiles.coefficient k) p)
      (zoneExp N k 3 : ℝ)

def zoneRatio {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (δ₀ : ℝ)
    (k : Fin N.profiles.count) : ℝ :=
  (5 + 2 * ε / δ₀) ^ ∑ i, |(zoneExp N k i : ℝ)|

theorem zoneTau_definable {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 ≤ ε) (N : AnnulusForm P ε)
    (hN : N.Regular) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (k : Fin N.profiles.count) :
    GloballySubanalyticOn univ (zoneTau N δ₀ k) :=
  globallySubanalyticOn_mul (mlow_bWin_definable (by positivity) (by positivity) hN.2.2 _)
    (mlow_bWin_definable (by positivity) hε (hN.2.1 k) _)

theorem zoneZ_definable {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 ≤ ε) (N : AnnulusForm P ε)
    (hN : N.Regular) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (k : Fin N.profiles.count) :
    GloballySubanalyticOn univ (zoneZ N δ₀ k) :=
  globallySubanalyticOn_mul (mlow_bWin_definable (by positivity) (by positivity) hN.2.2 _)
    (mlow_bWin_definable (by positivity) hε (hN.2.1 k) _)

/-- A point near the resonance with a non-small generator not parallel to the
resonant weight lies in a bounded cell. -/
theorem zone_cell_window {P : ScalarIdentityPiece A} {ε : ℝ} (hε4 : ε ≤ 1 / 4)
    (N : AnnulusForm P ε) (hm : N.statePower ≠ 1) (hl : N.clockPower ≠ 0)
    {x : Space (a + 2)} (hx : x ∈ P.region) {δ₀ κ' : ℝ} (hδ₀ : 0 < δ₀) (hδε : δ₀ ≤ ε)
    (hκ' : κ' ≤ |annulusResonantRate N| / 2)
    (hR : |annulusStateRate N x - annulusResonantRate N| < κ')
    (k : Fin N.profiles.count)
    (hk : N.profiles.clockPower k - annulusResonantWeight N * N.profiles.statePower k ≠ 0)
    (hkx : δ₀ / 2 < |annulusGen N x k|) :
    CellBounds P (zoneRatio N δ₀ k) (zoneTau N δ₀ k) (zoneZ N δ₀ k) x := by
  set p : Space a := fun i => x (Fin.castAdd 2 i)
  set τ := (P.coordinate x).1
  set z := (P.coordinate x).2
  have hτ : 0 < τ := P.positive_clock x hx
  have hz : 0 < z := N.positive_state x hx
  set Rres := annulusResonantRate N with hRres
  have hm1 : (N.statePower : ℝ) - 1 ≠ 0 := by
    intro h; apply hm; exact_mod_cast (sub_eq_zero.mp h)
  have hlR : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hl
  have hRres0 : 0 < |Rres| := abs_pos.mpr (by
    simp only [hRres, annulusResonantRate]; exact div_ne_zero (neg_ne_zero.mpr hlR) hm1)
  obtain ⟨-, -, herr⟩ := N.bounds x hx
  set F := N.factor.value p (N.profiles.value p τ z) 0
  have hF1 : |F - 1| < ε := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) herr
  have hFlo : 3 / 4 ≤ F := by have := (abs_lt.mp hF1).1; linarith
  have hFhi : F ≤ 5 / 4 := by have := (abs_lt.mp hF1).2; linarith
  have hA : 0 < |N.amplitude p| := abs_pos.mpr (N.amplitude_nonzero x hx)
  set x1 := τ ^ (N.clockPower : ℝ) * z ^ ((N.statePower : ℝ) - 1) with hx1
  have hx1pos : 0 < x1 := mul_pos (Real.rpow_pos_of_pos hτ _) (Real.rpow_pos_of_pos hz _)
  have hRx : |annulusStateRate N x| = |N.amplitude p| * x1 * F := by
    have hzp : z ^ (N.statePower - 1) = z ^ ((N.statePower : ℝ) - 1) := by
      rw [← Real.rpow_intCast]; push_cast; ring_nf
    simp only [annulusStateRate]
    show |N.amplitude p * Real.rpow τ (N.clockPower : ℝ) * z ^ (N.statePower - 1) * F| = _
    have e1 : |Real.rpow τ (N.clockPower : ℝ)| = Real.rpow τ (N.clockPower : ℝ) :=
      abs_of_pos (Real.rpow_pos_of_pos hτ _)
    have e2 : |z ^ (N.statePower - 1)| = z ^ (N.statePower - 1) := abs_of_pos (zpow_pos hz _)
    rw [abs_mul, abs_mul, abs_mul, e1, e2, abs_of_pos (by linarith : (0 : ℝ) < F), hx1, hzp]
    simp only [Real.rpow_eq_pow]; ring
  have hRlo : |Rres| / 2 < |annulusStateRate N x| := by
    have := abs_sub_abs_le_abs_sub Rres (annulusStateRate N x)
    rw [abs_sub_comm] at this; linarith
  have hRhi : |annulusStateRate N x| < 3 * |Rres| / 2 := by
    have := abs_sub_abs_le_abs_sub (annulusStateRate N x) Rres; linarith
  have h1 : bWin (2 / 5 * |Rres|) N.amplitude p ≤ x1 := by
    simp only [bWin]
    rw [div_le_iff₀ hA]
    have : |annulusStateRate N x| ≤ |N.amplitude p| * x1 * (5 / 4) := by
      rw [hRx]; exact mul_le_mul_of_nonneg_left hFhi (by positivity)
    nlinarith
  have h1' : x1 ≤ bWin (2 * |Rres|) N.amplitude p := by
    simp only [bWin]
    rw [le_div_iff₀ hA]
    have : |N.amplitude p| * x1 * (3 / 4) ≤ |annulusStateRate N x| := by
      rw [hRx]; exact mul_le_mul_of_nonneg_left hFlo (by positivity)
    nlinarith
  obtain ⟨hbk, h2, h2', hkr⟩ := gen_window N hx hδ₀ k hkx
  have hA1 : 0 < bWin (2 / 5 * |Rres|) N.amplitude p := div_pos (by positivity) hA
  have hA2 : 0 < bWin (δ₀ / 2) (N.profiles.coefficient k) p := div_pos (by positivity) hbk
  have hr1 : bWin (2 * |Rres|) N.amplitude p / bWin (2 / 5 * |Rres|) N.amplitude p = 5 := by
    simp only [bWin]; field_simp
  -- the determinant
  have hq : annulusResonantWeight N = N.clockPower / ((N.statePower : ℚ) - 1) := rfl
  have hm1q : (N.statePower : ℚ) - 1 ≠ 0 := by
    intro h; apply hm; exact_mod_cast (sub_eq_zero.mp h)
  have hDq : N.clockPower * N.profiles.statePower k -
      N.profiles.clockPower k * ((N.statePower : ℚ) - 1) ≠ 0 := by
    have he : N.clockPower * N.profiles.statePower k -
        N.profiles.clockPower k * ((N.statePower : ℚ) - 1) = -((N.statePower : ℚ) - 1) *
        (N.profiles.clockPower k - annulusResonantWeight N * N.profiles.statePower k) := by
      rw [hq]; field_simp; ring
    rw [he]; exact mul_ne_zero (neg_ne_zero.mpr hm1q) hk
  have hD : (N.clockPower : ℝ) * N.profiles.statePower k -
      N.profiles.clockPower k * ((N.statePower : ℝ) - 1) ≠ 0 := by
    have : ((N.clockPower * N.profiles.statePower k -
        N.profiles.clockPower k * ((N.statePower : ℚ) - 1) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hDq
    push_cast at this; exact this
  obtain ⟨w1, w2, w3, w4⟩ := mono_window hτ hz hD hA1 hA2 h1 h1' h2 h2'
  have he : ∀ i, (zoneExp N k i : ℝ) = ![(N.profiles.statePower k : ℝ) / ((N.clockPower : ℝ) *
      N.profiles.statePower k - N.profiles.clockPower k * ((N.statePower : ℝ) - 1)),
      -((N.statePower : ℝ) - 1) / ((N.clockPower : ℝ) *
      N.profiles.statePower k - N.profiles.clockPower k * ((N.statePower : ℝ) - 1)),
      -(N.profiles.clockPower k : ℝ) / ((N.clockPower : ℝ) *
      N.profiles.statePower k - N.profiles.clockPower k * ((N.statePower : ℝ) - 1)),
      (N.clockPower : ℝ) / ((N.clockPower : ℝ) *
      N.profiles.statePower k - N.profiles.clockPower k * ((N.statePower : ℝ) - 1))] i := by
    intro i; fin_cases i <;> simp [zoneExp]
  have hτ0 : zoneTau N δ₀ k p = mlow (bWin (2 / 5 * |Rres|) N.amplitude p)
      (bWin (2 * |Rres|) N.amplitude p) (zoneExp N k 0 : ℝ) *
      mlow (bWin (δ₀ / 2) (N.profiles.coefficient k) p) (bWin ε (N.profiles.coefficient k) p)
        (zoneExp N k 1 : ℝ) := rfl
  have hz0 : zoneZ N δ₀ k p = mlow (bWin (2 / 5 * |Rres|) N.amplitude p)
      (bWin (2 * |Rres|) N.amplitude p) (zoneExp N k 2 : ℝ) *
      mlow (bWin (δ₀ / 2) (N.profiles.coefficient k) p) (bWin ε (N.profiles.coefficient k) p)
        (zoneExp N k 3 : ℝ) := rfl
  rw [he 0, he 1] at hτ0
  rw [he 2, he 3] at hz0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hτ0 hz0
  rw [hr1, hkr] at w2 w4
  have hB1 : 0 < bWin (2 * |Rres|) N.amplitude p := lt_of_lt_of_le hA1 (h1.trans h1')
  have hB2 : 0 < bWin ε (N.profiles.coefficient k) p := lt_of_lt_of_le hA2 (h2.trans h2')
  set M := 5 + 2 * ε / δ₀ with hM
  have h2εδ : 0 ≤ 2 * ε / δ₀ := div_nonneg (by linarith) hδ₀.le
  have hM5 : 5 ≤ M := by linarith
  have hMe : 2 * ε / δ₀ ≤ M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hratio : ∀ (b1 b2 e1 e2 : ℝ), 0 ≤ b1 → 0 ≤ b2 → b1 ≤ M → b2 ≤ M → |e1| + |e2| ≤
      ∑ i, |(zoneExp N k i : ℝ)| → b1 ^ |e1| * b2 ^ |e2| ≤ zoneRatio N δ₀ k := by
    intro b1 b2 e1 e2 hb1 hb2 hb1M hb2M hsum
    calc b1 ^ |e1| * b2 ^ |e2| ≤ M ^ |e1| * M ^ |e2| :=
          mul_le_mul (Real.rpow_le_rpow hb1 hb1M (abs_nonneg _))
            (Real.rpow_le_rpow hb2 hb2M (abs_nonneg _)) (by positivity) (by positivity)
      _ = M ^ (|e1| + |e2|) := by rw [Real.rpow_add (by linarith)]
      _ ≤ zoneRatio N δ₀ k := Real.rpow_le_rpow_of_exponent_le hM1 hsum
  have hsum : ∑ i, |(zoneExp N k i : ℝ)| = |(zoneExp N k 0 : ℝ)| + |(zoneExp N k 1 : ℝ)| +
      |(zoneExp N k 2 : ℝ)| + |(zoneExp N k 3 : ℝ)| := Fin.sum_univ_four _
  rw [he 0, he 1, he 2, he 3] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hsum
  have hτpos : 0 < zoneTau N δ₀ k p := by rw [hτ0]; exact mul_pos (mlow_pos hA1 hB1) (mlow_pos hA2 hB2)
  have hzpos : 0 < zoneZ N δ₀ k p := by rw [hz0]; exact mul_pos (mlow_pos hA1 hB1) (mlow_pos hA2 hB2)
  refine ⟨hτpos, hzpos, by rw [hτ0]; exact w1, ?_, by rw [hz0]; exact w3, ?_⟩
  · rw [hτ0]
    refine w2.trans (mul_le_mul_of_nonneg_right (hratio _ _ _ _ (by norm_num) (by positivity)
      hM5 hMe ?_) (by rw [← hτ0]; exact hτpos.le))
    rw [hsum]; have := abs_nonneg (-(N.profiles.clockPower k : ℝ) / ((N.clockPower : ℝ) *
      N.profiles.statePower k - N.profiles.clockPower k * ((N.statePower : ℝ) - 1)))
    have := abs_nonneg ((N.clockPower : ℝ) / ((N.clockPower : ℝ) *
      N.profiles.statePower k - N.profiles.clockPower k * ((N.statePower : ℝ) - 1)))
    linarith
  · rw [hz0]
    refine w4.trans (mul_le_mul_of_nonneg_right (hratio _ _ _ _ (by norm_num) (by positivity)
      hM5 hMe ?_) (by rw [← hz0]; exact hzpos.le))
    rw [hsum]; have := abs_nonneg ((N.profiles.statePower k : ℝ) / ((N.clockPower : ℝ) *
      N.profiles.statePower k - N.profiles.clockPower k * ((N.statePower : ℝ) - 1)))
    have := abs_nonneg (-((N.statePower : ℝ) - 1) / ((N.clockPower : ℝ) *
      N.profiles.statePower k - N.profiles.clockPower k * ((N.statePower : ℝ) - 1)))
    linarith

end Hilbert16.TerminalModels
