import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusFramed
import Hilbert16.TerminalModels.AnnulusStrips
import Hilbert16.TerminalModels.AnnulusWeightBin
import Hilbert16.TerminalModels.AnnulusWeightWindows
import Hilbert16.TerminalModels.RpowLipschitz
/-! # The fast, slow and non-resonant forms of a weighted bin

With `ρ = A u_c^(m-1)` and `Z = ρ τ^λ'`, the weighted field is
`u (q + Z W F)`, `W = (u/u_c)^(m-1)`. It is
* `u_c ρ τ^λ' (u/u_c) (q/Z + W F)` where `q/Z` is small (fast, or `q = 0`);
* `u_c q (u/u_c) (1 + (Z/q) W F)` where `Z/q` is small (slow);
* `u_c M (u/u_c) (q/M + (ρ/M) W F)` with `M = |q| + |ρ|` at `λ' = 0`, away
  from the resonance `q + ρ W F = 0`.
Source: 09-subdivision.tex:556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The weighted rate coefficient `ρ = A |u_c|^(m-1)`. -/
def wRho {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (uc : Space a → ℝ)
    (p : Space a) : ℝ :=
  N.amplitude p * |uc p| ^ ((N.statePower : ℝ) - 1)

theorem wRho_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hN : N.Regular) {uc : Space a → ℝ} (huc : GloballySubanalyticOn univ uc) :
    GloballySubanalyticOn univ (wRho N uc) := by
  have h := globallySubanalyticOn_rpow_rat (globallySubanalyticOn_abs huc)
    (fun p _ => abs_nonneg _) ((N.statePower : ℚ) - 1)
  have he : (((N.statePower : ℚ) - 1 : ℚ) : ℝ) = (N.statePower : ℝ) - 1 := by push_cast; ring
  rw [he] at h
  exact globallySubanalyticOn_mul hN.2.2 h

/-- Bounds on the weighted state power and the factor in a bin. -/
theorem wbin_bounds {P : ScalarIdentityPiece A} {ε : ℝ} (hε4 : ε ≤ 1 / 4) (N : AnnulusForm P ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) {ucp u : ℝ} (huc : 0 < ucp) (h1 : ucp < u)
    (h2 : u < ucp * (1 + 1 / 8)) :
    (1 / 2 : ℝ) ^ |(N.statePower : ℝ) - 1| ≤ (u / ucp) ^ ((N.statePower : ℝ) - 1) ∧
      (u / ucp) ^ ((N.statePower : ℝ) - 1) ≤ (2 : ℝ) ^ |(N.statePower : ℝ) - 1| ∧
      3 / 4 ≤ |N.factor.value (fun i => x (Fin.castAdd 2 i)) (annulusGen N x ·) 0| ∧
      |N.factor.value (fun i => x (Fin.castAdd 2 i)) (annulusGen N x ·) 0| ≤ 5 / 4 := by
  have hu : u / ucp = 1 + (u / ucp - 1) := by ring
  have hI : u / ucp - 1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    constructor
    · have : 1 < u / ucp := by rw [lt_div_iff₀ huc]; linarith
      linarith
    · have : u / ucp < 1 + 1 / 8 := by rw [div_lt_iff₀ huc]; linarith
      linarith
  obtain ⟨-, -, herr⟩ := N.bounds x hx
  have hF : |N.factor.value (fun i => x (Fin.castAdd 2 i)) (annulusGen N x ·) 0 - 1| < ε :=
    lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) herr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hu]; exact one_add_rpow_ge_half_pow _ hI
  · rw [hu]; exact one_add_rpow_le_two_pow _ hI
  · have := abs_sub_abs_le_abs_sub 1
      (N.factor.value (fun i => x (Fin.castAdd 2 i)) (annulusGen N x ·) 0)
    rw [abs_one, abs_sub_comm] at this; linarith
  · have := abs_sub_abs_le_abs_sub
      (N.factor.value (fun i => x (Fin.castAdd 2 i)) (annulusGen N x ·) 0) 1
    rw [abs_one] at this; linarith

/-- The exponent of the fast generator `q / Z`. -/
def fastExp {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (q : ℚ) : ℚ :=
  if wLam N q = 0 then 1 else -wLam N q

theorem fastExp_ne {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (q : ℚ) :
    fastExp N q ≠ 0 := by
  unfold fastExp; split_ifs with h
  · exact one_ne_zero
  · exact neg_ne_zero.mpr h

/-- The weighted bin in fast form (or with zero weight). -/
theorem weightBin_fast {P : ScalarIdentityPiece A} {ε : ℝ} (hε4 : ε ≤ 1 / 4)
    (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas)
    (q : ℚ) (hq : wLam N q = 0 → q = 0) :
    ∃ (F : TerminalAnalyticFrame) (θ K : ℝ), 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < K ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ (uc : Space a → ℝ), GloballySubanalyticOn univ uc →
      ∀ (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
        (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
        (hdef : GloballySubanalytic U),
        (∀ x ∈ U, 0 < uc (fun i => x (Fin.castAdd 2 i)) ∧
          uc (fun i => x (Fin.castAdd 2 i)) < annulusWeightedState P q x ∧
          annulusWeightedState P q x < uc (fun i => x (Fin.castAdd 2 i)) * (1 + θ * η) ∧
          (∀ j, wExp N.profiles.clockPower N.profiles.statePower q j ≠ 0 →
            |annulusGen N x j| < η / K) ∧
          |q / wRho N uc (fun i => x (Fin.castAdd 2 i)) *
            Real.rpow (P.coordinate x).1 (fastExp N q : ℝ)| < η / K) →
        ∀ Q' : ScalarIdentityPiece A, Q'.region = U → HasFramedSubdivision Q' F η := by
  set c0 := (1 / 2 : ℝ) ^ |(N.statePower : ℝ) - 1| * (3 / 4) with hc0
  have hc00 : 0 < c0 := by positivity
  obtain ⟨F, θ, K, hθ, hθ8, hK, hbin⟩ := annulus_weightBin_framed hε4 N hN hatlas q (wLam N q)
    (fastExp N q) 1 (fastExp_ne N q) one_ne_zero (c' := c0 / 2) (by positivity)
  refine ⟨F, θ, K + 2 / c0, hθ, hθ8, by positivity,
    fun η hη hη1 uc huc U hU hopen hdef hx Q' hQ' => ?_⟩
  have hηK : η / (K + 2 / c0) ≤ η / K :=
    div_le_div_of_nonneg_left hη.le hK (le_add_of_nonneg_right (by positivity))
  have hηc : η / (K + 2 / c0) ≤ c0 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ c0 / 2 * (2 / c0) := by field_simp; norm_num
    nlinarith
  refine hbin η hη hη1 uc (fun _ => 0) (fun _ => 1) (fun p => q / wRho N uc p) (fun _ => 0)
    (fun p => uc p * wRho N uc p) huc
    (GloballySubanalyticOn.const (globallySubanalytic_univ a) 0)
    (GloballySubanalyticOn.const (globallySubanalytic_univ a) 1)
    (globallySubanalyticOn_mul huc (wRho_definable N hN huc)) U hU hopen hdef
    (fun x hxU => ?_) Q' hQ'
  obtain ⟨huc0, h1, h2, hfree, hfast⟩ := hx x hxU
  have hxP := hU hxU
  set p : Space a := fun i => x (Fin.castAdd 2 i)
  set τ := (P.coordinate x).1
  set u := annulusWeightedState P q x
  have hτ0 : 0 < τ := P.positive_clock x hxP
  have hθη : θ * η ≤ 1 / 8 := (mul_le_of_le_one_right hθ.le hη1).trans hθ8
  have h2' : u < uc p * (1 + 1 / 8) :=
    lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left (by linarith) huc0.le)
  obtain ⟨hW1, hW2, hF1, hF2⟩ := wbin_bounds hε4 N hxP huc0 h1 h2'
  have hρ : wRho N uc p ≠ 0 :=
    mul_ne_zero (N.amplitude_nonzero x hxP) (Real.rpow_pos_of_pos (abs_pos.mpr huc0.ne') _).ne'
  set W := (u / uc p) ^ ((N.statePower : ℝ) - 1)
  set Fv := N.factor.value p (annulusGen N x ·) 0
  set α1 := q / wRho N uc p * Real.rpow τ (fastExp N q : ℝ)
  refine ⟨huc0, h1, h2, fun j hj => (hfree j hj).trans_le hηK, by norm_num, by norm_num,
    hfast.trans_le hηK, by simp [hη, hK], mul_ne_zero huc0.ne' hρ, ?_, ?_⟩
  · -- margin
    have hWF : c0 ≤ |W * Fv| := by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) hW1)]
      exact mul_le_mul hW1 hF1 (by norm_num) (lt_of_lt_of_le (by positivity) hW1).le
    have := abs_sub_abs_le_abs_sub (W * Fv) (-α1)
    rw [abs_neg, sub_neg_eq_add] at this
    have e : (0 : ℝ) + α1 + (1 + 0 * Real.rpow τ ((1 : ℚ) : ℝ)) * W * Fv = W * Fv + α1 := by ring
    rw [e]
    linarith [hfast.trans_le hηc]
  · -- identity
    rw [weighted_rate_eq N q hxP huc0]
    have hR : wRho N uc p = N.amplitude p * uc p ^ ((N.statePower : ℝ) - 1) := by
      simp only [wRho, abs_of_pos huc0]
    rw [← hR]
    show u * ((q : ℝ) + wRho N uc p * Real.rpow τ (wLam N q : ℝ) * W * Fv) =
      uc p * wRho N uc p * Real.rpow τ (wLam N q : ℝ) * (u / uc p) *
        (0 + α1 + (1 + 0 * Real.rpow τ ((1 : ℚ) : ℝ)) * W * Fv)
    have hα : wRho N uc p * Real.rpow τ (wLam N q : ℝ) * α1 = q := by
      by_cases hl : wLam N q = 0
      · have hq0 : q = 0 := hq hl
        simp [α1, hq0]
      · have hfe : (fastExp N q : ℝ) = -(wLam N q : ℝ) := by
          simp [fastExp, hl]
        simp only [α1, hfe]
        rw [show Real.rpow τ (-(wLam N q : ℝ)) = (Real.rpow τ (wLam N q : ℝ))⁻¹ from
          Real.rpow_neg hτ0.le _]
        have : Real.rpow τ (wLam N q : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ0 _).ne'
        field_simp
    have huc' : uc p ≠ 0 := huc0.ne'
    calc u * ((q : ℝ) + wRho N uc p * Real.rpow τ (wLam N q : ℝ) * W * Fv)
        = u * (wRho N uc p * Real.rpow τ (wLam N q : ℝ) * α1 +
            wRho N uc p * Real.rpow τ (wLam N q : ℝ) * W * Fv) := by rw [hα]
      _ = _ := by field_simp; ring

/-- The weighted bin in slow form. -/
theorem weightBin_slow {P : ScalarIdentityPiece A} {ε : ℝ} (hε4 : ε ≤ 1 / 4)
    (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas)
    (q : ℚ) (hq : q ≠ 0) (hl : wLam N q ≠ 0) :
    ∃ (F : TerminalAnalyticFrame) (θ K : ℝ), 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < K ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ (uc : Space a → ℝ), GloballySubanalyticOn univ uc →
      ∀ (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
        (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
        (hdef : GloballySubanalytic U),
        (∀ x ∈ U, 0 < uc (fun i => x (Fin.castAdd 2 i)) ∧
          uc (fun i => x (Fin.castAdd 2 i)) < annulusWeightedState P q x ∧
          annulusWeightedState P q x < uc (fun i => x (Fin.castAdd 2 i)) * (1 + θ * η) ∧
          (∀ j, wExp N.profiles.clockPower N.profiles.statePower q j ≠ 0 →
            |annulusGen N x j| < η / K) ∧
          |wRho N uc (fun i => x (Fin.castAdd 2 i)) / q *
            Real.rpow (P.coordinate x).1 (wLam N q : ℝ)| < η / K) →
        ∀ Q' : ScalarIdentityPiece A, Q'.region = U → HasFramedSubdivision Q' F η := by
  set P2 := (2 : ℝ) ^ |(N.statePower : ℝ) - 1| with hP2
  have hP20 : 0 < P2 := by positivity
  obtain ⟨F, θ, K, hθ, hθ8, hK, hbin⟩ := annulus_weightBin_framed hε4 N hN hatlas q 0 1 (wLam N q)
    one_ne_zero hl (c' := 1 / 2) (by norm_num)
  refine ⟨F, θ, K + 4 * P2, hθ, hθ8, by positivity,
    fun η hη hη1 uc huc U hU hopen hdef hx Q' hQ' => ?_⟩
  have hηK : η / (K + 4 * P2) ≤ η / K :=
    div_le_div_of_nonneg_left hη.le hK (le_add_of_nonneg_right (by positivity))
  have hηc : η / (K + 4 * P2) ≤ 1 / (4 * P2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine hbin η hη hη1 uc (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun p => wRho N uc p / q)
    (fun p => uc p * q) huc
    (GloballySubanalyticOn.const (globallySubanalytic_univ a) 1)
    (GloballySubanalyticOn.const (globallySubanalytic_univ a) 0)
    (globallySubanalyticOn_mul huc (GloballySubanalyticOn.const (globallySubanalytic_univ a) _))
    U hU hopen hdef
    (fun x hxU => ?_) Q' hQ'
  obtain ⟨huc0, h1, h2, hfree, hslow⟩ := hx x hxU
  have hxP := hU hxU
  set p : Space a := fun i => x (Fin.castAdd 2 i)
  set τ := (P.coordinate x).1
  set u := annulusWeightedState P q x
  have hθη : θ * η ≤ 1 / 8 := (mul_le_of_le_one_right hθ.le hη1).trans hθ8
  have h2' : u < uc p * (1 + 1 / 8) :=
    lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left (by linarith) huc0.le)
  obtain ⟨hW1, hW2, hF1, hF2⟩ := wbin_bounds hε4 N hxP huc0 h1 h2'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  set W := (u / uc p) ^ ((N.statePower : ℝ) - 1)
  set Fv := N.factor.value p (annulusGen N x ·) 0
  set γ1 := wRho N uc p / q * Real.rpow τ (wLam N q : ℝ)
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW1
  refine ⟨huc0, h1, h2, fun j hj => (hfree j hj).trans_le hηK, by norm_num, by norm_num,
    by simp [hη, hK], hslow.trans_le hηK, mul_ne_zero huc0.ne' hqR, ?_, ?_⟩
  · have hg : |γ1| ≤ 1 / (4 * P2) := (hslow.trans_le hηc).le
    have hgWF : |γ1 * W * Fv| ≤ 1 / (4 * P2) * P2 * (5 / 4) := by
      rw [abs_mul, abs_mul, abs_of_pos hW0]
      exact mul_le_mul (mul_le_mul hg hW2 hW0.le (by positivity)) hF2 (abs_nonneg _)
        (by positivity)
    have h5 : 1 / (4 * P2) * P2 * (5 / 4) = 5 / 16 := by field_simp; ring
    have e : (1 : ℝ) + 0 * Real.rpow τ ((1 : ℚ) : ℝ) + (0 + γ1) * W * Fv = 1 + γ1 * W * Fv := by
      ring
    rw [e]
    have := abs_sub_abs_le_abs_sub 1 (-(γ1 * W * Fv))
    rw [abs_one, abs_neg, sub_neg_eq_add] at this
    linarith
  · rw [weighted_rate_eq N q hxP huc0]
    have hR : wRho N uc p = N.amplitude p * uc p ^ ((N.statePower : ℝ) - 1) := by
      simp only [wRho, abs_of_pos huc0]
    rw [← hR]
    show u * ((q : ℝ) + wRho N uc p * Real.rpow τ (wLam N q : ℝ) * W * Fv) =
      uc p * q * Real.rpow τ ((0 : ℚ) : ℝ) * (u / uc p) *
        (1 + 0 * Real.rpow τ ((1 : ℚ) : ℝ) + (0 + γ1) * W * Fv)
    rw [Rat.cast_zero, show Real.rpow τ 0 = 1 from Real.rpow_zero τ]
    have huc' : uc p ≠ 0 := huc0.ne'
    simp only [γ1]
    field_simp
    ring

/-- The weighted bin at zero weighted clock power, away from the resonance. -/
theorem weightBin_nonres {P : ScalarIdentityPiece A} {ε : ℝ} (hε4 : ε ≤ 1 / 4)
    (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas)
    (q : ℚ) (hq : q ≠ 0) (hl : wLam N q = 0)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (F : TerminalAnalyticFrame) (θ K : ℝ), 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < K ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ (uc : Space a → ℝ), GloballySubanalyticOn univ uc →
      ∀ (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
        (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
        (hdef : GloballySubanalytic U),
        (∀ x ∈ U, 0 < uc (fun i => x (Fin.castAdd 2 i)) ∧
          uc (fun i => x (Fin.castAdd 2 i)) < annulusWeightedState P q x ∧
          annulusWeightedState P q x < uc (fun i => x (Fin.castAdd 2 i)) * (1 + θ * η) ∧
          (∀ j, wExp N.profiles.clockPower N.profiles.statePower q j ≠ 0 →
            |annulusGen N x j| < η / K) ∧
          κ ≤ |annulusStateRate N x + q|) →
        ∀ Q' : ScalarIdentityPiece A, Q'.region = U → HasFramedSubdivision Q' F η := by
  set c0 := (1 / 2 : ℝ) ^ |(N.statePower : ℝ) - 1| * (3 / 4) with hc0
  have hc00 : 0 < c0 := by positivity
  have hc01 : c0 ≤ 3 / 4 := by
    have : (1 / 2 : ℝ) ^ |(N.statePower : ℝ) - 1| ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (abs_nonneg _)
    nlinarith
  have hqa : 0 < |(q : ℝ)| := abs_pos.mpr (by exact_mod_cast hq)
  set c'' := min (c0 / 4) (κ / ((|(q : ℝ)| + 1) * (1 + 2 / c0))) with hc''
  have hc''0 : 0 < c'' := lt_min (by positivity) (by positivity)
  obtain ⟨F, θ, K, hθ, hθ8, hK, hbin⟩ := annulus_weightBin_framed hε4 N hN hatlas q 0 1 1
    one_ne_zero one_ne_zero hc''0
  refine ⟨F, θ, K, hθ, hθ8, hK, fun η hη hη1 uc huc U hU hopen hdef hx Q' hQ' => ?_⟩
  set M : Space a → ℝ := fun p => |(q : ℝ)| + |wRho N uc p| with hM
  have hMdef : GloballySubanalyticOn univ M :=
    GloballySubanalyticOn.add (GloballySubanalyticOn.const (globallySubanalytic_univ a) _)
      (globallySubanalyticOn_abs (wRho_definable N hN huc)) (globallySubanalytic_univ a)
  have hM0 : ∀ p, 0 < M p := fun p => by simp only [hM]; positivity
  have hα0 : GloballySubanalyticOn univ (fun p => (q : ℝ) / M p) :=
    globallySubanalyticOn_div (GloballySubanalyticOn.const (globallySubanalytic_univ a) _) hMdef
  have hγ0 : GloballySubanalyticOn univ (fun p => wRho N uc p / M p) :=
    globallySubanalyticOn_div (wRho_definable N hN huc) hMdef
  refine hbin η hη hη1 uc (fun p => (q : ℝ) / M p) (fun p => wRho N uc p / M p) (fun _ => 0)
    (fun _ => 0) (fun p => uc p * M p) huc hα0 hγ0 (globallySubanalyticOn_mul huc hMdef)
    U hU hopen hdef (fun x hxU => ?_) Q' hQ'
  obtain ⟨huc0, h1, h2, hfree, hres⟩ := hx x hxU
  have hxP := hU hxU
  set p : Space a := fun i => x (Fin.castAdd 2 i)
  set τ := (P.coordinate x).1
  set u := annulusWeightedState P q x
  have hθη : θ * η ≤ 1 / 8 := (mul_le_of_le_one_right hθ.le hη1).trans hθ8
  have h2' : u < uc p * (1 + 1 / 8) :=
    lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left (by linarith) huc0.le)
  obtain ⟨hW1, hW2, hF1, hF2⟩ := wbin_bounds hε4 N hxP huc0 h1 h2'
  set W := (u / uc p) ^ ((N.statePower : ℝ) - 1)
  set Fv := N.factor.value p (annulusGen N x ·) 0
  set ρ := wRho N uc p
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW1
  have hMp := hM0 p
  have hRate : annulusStateRate N x = ρ * W * Fv := by
    rw [weighted_rate_eq N q hxP huc0, hl]
    have hR : ρ = N.amplitude p * uc p ^ ((N.statePower : ℝ) - 1) := by
      simp only [ρ, wRho, abs_of_pos huc0]
    rw [hR, Rat.cast_zero, show Real.rpow τ 0 = 1 from Real.rpow_zero τ]
    ring
  refine ⟨huc0, h1, h2, hfree, ?_, ?_, by simp [hη, hK], by simp [hη, hK],
    mul_ne_zero huc0.ne' hMp.ne', ?_, ?_⟩
  · rw [abs_div, abs_of_pos hMp, div_le_one hMp]; simp [M]
  · rw [abs_div, abs_of_pos hMp, div_le_one hMp]; simp [M, ρ]
  · -- margin
    have e : (q : ℝ) / M p + 0 * Real.rpow τ ((1 : ℚ) : ℝ) +
        (ρ / M p + 0 * Real.rpow τ ((1 : ℚ) : ℝ)) * W * Fv = ((q : ℝ) + ρ * W * Fv) / M p := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hMp, le_div_iff₀ hMp]
    have hres' : κ ≤ |(q : ℝ) + ρ * W * Fv| := by rw [← hRate, add_comm]; exact hres
    have hWF : c0 * |ρ| ≤ |ρ * W * Fv| := by
      rw [abs_mul, abs_mul, abs_of_pos hW0]
      have : c0 ≤ W * |Fv| := mul_le_mul hW1 hF1 (by norm_num) hW0.le
      nlinarith [abs_nonneg ρ]
    by_cases hbig : 2 * |(q : ℝ)| / c0 ≤ |ρ|
    · have h1' : 2 * |(q : ℝ)| ≤ c0 * |ρ| := by
        rw [div_le_iff₀ hc00] at hbig; linarith
      have hlow : c0 * |ρ| / 2 ≤ |(q : ℝ) + ρ * W * Fv| := by
        have := abs_sub_abs_le_abs_sub (ρ * W * Fv) (-(q : ℝ))
        rw [abs_neg, sub_neg_eq_add, add_comm] at this
        linarith
      have hMle : M p ≤ 2 * |ρ| := by simp only [M]; nlinarith
      calc c'' * M p ≤ c0 / 4 * (2 * |ρ|) :=
            mul_le_mul (min_le_left _ _) hMle hMp.le (by positivity)
        _ = c0 * |ρ| / 2 := by ring
        _ ≤ _ := hlow
    · push_neg at hbig
      have hMle : M p ≤ (|(q : ℝ)| + 1) * (1 + 2 / c0) := by
        simp only [M]
        have : 2 * |(q : ℝ)| / c0 ≤ (|(q : ℝ)| + 1) * (2 / c0) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hc00]; nlinarith [abs_nonneg (q : ℝ)]
        nlinarith [abs_nonneg (q : ℝ)]
      calc c'' * M p ≤ κ / ((|(q : ℝ)| + 1) * (1 + 2 / c0)) * ((|(q : ℝ)| + 1) * (1 + 2 / c0)) :=
            mul_le_mul (min_le_right _ _) hMle hMp.le (by positivity)
        _ = κ := by field_simp
        _ ≤ _ := hres'
  · rw [hRate]
    show u * ((q : ℝ) + ρ * W * Fv) =
      uc p * M p * Real.rpow τ ((0 : ℚ) : ℝ) * (u / uc p) *
        ((q : ℝ) / M p + 0 * Real.rpow τ ((1 : ℚ) : ℝ) +
          (ρ / M p + 0 * Real.rpow τ ((1 : ℚ) : ℝ)) * W * Fv)
    rw [Rat.cast_zero, show Real.rpow τ 0 = 1 from Real.rpow_zero τ]
    have huc' : uc p ≠ 0 := huc0.ne'
    field_simp
    ring

end Hilbert16.TerminalModels
