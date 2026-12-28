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
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.TerminalModels.AnnulusCellBin
import Hilbert16.TerminalModels.AnnulusCharts
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusFieldFamily
import Hilbert16.TerminalModels.AnnulusFramed
import Hilbert16.TerminalModels.AnnulusMasterFamily
import Hilbert16.TerminalModels.AnnulusMasterField
import Hilbert16.TerminalModels.RpowLipschitz
/-! # One bin of a pure-time strip

On a bin where the clock lies within a small relative distance above a
definable parameter-only value and every generator with nonzero state power
is small, the chart of the relative clock carries an annulus with clock power
one and the original state power. Its generators are the relative clock and
the state-dependent generators at the pinned clock; the pure-time generators
are pinned ordinary arguments.
Source: 09-subdivision.tex:130–146,233–254.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-! ### The time-strip generator layout -/

def timeCp {r : ℕ} (sp : Fin r → ℚ) : Fin (4 + r) → ℚ :=
  Fin.append ![1, 1, 1, 1] (fun j => if sp j = 0 then 1 else 0)
def timeSp {r : ℕ} (sp : Fin r → ℚ) : Fin (4 + r) → ℚ :=
  Fin.append ![0, 0, 0, 0] (fun j => if sp j = 0 then 0 else sp j)

theorem timeHnc {r : ℕ} (sp : Fin r → ℚ) : ∀ j, timeCp sp j ≠ 0 ∨ timeSp sp j ≠ 0 := by
  intro j
  induction j using Fin.addCases with
  | left i => fin_cases i <;> simp [timeCp, Fin.append_left]
  | right j =>
    by_cases h : sp j = 0
    · simp [timeCp, Fin.append_right, h]
    · simp [timeSp, Fin.append_right, h]

def timeCoef {r : ℕ} (sp : Fin r → ℚ) (ea : Fin r → ℝ) (b : Fin r → Space a → ℝ)
    (τc : Space a → ℝ) : Fin (4 + r) → Space a → ℝ :=
  Fin.append ![fun p => (|τc p|)⁻¹, fun _ => 0, fun _ => 0, fun _ => 0]
    (fun j p => if sp j = 0 then 0 else b j p * |τc p| ^ (ea j))

theorem timeGen_value {r : ℕ} (sp : Fin r → ℚ) (ea : Fin r → ℝ) (b : Fin r → Space a → ℝ)
    (τc : Space a → ℝ) (p : Space a) (t z : ℝ) :
    (genProfiles (timeCoef sp ea b τc) (timeCp sp) (timeSp sp) (timeHnc sp)).value p t z =
      mkGen (t / |τc p|) 0 0 0
        (fun j => if sp j = 0 then 0 else b j p * |τc p| ^ (ea j) * Real.rpow z (sp j : ℝ)) := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    fin_cases i <;>
      simp [genProfiles, ScalarProfiles.value, timeCoef, timeCp, timeSp, mkGen, Fin.append_left,
        Real.rpow_one, Real.rpow_zero, div_eq_inv_mul]
  | right j =>
    by_cases h : sp j = 0
    · simp [genProfiles, ScalarProfiles.value, timeCoef, mkGen, Fin.append_right, h]
    · simp [genProfiles, ScalarProfiles.value, timeCoef, timeCp, timeSp, mkGen, Fin.append_right,
        h, Real.rpow_zero]

theorem mul_mul_le_of_le_div {K θ η M : ℝ} (hK : 0 < K) (hθ : 0 ≤ θ) (hη1 : η ≤ 1)
    (hη : 0 ≤ η) (h : θ ≤ M / K) : K * (θ * η) ≤ M := by
  have h1 : θ * η ≤ θ := mul_le_of_le_one_right hθ hη1
  have h2 : K * θ ≤ M := by rw [le_div_iff₀ hK] at h; linarith
  calc K * (θ * η) ≤ K * θ := mul_le_mul_of_nonneg_left h1 hK.le
    _ ≤ M := h2

theorem div_le_of_le_K {K η M : ℝ} (hM : 0 < M) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hK : 1 / M ≤ K) :
    η / K ≤ M := by
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  rw [div_le_iff₀ hK0]
  have : 1 ≤ M * K := by rwa [div_le_iff₀ hM, mul_comm] at hK
  nlinarith

set_option maxHeartbeats 1600000 in
/-- One bin of a pure-time strip: in the chart of the relative clock, a bin of
small relative width with small state-dependent generators is an annulus at
the later tolerance, in one frame fixed before the tolerance and the bin.
Source: 09-subdivision.tex:130–146,233–254. -/
theorem annulus_timeBin_framed {P : ScalarIdentityPiece A} {ε : ℝ} (hε4 : ε ≤ 1 / 4)
    (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas) :
    ∃ (F : TerminalAnalyticFrame) (θ K : ℝ), 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < K ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ (τc : Space a → ℝ), GloballySubanalyticOn univ τc →
      ∀ (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
        (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
        (hdef : GloballySubanalytic U),
        (∀ x ∈ U, 0 < τc (fun i => x (Fin.castAdd 2 i)) ∧
          τc (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).1 ∧
          (P.coordinate x).1 < τc (fun i => x (Fin.castAdd 2 i)) * (1 + θ * η) ∧
          ∀ j, N.profiles.statePower j ≠ 0 → |annulusGen N x j| < η / K) →
        ∀ Q' : ScalarIdentityPiece A, Q'.region = U → HasFramedSubdivision Q' F η := by
  classical
  set k := N.factor.ordinaryCount
  set r := N.profiles.count
  set F0 := N.factor.field
  set C := N.factor.center
  set R := N.factor.radius
  set B := F0.bound
  have hR : 0 < R := N.factor.radius_positive
  have hB : 0 < B := F0.bound_positive
  let e : Fin 4 → ℝ := ![(N.clockPower : ℝ) - 1, 0, 0, 0]
  let ea : Fin r → ℝ := fun j => (N.profiles.clockPower j : ℝ)
  let es : Fin r → ℝ := fun j => (N.profiles.statePower j : ℝ)
  let sp : Fin r → ℚ := N.profiles.statePower
  obtain ⟨F, θf, hθf, hθf4, hfam⟩ := master_family_framed (A := A) F0 C hR N.factor.larger_room
    (c := 1 / 2) (by norm_num) e ea es (timeCp sp) (timeSp sp) (timeHnc sp) 1 N.statePower
    (fun _ => one_ne_zero)
  set Kp := ∑ j, pinConst (ea j) (es j) + 1 with hKp
  have hKp0 : 0 < Kp := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => pinConst_nonneg (ea j) (es j)
    linarith
  set S2 := ∑ j, (2 : ℝ) ^ |ea j| + 1 with hS2
  have hS20 : 0 < S2 := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (by positivity : (0 : ℝ) ≤ 2 ^ |ea j|)
    linarith
  set K := S2 / θf + (8 + 32 * B) / R + 1 with hK
  have hK0 : 0 < K := by positivity
  set θ := min θf (min (1 / 8) (min (R / 8 / Kp) (R / (32 * B) / Kp))) with hθ
  have hθ0 : 0 < θ := lt_min hθf (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hθ8 : θ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨F, θ, K, hθ0, hθ8, hK0, fun η hη hη1 τc hτc U hU hopen hdef hbin Q' hQ' => ?_⟩
  have hτpos : ∀ x ∈ U, |τc (fun i => x (Fin.castAdd 2 i))| < (P.coordinate x).1 :=
    fun x hx => by rw [abs_of_pos (hbin x hx).1]; exact (hbin x hx).2.1
  let Q1 := relClockPiece P U hU hopen hdef (fun p => |τc p|) (globallySubanalyticOn_abs hτc) hτpos
  refine hasFramedSubdivision_of_region_eq (Q' := Q1) (by rw [hQ']; rfl) ?_
  let Xs : Space a → Space r := fun p j =>
    if sp j = 0 then N.profiles.coefficient j p * |τc p| ^ (ea j) else 0
  let o' : Space a → Space (k + r + 2) := fun p => mkOrd (N.factor.ordinary p) (Xs p) 0 1
  let amp : Space a → ℝ := fun p => N.amplitude p * |τc p| ^ ((N.clockPower : ℝ) - 1)
  have hXs : ∀ j, GloballySubanalyticOn univ (fun p => Xs p j) := by
    intro j
    by_cases hj : sp j = 0
    · simp only [Xs, hj, ↓reduceIte]
      exact globallySubanalyticOn_mul (hN.2.1 j) (globallySubanalyticOn_rpow_rat
        (globallySubanalyticOn_abs hτc) (fun p _ => abs_nonneg _) (N.profiles.clockPower j))
    · simp only [Xs, hj, ↓reduceIte]
      exact GloballySubanalyticOn.const (globallySubanalytic_univ a) 0
  refine hfam η hη hη1 Q1 o' (timeCoef sp ea N.profiles.coefficient τc) amp
    (mkOrd_definable hN.1 hXs 0 1)
    (bin_amp_definable hN.2.2 hτc N.clockPower)
    (relClockPiece_hasLiteralChartAtlas P U hU hopen hdef (fun p => |τc p|)
      (globallySubanalyticOn_abs hτc) hτpos hatlas)
    (fun x hx => ?_)
  have hxU : x ∈ U := hx
  have hxP : x ∈ P.region := hU hxU
  have hcoord0 : Q1.coordinate x = ((P.coordinate x).1 - |τc (fun i => x (Fin.castAdd 2 i))|,
      (P.coordinate x).2) :=
    relClockPiece_coordinate P U hU hopen hdef (fun p => |τc p|)
      (globallySubanalyticOn_abs hτc) hτpos x
  have hscal0 : Q1.scalar (fun i => x (Fin.castAdd 2 i)) (Q1.coordinate x) =
      ((P.coordinate x).1 - |τc (fun i => x (Fin.castAdd 2 i))|) / (P.coordinate x).1 *
        P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) :=
    relClockPiece_scalar P U hU hopen hdef (fun p => |τc p|)
      (globallySubanalyticOn_abs hτc) hτpos x
  obtain ⟨hτc0, h1, h2, hfree⟩ := hbin x hxU
  set p : Space a := fun i => x (Fin.castAdd 2 i) with hp
  set τ := (P.coordinate x).1 with hτ
  set z := (P.coordinate x).2 with hz
  have hτ0 : 0 < τ := P.positive_clock x hxP
  have hz0 : 0 < z := N.positive_state x hxP
  set tc := |τc p| with htcdef
  have htc : tc = τc p := abs_of_pos hτc0
  have htc0 : 0 < tc := by rw [htc]; exact hτc0
  have hcoord : Q1.coordinate x = (τ - tc, z) := hcoord0
  set t := (τ - tc) / tc with htdef
  set Y : Space r := fun j =>
    if sp j = 0 then 0 else N.profiles.coefficient j p * tc ^ (ea j) * Real.rpow z (sp j : ℝ)
    with hYdef
  have hgen : (genProfiles (timeCoef sp ea N.profiles.coefficient τc) (timeCp sp) (timeSp sp)
      (timeHnc sp)).value p (Q1.coordinate x).1 (Q1.coordinate x).2 = mkGen t 0 0 0 Y := by
    rw [hcoord]; exact timeGen_value sp ea N.profiles.coefficient τc p _ _
  have hθη : θ * η ≤ θ := mul_le_of_le_one_right hθ0.le hη1
  have ht0 : 0 < t := div_pos (by rw [htc]; linarith) htc0
  have htθ : t < θ * η := by
    rw [htdef, div_lt_iff₀ htc0]; rw [htc] at *; nlinarith
  have h1t : 1 + t = τ / tc := by rw [htdef]; field_simp; ring
  set X := N.profiles.value p τ z with hXdef
  have hXj : ∀ j, X j = (Xs p j + Y j) * (1 + t) ^ (ea j) * (1 + 0) ^ (es j) := by
    intro j
    rw [add_zero, Real.one_rpow, mul_one, h1t, Real.div_rpow hτ0.le htc0.le]
    have ha : tc ^ (ea j) ≠ 0 := (Real.rpow_pos_of_pos htc0 _).ne'
    by_cases hj : sp j = 0
    · have hsj : N.profiles.statePower j = 0 := hj
      simp only [hXdef, ScalarProfiles.value, Xs, hYdef, hj, ↓reduceIte, add_zero, hsj,
        Rat.cast_zero]
      field_simp
      simp only [Real.rpow_eq_pow, ea, Real.rpow_zero, mul_one]
      ring
    · simp only [hXdef, ScalarProfiles.value, Xs, hYdef, hj, ↓reduceIte, zero_add]
      field_simp
      simp only [Real.rpow_eq_pow, ea, sp]
      ring
  obtain ⟨hXε, hroomX, herr⟩ := N.bounds x hxP
  have hF1 : |N.factor.value p X 0 - 1| < ε :=
    lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) herr
  have htη : |t| ≤ θ * η := by rw [abs_of_pos ht0]; exact htθ.le
  have hθη8 : θ * η ≤ 1 / 8 := hθη.trans hθ8
  have hpinK : ∀ j, pinConst (ea j) (es j) ≤ Kp := fun j => by
    have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => pinConst_nonneg (ea i) (es i))
      (Finset.mem_univ j)
    linarith
  have h2K : ∀ j, (2 : ℝ) ^ |ea j| ≤ S2 := fun j => by
    have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) =>
      (by positivity : (0 : ℝ) ≤ 2 ^ |ea i|)) (Finset.mem_univ j)
    linarith
  have hBR : 0 < (8 + 32 * B) / R := by positivity
  have hK1 : (8 + 32 * B) / R ≤ K := by
    have : 0 ≤ S2 / θf := by positivity
    linarith
  have hKS : S2 / θf ≤ K := by linarith
  set δ := Kp * (θ * η) + η / K with hδ
  have hηK : η / K ≤ R / (8 + 32 * B) := by
    apply div_le_of_le_K (by positivity) hη.le hη1
    rw [one_div_div]; exact hK1
  have hδR : δ ≤ R / 4 := by
    have h1 : Kp * (θ * η) ≤ R / 8 := mul_mul_le_of_le_div hKp0 hθ0.le hη1 hη.le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : R / (8 + 32 * B) ≤ R / 8 :=
      div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith)
    linarith
  have hδB : 4 * B / R * δ ≤ 1 / 4 := by
    have h1 : Kp * (θ * η) ≤ R / (32 * B) := mul_mul_le_of_le_div hKp0 hθ0.le hη1 hη.le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h3 : 4 * B / R * (R / (32 * B)) = 1 / 8 := by field_simp; ring
    have h4 : 4 * B / R * (R / (8 + 32 * B)) ≤ 1 / 8 := by
      rw [show 4 * B / R * (R / (8 + 32 * B)) = 4 * B / (8 + 32 * B) by field_simp]
      rw [div_le_iff₀ (by positivity)]; linarith
    have h5 : 4 * B / R * (Kp * (θ * η)) ≤ 1 / 8 := by
      rw [← h3]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h6 : 4 * B / R * (η / K) ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left hηK (by positivity)).trans h4
    rw [hδ, mul_add]; linarith
  have hYX : ∀ j, sp j ≠ 0 → Y j * (1 + t) ^ (ea j) = X j := fun j hj => by
    have := hXj j
    simp only [Xs, hj, ↓reduceIte, zero_add, add_zero, Real.one_rpow, mul_one] at this
    exact this.symm
  have hclose : ‖Xs p - X‖ ≤ δ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    by_cases hj : sp j = 0
    · have hYj : Y j = 0 := by simp [hYdef, hj]
      have hX := hXj j
      rw [hYj, add_zero, add_zero, Real.one_rpow, mul_one] at hX
      have hb : |Xs p j * (1 + t) ^ (ea j) * (1 + 0) ^ (es j)| ≤ 1 := by
        rw [add_zero, Real.one_rpow, mul_one, ← hX]; linarith [hXε j]
      have h := pinned_sub_le (ea j) (es j) (w := 0) ⟨by linarith, by linarith⟩
        ⟨by norm_num, by norm_num⟩ htη (by rw [abs_zero]; positivity) hb
      rw [add_zero, Real.one_rpow, mul_one, ← hX, abs_sub_comm] at h
      have : 0 ≤ η / K := by positivity
      calc |Xs p j - X j| ≤ pinConst (ea j) (es j) * (θ * η) := h
        _ ≤ Kp * (θ * η) := mul_le_mul_of_nonneg_right (hpinK j) (by positivity)
        _ ≤ δ := by rw [hδ]; linarith
    · have hXs0 : Xs p j = 0 := by simp [Xs, hj]
      rw [hXs0, zero_sub, abs_neg]
      have := hfree j hj
      have : 0 ≤ Kp * (θ * η) := by positivity
      show |annulusGen N x j| ≤ δ
      rw [hδ]; linarith [hfree j hj]
  obtain ⟨hbaseD, hbaseF⟩ := pinned_base_close N hxP (Xs p) hclose hδR
  have hmArg : mRealArg ea es (Fin.append (o' p) (mkGen t 0 0 0 Y)) = N.factor.arguments p X 0 := by
    rw [show o' p = mkOrd (N.factor.ordinary p) (Xs p) 0 1 from rfl, mRealArg_mk]
    show _ = Fin.append (Fin.append (N.factor.ordinary p) X) (fun _ : Fin 1 => (0 : ℝ))
    congr 2
    funext j
    rw [hXj j]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show o' p = mkOrd (N.factor.ordinary p) (Xs p) 0 1 from rfl, oBase_mkOrd]; exact hbaseD
  · show |oAo (mkOrd (N.factor.ordinary p) (Xs p) (0 : ℝ) 1)| ≤ 1
    rw [oAo_mkOrd]; norm_num
  · show |oGo (mkOrd (N.factor.ordinary p) (Xs p) (0 : ℝ) 1)| ≤ 1
    rw [oGo_mkOrd]; norm_num
  · show 1 / 2 ≤ |oAo (mkOrd (N.factor.ordinary p) (Xs p) (0 : ℝ) 1) +
      oGo (mkOrd (N.factor.ordinary p) (Xs p) (0 : ℝ) 1) * F0.realValue (oBase (o' p))|
    rw [oAo_mkOrd, oGo_mkOrd, zero_add, one_mul,
      show o' p = mkOrd (N.factor.ordinary p) (Xs p) 0 1 from rfl, oBase_mkOrd]
    have hA : 1 - |N.factor.value p X 0| ≤ |N.factor.value p X 0 - 1| := by
      have := abs_sub_abs_le_abs_sub 1 (N.factor.value p X 0)
      rw [abs_one, abs_sub_comm] at this; exact this
    set Fb := F0.realValue (Fin.append (Fin.append (N.factor.ordinary p) (Xs p))
      (fun _ : Fin 1 => (0 : ℝ)))
    have hBb : |N.factor.value p X 0| - |Fb| ≤ |Fb - N.factor.value p X 0| := by
      have := abs_sub_abs_le_abs_sub (N.factor.value p X 0) Fb
      rwa [abs_sub_comm] at this
    have : |Fb - N.factor.value p X 0| ≤ 1 / 4 := hbaseF.trans hδB
    linarith
  · rw [hcoord]; exact hz0
  · show N.amplitude p * |τc p| ^ ((N.clockPower : ℝ) - 1) ≠ 0
    exact mul_ne_zero (N.amplitude_nonzero x hxP) (Real.rpow_pos_of_pos htc0 _).ne'
  · rw [hgen]
    have hpos : 0 < θf * η := by positivity
    refine (pi_norm_lt_iff hpos).2 fun j => ?_
    have htf : θ * η ≤ θf * η := mul_le_mul_of_nonneg_right (min_le_left _ _) hη.le
    induction j using Fin.addCases with
    | left i =>
      fin_cases i
      · simp only [mkGen, Fin.append_left]; simp [abs_of_pos ht0]; linarith
      · simp [mkGen, Fin.append_left, hpos]
      · simp [mkGen, Fin.append_left, hpos]
      · simp [mkGen, Fin.append_left, hpos]
    | right j =>
      simp only [mkGen, Fin.append_right, Real.norm_eq_abs]
      by_cases hj : sp j = 0
      · have hYj : Y j = 0 := by simp [hYdef, hj]
        rw [hYj, abs_zero]; exact hpos
      · have hP1 := one_add_rpow_ge_half_pow (ea j) (u := t) ⟨by linarith, by linarith⟩
        have hP : 0 < (1 + t) ^ (ea j) := Real.rpow_pos_of_pos (by linarith) _
        have h2a : 0 < (2 : ℝ) ^ |ea j| := by positivity
        have hha : (1 / 2 : ℝ) ^ |ea j| = ((2 : ℝ) ^ |ea j|)⁻¹ := by
          rw [one_div, Real.inv_rpow (by norm_num)]
        rw [hha] at hP1
        have hXj' : |Y j| * (1 + t) ^ (ea j) = |X j| := by
          rw [← hYX j hj, abs_mul, abs_of_pos hP]
        have hXf : |X j| < η / K := hfree j hj
        have hY : |Y j| ≤ |X j| * (2 : ℝ) ^ |ea j| := by
          have h1 : |Y j| * ((2 : ℝ) ^ |ea j|)⁻¹ ≤ |X j| := by
            rw [← hXj']; exact mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)
          rw [← div_eq_mul_inv, div_le_iff₀ h2a] at h1; exact h1
        have hS : (2 : ℝ) ^ |ea j| * (η / K) ≤ θf * η := by
          have hK' : S2 / θf ≤ K := hKS
          rw [div_le_iff₀ hθf] at hK'
          rw [mul_div_assoc', div_le_iff₀ hK0]
          have : (2 : ℝ) ^ |ea j| * η ≤ S2 * η := mul_le_mul_of_nonneg_right (h2K j) hη.le
          nlinarith
        calc |Y j| ≤ |X j| * (2 : ℝ) ^ |ea j| := hY
          _ < η / K * (2 : ℝ) ^ |ea j| := mul_lt_mul_of_pos_right hXf h2a
          _ = (2 : ℝ) ^ |ea j| * (η / K) := by ring
          _ ≤ θf * η := hS
  · rw [hgen, hmArg]
    exact N.factor.larger_room (mem_ball.mpr (lt_trans hroomX (by linarith)))
  · have hid : P.scalar p (τ, z) = N.amplitude p * Real.rpow τ (N.clockPower : ℝ) *
        z ^ N.statePower * N.factor.value p X 0 := N.identity x hxP
    have hPc : P.coordinate x = (τ, z) := rfl
    rw [hscal0, hPc, hid, hgen, hcoord]
    rw [show o' p = mkOrd (N.factor.ordinary p) (Xs p) 0 1 from rfl]
    unfold masterReal
    simp only [mT_mk, mW_mk, mAo_mk, mAg_mk, mGo_mk, mGg_mk]
    rw [show o' p = mkOrd (N.factor.ordinary p) (Xs p) 0 1 from rfl] at hmArg
    rw [hmArg]
    have he0 : e 0 = (N.clockPower : ℝ) - 1 := rfl
    have he1 : e 1 = 0 := rfl
    have he2 : e 2 = 0 := rfl
    have he3 : e 3 = 0 := rfl
    rw [he0, he1, he2, he3]
    simp only [Real.rpow_zero]
    rw [h1t, Real.div_rpow hτ0.le htc0.le]
    show (τ - tc) / τ * (N.amplitude p * Real.rpow τ (N.clockPower : ℝ) * z ^ N.statePower *
        N.factor.value p X 0) =
      N.amplitude p * tc ^ ((N.clockPower : ℝ) - 1) *
        Real.rpow (τ - tc) ((1 : ℚ) : ℝ) * z ^ N.statePower *
        (τ ^ ((N.clockPower : ℝ) - 1) / tc ^ ((N.clockPower : ℝ) - 1) * 1 *
          (0 + 0 + (1 + 0) * 1 * 1 * N.factor.value p X 0))
    have htaul : Real.rpow τ (N.clockPower : ℝ) = τ ^ ((N.clockPower : ℝ) - 1) * τ := by
      rw [Real.rpow_sub_one hτ0.ne', Real.rpow_eq_pow]; field_simp
    have htcl : tc ^ ((N.clockPower : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos htc0 _).ne'
    have h1r : Real.rpow (τ - tc) ((1 : ℚ) : ℝ) = τ - tc := by
      rw [Rat.cast_one]; exact Real.rpow_one _
    rw [htaul, h1r]
    field_simp
    ring

#print axioms annulus_timeBin_framed

end Hilbert16.TerminalModels
