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
import Hilbert16.TerminalModels.AnnulusCharts
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusFieldFamily
import Hilbert16.TerminalModels.AnnulusFramed
import Hilbert16.TerminalModels.AnnulusMasterFamily
import Hilbert16.TerminalModels.AnnulusMasterField
import Hilbert16.TerminalModels.AnnulusSmallError
import Hilbert16.TerminalModels.Pending.HolomorphicLipschitz
import Hilbert16.TerminalModels.RpowLipschitz
/-! # One bin of a bounded cell

On a bin where the clock and the state lie within a small relative distance
above definable parameter-only values, the chart of the relative clock and
the relative state carries an annulus whose generators are the two relative
coordinates, with clock power one and state power zero. Its raw factor is
the original factor at the generators pinned at the bin corner, times the
Euler powers of the relative coordinates.
Source: 09-subdivision.tex:130–146,233–254.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

/-! ### Pinned generators -/

/-- The pinning constant of a generator with exponents `a`, `s`. -/
def pinConst (a s : ℝ) : ℝ :=
  (2 : ℝ) ^ |a| * (2 : ℝ) ^ |s| * (|a| * (2 : ℝ) ^ |a - 1| * (2 : ℝ) ^ |s| + |s| * (2 : ℝ) ^ |s - 1|)

theorem pinConst_nonneg (a s : ℝ) : 0 ≤ pinConst a s := by unfold pinConst; positivity

/-- A generator pinned at a bin corner is close to its actual value. -/
theorem pinned_sub_le (a s : ℝ) {t w X0 δ : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (hw : w ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (htδ : |t| ≤ δ) (hwδ : |w| ≤ δ)
    (hX : |X0 * (1 + t) ^ a * (1 + w) ^ s| ≤ 1) :
    |X0 * (1 + t) ^ a * (1 + w) ^ s - X0| ≤ pinConst a s * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg t).trans htδ
  have hP1l := one_add_rpow_ge_half_pow a ht
  have hP1u := one_add_rpow_le_two_pow a ht
  have hP2l := one_add_rpow_ge_half_pow s hw
  have hP2u := one_add_rpow_le_two_pow s hw
  set P1 := (1 + t) ^ a
  set P2 := (1 + w) ^ s
  have h2a : 0 < (2 : ℝ) ^ |a| := by positivity
  have h2s : 0 < (2 : ℝ) ^ |s| := by positivity
  have hha : (1 / 2 : ℝ) ^ |a| = ((2 : ℝ) ^ |a|)⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num)]
  have hhs : (1 / 2 : ℝ) ^ |s| = ((2 : ℝ) ^ |s|)⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num)]
  rw [hha] at hP1l
  rw [hhs] at hP2l
  have hP1 : 0 < P1 := lt_of_lt_of_le (inv_pos.mpr h2a) hP1l
  have hP2 : 0 < P2 := lt_of_lt_of_le (inv_pos.mpr h2s) hP2l
  -- size of the pinned value
  have hX0 : |X0| ≤ (2 : ℝ) ^ |a| * (2 : ℝ) ^ |s| := by
    have h1 : |X0| * (P1 * P2) ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hP1, abs_of_pos hP2] at hX; linarith
    have h2 : ((2 : ℝ) ^ |a|)⁻¹ * ((2 : ℝ) ^ |s|)⁻¹ ≤ P1 * P2 :=
      mul_le_mul hP1l hP2l (by positivity) hP1.le
    have h3 : |X0| * (((2 : ℝ) ^ |a|)⁻¹ * ((2 : ℝ) ^ |s|)⁻¹) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans h1
    rw [← mul_inv, ← div_eq_mul_inv, div_le_one (by positivity)] at h3
    exact h3
  -- the relative change of the monomial
  have hz : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hL1 := one_add_rpow_lipschitz a ht hz
  have hL2 := one_add_rpow_lipschitz s hw hz
  simp only [add_zero, Real.one_rpow, sub_zero] at hL1 hL2
  have hrel : |P1 * P2 - 1| ≤
      (|a| * (2 : ℝ) ^ |a - 1| * (2 : ℝ) ^ |s| + |s| * (2 : ℝ) ^ |s - 1|) * δ := by
    have he : P1 * P2 - 1 = (P1 - 1) * P2 + (P2 - 1) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hP2]
    have hA : |P1 - 1| * P2 ≤ |a| * (2 : ℝ) ^ |a - 1| * δ * (2 : ℝ) ^ |s| :=
      mul_le_mul (hL1.trans (mul_le_mul_of_nonneg_left htδ (by positivity))) hP2u hP2.le
        (by positivity)
    have hB : |P2 - 1| ≤ |s| * (2 : ℝ) ^ |s - 1| * δ :=
      hL2.trans (mul_le_mul_of_nonneg_left hwδ (by positivity))
    nlinarith
  have he : X0 * P1 * P2 - X0 = X0 * (P1 * P2 - 1) := by ring
  rw [he, abs_mul]
  calc |X0| * |P1 * P2 - 1| ≤ ((2 : ℝ) ^ |a| * (2 : ℝ) ^ |s|) *
        ((|a| * (2 : ℝ) ^ |a - 1| * (2 : ℝ) ^ |s| + |s| * (2 : ℝ) ^ |s - 1|) * δ) :=
        mul_le_mul hX0 hrel (abs_nonneg _) (by positivity)
    _ = pinConst a s * δ := by unfold pinConst; ring

#print axioms pinned_sub_le

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem mkOrd_definable {k r : ℕ} {o : Space a → Space k} {Xp : Space a → Space r}
    (ho : ∀ i, GloballySubanalyticOn univ (fun p => o p i))
    (hX : ∀ j, GloballySubanalyticOn univ (fun p => Xp p j)) (a0 g0 : ℝ) :
    ∀ i, GloballySubanalyticOn univ (fun p => (mkOrd (o p) (Xp p) a0 g0 : Space (k + r + 2)) i) := by
  intro i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => simpa [mkOrd, Fin.append_left] using ho i
    | right j => simpa [mkOrd, Fin.append_left, Fin.append_right] using hX j
  | right i =>
    fin_cases i
    · simpa [mkOrd, Fin.append_right] using
        GloballySubanalyticOn.const (globallySubanalytic_univ a) a0
    · simpa [mkOrd, Fin.append_right] using
        GloballySubanalyticOn.const (globallySubanalytic_univ a) g0

/-! ### The cell generator layout -/

def cellCp (r : ℕ) : Fin (4 + r) → ℚ := Fin.append ![1, 0, 1, 1] (fun _ => 1)
def cellSp (r : ℕ) : Fin (4 + r) → ℚ := Fin.append ![0, 1, 0, 0] (fun _ => 0)

theorem cellHnc (r : ℕ) : ∀ j, cellCp r j ≠ 0 ∨ cellSp r j ≠ 0 := by
  intro j
  induction j using Fin.addCases with
  | left i => fin_cases i <;> simp [cellCp, cellSp, Fin.append_left]
  | right j => simp [cellCp, Fin.append_right]

def cellCoef (r : ℕ) (τc zc : Space a → ℝ) : Fin (4 + r) → Space a → ℝ :=
  Fin.append ![fun p => (|τc p|)⁻¹, fun p => (|zc p|)⁻¹, fun _ => 0, fun _ => 0] (fun _ _ => 0)

theorem cellGen_value (r : ℕ) (τc zc : Space a → ℝ) (p : Space a) (t z : ℝ) :
    (genProfiles (cellCoef r τc zc) (cellCp r) (cellSp r) (cellHnc r)).value p t z =
      mkGen (t / |τc p|) (z / |zc p|) 0 0 0 := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    fin_cases i <;>
      simp [genProfiles, ScalarProfiles.value, cellCoef, cellCp, cellSp, mkGen, Fin.append_left,
        Real.rpow_one, Real.rpow_zero, div_eq_inv_mul]
  | right j =>
    simp [genProfiles, ScalarProfiles.value, cellCoef, mkGen, Fin.append_right]

theorem mRealArg_mk {k r : ℕ} (ea es : Fin r → ℝ) (o : Space k) (Xp : Space r) (a0 g0 t w a1 g1 : ℝ)
    (Y : Space r) :
    mRealArg ea es (Fin.append (mkOrd o Xp a0 g0) (mkGen t w a1 g1 Y)) =
      Fin.append (Fin.append o (fun j => (Xp j + Y j) * (1 + t) ^ (ea j) * (1 + w) ^ (es j)))
        (fun _ : Fin 1 => (0 : ℝ)) := by
  simp only [mRealArg, mO_mk, mXp_mk, mY_mk, mT_mk, mW_mk]

theorem oBase_mkOrd {k r : ℕ} (o : Space k) (Xp : Space r) (a0 g0 : ℝ) :
    oBase (mkOrd o Xp a0 g0) = Fin.append (Fin.append o Xp) (fun _ : Fin 1 => (0 : ℝ)) := by
  simp only [oBase, oO_mkOrd, oXp_mkOrd]

theorem bin_width_le {K θ η R : ℝ} (hK : 0 < K) (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (h : θ ≤ R / (4 * K)) : K * (θ * η) ≤ R / 4 := by
  have h1 : θ * η ≤ θ := mul_le_of_le_one_right hθ hη1
  have h2 : K * θ ≤ K * (R / (4 * K)) := mul_le_mul_of_nonneg_left h hK.le
  have h3 : K * (R / (4 * K)) = R / 4 := by field_simp
  calc K * (θ * η) ≤ K * θ := mul_le_mul_of_nonneg_left h1 hK.le
    _ ≤ R / 4 := h2.trans h3.le

theorem bin_lip_le {K θ η R B : ℝ} (hK : 0 < K) (hR : 0 < R) (hB : 0 < B) (hθ : 0 ≤ θ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (h : θ ≤ R / (16 * B * K)) :
    4 * B / R * (K * (θ * η)) ≤ 1 / 4 := by
  have h1 : θ * η ≤ θ := mul_le_of_le_one_right hθ hη1
  have h2 : K * (θ * η) ≤ K * (R / (16 * B * K)) :=
    mul_le_mul_of_nonneg_left (h1.trans h) hK.le
  have h3 : 4 * B / R * (K * (R / (16 * B * K))) = 1 / 4 := by field_simp; ring
  calc 4 * B / R * (K * (θ * η)) ≤ 4 * B / R * (K * (R / (16 * B * K))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 1 / 4 := h3

/-- Ordinary generator values within `δ ≤ R/4` of the actual generators keep the
factor arguments in the room, and the factor moves by at most `4B/R · δ`. -/
theorem pinned_base_close {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) (Xp : Space N.profiles.count) {δ : ℝ}
    (hδ : ‖Xp - N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1
      (P.coordinate x).2‖ ≤ δ) (hδR : δ ≤ N.factor.radius / 4) :
    dist (complexify (Fin.append (Fin.append (N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) Xp)
      (fun _ : Fin 1 => (0 : ℝ)))) N.factor.center ≤ 3 / 2 * N.factor.radius ∧
    |N.factor.field.realValue (Fin.append (Fin.append
        (N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) Xp) (fun _ : Fin 1 => (0 : ℝ))) -
      N.factor.value (fun i => x (Fin.castAdd 2 i)) (N.profiles.value (fun i => x (Fin.castAdd 2 i))
        (P.coordinate x).1 (P.coordinate x).2) 0| ≤
      4 * N.factor.field.bound / N.factor.radius * δ := by
  set p : Space a := fun i => x (Fin.castAdd 2 i)
  set X := N.profiles.value p (P.coordinate x).1 (P.coordinate x).2
  set F0 := N.factor.field
  set R := N.factor.radius
  set C := N.factor.center
  have hR : 0 < R := N.factor.radius_positive
  have hB : 0 < F0.bound := F0.bound_positive
  obtain ⟨-, hroomX, -⟩ := N.bounds x hx
  set u := profileArgs (complexify (N.factor.ordinary p)) (complexify X)
  set v := profileArgs (complexify (N.factor.ordinary p)) (complexify Xp)
  have hu : complexify (N.factor.arguments p X 0) = u := complexify_profileArgs _ _
  have hv : complexify (Fin.append (Fin.append (N.factor.ordinary p) Xp)
      (fun _ : Fin 1 => (0 : ℝ))) = v := complexify_profileArgs _ _
  have huC : dist u C < R := by rw [← hu]; exact hroomX
  have hvu : ‖v - u‖ ≤ δ := by
    rw [norm_profileArgs_sub]
    have e : complexify Xp - complexify X = complexify (Xp - X) := by
      funext j; simp [complexify]
    rw [e, norm_complexify_AnnulusSmallError]; exact hδ
  have hdomU : ball u R ⊆ F0.domain := by
    refine subset_trans ?_ N.factor.larger_room
    intro y hy
    rw [mem_ball] at hy ⊢
    calc dist y C ≤ dist y u + dist u C := dist_triangle _ _ _
      _ < R + R := add_lt_add hy huC
      _ = 2 * R := by ring
  have hLip : ‖F0.value v - F0.value u‖ ≤ 4 * F0.bound / R * ‖v - u‖ :=
    norm_sub_le_of_bounded_holomorphic hR (F0.analytic.mono hdomU).differentiableOn
      (fun y hy => F0.bounded y (hdomU hy)) (mem_ball_self (by linarith))
      (by linarith)
  refine ⟨?_, ?_⟩
  · rw [hv]
    calc dist v C ≤ dist v u + dist u C := dist_triangle _ _ _
      _ ≤ R / 4 + R := add_le_add (by rw [dist_eq_norm]; exact hvu.trans hδR) huC.le
      _ ≤ 3 / 2 * R := by linarith
  · have e1 : F0.realValue (Fin.append (Fin.append (N.factor.ordinary p) Xp)
        (fun _ : Fin 1 => (0 : ℝ))) = (F0.value v).re := by
      show (F0.value (complexify _)).re = _; rw [hv]
    have e2 : N.factor.value p X 0 = (F0.value u).re := by
      show (F0.value (complexify _)).re = _; rw [hu]
    rw [e1, e2, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (hLip.trans ?_)
    exact mul_le_mul_of_nonneg_left hvu (by positivity)

set_option maxHeartbeats 1600000 in
/-- One bin of a bounded cell: in the chart of the relative clock and the
relative state, a bin of small relative width is an annulus at the later
tolerance, in one frame fixed before the tolerance and the bin.
Source: 09-subdivision.tex:130–146,233–254. -/
theorem annulus_cellBin_framed {P : ScalarIdentityPiece A} {ε : ℝ} (hε4 : ε ≤ 1 / 4)
    (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas) :
    ∃ (F : TerminalAnalyticFrame) (θ : ℝ), 0 < θ ∧ θ ≤ 1 / 8 ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ (τc zc : Space a → ℝ), GloballySubanalyticOn univ τc → GloballySubanalyticOn univ zc →
      ∀ (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
        (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
        (hdef : GloballySubanalytic U),
        (∀ x ∈ U, 0 < τc (fun i => x (Fin.castAdd 2 i)) ∧ 0 < zc (fun i => x (Fin.castAdd 2 i)) ∧
          τc (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).1 ∧
          (P.coordinate x).1 < τc (fun i => x (Fin.castAdd 2 i)) * (1 + θ * η) ∧
          zc (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).2 ∧
          (P.coordinate x).2 < zc (fun i => x (Fin.castAdd 2 i)) * (1 + θ * η)) →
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
  let e : Fin 4 → ℝ := ![(N.clockPower : ℝ) - 1, (N.statePower : ℝ), 0, 0]
  let ea : Fin r → ℝ := fun j => (N.profiles.clockPower j : ℝ)
  let es : Fin r → ℝ := fun j => (N.profiles.statePower j : ℝ)
  obtain ⟨F, θf, hθf, hθf4, hfam⟩ := master_family_framed (A := A) F0 C hR N.factor.larger_room
    (c := 1 / 2) (by norm_num) e ea es (cellCp r) (cellSp r) (cellHnc r) 1 0
    (fun h => absurd h (by norm_num))
  set K := ∑ j, pinConst (ea j) (es j) + 1 with hK
  have hK0 : 0 < K := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => pinConst_nonneg (ea j) (es j)
    linarith
  set θ := min θf (min (1 / 8) (min (R / (4 * K)) (R / (16 * B * K)))) with hθ
  have hθ0 : 0 < θ := lt_min hθf (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hθ8 : θ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨F, θ, hθ0, hθ8, fun η hη hη1 τc zc hτc hzc U hU hopen hdef hbin Q' hQ' => ?_⟩
  have hτpos : ∀ x ∈ U, |τc (fun i => x (Fin.castAdd 2 i))| < (P.coordinate x).1 :=
    fun x hx => by rw [abs_of_pos (hbin x hx).1]; exact (hbin x hx).2.2.1
  let Q1 := relClockPiece P U hU hopen hdef (fun p => |τc p|) (globallySubanalyticOn_abs hτc) hτpos
  have hzpos : ∀ x ∈ U, |zc (fun i => x (Fin.castAdd 2 i))| < (Q1.coordinate x).2 :=
    fun x hx => by
      rw [relClockPiece_coordinate, abs_of_pos (hbin x hx).2.1]; exact (hbin x hx).2.2.2.2.1
  let Q2 := relStatePiece Q1 U subset_rfl hopen hdef (fun p => |zc p|)
    (globallySubanalyticOn_abs hzc) hzpos
  refine hasFramedSubdivision_of_region_eq (Q' := Q2) (by rw [hQ']; rfl) ?_
  let Xs : Space a → Space r := fun p j =>
    N.profiles.coefficient j p * |τc p| ^ (ea j) * |zc p| ^ (es j)
  let o' : Space a → Space (k + r + 2) := fun p => mkOrd (N.factor.ordinary p) (Xs p) 0 1
  let amp : Space a → ℝ := fun p =>
    N.amplitude p * |τc p| ^ ((N.clockPower : ℝ) - 1) * |zc p| ^ N.statePower
  have hXs : ∀ j, GloballySubanalyticOn univ (fun p => Xs p j) := by
    intro j
    have h1 := hN.2.1 j
    have h2 := globallySubanalyticOn_rpow_rat (globallySubanalyticOn_abs hτc)
      (fun p _ => abs_nonneg _) (N.profiles.clockPower j)
    have h3 := globallySubanalyticOn_rpow_rat (globallySubanalyticOn_abs hzc)
      (fun p _ => abs_nonneg _) (N.profiles.statePower j)
    exact globallySubanalyticOn_mul (globallySubanalyticOn_mul h1 h2) h3
  refine hfam η hη hη1 Q2 o' (cellCoef r τc zc) amp (mkOrd_definable hN.1 hXs 0 1)
    (globallySubanalyticOn_mul (bin_amp_definable hN.2.2 hτc N.clockPower)
      (globallySubanalyticOn_zpow (globallySubanalyticOn_abs hzc) N.statePower))
    (relStatePiece_hasLiteralChartAtlas Q1 U subset_rfl hopen hdef (fun p => |zc p|)
      (globallySubanalyticOn_abs hzc) hzpos
      (relClockPiece_hasLiteralChartAtlas P U hU hopen hdef (fun p => |τc p|)
        (globallySubanalyticOn_abs hτc) hτpos hatlas))
    (fun x hx => ?_)
  have hxU : x ∈ U := hx
  have hxP : x ∈ P.region := hU hxU
  have hcoord0 : Q2.coordinate x = ((P.coordinate x).1 - |τc (fun i => x (Fin.castAdd 2 i))|,
      (P.coordinate x).2 - |zc (fun i => x (Fin.castAdd 2 i))|) := by
    have e1 := relStatePiece_coordinate Q1 U subset_rfl hopen hdef (fun p => |zc p|)
      (globallySubanalyticOn_abs hzc) hzpos x
    have e2 := relClockPiece_coordinate P U hU hopen hdef (fun p => |τc p|)
      (globallySubanalyticOn_abs hτc) hτpos x
    rw [e2] at e1; exact e1
  have hscal0 : Q2.scalar (fun i => x (Fin.castAdd 2 i)) (Q2.coordinate x) =
      ((P.coordinate x).1 - |τc (fun i => x (Fin.castAdd 2 i))|) / (P.coordinate x).1 *
        P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) := by
    have e1 := relStatePiece_scalar Q1 U subset_rfl hopen hdef (fun p => |zc p|)
      (globallySubanalyticOn_abs hzc) hzpos x
    have e2 := relClockPiece_scalar P U hU hopen hdef (fun p => |τc p|)
      (globallySubanalyticOn_abs hτc) hτpos x
    rw [e2] at e1; exact e1
  obtain ⟨hτc0, hzc0, h1, h2, h3, h4⟩ := hbin x hxU
  set p : Space a := fun i => x (Fin.castAdd 2 i) with hp
  set τ := (P.coordinate x).1 with hτ
  set z := (P.coordinate x).2 with hz
  have hτ0 : 0 < τ := P.positive_clock x hxP
  have hz0 : 0 < z := N.positive_state x hxP
  set tc := |τc p| with htcdef
  set zc' := |zc p| with hzcdef
  have htc : tc = τc p := abs_of_pos hτc0
  have hzc' : zc' = zc p := abs_of_pos hzc0
  have htc0 : 0 < tc := by rw [htc]; exact hτc0
  have hzc0' : 0 < zc' := by rw [hzc']; exact hzc0
  have hcoord : Q2.coordinate x = (τ - tc, z - zc') := hcoord0
  set t := (τ - tc) / tc with htdef
  set w := (z - zc') / zc' with hwdef
  have hgen : (genProfiles (cellCoef r τc zc) (cellCp r) (cellSp r) (cellHnc r)).value p
      (Q2.coordinate x).1 (Q2.coordinate x).2 = mkGen t w 0 0 0 := by
    rw [hcoord]; exact cellGen_value r τc zc p _ _
  have hθη : θ * η ≤ θ := mul_le_of_le_one_right hθ0.le hη1
  have ht0 : 0 < t := div_pos (by rw [htc]; linarith) htc0
  have htθ : t < θ * η := by
    rw [htdef, div_lt_iff₀ htc0]; rw [htc] at *; nlinarith
  have hw0 : 0 < w := div_pos (by rw [hzc']; linarith) hzc0'
  have hwθ : w < θ * η := by
    rw [hwdef, div_lt_iff₀ hzc0']; rw [hzc'] at *; nlinarith
  have h1t : 1 + t = τ / tc := by rw [htdef]; field_simp; ring
  have h1w : 1 + w = z / zc' := by rw [hwdef]; field_simp; ring
  set X := N.profiles.value p τ z with hXdef
  have hXj : ∀ j, X j = Xs p j * (1 + t) ^ (ea j) * (1 + w) ^ (es j) := by
    intro j
    rw [h1t, h1w, Real.div_rpow hτ0.le htc0.le, Real.div_rpow hz0.le hzc0'.le]
    have ha : tc ^ (ea j) ≠ 0 := (Real.rpow_pos_of_pos htc0 _).ne'
    have hs : zc' ^ (es j) ≠ 0 := (Real.rpow_pos_of_pos hzc0' _).ne'
    simp only [hXdef, ScalarProfiles.value, Xs]
    field_simp
    simp only [Real.rpow_eq_pow, ea, es]
    ring
  obtain ⟨hXε, hroomX, herr⟩ := N.bounds x hxP
  have hF1 : |N.factor.value p X 0 - 1| < ε :=
    lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) herr
  have htη : |t| ≤ θ * η := by rw [abs_of_pos ht0]; exact htθ.le
  have hwη : |w| ≤ θ * η := by rw [abs_of_pos hw0]; exact hwθ.le
  have hθη8 : θ * η ≤ 1 / 8 := hθη.trans hθ8
  have hpinK : ∀ j, pinConst (ea j) (es j) ≤ K := fun j => by
    have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => pinConst_nonneg (ea i) (es i))
      (Finset.mem_univ j)
    linarith
  have hpin : ∀ j, |X j - Xs p j| ≤ K * (θ * η) := by
    intro j
    have hb : |Xs p j * (1 + t) ^ (ea j) * (1 + w) ^ (es j)| ≤ 1 := by
      rw [← hXj j]; linarith [hXε j]
    have h := pinned_sub_le (ea j) (es j) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      htη hwη hb
    rw [← hXj j] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hpinK j) (by positivity))
  have hKθ : K * (θ * η) ≤ R / 4 := bin_width_le hK0 hθ0.le hη.le hη1
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hKθB : 4 * B / R * (K * (θ * η)) ≤ 1 / 4 := bin_lip_le hK0 hR hB hθ0.le hη.le hη1
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the pinned and the actual factor arguments
  set u : ComplexSpace (k + r + 1) := profileArgs (complexify (N.factor.ordinary p)) (complexify X)
  set v : ComplexSpace (k + r + 1) :=
    profileArgs (complexify (N.factor.ordinary p)) (complexify (Xs p))
  have hu : complexify (N.factor.arguments p X 0) = u := complexify_profileArgs _ _
  have hv : complexify (oBase (o' p)) = v := by
    rw [show o' p = mkOrd (N.factor.ordinary p) (Xs p) 0 1 from rfl, oBase_mkOrd]
    exact complexify_profileArgs _ _
  have huC : dist u C < R := by rw [← hu]; exact hroomX
  have hvu : ‖v - u‖ ≤ K * (θ * η) := by
    rw [norm_profileArgs_sub]
    have e : complexify (Xs p) - complexify X = complexify (Xs p - X) := by
      funext j; simp [complexify]
    rw [e, norm_complexify_AnnulusSmallError]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    exact hpin j
  have hdomU : ball u R ⊆ F0.domain := by
    refine subset_trans ?_ N.factor.larger_room
    intro y hy
    rw [mem_ball] at hy ⊢
    calc dist y C ≤ dist y u + dist u C := dist_triangle _ _ _
      _ < R + R := add_lt_add hy huC
      _ = 2 * R := by ring
  have hLip : ‖F0.value v - F0.value u‖ ≤ 4 * B / R * ‖v - u‖ :=
    norm_sub_le_of_bounded_holomorphic hR (F0.analytic.mono hdomU).differentiableOn
      (fun y hy => F0.bounded y (hdomU hy)) (mem_ball_self (by linarith))
      (by linarith)
  have hFstar : 1 / 2 ≤ |F0.realValue (oBase (o' p))| := by
    have e1 : F0.realValue (oBase (o' p)) = (F0.value v).re := by
      show (F0.value (complexify _)).re = _; rw [hv]
    have e2 : N.factor.value p X 0 = (F0.value u).re := by
      show (F0.value (complexify _)).re = _; rw [hu]
    have hd : |F0.realValue (oBase (o' p)) - N.factor.value p X 0| ≤ 1 / 4 := by
      rw [e1, e2, ← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans (hLip.trans ?_)
      exact (mul_le_mul_of_nonneg_left hvu (by positivity)).trans hKθB
    have hA : 1 - |N.factor.value p X 0| ≤ |N.factor.value p X 0 - 1| := by
      have := abs_sub_abs_le_abs_sub 1 (N.factor.value p X 0)
      rw [abs_one, abs_sub_comm] at this; exact this
    have hBb : |N.factor.value p X 0| - |F0.realValue (oBase (o' p))| ≤
        |F0.realValue (oBase (o' p)) - N.factor.value p X 0| := by
      have := abs_sub_abs_le_abs_sub (N.factor.value p X 0) (F0.realValue (oBase (o' p)))
      rwa [abs_sub_comm] at this
    linarith
  have hmArg : mRealArg ea es (Fin.append (o' p) (mkGen t w 0 0 0)) = N.factor.arguments p X 0 := by
    rw [show o' p = mkOrd (N.factor.ordinary p) (Xs p) 0 1 from rfl, mRealArg_mk]
    show _ = Fin.append (Fin.append (N.factor.ordinary p) X) (fun _ : Fin 1 => (0 : ℝ))
    congr 2
    funext j
    rw [hXj j]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv]
    calc dist v C ≤ dist v u + dist u C := dist_triangle _ _ _
      _ ≤ R / 4 + R := add_le_add (by rw [dist_eq_norm]; exact hvu.trans hKθ) huC.le
      _ ≤ 3 / 2 * R := by linarith
  · show |oAo (mkOrd (N.factor.ordinary p) (Xs p) (0 : ℝ) 1)| ≤ 1
    rw [oAo_mkOrd]; norm_num
  · show |oGo (mkOrd (N.factor.ordinary p) (Xs p) (0 : ℝ) 1)| ≤ 1
    rw [oGo_mkOrd]; norm_num
  · show 1 / 2 ≤ |oAo (mkOrd (N.factor.ordinary p) (Xs p) (0 : ℝ) 1) +
      oGo (mkOrd (N.factor.ordinary p) (Xs p) (0 : ℝ) 1) * F0.realValue (oBase (o' p))|
    rw [oAo_mkOrd, oGo_mkOrd, zero_add, one_mul]; exact hFstar
  · rw [hcoord]; show 0 < z - zc'; rw [hzc']; linarith
  · show N.amplitude p * |τc p| ^ ((N.clockPower : ℝ) - 1) * |zc p| ^ N.statePower ≠ 0
    refine mul_ne_zero (mul_ne_zero (N.amplitude_nonzero x hxP) ?_) ?_
    · exact (Real.rpow_pos_of_pos htc0 _).ne'
    · exact zpow_ne_zero _ hzc0'.ne'
  · rw [hgen]
    have hpos : 0 < θf * η := by positivity
    refine (pi_norm_lt_iff hpos).2 fun j => ?_
    have htf : θ * η ≤ θf * η := mul_le_mul_of_nonneg_right (min_le_left _ _) hη.le
    induction j using Fin.addCases with
    | left i =>
      fin_cases i
      · simp only [mkGen, Fin.append_left]; simp [abs_of_pos ht0]; linarith
      · simp only [mkGen, Fin.append_left]; simp [abs_of_pos hw0]; linarith
      · simp [mkGen, Fin.append_left, hpos]
      · simp [mkGen, Fin.append_left, hpos]
    | right j => simp [mkGen, Fin.append_right, hpos]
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
    have he1 : e 1 = ((N.statePower : ℤ) : ℝ) := rfl
    have he2 : e 2 = 0 := rfl
    have he3 : e 3 = 0 := rfl
    rw [he0, he1, he2, he3, Real.rpow_zero, Real.rpow_zero, Real.rpow_intCast, h1t, h1w,
      Real.div_rpow hτ0.le htc0.le, div_zpow]
    show (τ - tc) / τ * (N.amplitude p * Real.rpow τ (N.clockPower : ℝ) * z ^ N.statePower *
        N.factor.value p X 0) =
      N.amplitude p * tc ^ ((N.clockPower : ℝ) - 1) * zc' ^ N.statePower *
        Real.rpow (τ - tc) ((1 : ℚ) : ℝ) * (z - zc') ^ (0 : ℤ) *
        (τ ^ ((N.clockPower : ℝ) - 1) / tc ^ ((N.clockPower : ℝ) - 1) *
          (z ^ N.statePower / zc' ^ N.statePower) *
          (0 + 0 + (1 + 0) * 1 * 1 * N.factor.value p X 0))
    have htaul : Real.rpow τ (N.clockPower : ℝ) = τ ^ ((N.clockPower : ℝ) - 1) * τ := by
      rw [Real.rpow_sub_one hτ0.ne', Real.rpow_eq_pow]; field_simp
    have htcl : tc ^ ((N.clockPower : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos htc0 _).ne'
    have hzcm : zc' ^ N.statePower ≠ 0 := zpow_ne_zero _ hzc0'.ne'
    have h1r : Real.rpow (τ - tc) ((1 : ℚ) : ℝ) = τ - tc := by
      rw [Rat.cast_one]; exact Real.rpow_one _
    rw [htaul, h1r, zpow_zero]
    field_simp
    ring

#print axioms annulus_cellBin_framed

end Hilbert16.TerminalModels
