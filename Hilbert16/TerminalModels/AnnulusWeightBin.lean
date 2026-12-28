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
import Hilbert16.ScalarSubdivision.ResonantWeighting
import Hilbert16.TerminalModels.AnnulusCellBin
import Hilbert16.TerminalModels.AnnulusCharts
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusFieldFamily
import Hilbert16.TerminalModels.AnnulusFramed
import Hilbert16.TerminalModels.AnnulusMasterFamily
import Hilbert16.TerminalModels.AnnulusMasterField
import Hilbert16.TerminalModels.AnnulusStrips
import Hilbert16.TerminalModels.AnnulusTimeBin
import Hilbert16.TerminalModels.RpowLipschitz
/-! # One bin of a weighted strip

For a weight `q`, the weighted state `u = z τ^q` of an annulus has the Euler
rate `u (q + R)`, where `R = A τ^λ z^(m-1) F` is the state rate. On a bin
where `u` lies within a small relative distance above a definable value, the
chart of the relative weighted state carries the field
`u (q + R) = amp τ^λ' (u / u_c) (α + γ (u / u_c)^(m-1) F)` in each of the
slow, fast and non-resonant forms, with the generators parallel to the
weight pinned and the others small. Away from the zeros of the two-term
rate this is an annulus with state power zero.
Source: 09-subdivision.tex:233–254,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-! ### The weighted generator layout -/

/-- Weighted clock exponents `a - q s` of the generators. -/
def wExp {r : ℕ} (cp sp : Fin r → ℚ) (q : ℚ) : Fin r → ℚ := fun j => cp j - q * sp j

def wCp {r : ℕ} (ap : Fin r → ℚ) (cpα cpγ : ℚ) : Fin (4 + r) → ℚ :=
  Fin.append ![1, 0, cpα, cpγ] (fun j => if ap j = 0 then 1 else ap j)
def wSp {r : ℕ} : Fin (4 + r) → ℚ := Fin.append ![0, 1, 0, 0] (fun _ => 0)

theorem wHnc {r : ℕ} (ap : Fin r → ℚ) {cpα cpγ : ℚ} (hα : cpα ≠ 0) (hγ : cpγ ≠ 0) :
    ∀ j, wCp ap cpα cpγ j ≠ 0 ∨ (wSp : Fin (4 + r) → ℚ) j ≠ 0 := by
  intro j
  induction j using Fin.addCases with
  | left i => fin_cases i <;> simp [wCp, wSp, Fin.append_left, hα, hγ]
  | right j =>
    left
    by_cases h : ap j = 0
    · simp [wCp, Fin.append_right, h]
    · simp [wCp, Fin.append_right, h]

def wCoef {r : ℕ} (ap : Fin r → ℚ) (es : Fin r → ℝ) (b : Fin r → Space a → ℝ)
    (uc cα cγ : Space a → ℝ) : Fin (4 + r) → Space a → ℝ :=
  Fin.append ![fun _ => 0, fun p => (|uc p|)⁻¹, cα, cγ]
    (fun j p => if ap j = 0 then 0 else b j p * |uc p| ^ (es j))

theorem wGen_value {r : ℕ} (ap : Fin r → ℚ) {cpα cpγ : ℚ} (hα : cpα ≠ 0) (hγ : cpγ ≠ 0)
    (es : Fin r → ℝ) (b : Fin r → Space a → ℝ) (uc cα cγ : Space a → ℝ) (p : Space a)
    (t u : ℝ) :
    (genProfiles (wCoef ap es b uc cα cγ) (wCp ap cpα cpγ) wSp (wHnc ap hα hγ)).value p t u =
      mkGen 0 (u / |uc p|) (cα p * Real.rpow t (cpα : ℝ)) (cγ p * Real.rpow t (cpγ : ℝ))
        (fun j => if ap j = 0 then 0 else b j p * |uc p| ^ (es j) * Real.rpow t (ap j : ℝ)) := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    fin_cases i <;>
      simp [genProfiles, ScalarProfiles.value, wCoef, wCp, wSp, mkGen, Fin.append_left,
        Real.rpow_one, Real.rpow_zero, div_eq_inv_mul]
  | right j =>
    by_cases h : ap j = 0
    · simp [genProfiles, ScalarProfiles.value, wCoef, mkGen, Fin.append_right, h]
    · simp [genProfiles, ScalarProfiles.value, wCoef, wCp, wSp, mkGen, Fin.append_right,
        h, Real.rpow_zero]

/-! ### The weighted chart -/

theorem weighted_coordinate_eq (P : ScalarIdentityPiece A) (q : ℚ) {x : Space (a + 2)}
    (hx : x ∈ P.region) :
    (weightedScalarPiece P (-q)).coordinate x =
      ((P.coordinate x).1, annulusWeightedState P q x) := by
  rw [weightedScalarPiece_coordinate]
  have hτ := P.positive_clock x hx
  congr 1
  rw [annulusWeightedState, Rat.cast_neg]
  have h : Real.rpow (P.coordinate x).1 (-(q : ℝ)) = (Real.rpow (P.coordinate x).1 (q : ℝ))⁻¹ :=
    Real.rpow_neg hτ.le _
  rw [h, div_inv_eq_mul]

theorem weighted_scalar_eq (P : ScalarIdentityPiece A) (q : ℚ) {x : Space (a + 2)}
    (hx : x ∈ P.region) :
    (weightedScalarPiece P (-q)).scalar (fun i => x (Fin.castAdd 2 i))
      ((weightedScalarPiece P (-q)).coordinate x) =
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) *
        Real.rpow (P.coordinate x).1 (q : ℝ) + (q : ℝ) * annulusWeightedState P q x := by
  have hτ := P.positive_clock x hx
  rw [weighted_coordinate_eq P q hx, weightedScalarPiece_scalar P (-q) _ hτ]
  have hτq : Real.rpow (P.coordinate x).1 ((-q : ℚ) : ℝ) =
      (Real.rpow (P.coordinate x).1 (q : ℝ))⁻¹ := by
    rw [Rat.cast_neg]; exact Real.rpow_neg hτ.le _
  have hpos : 0 < Real.rpow (P.coordinate x).1 (q : ℝ) := Real.rpow_pos_of_pos hτ _
  rw [hτq]
  have hz : (Real.rpow (P.coordinate x).1 (q : ℝ))⁻¹ * annulusWeightedState P q x =
      (P.coordinate x).2 := by
    rw [annulusWeightedState]; field_simp
  rw [hz, Rat.cast_neg]
  have : ((P.coordinate x).1, (P.coordinate x).2) = P.coordinate x := rfl
  rw [this, div_inv_eq_mul]
  ring

theorem scalar_eq_state_mul_rate {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) =
      (P.coordinate x).2 * annulusStateRate N x := by
  have hz := N.positive_state x hx
  have hid : P.scalar (fun i => x (Fin.castAdd 2 i)) ((P.coordinate x).1, (P.coordinate x).2) =
      _ := N.identity x hx
  have hc : ((P.coordinate x).1, (P.coordinate x).2) = P.coordinate x := rfl
  rw [hc] at hid
  rw [hid, annulusStateRate, zpow_sub_one₀ hz.ne']
  field_simp

/-- The weighted generators: `X_j = b_j |u_c|^s_j τ^(a_j - q s_j) (u/|u_c|)^s_j`. -/
theorem weighted_gen_eq (b : ℝ) {τ z uc : ℝ} (hτ : 0 < τ) (hz : 0 < z) (huc : 0 < uc)
    (q aj sj : ℚ) :
    b * Real.rpow τ (aj : ℝ) * Real.rpow z (sj : ℝ) =
      b * uc ^ (sj : ℝ) * Real.rpow τ ((aj - q * sj : ℚ) : ℝ) *
        ((z * Real.rpow τ (q : ℝ)) / uc) ^ (sj : ℝ) := by
  have hτq : 0 < Real.rpow τ (q : ℝ) := Real.rpow_pos_of_pos hτ _
  rw [Real.div_rpow (by positivity) huc.le, Real.mul_rpow hz.le hτq.le]
  have hu : uc ^ (sj : ℝ) ≠ 0 := (Real.rpow_pos_of_pos huc _).ne'
  have hsplit : Real.rpow τ ((aj - q * sj : ℚ) : ℝ) * (Real.rpow τ (q : ℝ)) ^ (sj : ℝ) =
      Real.rpow τ (aj : ℝ) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_mul hτ.le, ← Real.rpow_add hτ]
    congr 1
    push_cast; ring
  field_simp
  simp only [Real.rpow_eq_pow] at hsplit ⊢
  rw [← hsplit]
  ring

set_option maxHeartbeats 3200000 in
/-- One bin of a weighted strip, in a two-term form `amp τ^λ' (u/u_c) (α + γ (u/u_c)^(m-1) F)`
with a fixed margin: an annulus at the later tolerance, in one frame fixed
before the tolerance and the bin.
Source: 09-subdivision.tex:233–254,556–650. -/
theorem annulus_weightBin_framed {P : ScalarIdentityPiece A} {ε : ℝ} (hε4 : ε ≤ 1 / 4)
    (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas)
    (q lam' cpα cpγ : ℚ) (hα : cpα ≠ 0) (hγ : cpγ ≠ 0)
    {c' : ℝ} (hc' : 0 < c') :
    ∃ (F : TerminalAnalyticFrame) (θ K : ℝ), 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < K ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ (uc α₀ γ₀ cα cγ amp : Space a → ℝ), GloballySubanalyticOn univ uc →
        GloballySubanalyticOn univ α₀ → GloballySubanalyticOn univ γ₀ →
        GloballySubanalyticOn univ amp →
      ∀ (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
        (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
        (hdef : GloballySubanalytic U),
        (∀ x ∈ U, 0 < uc (fun i => x (Fin.castAdd 2 i)) ∧
          uc (fun i => x (Fin.castAdd 2 i)) < annulusWeightedState P q x ∧
          annulusWeightedState P q x < uc (fun i => x (Fin.castAdd 2 i)) * (1 + θ * η) ∧
          (∀ j, wExp N.profiles.clockPower N.profiles.statePower q j ≠ 0 →
            |annulusGen N x j| < η / K) ∧
          |α₀ (fun i => x (Fin.castAdd 2 i))| ≤ 1 ∧ |γ₀ (fun i => x (Fin.castAdd 2 i))| ≤ 1 ∧
          |cα (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (cpα : ℝ)| < η / K ∧
          |cγ (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (cpγ : ℝ)| < η / K ∧
          amp (fun i => x (Fin.castAdd 2 i)) ≠ 0 ∧
          c' ≤ |α₀ (fun i => x (Fin.castAdd 2 i)) +
              cα (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (cpα : ℝ) +
            (γ₀ (fun i => x (Fin.castAdd 2 i)) +
              cγ (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (cpγ : ℝ)) *
            (annulusWeightedState P q x / uc (fun i => x (Fin.castAdd 2 i))) ^
              ((N.statePower : ℝ) - 1) *
            N.factor.value (fun i => x (Fin.castAdd 2 i)) (annulusGen N x ·) 0| ∧
          annulusWeightedState P q x * (q + annulusStateRate N x) =
            amp (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (lam' : ℝ) *
              (annulusWeightedState P q x / uc (fun i => x (Fin.castAdd 2 i))) *
              (α₀ (fun i => x (Fin.castAdd 2 i)) +
                cα (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (cpα : ℝ) +
              (γ₀ (fun i => x (Fin.castAdd 2 i)) +
                cγ (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (cpγ : ℝ)) *
              (annulusWeightedState P q x / uc (fun i => x (Fin.castAdd 2 i))) ^
                ((N.statePower : ℝ) - 1) *
              N.factor.value (fun i => x (Fin.castAdd 2 i)) (annulusGen N x ·) 0)) →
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
  set m : ℤ := N.statePower
  let e : Fin 4 → ℝ := ![0, 1, 0, (m : ℝ) - 1]
  let ea : Fin r → ℝ := fun j => (N.profiles.clockPower j : ℝ)
  let es : Fin r → ℝ := fun j => (N.profiles.statePower j : ℝ)
  let ap : Fin r → ℚ := wExp N.profiles.clockPower N.profiles.statePower q
  obtain ⟨F, θf, hθf, hθf4, hfam⟩ := master_family_framed (A := A) F0 C hR N.factor.larger_room
    (c := c' / 2) (by positivity) e ea es (wCp ap cpα cpγ) wSp (wHnc ap hα hγ) lam' 0
    (fun h => absurd h (by norm_num))
  set Kp := ∑ j, pinConst (ea j) (es j) + 1 with hKp
  have hKp0 : 0 < Kp := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => pinConst_nonneg (ea j) (es j)
    linarith
  set S2 := ∑ j, (2 : ℝ) ^ |es j| + 1 with hS2
  have hS20 : 0 < S2 := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (by positivity : (0 : ℝ) ≤ 2 ^ |es j|)
    linarith
  set P2 := (2 : ℝ) ^ |(m : ℝ) - 1| with hP2
  set L := |(m : ℝ) - 1| * (2 : ℝ) ^ |(m : ℝ) - 1 - 1| with hL
  have hP20 : 0 < P2 := by positivity
  have hL0 : 0 ≤ L := by positivity
  set K := S2 / θf + (8 + 32 * B) / R + 4 * (1 + 2 * P2 + 4 * B / R) / c' + 1 / θf + 1 with hK
  have hK0 : 0 < K := by positivity
  set θ := min θf (min (1 / 8) (min (R / 8 / Kp) (min (R / (32 * B) / Kp)
    (c' / (4 * (2 * L + 4 * B / R * Kp + 1)))))) with hθ
  have hθ0 : 0 < θ := lt_min hθf (lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))
  have hθ8 : θ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨F, θ, K, hθ0, hθ8, hK0, fun η hη hη1 uc α₀ γ₀ cα cγ amp huc hα₀ hγ₀ hampd U hU hopen hdef
    hbin Q' hQ' => ?_⟩
  let Pw := weightedScalarPiece P (-q)
  have hUw : U ⊆ Pw.region := hU
  have hupos : ∀ x ∈ U, |uc (fun i => x (Fin.castAdd 2 i))| < (Pw.coordinate x).2 :=
    fun x hx => by
      rw [weighted_coordinate_eq P q (hU hx), abs_of_pos (hbin x hx).1]; exact (hbin x hx).2.1
  let Q2 := relStatePiece Pw U hUw hopen hdef (fun p => |uc p|) (globallySubanalyticOn_abs huc)
    hupos
  refine hasFramedSubdivision_of_region_eq (Q' := Q2) (by rw [hQ']; rfl) ?_
  let Xs : Space a → Space r := fun p j =>
    if ap j = 0 then N.profiles.coefficient j p * |uc p| ^ (es j) else 0
  let o' : Space a → Space (k + r + 2) := fun p => mkOrd (N.factor.ordinary p) (Xs p) (α₀ p) (γ₀ p)
  have hXs : ∀ j, GloballySubanalyticOn univ (fun p => Xs p j) := by
    intro j
    by_cases hj : ap j = 0
    · simp only [Xs, hj, ↓reduceIte]
      exact globallySubanalyticOn_mul (hN.2.1 j) (globallySubanalyticOn_rpow_rat
        (globallySubanalyticOn_abs huc) (fun p _ => abs_nonneg _) (N.profiles.statePower j))
    · simp only [Xs, hj, ↓reduceIte]
      exact GloballySubanalyticOn.const (globallySubanalytic_univ a) 0
  have ho' : ∀ i, GloballySubanalyticOn univ (fun p => o' p i) := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simpa [o', mkOrd, Fin.append_left] using hN.1 i
      | right j => simpa [o', mkOrd, Fin.append_left, Fin.append_right] using hXs j
    | right i =>
      fin_cases i
      · simpa [o', mkOrd, Fin.append_right] using hα₀
      · simpa [o', mkOrd, Fin.append_right] using hγ₀
  refine hfam η hη hη1 Q2 o' (wCoef ap es N.profiles.coefficient uc cα cγ) amp ho' hampd
    (relStatePiece_hasLiteralChartAtlas Pw U hUw hopen hdef (fun p => |uc p|)
      (globallySubanalyticOn_abs huc) hupos
      (hatlas.of_state_mul_scaling (show Pw.region ⊆ P.region from subset_rfl) (fun _ => 1) q
        (fun x hx => by
          rw [weighted_coordinate_eq P q hx]
          exact Prod.ext rfl (div_one _).symm)))
    (fun x hx => ?_)
  have hxU : x ∈ U := hx
  have hxP : x ∈ P.region := hU hxU
  have hcoord0 : Q2.coordinate x = ((P.coordinate x).1,
      annulusWeightedState P q x - |uc (fun i => x (Fin.castAdd 2 i))|) := by
    have e1 := relStatePiece_coordinate Pw U hUw hopen hdef (fun p => |uc p|)
      (globallySubanalyticOn_abs huc) hupos x
    rw [weighted_coordinate_eq P q hxP] at e1; exact e1
  have hscal0 : Q2.scalar (fun i => x (Fin.castAdd 2 i)) (Q2.coordinate x) =
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) *
        Real.rpow (P.coordinate x).1 (q : ℝ) + (q : ℝ) * annulusWeightedState P q x := by
    have e1 := relStatePiece_scalar Pw U hUw hopen hdef (fun p => |uc p|)
      (globallySubanalyticOn_abs huc) hupos x
    rw [weighted_scalar_eq P q hxP] at e1; exact e1
  have hSR := scalar_eq_state_mul_rate N hxP
  obtain ⟨huc0, h1, h2, hfree, hα1, hγ1, hcα, hcγ, hamp, hmargin, hident⟩ := hbin x hxU
  set p : Space a := fun i => x (Fin.castAdd 2 i) with hp
  set τ := (P.coordinate x).1 with hτ
  set z := (P.coordinate x).2 with hz
  set u := annulusWeightedState P q x with hudef
  have hτ0 : 0 < τ := P.positive_clock x hxP
  have hz0 : 0 < z := N.positive_state x hxP
  set ucp := |uc p| with hucdef
  have huc' : ucp = uc p := abs_of_pos huc0
  have huc0' : 0 < ucp := by rw [huc']; exact huc0
  have hcoord : Q2.coordinate x = (τ, u - ucp) := hcoord0
  set w := (u - ucp) / ucp with hwdef
  set α1 := cα p * Real.rpow τ (cpα : ℝ) with hα1def
  set γ1 := cγ p * Real.rpow τ (cpγ : ℝ) with hγ1def
  set Y : Space r := fun j =>
    if ap j = 0 then 0 else N.profiles.coefficient j p * ucp ^ (es j) * Real.rpow τ (ap j : ℝ)
    with hYdef
  have hgen : (genProfiles (wCoef ap es N.profiles.coefficient uc cα cγ) (wCp ap cpα cpγ) wSp
      (wHnc ap hα hγ)).value p (Q2.coordinate x).1 (Q2.coordinate x).2 = mkGen 0 w α1 γ1 Y := by
    rw [hcoord]; exact wGen_value ap hα hγ es N.profiles.coefficient uc cα cγ p _ _
  have hθη : θ * η ≤ θ := mul_le_of_le_one_right hθ0.le hη1
  have hw0 : 0 < w := div_pos (by rw [huc']; linarith) huc0'
  have hwθ : w < θ * η := by
    rw [hwdef, div_lt_iff₀ huc0']; rw [huc'] at *; nlinarith
  have h1w : 1 + w = u / ucp := by rw [hwdef]; field_simp; ring
  set X := N.profiles.value p τ z with hXdef
  have hXj : ∀ j, X j = (Xs p j + Y j) * (1 + 0) ^ (ea j) * (1 + w) ^ (es j) := by
    intro j
    rw [add_zero, Real.one_rpow, mul_one, h1w]
    have hg := weighted_gen_eq (N.profiles.coefficient j p) hτ0 hz0 huc0' q
      (N.profiles.clockPower j) (N.profiles.statePower j)
    have hX : X j = N.profiles.coefficient j p * Real.rpow τ (N.profiles.clockPower j : ℝ) *
        Real.rpow z (N.profiles.statePower j : ℝ) := rfl
    rw [hX, hg]
    have hu' : z * Real.rpow τ (q : ℝ) = u := by rw [hudef, annulusWeightedState]
    rw [hu']
    by_cases hj : ap j = 0
    · have hj' : (N.profiles.clockPower j - q * N.profiles.statePower j : ℚ) = 0 := hj
      simp only [Xs, hYdef, hj, ↓reduceIte, add_zero, hj', Rat.cast_zero, es]
      rw [show Real.rpow τ 0 = 1 from Real.rpow_zero τ, mul_one]
    · have hj' : ¬(N.profiles.clockPower j - q * N.profiles.statePower j = 0) := hj
      simp only [Xs, hYdef, hj', ↓reduceIte, zero_add, es, ap, wExp]
  obtain ⟨hXε, hroomX, herr⟩ := N.bounds x hxP
  set Fv := N.factor.value p X 0 with hFvdef
  have hF1 : |Fv - 1| < ε := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) herr
  have hFv2 : |Fv| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub Fv 1; rw [abs_one] at this; linarith
  have hwη : |w| ≤ θ * η := by rw [abs_of_pos hw0]; exact hwθ.le
  have hθη8 : θ * η ≤ 1 / 8 := hθη.trans hθ8
  have hwI : w ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hpinK : ∀ j, pinConst (ea j) (es j) ≤ Kp := fun j => by
    have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => pinConst_nonneg (ea i) (es i))
      (Finset.mem_univ j)
    linarith
  have h2K : ∀ j, (2 : ℝ) ^ |es j| ≤ S2 := fun j => by
    have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) =>
      (by positivity : (0 : ℝ) ≤ 2 ^ |es i|)) (Finset.mem_univ j)
    linarith
  have hK1 : (8 + 32 * B) / R ≤ K := by
    have : 0 ≤ S2 / θf := by positivity
    have : 0 ≤ 4 * (1 + 2 * P2 + 4 * B / R) / c' := by positivity
    have : 0 ≤ 1 / θf := by positivity
    linarith
  have hKS : S2 / θf ≤ K := by
    have : 0 ≤ (8 + 32 * B) / R := by positivity
    have : 0 ≤ 4 * (1 + 2 * P2 + 4 * B / R) / c' := by positivity
    have : 0 ≤ 1 / θf := by positivity
    linarith
  have hKθ : 1 / θf ≤ K := by
    have : 0 ≤ (8 + 32 * B) / R := by positivity
    have : 0 ≤ 4 * (1 + 2 * P2 + 4 * B / R) / c' := by positivity
    have : 0 ≤ S2 / θf := by positivity
    linarith
  have hKc : 4 * (1 + 2 * P2 + 4 * B / R) / c' ≤ K := by
    have : 0 ≤ (8 + 32 * B) / R := by positivity
    have : 0 ≤ S2 / θf := by positivity
    have : 0 ≤ 1 / θf := by positivity
    linarith
  have hηKf : η / K ≤ θf * η := by
    rw [div_le_iff₀ hK0]
    rw [div_le_iff₀ hθf] at hKθ
    nlinarith
  set δ := Kp * (θ * η) + η / K with hδ
  have hηK : η / K ≤ R / (8 + 32 * B) := by
    apply div_le_of_le_K (K := K) (by positivity) hη.le hη1
    rw [one_div_div]; exact hK1
  have hδR : δ ≤ R / 4 := by
    have h1 : Kp * (θ * η) ≤ R / 8 := mul_mul_le_of_le_div hKp0 hθ0.le hη1 hη.le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : R / (8 + 32 * B) ≤ R / 8 :=
      div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith)
    linarith
  have hYX : ∀ j, ap j ≠ 0 → Y j * (1 + w) ^ (es j) = X j := fun j hj => by
    have := hXj j
    simp only [Xs, hj, ↓reduceIte, zero_add, add_zero, Real.one_rpow, mul_one] at this
    exact this.symm
  have hclose : ‖Xs p - X‖ ≤ δ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    by_cases hj : ap j = 0
    · have hYj : Y j = 0 := by simp [hYdef, hj]
      have hX := hXj j
      rw [hYj, add_zero] at hX
      have hb : |Xs p j * (1 + 0) ^ (ea j) * (1 + w) ^ (es j)| ≤ 1 := by
        rw [← hX]; linarith [hXε j]
      have h := pinned_sub_le (ea j) (es j) (t := 0) ⟨by norm_num, by norm_num⟩ hwI
        (by rw [abs_zero]; positivity) hwη hb
      rw [← hX, abs_sub_comm] at h
      have : 0 ≤ η / K := by positivity
      calc |Xs p j - X j| ≤ pinConst (ea j) (es j) * (θ * η) := h
        _ ≤ Kp * (θ * η) := mul_le_mul_of_nonneg_right (hpinK j) (by positivity)
        _ ≤ δ := by rw [hδ]; linarith
    · have hXs0 : Xs p j = 0 := by simp [Xs, hj]
      rw [hXs0, zero_sub, abs_neg]
      have : 0 ≤ Kp * (θ * η) := by positivity
      show |annulusGen N x j| ≤ δ
      rw [hδ]; linarith [hfree j hj]
  obtain ⟨hbaseD, hbaseF⟩ := pinned_base_close N hxP (Xs p) hclose hδR
  have hmArg : mRealArg ea es (Fin.append (o' p) (mkGen 0 w α1 γ1 Y)) =
      N.factor.arguments p X 0 := by
    rw [show o' p = mkOrd (N.factor.ordinary p) (Xs p) (α₀ p) (γ₀ p) from rfl, mRealArg_mk]
    show _ = Fin.append (Fin.append (N.factor.ordinary p) X) (fun _ : Fin 1 => (0 : ℝ))
    congr 2
    funext j
    rw [hXj j]
  have hWp : (u / uc p) ^ ((m : ℝ) - 1) = (1 + w) ^ ((m : ℝ) - 1) := by rw [h1w, huc']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show o' p = mkOrd (N.factor.ordinary p) (Xs p) (α₀ p) (γ₀ p) from rfl, oBase_mkOrd]
    exact hbaseD
  · show |oAo (mkOrd (N.factor.ordinary p) (Xs p) (α₀ p) (γ₀ p))| ≤ 1
    rw [oAo_mkOrd]; exact hα1
  · show |oGo (mkOrd (N.factor.ordinary p) (Xs p) (α₀ p) (γ₀ p))| ≤ 1
    rw [oGo_mkOrd]; exact hγ1
  · show c' / 2 ≤ |oAo (mkOrd (N.factor.ordinary p) (Xs p) (α₀ p) (γ₀ p)) +
      oGo (mkOrd (N.factor.ordinary p) (Xs p) (α₀ p) (γ₀ p)) * F0.realValue (oBase (o' p))|
    rw [oAo_mkOrd, oGo_mkOrd,
      show o' p = mkOrd (N.factor.ordinary p) (Xs p) (α₀ p) (γ₀ p) from rfl, oBase_mkOrd]
    set Fb := F0.realValue (Fin.append (Fin.append (N.factor.ordinary p) (Xs p))
      (fun _ : Fin 1 => (0 : ℝ)))
    have hFb : |Fb - Fv| ≤ 4 * B / R * δ := hbaseF
    set W := (1 + w) ^ ((m : ℝ) - 1) with hWdef
    have hW : |W| ≤ P2 := by
      rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
      exact one_add_rpow_le_two_pow _ hwI
    have hW1 : |W - 1| ≤ L * (θ * η) := by
      have h := one_add_rpow_lipschitz ((m : ℝ) - 1) (t := 0) hwI ⟨by norm_num, by norm_num⟩
      rw [add_zero, Real.one_rpow, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left hwη hL0)
    have hm' : c' ≤ |α₀ p + α1 + (γ₀ p + γ1) * W * Fv| := by
      have := hmargin; rw [hWp] at this; exact this
    have hD : |(α₀ p + α1 + (γ₀ p + γ1) * W * Fv) - (α₀ p + γ₀ p * Fb)| ≤ c' / 2 := by
      have he : (α₀ p + α1 + (γ₀ p + γ1) * W * Fv) - (α₀ p + γ₀ p * Fb) =
          α1 + γ1 * W * Fv + γ₀ p * ((W - 1) * Fv + (Fv - Fb)) := by ring
      rw [he]
      have hd1 : |α1| ≤ η / K := hcα.le
      have hd2 : |γ1 * W * Fv| ≤ η / K * P2 * 2 := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul hcγ.le hW (abs_nonneg _) (by positivity)) hFv2
          (abs_nonneg _) (by positivity)
      have hd3 : |γ₀ p * ((W - 1) * Fv + (Fv - Fb))| ≤ L * (θ * η) * 2 + 4 * B / R * δ := by
        rw [abs_mul]
        have h1 : |(W - 1) * Fv + (Fv - Fb)| ≤ L * (θ * η) * 2 + 4 * B / R * δ := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul hW1 hFv2 (abs_nonneg _) (by positivity)
          · rw [abs_sub_comm]; exact hFb
        calc |γ₀ p| * |(W - 1) * Fv + (Fv - Fb)| ≤ 1 * (L * (θ * η) * 2 + 4 * B / R * δ) :=
              mul_le_mul hγ1 h1 (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have hA : η / K * (1 + 2 * P2 + 4 * B / R) ≤ c' / 4 := by
        have hM : 0 < c' / (4 * (1 + 2 * P2 + 4 * B / R)) := by positivity
        have h := div_le_of_le_K (K := K) hM hη.le hη1 (by rw [one_div_div]; exact hKc)
        calc η / K * (1 + 2 * P2 + 4 * B / R) ≤
              c' / (4 * (1 + 2 * P2 + 4 * B / R)) * (1 + 2 * P2 + 4 * B / R) :=
              mul_le_mul_of_nonneg_right h (by positivity)
          _ = c' / 4 := by field_simp
      have hBθ : (2 * L + 4 * B / R * Kp + 1) * (θ * η) ≤ c' / 4 := by
        refine mul_mul_le_of_le_div (by positivity) hθ0.le hη1 hη.le ?_
        have : θ ≤ c' / (4 * (2 * L + 4 * B / R * Kp + 1)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            (min_le_right _ _)))
        rwa [div_div]
      have hpos : 0 ≤ θ * η := by positivity
      have hsplit : 4 * B / R * δ = 4 * B / R * Kp * (θ * η) + η / K * (4 * B / R) := by
        rw [hδ]; ring
      have : |α1 + γ1 * W * Fv + γ₀ p * ((W - 1) * Fv + (Fv - Fb))| ≤
          |α1| + |γ1 * W * Fv| + |γ₀ p * ((W - 1) * Fv + (Fv - Fb))| :=
        abs_add_three _ _ _
      nlinarith
    have := abs_sub_abs_le_abs_sub (α₀ p + α1 + (γ₀ p + γ1) * W * Fv) (α₀ p + γ₀ p * Fb)
    linarith
  · rw [hcoord]; show 0 < u - ucp; rw [huc']; linarith
  · exact hamp
  · rw [hgen]
    have hpos : 0 < θf * η := by positivity
    refine (pi_norm_lt_iff hpos).2 fun j => ?_
    have htf : θ * η ≤ θf * η := mul_le_mul_of_nonneg_right (min_le_left _ _) hη.le
    induction j using Fin.addCases with
    | left i =>
      fin_cases i
      · simp [mkGen, Fin.append_left, hpos]
      · simp only [mkGen, Fin.append_left]; simp [abs_of_pos hw0]; linarith
      · simp only [mkGen, Fin.append_left]; simp only [Real.norm_eq_abs]
        show |α1| < θf * η
        linarith [hcα]
      · simp only [mkGen, Fin.append_left]; simp only [Real.norm_eq_abs]
        show |γ1| < θf * η
        linarith [hcγ]
    | right j =>
      simp only [mkGen, Fin.append_right, Real.norm_eq_abs]
      by_cases hj : ap j = 0
      · have hYj : Y j = 0 := by simp [hYdef, hj]
        rw [hYj, abs_zero]; exact hpos
      · have hP1 := one_add_rpow_ge_half_pow (es j) hwI
        have hP : 0 < (1 + w) ^ (es j) := Real.rpow_pos_of_pos (by linarith) _
        have h2a : 0 < (2 : ℝ) ^ |es j| := by positivity
        have hha : (1 / 2 : ℝ) ^ |es j| = ((2 : ℝ) ^ |es j|)⁻¹ := by
          rw [one_div, Real.inv_rpow (by norm_num)]
        rw [hha] at hP1
        have hXj' : |Y j| * (1 + w) ^ (es j) = |X j| := by
          rw [← hYX j hj, abs_mul, abs_of_pos hP]
        have hXf : |X j| < η / K := hfree j hj
        have hY : |Y j| ≤ |X j| * (2 : ℝ) ^ |es j| := by
          have h1 : |Y j| * ((2 : ℝ) ^ |es j|)⁻¹ ≤ |X j| := by
            rw [← hXj']; exact mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)
          rw [← div_eq_mul_inv, div_le_iff₀ h2a] at h1; exact h1
        have hS : (2 : ℝ) ^ |es j| * (η / K) ≤ θf * η := by
          have hK' : S2 / θf ≤ K := hKS
          rw [div_le_iff₀ hθf] at hK'
          rw [mul_div_assoc', div_le_iff₀ hK0]
          have : (2 : ℝ) ^ |es j| * η ≤ S2 * η := mul_le_mul_of_nonneg_right (h2K j) hη.le
          nlinarith
        calc |Y j| ≤ |X j| * (2 : ℝ) ^ |es j| := hY
          _ < η / K * (2 : ℝ) ^ |es j| := mul_lt_mul_of_pos_right hXf h2a
          _ = (2 : ℝ) ^ |es j| * (η / K) := by ring
          _ ≤ θf * η := hS
  · rw [hgen, hmArg]
    exact N.factor.larger_room (mem_ball.mpr (lt_trans hroomX (by linarith)))
  · rw [hscal0, hSR, hgen, hcoord]
    rw [show o' p = mkOrd (N.factor.ordinary p) (Xs p) (α₀ p) (γ₀ p) from rfl]
    unfold masterReal
    simp only [mT_mk, mW_mk, mAo_mk, mAg_mk, mGo_mk, mGg_mk]
    rw [show o' p = mkOrd (N.factor.ordinary p) (Xs p) (α₀ p) (γ₀ p) from rfl] at hmArg
    rw [hmArg]
    have he0 : e 0 = 0 := rfl
    have he1 : e 1 = 1 := rfl
    have he2 : e 2 = 0 := rfl
    have he3 : e 3 = (m : ℝ) - 1 := rfl
    rw [he0, he1, he2, he3]
    simp only [Real.rpow_zero, Real.rpow_one, add_zero, zpow_zero, mul_one, one_mul]
    have hu' : z * Real.rpow τ (q : ℝ) = u := by rw [hudef, annulusWeightedState]
    have hFv : F0.realValue (N.factor.arguments p X 0) = Fv := rfl
    rw [hFv, h1w, huc']
    have hident2 : u * ((q : ℝ) + annulusStateRate N x) =
        amp p * Real.rpow τ (lam' : ℝ) * (u / uc p) *
          (α₀ p + α1 + (γ₀ p + γ1) * (u / uc p) ^ ((m : ℝ) - 1) * Fv) := hident
    calc z * annulusStateRate N x * Real.rpow τ (q : ℝ) + (q : ℝ) * u
        = u * ((q : ℝ) + annulusStateRate N x) := by rw [← hu']; ring
      _ = _ := hident2
      _ = _ := by ring

#print axioms annulus_weightBin_framed

/-- The weighted clock power `λ - (m - 1) q`. -/
def wLam {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (q : ℚ) : ℚ :=
  N.clockPower - ((N.statePower : ℚ) - 1) * q

/-- The state rate in the weighted chart:
`R = A |u_c|^(m-1) τ^(λ - (m-1) q) (u / |u_c|)^(m-1) F`. -/
theorem weighted_rate_eq {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (q : ℚ)
    {x : Space (a + 2)} (hx : x ∈ P.region) {uc : ℝ} (huc : 0 < uc) :
    annulusStateRate N x =
      N.amplitude (fun i => x (Fin.castAdd 2 i)) * uc ^ ((N.statePower : ℝ) - 1) *
        Real.rpow (P.coordinate x).1 (wLam N q : ℝ) *
        (annulusWeightedState P q x / uc) ^ ((N.statePower : ℝ) - 1) *
        N.factor.value (fun i => x (Fin.castAdd 2 i)) (annulusGen N x ·) 0 := by
  show _ = _ * N.factor.value (fun i => x (Fin.castAdd 2 i))
    (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2) 0
  have hτ := P.positive_clock x hx
  have hz := N.positive_state x hx
  set τ := (P.coordinate x).1
  set z := (P.coordinate x).2
  have hτq : 0 < Real.rpow τ (q : ℝ) := Real.rpow_pos_of_pos hτ _
  rw [annulusStateRate, annulusWeightedState, Real.div_rpow (by positivity) huc.le,
    Real.mul_rpow hz.le hτq.le]
  have hu : uc ^ ((N.statePower : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos huc _).ne'
  have hzp : z ^ (N.statePower - 1) = z ^ ((N.statePower : ℝ) - 1) := by
    rw [← Real.rpow_intCast]; push_cast; ring_nf
  have hτs : Real.rpow τ (N.clockPower : ℝ) =
      Real.rpow τ (wLam N q : ℝ) * (Real.rpow τ (q : ℝ)) ^ ((N.statePower : ℝ) - 1) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_mul hτ.le, ← Real.rpow_add hτ, wLam]
    congr 1; push_cast; ring
  rw [hzp, hτs]
  field_simp
  simp only [Real.rpow_eq_pow]
  ring

end Hilbert16.TerminalModels
