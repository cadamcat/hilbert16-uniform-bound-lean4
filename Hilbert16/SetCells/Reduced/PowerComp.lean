import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Power
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.Recenter
import Hilbert16.SetCells.Reduced.ReducedOn
import Hilbert16.SetCells.Reduced.TwoCenters
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
/-!
# Functions reduced on a set pulled back along a power map

For a writing around a center `θ` in the power coordinate `u = (d / a) ^ s`,
`d = |y − θ₀|`, the distance `|u − θ|` factors on finitely many sign-defined
regions as a coefficient times a power of the distance of `y` to a new center
times a positive analytic unit of a bounded monomial argument: far from
`u = θ` the new center is `θ₀` and the unit is affine in `u / |θ|` or `|θ| / u`;
near `u = θ > 0` the new center is the preimage `θ₀ ± a θ ^ (1 / s)` and the unit
is the difference quotient of `w ↦ (1 + w) ^ s` (property 7 of Lion–Rolin).
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

theorem powMap_last_eq (θ₀ a : Space n → ℝ) (hapos : ∀ x, 0 < a x) (s : ℚ) (z : Space (n + 1)) :
    powMap θ₀ a s z (Fin.last n) =
      (a (Fin.init z) ^ (s : ℝ))⁻¹ * dist₁ θ₀ z ^ (s : ℝ) := by
  rw [powMap_last, Real.div_rpow (dist₁_nonneg _ _) (hapos _).le, div_eq_inv_mul]

/-! ### The unit near the center -/

/-- The difference quotient of `w ↦ (1 + w) ^ s` at `0`, divided by `s`. -/
noncomputable def powUnit (s v : ℝ) : ℝ := dslope (fun w : ℝ => (1 + w) ^ s - 1) 0 v / s

theorem analyticAt_one_add_rpow (s : ℝ) {v : ℝ} (hv : -1 < v) :
    AnalyticAt ℝ (fun w : ℝ => (1 + w) ^ s - 1) v := by
  have hpos : 0 < 1 + v := by linarith
  have hf : AnalyticAt ℝ (fun w : ℝ => 1 + w) v := analyticAt_const.add analyticAt_id
  have h1 : AnalyticAt ℝ (fun w => Real.log (1 + w)) v := (analyticAt_log hpos).comp hf
  have h := (h1.mul (analyticAt_const (v := s))).rexp'
  refine (h.congr ?_).sub analyticAt_const
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hpos)] with w hw
  rw [Real.rpow_def_of_pos hw]
  rfl

theorem analyticAt_powUnit (s : ℝ) {v : ℝ} (hv : -1 < v) : AnalyticAt ℝ (powUnit s) v := by
  have hg := analyticAt_one_add_rpow s hv
  suffices h : AnalyticAt ℝ (dslope (fun w : ℝ => (1 + w) ^ s - 1) 0) v from
    h.mul analyticAt_const
  by_cases hv0 : v = 0
  · subst hv0
    obtain ⟨p, hp⟩ := hg
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have he : dslope (fun w : ℝ => (1 + w) ^ s - 1) 0 =ᶠ[nhds v]
        slope (fun w : ℝ => (1 + w) ^ s - 1) 0 := dslope_eventuallyEq_slope_of_ne _ hv0
    have ha : AnalyticAt ℝ (fun w : ℝ => (w - 0)⁻¹ * (((1 + w) ^ s - 1) - ((1 + 0) ^ s - 1))) v :=
      ((analyticAt_id.sub analyticAt_const).inv (by simpa using hv0)).mul
        (hg.sub analyticAt_const)
    refine (ha.congr (Filter.Eventually.of_forall fun w => ?_)).congr he.symm
    simp only [slope, vsub_eq_sub, smul_eq_mul]

theorem powUnit_mul {s : ℝ} (hs : s ≠ 0) (v : ℝ) : (1 + v) ^ s - 1 = s * v * powUnit s v := by
  have h := sub_smul_dslope (fun w : ℝ => (1 + w) ^ s - 1) 0 v
  simp only [sub_zero, add_zero, Real.one_rpow, sub_self, smul_eq_mul] at h
  unfold powUnit
  rw [← h]
  field_simp

theorem powUnit_pos {s : ℝ} (hs : s ≠ 0) {v : ℝ} (hv : -1 < v) : 0 < powUnit s v := by
  by_cases hv0 : v = 0
  · subst hv0
    unfold powUnit
    rw [dslope_same]
    have hd : HasDerivAt (fun w : ℝ => (1 + w) ^ s - 1) s 0 := by
      have h1 : HasDerivAt (fun w : ℝ => 1 + w) 1 0 := (hasDerivAt_id' 0).const_add 1
      have h2 := (h1.rpow_const (p := s) (Or.inl (by norm_num))).sub_const 1
      convert h2 using 1
      simp
    rw [hd.deriv, div_self hs]
    exact one_pos
  · have key := powUnit_mul hs v
    have hsv : s * v ≠ 0 := mul_ne_zero hs hv0
    have hP : powUnit s v = ((1 + v) ^ s - 1) / (s * v) := by
      rw [key]; field_simp
    rw [hP]
    have h1 : 0 < 1 + v := by linarith
    rcases lt_or_gt_of_ne hv0 with hvn | hvp <;> rcases lt_or_gt_of_ne hs with hsn | hsp
    · apply div_pos
      · have := Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1 (by linarith) hsn; linarith
      · nlinarith
    · apply div_pos_of_neg_of_neg
      · have := Real.rpow_lt_one h1.le (by linarith) hsp; linarith
      · nlinarith
    · apply div_pos_of_neg_of_neg
      · have := Real.rpow_lt_one_of_one_lt_of_neg (by linarith : (1 : ℝ) < 1 + v) hsn; linarith
      · nlinarith
    · apply div_pos
      · have := Real.one_lt_rpow (by linarith : (1 : ℝ) < 1 + v) hsp; linarith
      · nlinarith

/-- A writing with zero exponents is a function of the base point; it transfers
along any map preserving the base point. -/
noncomputable def Writing.compTrivial {P : (Space n → ℝ) → Prop} {C D : Set (Space (n + 1))}
    {h : Space (n + 1) → ℝ} (W : Writing P C h) (hr : W.r = 0) (hq : ∀ j, W.q j = 0)
    (σ : Space (n + 1) → Space (n + 1)) (hσi : ∀ z, Fin.init (σ z) = Fin.init z)
    (hσD : ∀ z ∈ D, σ z ∈ C) : Writing P D (fun z => h (σ z)) :=
  have hargs : ∀ z, monoArgs W.θ W.c W.q (σ z) = monoArgs W.θ W.c W.q z := fun z => by
    funext j; simp [monoArgs, hq j, hσi z]
  have himg : monoArgs W.θ W.c W.q '' D ⊆ monoArgs W.θ W.c W.q '' C := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨σ z, hσD z hz, hargs z⟩
  { θ := W.θ
    A := W.A
    r := 0
    M := W.M
    c := W.c
    q := W.q
    V := W.V
    O := W.O
    hθ := W.hθ
    hA := W.hA
    hc := W.hc
    hO := W.hO
    hV := W.hV
    hVpos := W.hVpos
    hbdd := W.hbdd.subset himg
    hclosure := (closure_mono himg).trans W.hclosure
    hcenter := Or.inr ⟨rfl, hq⟩
    heq := fun z hz => by
      rw [W.heq _ (hσD z hz), hr, hargs z, hσi z]
      simp }

section

variable (hB : ReducedAlgebra (R n))
include hB

/-- Below a negative center: `|u − θ| = |θ| (1 + u / |θ|)` with `u / |θ| ∈ (0, 1]`. -/
theorem factor_pow_neg_low {θ₀ a θ : Space n → ℝ} (ha : R n a) (hapos : ∀ x, 0 < a x)
    {s : ℚ} (hθ : R n θ) {side : Bool} {D : Set (Space (n + 1))}
    (hD : ∀ z ∈ D, z ∈ sideSet θ₀ side ∧ θ (Fin.init z) < 0 ∧
      powMap θ₀ a s z (Fin.last n) ≤ -θ (Fin.init z)) :
    Nonempty (DistFactor (R n) D (fun z => dist₁ θ (powMap θ₀ a s z)) θ₀) := by
  obtain ⟨ν, hν, hνpos, hνeq⟩ := hB.exists_pos_modify (hB.neg hθ)
  have hA : R n (fun x => (a x ^ (s : ℝ))⁻¹) :=
    hB.inv _ (hB.rpow _ ha hapos s) (fun x => (Real.rpow_pos_of_pos (hapos x) _).ne')
  have hc : R n (fun x => (a x ^ (s : ℝ))⁻¹ * (ν x)⁻¹) :=
    hB.mul _ _ hA (hB.inv _ hν (fun x => (hνpos x).ne'))
  have key (z : Space (n + 1)) (hz : z ∈ D) :
      ν (Fin.init z) = -θ (Fin.init z) ∧
      (a (Fin.init z) ^ (s : ℝ))⁻¹ * (ν (Fin.init z))⁻¹ * dist₁ θ₀ z ^ (s : ℝ) =
        powMap θ₀ a s z (Fin.last n) / ν (Fin.init z) ∧
      0 < powMap θ₀ a s z (Fin.last n) := by
    obtain ⟨hs, hθz, -⟩ := hD z hz
    refine ⟨hνeq _ (by linarith), ?_, powMap_last_pos hapos s hs⟩
    rw [powMap_last_eq θ₀ a hapos]; ring
  refine ⟨DistFactor.affine ν hν hνpos 0 _ hc s 1 1 1 1 one_pos (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => ?_)⟩
  · obtain ⟨h1, h2, h3⟩ := key z hz
    obtain ⟨-, -, hle⟩ := hD z hz
    rw [h2, abs_div, abs_of_pos h3, abs_of_pos (hνpos _), div_le_one (hνpos _)]
    linarith
  · obtain ⟨h1, h2, h3⟩ := key z hz
    rw [h2]
    have := div_pos h3 (hνpos (Fin.init z))
    linarith
  · obtain ⟨h1, h2, h3⟩ := key z hz
    rw [h2]
    simp only [dist₁, powMap_init, Rat.cast_zero, Real.rpow_zero, mul_one, one_mul]
    rw [show (powMap θ₀ a s z) (Fin.last n) - θ (Fin.init z) =
      ν (Fin.init z) * (1 + powMap θ₀ a s z (Fin.last n) / ν (Fin.init z)) by
        field_simp [(hνpos (Fin.init z)).ne']; linarith]
    rw [abs_of_pos (mul_pos (hνpos _) (by have := div_pos h3 (hνpos (Fin.init z)); linarith))]

/-- Above a negative center: `|u − θ| = u (1 + |θ| / u)` with `|θ| / u ∈ (0, 1)`. -/
theorem factor_pow_neg_high {θ₀ a θ : Space n → ℝ} (ha : R n a) (hapos : ∀ x, 0 < a x)
    {s : ℚ} (hθ : R n θ) {side : Bool} {D : Set (Space (n + 1))}
    (hD : ∀ z ∈ D, z ∈ sideSet θ₀ side ∧ θ (Fin.init z) < 0 ∧
      -θ (Fin.init z) < powMap θ₀ a s z (Fin.last n)) :
    Nonempty (DistFactor (R n) D (fun z => dist₁ θ (powMap θ₀ a s z)) θ₀) := by
  obtain ⟨ν, hν, hνpos, hνeq⟩ := hB.exists_pos_modify (hB.neg hθ)
  have hApos (x : Space n) : 0 < a x ^ (s : ℝ) := Real.rpow_pos_of_pos (hapos x) _
  have hA : R n (fun x => (a x ^ (s : ℝ))⁻¹) :=
    hB.inv _ (hB.rpow _ ha hapos s) (fun x => (hApos x).ne')
  have hc : R n (fun x => ν x * a x ^ (s : ℝ)) := hB.mul _ _ hν (hB.rpow _ ha hapos s)
  have key (z : Space (n + 1)) (hz : z ∈ D) :
      ν (Fin.init z) = -θ (Fin.init z) ∧
      ν (Fin.init z) * a (Fin.init z) ^ (s : ℝ) * dist₁ θ₀ z ^ (((-s : ℚ)) : ℝ) =
        ν (Fin.init z) / powMap θ₀ a s z (Fin.last n) ∧
      0 < powMap θ₀ a s z (Fin.last n) ∧
      powMap θ₀ a s z (Fin.last n) = (a (Fin.init z) ^ (s : ℝ))⁻¹ * dist₁ θ₀ z ^ (s : ℝ) := by
    obtain ⟨hs, hθz, -⟩ := hD z hz
    have hd := dist_pos_of_side hs
    refine ⟨hνeq _ (by linarith), ?_, powMap_last_pos hapos s hs, powMap_last_eq θ₀ a hapos s z⟩
    rw [powMap_last_eq θ₀ a hapos, Rat.cast_neg, Real.rpow_neg hd.le]
    field_simp [(hApos (Fin.init z)).ne', (Real.rpow_pos_of_pos hd (s : ℝ)).ne']
  refine ⟨DistFactor.affine _ hA (fun x => inv_pos.mpr (hApos x)) s _ hc (-s) 1 1 1 1 one_pos
    (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)⟩
  · obtain ⟨h1, h2, h3, -⟩ := key z hz
    obtain ⟨-, -, hlt⟩ := hD z hz
    rw [h2, abs_div, abs_of_pos h3, abs_of_pos (hνpos _), div_le_one h3]
    linarith
  · obtain ⟨h1, h2, h3, -⟩ := key z hz
    rw [h2]
    have := div_pos (hνpos (Fin.init z)) h3
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := key z hz
    rw [h2, ← h4]
    show |powMap θ₀ a s z (Fin.last n) - θ (Fin.init (powMap θ₀ a s z))| = _
    rw [powMap_init, show powMap θ₀ a s z (Fin.last n) - θ (Fin.init z) =
      powMap θ₀ a s z (Fin.last n) * (1 + 1 * (ν (Fin.init z) / powMap θ₀ a s z (Fin.last n))) by
        field_simp [h3.ne']; linarith]
    rw [abs_of_pos (mul_pos h3 (by have := div_pos (hνpos (Fin.init z)) h3; linarith))]

/-- At a zero center: `|u − 0| = a ^ (−s) d ^ s`. -/
theorem factor_pow_zero {θ₀ a θ : Space n → ℝ} (ha : R n a) (hapos : ∀ x, 0 < a x)
    {s : ℚ} {side : Bool} {D : Set (Space (n + 1))}
    (hD : ∀ z ∈ D, z ∈ sideSet θ₀ side ∧ θ (Fin.init z) = 0) :
    Nonempty (DistFactor (R n) D (fun z => dist₁ θ (powMap θ₀ a s z)) θ₀) := by
  have hApos (x : Space n) : 0 < a x ^ (s : ℝ) := Real.rpow_pos_of_pos (hapos x) _
  have hA : R n (fun x => (a x ^ (s : ℝ))⁻¹) :=
    hB.inv _ (hB.rpow _ ha hapos s) (fun x => (hApos x).ne')
  refine ⟨DistFactor.affine _ hA (fun x => inv_pos.mpr (hApos x)) s _ (hB.const 0) 0 1 0 1 1
    one_pos (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)⟩
  · simp
  · simp
  · obtain ⟨hs, hθz⟩ := hD z hz
    rw [zero_mul, add_zero, mul_one, ← powMap_last_eq θ₀ a hapos s z]
    show |powMap θ₀ a s z (Fin.last n) - θ (Fin.init (powMap θ₀ a s z))| = _
    rw [powMap_init, hθz, sub_zero, abs_of_pos (powMap_last_pos hapos s hs)]

/-- Below a positive center: `|u − θ| = θ (1 − u / θ)` with `u / θ ∈ (0, 1/2)`. -/
theorem factor_pow_pos_low {θ₀ a θ : Space n → ℝ} (ha : R n a) (hapos : ∀ x, 0 < a x)
    {s : ℚ} (hθ : R n θ) {side : Bool} {D : Set (Space (n + 1))}
    (hD : ∀ z ∈ D, z ∈ sideSet θ₀ side ∧ 0 < θ (Fin.init z) ∧
      powMap θ₀ a s z (Fin.last n) < θ (Fin.init z) / 2) :
    Nonempty (DistFactor (R n) D (fun z => dist₁ θ (powMap θ₀ a s z)) θ₀) := by
  obtain ⟨ν, hν, hνpos, hνeq⟩ := hB.exists_pos_modify hθ
  have hA : R n (fun x => (a x ^ (s : ℝ))⁻¹) :=
    hB.inv _ (hB.rpow _ ha hapos s) (fun x => (Real.rpow_pos_of_pos (hapos x) _).ne')
  have hc : R n (fun x => (a x ^ (s : ℝ))⁻¹ * (ν x)⁻¹) :=
    hB.mul _ _ hA (hB.inv _ hν (fun x => (hνpos x).ne'))
  have key (z : Space (n + 1)) (hz : z ∈ D) :
      ν (Fin.init z) = θ (Fin.init z) ∧
      (a (Fin.init z) ^ (s : ℝ))⁻¹ * (ν (Fin.init z))⁻¹ * dist₁ θ₀ z ^ (s : ℝ) =
        powMap θ₀ a s z (Fin.last n) / ν (Fin.init z) ∧
      0 < powMap θ₀ a s z (Fin.last n) := by
    obtain ⟨hs, hθz, -⟩ := hD z hz
    refine ⟨hνeq _ hθz, ?_, powMap_last_pos hapos s hs⟩
    rw [powMap_last_eq θ₀ a hapos]; ring
  refine ⟨DistFactor.affine ν hν hνpos 0 _ hc s 1 (-1) (1 / 2) 1 (by norm_num)
    (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)⟩
  · obtain ⟨h1, h2, h3⟩ := key z hz
    obtain ⟨-, -, hlt⟩ := hD z hz
    rw [h2, abs_div, abs_of_pos h3, abs_of_pos (hνpos _), div_le_one (hνpos _)]
    linarith
  · obtain ⟨h1, h2, h3⟩ := key z hz
    obtain ⟨-, -, hlt⟩ := hD z hz
    rw [h2]
    have : powMap θ₀ a s z (Fin.last n) / ν (Fin.init z) < 1 / 2 := by
      rw [div_lt_iff₀ (hνpos _)]; linarith
    linarith
  · obtain ⟨h1, h2, h3⟩ := key z hz
    obtain ⟨-, -, hlt⟩ := hD z hz
    rw [h2]
    show |powMap θ₀ a s z (Fin.last n) - θ (Fin.init (powMap θ₀ a s z))| = _
    simp only [powMap_init, Rat.cast_zero, Real.rpow_zero, mul_one]
    rw [abs_of_neg (by linarith), ← h1]
    field_simp [(hνpos (Fin.init z)).ne']
    ring

/-- Above a positive center: `|u − θ| = u (1 − θ / u)` with `θ / u ∈ (0, 2/3)`. -/
theorem factor_pow_pos_high {θ₀ a θ : Space n → ℝ} (ha : R n a) (hapos : ∀ x, 0 < a x)
    {s : ℚ} (hθ : R n θ) {side : Bool} {D : Set (Space (n + 1))}
    (hD : ∀ z ∈ D, z ∈ sideSet θ₀ side ∧ 0 < θ (Fin.init z) ∧
      3 * θ (Fin.init z) / 2 < powMap θ₀ a s z (Fin.last n)) :
    Nonempty (DistFactor (R n) D (fun z => dist₁ θ (powMap θ₀ a s z)) θ₀) := by
  obtain ⟨ν, hν, hνpos, hνeq⟩ := hB.exists_pos_modify hθ
  have hApos (x : Space n) : 0 < a x ^ (s : ℝ) := Real.rpow_pos_of_pos (hapos x) _
  have hA : R n (fun x => (a x ^ (s : ℝ))⁻¹) :=
    hB.inv _ (hB.rpow _ ha hapos s) (fun x => (hApos x).ne')
  have hc : R n (fun x => ν x * a x ^ (s : ℝ)) := hB.mul _ _ hν (hB.rpow _ ha hapos s)
  have key (z : Space (n + 1)) (hz : z ∈ D) :
      ν (Fin.init z) = θ (Fin.init z) ∧
      ν (Fin.init z) * a (Fin.init z) ^ (s : ℝ) * dist₁ θ₀ z ^ (((-s : ℚ)) : ℝ) =
        ν (Fin.init z) / powMap θ₀ a s z (Fin.last n) ∧
      0 < powMap θ₀ a s z (Fin.last n) ∧
      powMap θ₀ a s z (Fin.last n) = (a (Fin.init z) ^ (s : ℝ))⁻¹ * dist₁ θ₀ z ^ (s : ℝ) := by
    obtain ⟨hs, hθz, -⟩ := hD z hz
    have hd := dist_pos_of_side hs
    refine ⟨hνeq _ hθz, ?_, powMap_last_pos hapos s hs, powMap_last_eq θ₀ a hapos s z⟩
    rw [powMap_last_eq θ₀ a hapos, Rat.cast_neg, Real.rpow_neg hd.le]
    field_simp [(hApos (Fin.init z)).ne', (Real.rpow_pos_of_pos hd (s : ℝ)).ne']
  refine ⟨DistFactor.affine _ hA (fun x => inv_pos.mpr (hApos x)) s _ hc (-s) 1 (-1) (1 / 3) 1
    (by norm_num) (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)⟩
  · obtain ⟨h1, h2, h3, -⟩ := key z hz
    obtain ⟨-, hθz, hlt⟩ := hD z hz
    rw [h2, abs_div, abs_of_pos h3, abs_of_pos (hνpos _), div_le_one h3, h1]
    linarith
  · obtain ⟨h1, h2, h3, -⟩ := key z hz
    obtain ⟨-, hθz, hlt⟩ := hD z hz
    rw [h2]
    have : ν (Fin.init z) / powMap θ₀ a s z (Fin.last n) < 2 / 3 := by
      rw [div_lt_iff₀ h3, h1]; linarith
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := key z hz
    obtain ⟨-, hθz, hlt⟩ := hD z hz
    rw [h2, ← h4]
    show |powMap θ₀ a s z (Fin.last n) - θ (Fin.init (powMap θ₀ a s z))| = _
    rw [powMap_init, abs_of_pos (by linarith), ← h1]
    field_simp [h3.ne']
    ring

/-- The preimage `θ₀ ± a θp ^ (1 / s)` of the center `u = θp` on one side of `θ₀`. -/
noncomputable def nearCenter (θ₀ a : Space n → ℝ) (s : ℚ) (side : Bool) (θp : Space n → ℝ)
    (x : Space n) : ℝ :=
  θ₀ x + bsign side * a x * θp x ^ (((s⁻¹ : ℚ)) : ℝ)

theorem R_nearCenter {θ₀ a θp : Space n → ℝ} (hθ₀ : R n θ₀) (ha : R n a) (hθp : R n θp)
    (hθppos : ∀ x, 0 < θp x) (s : ℚ) (side : Bool) : R n (nearCenter θ₀ a s side θp) :=
  hB.add _ _ hθ₀ (hB.mul _ _ (hB.mul _ _ (hB.const _) ha) (hB.rpow _ hθp hθppos _))

/-- Near a positive center: with `t₀ = θ ^ (1 / s)` and `w = d / (a t₀) − 1`,
`|u − θ| = θ |s| |w| P(w)` where `P` is the difference-quotient unit, and `|w|` is
a multiple of the distance to the preimage of the center. -/
theorem factor_pow_near {θ₀ a θ θp : Space n → ℝ} (ha : R n a) (hapos : ∀ x, 0 < a x)
    {s : ℚ} (hs : s ≠ 0) (hθp : R n θp) (hθppos : ∀ x, 0 < θp x) {side σ : Bool}
    {D : Set (Space (n + 1))}
    (hD : ∀ z ∈ D, z ∈ sideSet θ₀ side ∧ θ (Fin.init z) = θp (Fin.init z) ∧
      θ (Fin.init z) / 2 ≤ powMap θ₀ a s z (Fin.last n) ∧
      powMap θ₀ a s z (Fin.last n) ≤ 3 * θ (Fin.init z) / 2 ∧
      z ∈ sideSet (nearCenter θ₀ a s side θp) σ) :
    Nonempty (DistFactor (R n) D (fun z => dist₁ θ (powMap θ₀ a s z))
      (nearCenter θ₀ a s side θp)) := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  set θ' := nearCenter θ₀ a s side θp with hθ'
  set t₀ : Space n → ℝ := fun x => θp x ^ (((s⁻¹ : ℚ)) : ℝ) with ht₀
  have ht₀pos : ∀ x, 0 < t₀ x := fun x => Real.rpow_pos_of_pos (hθppos x) _
  have hat : ∀ x, 0 < a x * t₀ x := fun x => mul_pos (hapos x) (ht₀pos x)
  have ht₀R : R n t₀ := hB.rpow _ hθp hθppos _
  have ht₀s : ∀ x, t₀ x ^ (s : ℝ) = θp x := fun x => by
    simp only [ht₀, Rat.cast_inv]; exact Real.rpow_inv_rpow (hθppos x).le hs'
  set L := min ((1 / 2 : ℝ) ^ ((s : ℝ)⁻¹)) ((3 / 2 : ℝ) ^ ((s : ℝ)⁻¹)) with hLdef
  set U := max ((1 / 2 : ℝ) ^ ((s : ℝ)⁻¹)) ((3 / 2 : ℝ) ^ ((s : ℝ)⁻¹)) with hUdef
  have hL : 0 < L := lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hbnd : ∀ ρ : ℝ, 1 / 2 ≤ ρ → ρ ≤ 3 / 2 → L ≤ ρ ^ ((s : ℝ)⁻¹) ∧ ρ ^ ((s : ℝ)⁻¹) ≤ U := by
    intro ρ h1 h2
    rcases lt_or_gt_of_ne (inv_ne_zero hs') with hn | hp
    · have a1 := Real.rpow_le_rpow_of_nonpos (by norm_num) h1 hn.le
      have a2 := Real.rpow_le_rpow_of_nonpos (by linarith) h2 hn.le
      exact ⟨le_trans (min_le_right _ _) a2, le_trans a1 (le_max_left _ _)⟩
    · have a1 := Real.rpow_le_rpow (by norm_num) h1 hp.le
      have a2 := Real.rpow_le_rpow (by linarith) h2 hp.le
      exact ⟨le_trans (min_le_left _ _) a1, le_trans a2 (le_max_right _ _)⟩
  let c : Fin 1 → Space n → ℝ := fun _ x => bsign side * bsign σ * (a x * t₀ x)⁻¹
  let q : Fin 1 → ℚ := fun _ => 1
  have hc : ∀ j, R n (c j) := fun _ =>
    hB.mul _ _ (hB.const _) (hB.inv _ (hB.mul _ _ ha ht₀R) (fun x => (hat x).ne'))
  have hlam : R n (fun x => θp x * |(s : ℝ)| * (a x * t₀ x)⁻¹) :=
    hB.mul _ _ (hB.mul _ _ hθp (hB.const _))
      (hB.inv _ (hB.mul _ _ ha ht₀R) (fun x => (hat x).ne'))
  have hlampos : ∀ x, 0 < θp x * |(s : ℝ)| * (a x * t₀ x)⁻¹ := fun x =>
    mul_pos (mul_pos (hθppos x) (abs_pos.mpr hs')) (inv_pos.mpr (hat x))
  -- the argument and the identities on `D`
  have key (z : Space (n + 1)) (hz : z ∈ D) :
      monoArgs θ' c q z 0 = dist₁ θ₀ z / (a (Fin.init z) * t₀ (Fin.init z)) - 1 ∧
      dist₁ θ₀ z / (a (Fin.init z) * t₀ (Fin.init z)) =
        (powMap θ₀ a s z (Fin.last n) / θp (Fin.init z)) ^ ((s : ℝ)⁻¹) ∧
      dist₁ θ' z = |monoArgs θ' c q z 0| * (a (Fin.init z) * t₀ (Fin.init z)) := by
    obtain ⟨hside, -, -, -, hσ⟩ := hD z hz
    have hd := dist_pos_of_side hside
    have e1 := dist_of_side hside
    have e2 := dist_of_side hσ
    have hm : monoArgs θ' c q z 0 =
        bsign side * bsign σ * (a (Fin.init z) * t₀ (Fin.init z))⁻¹ * dist₁ θ' z := by
      simp [monoArgs, c, q]
    refine ⟨?_, ?_, ?_⟩
    · rw [hm, e2, e1]
      have ht0 : θp (Fin.init z) ^ ((s : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos (hθppos _) _).ne'
      have ha0 := (hapos (Fin.init z)).ne'
      simp only [hθ', nearCenter, ht₀, Rat.cast_inv]
      generalize θp (Fin.init z) ^ ((s : ℝ)⁻¹) = X at ht0 ⊢
      cases side <;> cases σ <;> simp only [bsign, ite_true, Bool.false_eq_true, ite_false] <;>
        field_simp <;> ring
    · rw [powMap_last, Real.div_rpow (Real.rpow_nonneg (div_nonneg hd.le (hapos _).le) _)
        (hθppos _).le, Real.rpow_rpow_inv (div_nonneg hd.le (hapos _).le) hs']
      simp only [ht₀, Rat.cast_inv]
      rw [div_div]
    · rw [hm, abs_mul, abs_mul, abs_mul, bsign_abs, bsign_abs, abs_inv, abs_of_pos (hat _),
        abs_of_nonneg (dist₁_nonneg _ _), one_mul, one_mul, inv_mul_eq_div,
        div_mul_cancel₀ _ (hat _).ne']
  have hwlow : ∀ z ∈ D, L - 1 ≤ monoArgs θ' c q z 0 ∧ monoArgs θ' c q z 0 ≤ U - 1 := by
    intro z hz
    obtain ⟨k1, k2, -⟩ := key z hz
    obtain ⟨-, hθz, hlo, hhi, -⟩ := hD z hz
    rw [hθz] at hlo hhi
    have hp := hθppos (Fin.init z)
    have b := hbnd (powMap θ₀ a s z (Fin.last n) / θp (Fin.init z))
      (by rw [le_div_iff₀ hp]; linarith) (by rw [div_le_iff₀ hp]; linarith)
    rw [k1, k2]
    constructor <;> linarith [b.1, b.2]
  refine ⟨{ lam := fun x => θp x * |(s : ℝ)| * (a x * t₀ x)⁻¹
            s := 1
            M := 1
            c := c
            q := q
            E := fun v => powUnit s (v 0)
            O := {v | -1 < v 0}
            hlam := hlam
            hlampos := hlampos
            hc := hc
            hO := isOpen_lt continuous_const (continuous_apply 0)
            hE := fun v hv => AnalyticAt.comp (g := powUnit (s : ℝ)) (f := fun v : Space 1 => v 0)
              (x := v) (analyticAt_powUnit (s : ℝ) hv)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt v)
            hEpos := fun v hv => powUnit_pos hs' hv
            hbdd := isBounded_of_coord (|L - 1| + |U - 1|) ?_
            hclosure := ?_
            heq := ?_ }⟩
  · rintro _ ⟨z, hz, rfl⟩ j
    fin_cases j
    obtain ⟨h1, h2⟩ := hwlow z hz
    simp only [Fin.zero_eta, Fin.isValue]
    rw [abs_le]
    constructor <;> cases abs_cases (L - 1) <;> cases abs_cases (U - 1) <;> linarith
  · have hcl : IsClosed {v : Space 1 | L - 1 ≤ v 0} :=
      isClosed_le continuous_const (continuous_apply 0)
    refine (closure_minimal ?_ hcl).trans (fun v hv => ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact (hwlow z hz).1
    · show -1 < v 0
      have : L - 1 ≤ v 0 := hv
      linarith
  · intro z hz
    obtain ⟨k1, k2, k3⟩ := key z hz
    obtain ⟨hside, hθz, -, -, -⟩ := hD z hz
    set x := Fin.init z
    set w := monoArgs θ' c q z 0
    have hd := dist_pos_of_side hside
    have hw1 : 1 + w = dist₁ θ₀ z / (a x * t₀ x) := by rw [k1]; ring
    have hwgt : -1 < w := by
      have : 0 < dist₁ θ₀ z / (a x * t₀ x) := div_pos hd (hat x)
      linarith
    have hu : powMap θ₀ a s z (Fin.last n) = θp x * (1 + w) ^ (s : ℝ) := by
      rw [hw1, k2, ← Real.rpow_mul (div_nonneg (powMap_last_pos hapos s hside).le (hθppos x).le),
        inv_mul_cancel₀ hs', Real.rpow_one]
      field_simp [(hθppos x).ne']
    have hP := powUnit_pos hs' hwgt
    show |powMap θ₀ a s z (Fin.last n) - θ (Fin.init (powMap θ₀ a s z))| = _
    rw [powMap_init, hθz, hu, Rat.cast_one, Real.rpow_one, k3]
    rw [show θp x * (1 + w) ^ (s : ℝ) - θp x = θp x * ((1 + w) ^ (s : ℝ) - 1) by ring,
      powUnit_mul hs' w]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hθppos x), abs_of_pos hP]
    field_simp [(hapos x).ne', (ht₀pos x).ne']

/-- A writing pulled back along a power map, on one side of the center, gives
writings on finitely many sign-defined pieces: by the sign of the old center
and the position of `u` relative to it. -/
theorem reducedOn_powMap_writing {θ₀ a : Space n → ℝ} (hθ₀ : R n θ₀) (ha : R n a)
    (hapos : ∀ x, 0 < a x) {s : ℚ} (hs : s ≠ 0) (side : Bool)
    {E : Set (Space (n + 1))} (hE : RSet (R (n + 1)) E) {h : Space (n + 1) → ℝ}
    (W : Writing (R n) E h) :
    ReducedOn (sideSet θ₀ side ∩ powMap θ₀ a s ⁻¹' E) (fun z => h (powMap θ₀ a s z)) := by
  classical
  rcases W.hcenter with hne | ⟨hr, hq⟩
  swap
  · exact ReducedOn.of_writing (rset_powMap_preimage hB hθ₀ ha hapos hs side hE)
      (W.compTrivial hr hq _ (powMap_init θ₀ a s) (fun z hz => hz.2))
  set θ := W.θ with hθdef
  have hθ : R n θ := W.hθ
  obtain ⟨θp, hθp, hθppos, hθpeq⟩ := hB.exists_pos_modify hθ
  have hθ2 : R n (fun x => θ x / 2) :=
    hB.congr (hB.mul _ _ hθ (hB.const (1 / 2))) (fun x => by ring)
  have hθ3 : R n (fun x => 3 * θ x / 2) :=
    hB.congr (hB.mul _ _ (hB.const (3 / 2)) hθ) (fun x => by ring)
  have bneg := rset_succ_base hB (RSet.neg hθ)
  have bpos := rset_succ_base hB (RSet.pos hθ)
  -- the regions in the power coordinate
  let G : Fin 6 → Set (Space (n + 1)) := ![
    {w | θ (Fin.init w) < 0 ∧ w (Fin.last n) ≤ -θ (Fin.init w)},
    {w | θ (Fin.init w) < 0 ∧ -θ (Fin.init w) < w (Fin.last n)},
    {w | θ (Fin.init w) = 0},
    {w | 0 < θ (Fin.init w) ∧ w (Fin.last n) < θ (Fin.init w) / 2},
    {w | 0 < θ (Fin.init w) ∧ 3 * θ (Fin.init w) / 2 < w (Fin.last n)},
    {w | 0 < θ (Fin.init w) ∧ θ (Fin.init w) / 2 ≤ w (Fin.last n) ∧
      w (Fin.last n) ≤ 3 * θ (Fin.init w) / 2}]
  have hG : ∀ i, RSet (R (n + 1)) (G i) := by
    intro i
    fin_cases i
    · refine (bneg.inter (rset_succ_lt_last hB (hB.neg hθ)).compl).congr ?_
      ext w; simp [G, not_lt, -powMap_last]
    · refine (bneg.inter (rset_succ_lt_last hB (hB.neg hθ))).congr ?_
      ext w; simp [G]
    · refine (rset_succ_base hB (RSet.zero hθ)).congr ?_
      ext w; simp [G]
    · refine (bpos.inter (rset_succ_last_lt hB hθ2)).congr ?_
      ext w; simp [G]
    · refine (bpos.inter (rset_succ_lt_last hB hθ3)).congr ?_
      ext w; simp [G]
    · refine ((bpos.inter (rset_succ_last_lt hB hθ2).compl).inter
        (rset_succ_lt_last hB hθ3).compl).congr ?_
      ext w; simp [G, not_lt, and_assoc, -powMap_last]
  set θ' := nearCenter θ₀ a s side θp with hθ'def
  have hθ' : R n θ' := R_nearCenter hB hθ₀ ha hθp hθppos s side
  -- the pieces
  let Pc : Fin 6 → Set (Space (n + 1)) := fun i => sideSet θ₀ side ∩ powMap θ₀ a s ⁻¹' (E ∩ G i)
  have hPc : ∀ i, RSet (R (n + 1)) (Pc i) := fun i =>
    rset_powMap_preimage hB hθ₀ ha hapos hs side (hE.inter (hG i))
  let P : Fin 7 → Set (Space (n + 1)) := fun i =>
    if h6 : (i : ℕ) < 5 then Pc ⟨i, by omega⟩
    else Pc 5 ∩ sideSet θ' (decide ((i : ℕ) = 6))
  have hP : ∀ i, RSet (R (n + 1)) (P i) := by
    intro i
    by_cases h6 : (i : ℕ) < 5
    · simp only [P, h6, dite_true]; exact hPc _
    · simp only [P, h6, dite_false]; exact (hPc 5).inter (rset_sideSet hB hθ' _)
  have hσD : ∀ i, ∀ z ∈ Pc i, powMap θ₀ a s z ∈ E := fun i z hz => hz.2.1
  have hcen : ∀ i, ∀ z ∈ Pc i, z (Fin.last n) ≠ θ₀ (Fin.init z) := fun i z hz => (side_sign hz.1).2
  have mk : ∀ (D : Set (Space (n + 1))) (θn : Space n → ℝ), R n θn →
      RSet (R (n + 1)) D → (∀ z ∈ D, powMap θ₀ a s z ∈ E) →
      (∀ z ∈ D, z (Fin.last n) ≠ θn (Fin.init z)) →
      Nonempty (DistFactor (R n) D (fun z => dist₁ W.θ (powMap θ₀ a s z)) θn) →
      ReducedOn D (fun z => h (powMap θ₀ a s z)) := by
    intro D θn hθn hD hDE hDn ⟨F⟩
    exact ReducedOn.of_writing hD (W.pullback hB (powMap θ₀ a s) (powMap_init θ₀ a s) hDE hθn F
      (Or.inl hDn))
  refine ReducedOn.of_cover P (fun z hz => ?_) (fun i => ?_)
  · -- every point lies in a piece
    obtain ⟨hzs, hzE⟩ := hz
    have hu := powMap_last_pos hapos s hzs
    have hinit := powMap_init θ₀ a s z
    have memPc : ∀ i : Fin 6, powMap θ₀ a s z ∈ G i → z ∈ Pc i := fun i hi => ⟨hzs, hzE, hi⟩
    have hP5 : ∀ i : Fin 7, ∀ hi : (i : ℕ) < 5, P i = Pc ⟨i, by omega⟩ := fun i hi => by
      simp only [P, hi, dite_true]
    rcases lt_trichotomy (θ (Fin.init z)) 0 with hneg | hzero | hpos
    · by_cases h1 : powMap θ₀ a s z (Fin.last n) ≤ -θ (Fin.init z)
      · refine ⟨0, ?_⟩
        rw [hP5 0 (by norm_num)]
        exact memPc 0 (by simp [G, hinit, hneg, h1, -powMap_last])
      · refine ⟨1, ?_⟩
        rw [hP5 1 (by norm_num)]
        exact memPc 1 (by simp [G, hinit, hneg, lt_of_not_ge h1, -powMap_last])
    · refine ⟨2, ?_⟩
      rw [hP5 2 (by norm_num)]
      exact memPc 2 (by simp [G, hinit, hzero, -powMap_last])
    · by_cases h4 : powMap θ₀ a s z (Fin.last n) < θ (Fin.init z) / 2
      · refine ⟨3, ?_⟩
        rw [hP5 3 (by norm_num)]
        exact memPc 3 (by simp [G, hinit, hpos, h4, -powMap_last])
      by_cases h5 : 3 * θ (Fin.init z) / 2 < powMap θ₀ a s z (Fin.last n)
      · refine ⟨4, ?_⟩
        rw [hP5 4 (by norm_num)]
        exact memPc 4 (by simp [G, hinit, hpos, h5, -powMap_last])
      have hz6 : z ∈ Pc 5 := memPc 5 (by simp [G, hinit, hpos, not_lt.mp h4, not_lt.mp h5, -powMap_last])
      -- off the preimage of the center
      have hne' : z (Fin.last n) ≠ θ' (Fin.init z) := by
        intro heq
        apply hne _ hzE
        rw [hinit, powMap_last, ← hθpeq _ hpos]
        have hd : dist₁ θ₀ z = a (Fin.init z) * θp (Fin.init z) ^ (((s⁻¹ : ℚ)) : ℝ) := by
          unfold dist₁
          rw [heq, hθ'def, nearCenter, add_sub_cancel_left, abs_mul, abs_mul, bsign_abs, one_mul,
            abs_of_pos (hapos _), abs_of_pos (Real.rpow_pos_of_pos (hθppos _) _)]
        have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
        rw [hd, mul_div_cancel_left₀ _ (hapos _).ne', Rat.cast_inv,
          Real.rpow_inv_rpow (hθppos _).le hs']
      obtain ⟨σ, hσ⟩ := side_mem θ' hne'
      cases σ
      · exact ⟨5, by simp only [P]; simp; exact ⟨hz6, hσ⟩⟩
      · exact ⟨6, by simp only [P]; simp; exact ⟨hz6, hσ⟩⟩
  · -- a writing on each piece
    by_cases h6 : (i : ℕ) < 5
    · have hPi : P i = Pc ⟨i, by omega⟩ := by simp only [P, h6, dite_true]
      rw [hPi]
      obtain ⟨i, hi⟩ := i
      simp only at h6 ⊢
      have hmem : ∀ z ∈ Pc ⟨i, by omega⟩, z ∈ sideSet θ₀ side ∧
          powMap θ₀ a s z ∈ G ⟨i, by omega⟩ := fun z hz => ⟨hz.1, hz.2.2⟩
      refine mk _ θ₀ hθ₀ (hPc _) (hσD _) (hcen _) ?_
      interval_cases i
      · exact factor_pow_neg_low hB ha hapos hθ fun z hz => by
          obtain ⟨h1, h2⟩ := hmem z hz
          simp [G, powMap_init, -powMap_last] at h2
          exact ⟨h1, h2⟩
      · exact factor_pow_neg_high hB ha hapos hθ fun z hz => by
          obtain ⟨h1, h2⟩ := hmem z hz
          simp [G, powMap_init, -powMap_last] at h2
          exact ⟨h1, h2⟩
      · exact factor_pow_zero hB ha hapos fun z hz => by
          obtain ⟨h1, h2⟩ := hmem z hz
          simp [G, powMap_init, -powMap_last] at h2
          exact ⟨h1, h2⟩
      · exact factor_pow_pos_low hB ha hapos hθ fun z hz => by
          obtain ⟨h1, h2⟩ := hmem z hz
          simp [G, powMap_init, -powMap_last] at h2
          exact ⟨h1, h2⟩
      · exact factor_pow_pos_high hB ha hapos hθ fun z hz => by
          obtain ⟨h1, h2⟩ := hmem z hz
          simp [G, powMap_init, -powMap_last] at h2
          exact ⟨h1, h2⟩
    · have hPi : P i = Pc 5 ∩ sideSet θ' (decide ((i : ℕ) = 6)) := by
        simp only [P, h6, dite_false]
      rw [hPi]
      refine mk _ θ' hθ' ((hPc 5).inter (rset_sideSet hB hθ' _)) (fun z hz => hσD 5 z hz.1)
        (fun z hz => (side_sign hz.2).2) ?_
      refine factor_pow_near hB ha hapos hs hθp hθppos (σ := decide ((i : ℕ) = 6)) fun z hz => ?_
      obtain ⟨⟨h1, -, h2⟩, h3⟩ := hz
      simp [G, powMap_init, -powMap_last] at h2
      exact ⟨h1, (hθpeq _ h2.1).symm, h2.2.1, h2.2.2, h3⟩

/-- Functions reduced on a set stay reduced on its preimage under a power map,
on one side of the center.
Source: refs/lion-rolin-1997-aif-1583.txt:355–368 (propriété 7). -/
theorem ReducedOn.comp_powMap {θ₀ a : Space n → ℝ} (hθ₀ : R n θ₀) (ha : R n a)
    (hapos : ∀ x, 0 < a x) {s : ℚ} (hs : s ≠ 0) (side : Bool)
    {T : Set (Space (n + 1))} {h : Space (n + 1) → ℝ} (hh : ReducedOn T h) :
    ReducedOn (sideSet θ₀ side ∩ powMap θ₀ a s ⁻¹' T) (fun z => h (powMap θ₀ a s z)) := by
  obtain ⟨k, E, hE, hcov, hW⟩ := hh
  refine ReducedOn.of_cover (fun l => sideSet θ₀ side ∩ powMap θ₀ a s ⁻¹' E l) (fun z hz => ?_)
    (fun l => reducedOn_powMap_writing hB hθ₀ ha hapos hs side (hE l) (hW l).some)
  obtain ⟨l, hl⟩ := hcov _ hz.2
  exact ⟨l, hz.1, hl⟩

end

end Hilbert16.SetCells.Reduced
