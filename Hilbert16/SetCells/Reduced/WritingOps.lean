import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.Writing
/-!
# Operations on prepared writings

Products of writings with a common center, inverses and rational powers of
writings, and the collapse of a writing on a graph to a writing with zero
exponents around any center. Reduced coefficients that are positive or
nonzero only where needed are replaced by everywhere positive or nonzero
reduced functions by gluing along their sign sets.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

namespace ReducedAlgebra

variable {n : ℕ} {P : (Space n → ℝ) → Prop}

/-- Gluing two reduced functions along a sign-defined set and its complement. -/
theorem ite (hP : ReducedAlgebra P) {T : Set (Space n)} (hT : RSet P T) {f g : Space n → ℝ}
    (hf : P f) (hg : P g) [DecidablePred (· ∈ T)] :
    P (fun x => if x ∈ T then f x else g x) := by
  refine hP.glue 2 ![T, Tᶜ] ![f, g] (fun i => by fin_cases i <;> simp [hT, hT.compl])
    (fun i => by fin_cases i <;> simp [hf, hg]) (fun x => ?_) _ (fun i => ?_)
  · by_cases hx : x ∈ T
    · exact ⟨0, by simpa using hx⟩
    · exact ⟨1, by simpa using hx⟩
  · fin_cases i
    · intro x hx
      have hx' : x ∈ T := by simpa using hx
      simp [hx']
    · intro x hx
      have hx' : x ∉ T := by simpa using hx
      simp [hx']

theorem abs (hP : ReducedAlgebra P) {f : Space n → ℝ} (hf : P f) : P (fun x => |f x|) := by
  classical
  have h := hP.ite (RSet.neg hf) (hP.neg hf) hf
  refine hP.congr h (fun x => ?_)
  by_cases hx : f x < 0
  · simp [hx, abs_of_neg hx]
  · simp [hx, abs_of_nonneg (not_lt.mp hx)]

/-- A reduced function equal to `f` where `f` is positive and positive everywhere. -/
theorem exists_pos_modify (hP : ReducedAlgebra P) {f : Space n → ℝ} (hf : P f) :
    ∃ g, P g ∧ (∀ x, 0 < g x) ∧ ∀ x, 0 < f x → g x = f x := by
  classical
  refine ⟨fun x => if x ∈ {x | 0 < f x} then f x else 1, hP.ite (RSet.pos hf) hf (hP.const 1),
    fun x => ?_, fun x hx => by simp [hx]⟩
  by_cases hx : 0 < f x
  · simp [hx]
  · simp [hx]

/-- A reduced function equal to `f` where `f` is nonzero and nonzero everywhere. -/
theorem exists_ne_modify (hP : ReducedAlgebra P) {f : Space n → ℝ} (hf : P f) :
    ∃ g, P g ∧ (∀ x, g x ≠ 0) ∧ ∀ x, f x ≠ 0 → g x = f x := by
  classical
  refine ⟨fun x => if x ∈ {x | f x = 0} then 1 else f x, hP.ite (RSet.zero hf) (hP.const 1) hf,
    fun x => ?_, fun x hx => by simp [hx]⟩
  by_cases hx : f x = 0
  · simp [hx]
  · simp [hx]

end ReducedAlgebra

variable {n : ℕ} {P : (Space n → ℝ) → Prop}

theorem Writing.args_mem_O {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : Writing P C f) {z : Space (n + 1)} (hz : z ∈ C) : monoArgs W.θ W.c W.q z ∈ W.O :=
  W.hclosure (subset_closure (mem_image_of_mem _ hz))

theorem Writing.V_pos {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : Writing P C f) {z : Space (n + 1)} (hz : z ∈ C) : 0 < W.V (monoArgs W.θ W.c W.q z) :=
  W.hVpos _ (W.args_mem_O hz)

/-- The power of the distance in a writing is positive. -/
theorem Writing.dist_rpow_pos {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : Writing P C f) {z : Space (n + 1)} (hz : z ∈ C) : 0 < dist₁ W.θ z ^ (W.r : ℝ) := by
  rcases W.hcenter with hne | ⟨hr, _⟩
  · exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hne z hz))) _
  · simp [hr]

/-- The inverse of a nonvanishing function with a writing has a writing. -/
noncomputable def Writing.inv (hP : ReducedAlgebra P) {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : Writing P C f) (hf : ∀ z ∈ C, f z ≠ 0) :
    Writing P C (fun z => (f z)⁻¹) :=
  let hm := hP.exists_ne_modify W.hA
  { θ := W.θ
    A := fun x => (hm.choose x)⁻¹
    r := -W.r
    M := W.M
    c := W.c
    q := W.q
    V := fun v => (W.V v)⁻¹
    O := W.O
    hθ := W.hθ
    hA := hP.inv _ hm.choose_spec.1 hm.choose_spec.2.1
    hc := W.hc
    hO := W.hO
    hV := fun v hv => (W.hV v hv).inv (W.hVpos v hv).ne'
    hVpos := fun v hv => inv_pos.mpr (W.hVpos v hv)
    hbdd := W.hbdd
    hclosure := W.hclosure
    hcenter := W.hcenter.imp id (fun ⟨hr, hq⟩ => ⟨by rw [hr]; rfl, hq⟩)
    heq := fun z hz => by
      have hA : W.A (Fin.init z) ≠ 0 := by
        intro h0
        apply hf z hz
        rw [W.heq z hz, h0, zero_mul, zero_mul]
      rw [W.heq z hz, hm.choose_spec.2.2 _ hA, Rat.cast_neg,
        Real.rpow_neg (dist₁_nonneg _ _), mul_inv, mul_inv] }

/-- A rational power of a positive function with a writing has a writing. -/
noncomputable def Writing.rpow (hP : ReducedAlgebra P) {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : Writing P C f) (hf : ∀ z ∈ C, 0 < f z) (t : ℚ) :
    Writing P C (fun z => f z ^ (t : ℝ)) :=
  let hm := hP.exists_pos_modify W.hA
  { θ := W.θ
    A := fun x => hm.choose x ^ (t : ℝ)
    r := W.r * t
    M := W.M
    c := W.c
    q := W.q
    V := fun v => W.V v ^ (t : ℝ)
    O := W.O
    hθ := W.hθ
    hA := hP.rpow _ hm.choose_spec.1 hm.choose_spec.2.1 t
    hc := W.hc
    hO := W.hO
    hV := fun v hv => analyticAt_rpow_of_pos (W.hV v hv) (W.hVpos v hv) _
    hVpos := fun v hv => Real.rpow_pos_of_pos (W.hVpos v hv) _
    hbdd := W.hbdd
    hclosure := W.hclosure
    hcenter := W.hcenter.imp id (fun ⟨hr, hq⟩ => ⟨by rw [hr, zero_mul], hq⟩)
    heq := fun z hz => by
      have hA : 0 < W.A (Fin.init z) := by
        have h := hf z hz
        rw [W.heq z hz] at h
        exact pos_of_mul_pos_left (pos_of_mul_pos_left h (W.V_pos hz).le)
          (W.dist_rpow_pos hz).le
      rw [W.heq z hz, hm.choose_spec.2.2 _ hA, Rat.cast_mul,
        Real.mul_rpow (mul_nonneg hA.le (W.dist_rpow_pos hz).le) (W.V_pos hz).le,
        Real.mul_rpow hA.le (W.dist_rpow_pos hz).le, ← Real.rpow_mul (dist₁_nonneg _ _)] }

/-- The product of two writings with the same center. -/
noncomputable def Writing.mul {C : Set (Space (n + 1))} (hP : ReducedAlgebra P)
    {f g : Space (n + 1) → ℝ} (W₁ : Writing P C f) (W₂ : Writing P C g) (hθ : W₂.θ = W₁.θ) :
    Writing P C (fun z => f z * g z) where
  θ := W₁.θ
  A := fun x => W₁.A x * W₂.A x
  r := W₁.r + W₂.r
  M := W₁.M + W₂.M
  c := Fin.append W₁.c W₂.c
  q := Fin.append W₁.q W₂.q
  V := fun v => W₁.V (lb v) * W₂.V (rb v)
  O := lb ⁻¹' W₁.O ∩ rb ⁻¹' W₂.O
  hθ := W₁.hθ
  hA := hP.mul _ _ W₁.hA W₂.hA
  hc := fun j => Fin.addCases (fun i => by simpa using W₁.hc i)
    (fun i => by simpa using W₂.hc i) j
  hO := (W₁.hO.preimage (lbCLM W₁.M W₂.M).continuous).inter
    (W₂.hO.preimage (rbCLM W₁.M W₂.M).continuous)
  hV := fun v hv => ((W₁.hV _ hv.1).comp ((lbCLM W₁.M W₂.M).analyticAt v)).mul
    ((W₂.hV _ hv.2).comp ((rbCLM W₁.M W₂.M).analyticAt v))
  hVpos := fun v hv => mul_pos (W₁.hVpos _ hv.1) (W₂.hVpos _ hv.2)
  hbdd := by
    obtain ⟨K₁, hK₁⟩ := coord_bound W₁.hbdd
    obtain ⟨K₂, hK₂⟩ := coord_bound W₂.hbdd
    refine isBounded_of_coord (max K₁ K₂) ?_
    rintro _ ⟨z, hz, rfl⟩ j
    rw [monoArgs_append]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]
      exact le_trans (hK₁ _ (mem_image_of_mem _ hz) i) (le_max_left _ _)
    · simp only [Fin.append_right]
      have := hK₂ _ (mem_image_of_mem _ hz) i
      rw [hθ] at this
      exact le_trans this (le_max_right _ _)
  hclosure := by
    intro v hv
    refine ⟨W₁.hclosure ?_, W₂.hclosure ?_⟩
    · refine map_mem_closure (lbCLM W₁.M W₂.M).continuous hv ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [monoArgs_append]
      exact ⟨z, hz, (lb_append _ _).symm⟩
    · refine map_mem_closure (rbCLM W₁.M W₂.M).continuous hv ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [monoArgs_append]
      refine ⟨z, hz, ?_⟩
      show monoArgs W₂.θ W₂.c W₂.q z = rb (Fin.append _ _)
      rw [rb_append, hθ]
  hcenter := by
    rcases W₁.hcenter with h1 | ⟨hr1, hq1⟩
    · exact Or.inl h1
    rcases W₂.hcenter with h2 | ⟨hr2, hq2⟩
    · exact Or.inl (fun z hz => by rw [← hθ]; exact h2 z hz)
    · refine Or.inr ⟨by rw [hr1, hr2, add_zero], fun j => Fin.addCases (fun i => ?_)
        (fun i => ?_) j⟩
      · simpa using hq1 i
      · simpa using hq2 i
  heq := fun z hz => by
    rw [W₁.heq z hz, W₂.heq z hz, monoArgs_append, lb_append, rb_append, hθ, Rat.cast_add]
    have hpow : dist₁ W₁.θ z ^ ((W₁.r : ℝ) + (W₂.r : ℝ)) =
        dist₁ W₁.θ z ^ (W₁.r : ℝ) * dist₁ W₁.θ z ^ (W₂.r : ℝ) := by
      rcases W₁.hcenter with h1 | ⟨hr1, _⟩
      · exact Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr (h1 z hz))) _ _
      rcases W₂.hcenter with h2 | ⟨hr2, _⟩
      · rw [← hθ]
        exact Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr (h2 z hz))) _ _
      · simp [hr1, hr2]
    rw [hpow]
    ring

end Hilbert16.SetCells.Reduced
