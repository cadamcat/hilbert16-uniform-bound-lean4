import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Algebra
import Hilbert16.SetCells.Reduced.Claims
import Hilbert16.SetCells.Reduced.CommonCenter
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.TwoCenters
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
/-!
# Sums of reduced functions

Two reduced functions have writings with a common center on the cylinders of
one cover. On each cylinder the space splits into finitely many sets defined
by signs of reduced functions on which one function vanishes or dominates the
other up to a constant: the ratio of the two writings is a monomial in the
distance to the center times a ratio of units, and the units are bounded
above and below. Where `f` dominates, `f + g = f · (1 + g/f)` with `g/f`
bounded, which is reduced by the composition claim.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- The unit of a writing is bounded above and below by positive constants. -/
theorem Writing.V_bounds {P : (Space n → ℝ) → Prop} {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : Writing P C f) :
    ∃ k K : ℝ, 0 < k ∧ ∀ z ∈ C, k ≤ W.V (monoArgs W.θ W.c W.q z) ∧
      W.V (monoArgs W.θ W.c W.q z) ≤ K := by
  have hcpt : IsCompact (closure (monoArgs W.θ W.c W.q '' C)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure W.hbdd.closure
  have hcont : ContinuousOn W.V (closure (monoArgs W.θ W.c W.q '' C)) :=
    fun v hv => (W.hV v (W.hclosure hv)).continuousAt.continuousWithinAt
  by_cases hne : (closure (monoArgs W.θ W.c W.q '' C)).Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := hcpt.exists_isMinOn hne hcont
    obtain ⟨K, hK⟩ := hcpt.exists_bound_of_continuousOn hcont
    refine ⟨W.V v₀, K, W.hVpos _ (W.hclosure hv₀), fun z hz => ?_⟩
    have hmem := subset_closure (mem_image_of_mem (monoArgs W.θ W.c W.q) hz)
    refine ⟨hmin hmem, ?_⟩
    have := hK _ hmem
    rw [Real.norm_eq_abs] at this
    exact le_trans (le_abs_self _) this
  · refine ⟨1, 1, one_pos, fun z hz => ?_⟩
    exact absurd ⟨_, subset_closure (mem_image_of_mem (monoArgs W.θ W.c W.q) hz)⟩ hne

/-- The dominance alternatives on a set. -/
def Dom (f g : Space (n + 1) → ℝ) (S : Set (Space (n + 1))) : Prop :=
  (∀ z ∈ S, f z = 0) ∨ (∀ z ∈ S, g z = 0) ∨
    (∃ K, ∀ z ∈ S, f z ≠ 0 ∧ |g z| ≤ K * |f z|) ∨
    (∃ K, ∀ z ∈ S, g z ≠ 0 ∧ |f z| ≤ K * |g z|)

theorem Dom.mono {f g : Space (n + 1) → ℝ} {S T : Set (Space (n + 1))} (h : Dom f g S)
    (hTS : T ⊆ S) : Dom f g T := by
  rcases h with h | h | ⟨K, h⟩ | ⟨K, h⟩
  · exact Or.inl fun z hz => h z (hTS hz)
  · exact Or.inr (Or.inl fun z hz => h z (hTS hz))
  · exact Or.inr (Or.inr (Or.inl ⟨K, fun z hz => h z (hTS hz)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨K, fun z hz => h z (hTS hz)⟩))

section Steps

variable (hB : ReducedAlgebra (R n))
include hB

/-- Gluing two reduced functions along a sign-defined set one dimension higher. -/
theorem R_succ_ite {T : Set (Space (n + 1))} (hT : RSet (R (n + 1)) T) [DecidablePred (· ∈ T)]
    {a b : Space (n + 1) → ℝ} (ha : R (n + 1) a) (hb : R (n + 1) b) :
    R (n + 1) (fun z => if z ∈ T then a z else b z) := by
  refine R_succ_glue hB (S := ![T, Tᶜ]) (g := ![a, b]) (fun i => by fin_cases i <;> simp [hT, hT.compl])
    (fun i => by fin_cases i <;> simpa) (fun z => ?_) (fun i => ?_)
  · by_cases hz : z ∈ T
    · exact ⟨0, by simpa using hz⟩
    · exact ⟨1, by simpa using hz⟩
  · fin_cases i
    · intro z hz
      have hz' : z ∈ T := by simpa using hz
      simp [hz']
    · intro z hz
      have hz' : z ∉ T := by simpa using hz
      simp [hz']

/-- Where `f` dominates `g`, the sum is reduced. -/
theorem exists_sum_of_dom (hA' : AClaim (n + 1)) {f g : Space (n + 1) → ℝ} (hf : R (n + 1) f)
    (hg : R (n + 1) g) {T : Set (Space (n + 1))} (hT : RSet (R (n + 1)) T) {K : ℝ}
    (hdom : ∀ z ∈ T, f z ≠ 0 ∧ |g z| ≤ K * |f z|) :
    ∃ h, R (n + 1) h ∧ ∀ z ∈ T, h z = f z + g z := by
  classical
  have hfz : RSet (R (n + 1)) {z : Space (n + 1) | f z = 0} := RSet.zero hf
  let f' : Space (n + 1) → ℝ := fun z => if z ∈ {z | f z = 0} then 1 else f z
  have hf' : R (n + 1) f' := R_succ_ite hB hfz (R_succ_const hB 1) hf
  have hf'ne : ∀ z, f' z ≠ 0 := by
    intro z
    by_cases h : f z = 0
    · simp [f', h]
    · simp [f', h]
  let u : Space (n + 1) → ℝ := fun z => if z ∈ T then g z * (f' z)⁻¹ else 0
  have hu : R (n + 1) u :=
    R_succ_ite hB hT (R_succ_mul hB hg (R_succ_inv hB hf' hf'ne)) (R_succ_const hB 0)
  have hubound : ∀ z, |u z| ≤ |K| := by
    intro z
    by_cases hz : z ∈ T
    · obtain ⟨hne, hle⟩ := hdom z hz
      simp only [u, hz, ite_true, f', mem_ofPred_eq, hne, ite_false]
      rw [abs_mul, abs_inv]
      rw [mul_inv_le_iff₀ (abs_pos.mpr hne)]
      exact le_trans hle (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))
    · simp [u, hz]
  have hbdd : Bornology.IsBounded (range fun z (i : Fin 1) => (![u] : Fin 1 → _) i z) := by
    refine isBounded_of_coord |K| ?_
    rintro _ ⟨z, rfl⟩ i
    fin_cases i
    simpa using hubound z
  have h1 := hA' 1 ![u] (fun i => by fin_cases i; simpa) hbdd (fun v => 1 + v 0) univ isOpen_univ
    (subset_univ _) (fun v _ => analyticAt_const.add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt v))
  refine ⟨fun z => f z * (1 + u z), R_succ_mul hB hf (by simpa using h1), fun z hz => ?_⟩
  have hne := (hdom z hz).1
  simp only [u, hz, ite_true, f', mem_ofPred_eq, hne, ite_false]
  field_simp

end Steps

section Steps2

variable (hB : ReducedAlgebra (R n))
include hB

/-- The distance to the center is positive on a set carrying two writings with a
common center and different exponents. -/
theorem dist_pos_of_ne {C : Set (Space (n + 1))} {f g : Space (n + 1) → ℝ}
    (W₁ : Writing (R n) C f) (W₂ : Writing (R n) C g) (hθ : W₂.θ = W₁.θ) (hr : W₁.r ≠ W₂.r)
    {z : Space (n + 1)} (hz : z ∈ C) : 0 < dist₁ W₁.θ z := by
  apply abs_pos.mpr
  apply sub_ne_zero.mpr
  rcases W₁.hcenter with h1 | ⟨hr1, _⟩
  · exact h1 z hz
  rcases W₂.hcenter with h2 | ⟨hr2, _⟩
  · rw [← hθ]; exact h2 z hz
  · exact absurd (hr1.trans hr2.symm) hr

/-- Comparison of the leading monomials gives dominance. -/
theorem dom_of_monomial_le {C : Set (Space (n + 1))} {f g : Space (n + 1) → ℝ}
    (W₁ : Writing (R n) C f) (W₂ : Writing (R n) C g) (hθ : W₂.θ = W₁.θ) {S : Set (Space (n + 1))}
    (hSC : S ⊆ C) (hA : ∀ z ∈ S, W₁.A (Fin.init z) ≠ 0)
    (hle : ∀ z ∈ S, |W₂.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₂.r : ℝ) ≤
      |W₁.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₁.r : ℝ)) :
    ∃ K, ∀ z ∈ S, f z ≠ 0 ∧ |g z| ≤ K * |f z| := by
  obtain ⟨k₁, K₁, hk₁, hb₁⟩ := W₁.V_bounds
  obtain ⟨k₂, K₂, hk₂, hb₂⟩ := W₂.V_bounds
  refine ⟨K₂ / k₁, fun z hz => ?_⟩
  have hzC := hSC hz
  have hf := W₁.heq z hzC
  have hg : g z = W₂.A (Fin.init z) * dist₁ W₁.θ z ^ (W₂.r : ℝ) *
      W₂.V (monoArgs W₂.θ W₂.c W₂.q z) := by
    rw [W₂.heq z hzC, show dist₁ W₂.θ z = dist₁ W₁.θ z by rw [hθ]]
  have hd₁ := W₁.dist_rpow_pos hzC
  have hV₁ := W₁.V_pos hzC
  have hV₂ := W₂.V_pos hzC
  have hfne : f z ≠ 0 := by
    rw [hf]; exact mul_ne_zero (mul_ne_zero (hA z hz) hd₁.ne') hV₁.ne'
  refine ⟨hfne, ?_⟩
  have hk₂K : k₂ ≤ K₂ := le_trans (hb₂ z hzC).1 (hb₂ z hzC).2
  have hd₂ : 0 ≤ dist₁ W₁.θ z ^ (W₂.r : ℝ) := Real.rpow_nonneg (dist₁_nonneg _ _) _
  rw [hf, hg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hd₁, abs_of_nonneg hd₂,
    abs_of_pos hV₁, abs_of_pos hV₂]
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hk₂ hk₂K
  calc |W₂.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₂.r : ℝ) * W₂.V (monoArgs W₂.θ W₂.c W₂.q z)
      ≤ |W₁.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₁.r : ℝ) * K₂ :=
        mul_le_mul (hle z hz) (hb₂ z hzC).2 hV₂.le (by positivity)
    _ ≤ K₂ / k₁ * (|W₁.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₁.r : ℝ) *
        W₁.V (monoArgs W₁.θ W₁.c W₁.q z)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hk₁]
        have h1 := (hb₁ z hzC).1
        have h0 : 0 ≤ |W₁.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₁.r : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h0 hK₂.le)]

/-- Dominance regions for two writings with a common center. -/
theorem dominance_regions {C : Set (Space (n + 1))} {f g : Space (n + 1) → ℝ}
    (W₁ : Writing (R n) C f) (W₂ : Writing (R n) C g) (hθ : W₂.θ = W₁.θ) :
    ∃ (k : ℕ) (T : Fin k → Set (Space (n + 1))), (∀ l, RSet (R (n + 1)) (T l)) ∧
      (∀ z, ∃ l, z ∈ T l) ∧ ∀ l, Dom f g (C ∩ T l) := by
  classical
  have hA₁ := W₁.hA
  have hA₂ := W₂.hA
  have T0 : RSet (R (n + 1)) {z : Space (n + 1) | W₁.A (Fin.init z) = 0} :=
    rset_succ_base hB (RSet.zero hA₁)
  have T1 : RSet (R (n + 1)) {z : Space (n + 1) | W₂.A (Fin.init z) = 0} :=
    rset_succ_base hB (RSet.zero hA₂)
  have hf0 : Dom f g (C ∩ {z | W₁.A (Fin.init z) = 0}) := Or.inl fun z hz => by
    rw [W₁.heq z hz.1, hz.2, zero_mul, zero_mul]
  have hg0 : Dom f g (C ∩ {z | W₂.A (Fin.init z) = 0}) := Or.inr (Or.inl fun z hz => by
    rw [W₂.heq z hz.1, hz.2, zero_mul, zero_mul])
  have hB12 : RSet (R (n + 1)) {z : Space (n + 1) | W₁.A (Fin.init z) ≠ 0 ∧
      W₂.A (Fin.init z) ≠ 0} := by
    refine (T0.compl.inter T1.compl).congr ?_
    ext z; simp
  let S0' : Set (Space (n + 1)) := {z | W₁.A (Fin.init z) = 0}
  let S1' : Set (Space (n + 1)) := {z | W₂.A (Fin.init z) = 0}
  by_cases hr : W₁.r = W₂.r
  · -- equal exponents: compare the coefficients
    let S0 : Set (Space (n + 1)) := {z | W₁.A (Fin.init z) = 0}
    let S1 : Set (Space (n + 1)) := {z | W₂.A (Fin.init z) = 0}
    let S2 : Set (Space (n + 1)) := {z | W₁.A (Fin.init z) ≠ 0 ∧ W₂.A (Fin.init z) ≠ 0} ∩
      {z | Fin.init z ∈ {x | |W₂.A x| ≤ |W₁.A x|}}
    let S3 : Set (Space (n + 1)) := {z | W₁.A (Fin.init z) ≠ 0 ∧ W₂.A (Fin.init z) ≠ 0} ∩
      {z | Fin.init z ∈ {x | |W₁.A x| ≤ |W₂.A x|}}
    have T2 : RSet (R (n + 1)) S2 :=
      hB12.inter (rset_succ_base hB (RSet.le hB (hB.abs hA₂) (hB.abs hA₁)))
    have T3 : RSet (R (n + 1)) S3 :=
      hB12.inter (rset_succ_base hB (RSet.le hB (hB.abs hA₁) (hB.abs hA₂)))
    refine ⟨4, ![S0, S1, S2, S3], fun l => ?_, fun z => ?_, fun l => ?_⟩
    · fin_cases l
      exacts [T0, T1, T2, T3]
    · by_cases h1 : W₁.A (Fin.init z) = 0
      · exact ⟨0, h1⟩
      by_cases h2 : W₂.A (Fin.init z) = 0
      · exact ⟨1, h2⟩
      by_cases h3 : |W₂.A (Fin.init z)| ≤ |W₁.A (Fin.init z)|
      · exact ⟨2, show z ∈ S2 from ⟨⟨h1, h2⟩, h3⟩⟩
      · exact ⟨3, show z ∈ S3 from ⟨⟨h1, h2⟩, (not_le.mp h3).le⟩⟩
    · fin_cases l
      · exact hf0
      · exact hg0
      · show Dom f g (C ∩ S2)
        right; right; left
        refine dom_of_monomial_le hB W₁ W₂ hθ inter_subset_left (fun z hz => hz.2.1.1)
          (fun z hz => ?_)
        rw [← hr]
        exact mul_le_mul_of_nonneg_right hz.2.2 (Real.rpow_nonneg (dist₁_nonneg _ _) _)
      · show Dom f g (C ∩ S3)
        right; right; right
        have hθ' : W₁.θ = W₂.θ := hθ.symm
        refine dom_of_monomial_le hB W₂ W₁ hθ' inter_subset_left (fun z hz => hz.2.1.2)
          (fun z hz => ?_)
        rw [hθ, hr]
        exact mul_le_mul_of_nonneg_right hz.2.2 (Real.rpow_nonneg (dist₁_nonneg _ _) _)
  · -- different exponents: compare the distance with a threshold
    have hs : ((W₂.r : ℝ) - W₁.r) ≠ 0 := by
      intro h; apply hr; exact_mod_cast (sub_eq_zero.mp h).symm
    obtain ⟨a₁, ha₁, ha₁pos, ha₁eq⟩ := hB.exists_pos_modify (hB.abs hA₁)
    obtain ⟨a₂, ha₂, ha₂pos, ha₂eq⟩ := hB.exists_pos_modify (hB.abs hA₂)
    let σ : ℚ := 1 / (W₂.r - W₁.r)
    have hq : R n (fun x => a₁ x * (a₂ x)⁻¹) := hB.mul _ _ ha₁ (hB.inv _ ha₂ (fun x => (ha₂pos x).ne'))
    have hqpos : ∀ x, 0 < a₁ x * (a₂ x)⁻¹ := fun x => mul_pos (ha₁pos x) (inv_pos.mpr (ha₂pos x))
    let τ : Space n → ℝ := fun x => (a₁ x * (a₂ x)⁻¹) ^ (σ : ℝ)
    have hτ : R n τ := hB.rpow _ hq hqpos σ
    have hτpos : ∀ x, 0 < τ x := fun x => Real.rpow_pos_of_pos (hqpos x) _
    have hτs : ∀ x, τ x ^ ((W₂.r : ℝ) - W₁.r) = a₁ x * (a₂ x)⁻¹ := by
      intro x
      rw [← Real.rpow_mul (hqpos x).le]
      have : (σ : ℝ) * ((W₂.r : ℝ) - W₁.r) = 1 := by
        simp only [σ, Rat.cast_div, Rat.cast_one, Rat.cast_sub]
        field_simp
      rw [this, Real.rpow_one]
    let S2 : Set (Space (n + 1)) := {z | W₁.A (Fin.init z) ≠ 0 ∧ W₂.A (Fin.init z) ≠ 0} ∩
      {z | |z (Fin.last n) - W₁.θ (Fin.init z)| ≤ τ (Fin.init z)}
    let S3 : Set (Space (n + 1)) := {z | W₁.A (Fin.init z) ≠ 0 ∧ W₂.A (Fin.init z) ≠ 0} ∩
      {z | |z (Fin.last n) - W₁.θ (Fin.init z)| < τ (Fin.init z)}ᶜ
    have T2 : RSet (R (n + 1)) S2 := hB12.inter (rset_succ_abs_le hB W₁.hθ hτ)
    have T3 : RSet (R (n + 1)) S3 := hB12.inter (rset_succ_abs_lt hB W₁.hθ hτ).compl
    -- the comparison of monomials from a comparison of powers of the distance
    have key : ∀ z ∈ C, W₁.A (Fin.init z) ≠ 0 → W₂.A (Fin.init z) ≠ 0 →
        (dist₁ W₁.θ z ^ ((W₂.r : ℝ) - W₁.r) ≤ τ (Fin.init z) ^ ((W₂.r : ℝ) - W₁.r) →
          |W₂.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₂.r : ℝ) ≤
            |W₁.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₁.r : ℝ)) ∧
        (τ (Fin.init z) ^ ((W₂.r : ℝ) - W₁.r) ≤ dist₁ W₁.θ z ^ ((W₂.r : ℝ) - W₁.r) →
          |W₁.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₁.r : ℝ) ≤
            |W₂.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₂.r : ℝ)) := by
      intro z hz h1 h2
      have hd := dist_pos_of_ne hB W₁ W₂ hθ hr hz
      have hsplit : dist₁ W₁.θ z ^ (W₂.r : ℝ) =
          dist₁ W₁.θ z ^ (W₁.r : ℝ) * dist₁ W₁.θ z ^ ((W₂.r : ℝ) - W₁.r) := by
        rw [← Real.rpow_add hd]; congr 1; ring
      have hd1 := Real.rpow_pos_of_pos hd (W₁.r : ℝ)
      have hA1 : 0 < |W₁.A (Fin.init z)| := abs_pos.mpr h1
      have hA2 : 0 < |W₂.A (Fin.init z)| := abs_pos.mpr h2
      rw [hτs, ha₁eq _ hA1, ha₂eq _ hA2, hsplit]
      constructor
      · intro hle
        calc |W₂.A (Fin.init z)| * (dist₁ W₁.θ z ^ (W₁.r : ℝ) *
              dist₁ W₁.θ z ^ ((W₂.r : ℝ) - W₁.r))
            ≤ |W₂.A (Fin.init z)| * (dist₁ W₁.θ z ^ (W₁.r : ℝ) *
              (|W₁.A (Fin.init z)| * (|W₂.A (Fin.init z)|)⁻¹)) := by gcongr
          _ = |W₁.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₁.r : ℝ) := by field_simp
      · intro hle
        calc |W₁.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₁.r : ℝ)
            = |W₂.A (Fin.init z)| * (dist₁ W₁.θ z ^ (W₁.r : ℝ) *
              (|W₁.A (Fin.init z)| * (|W₂.A (Fin.init z)|)⁻¹)) := by field_simp
          _ ≤ |W₂.A (Fin.init z)| * (dist₁ W₁.θ z ^ (W₁.r : ℝ) *
              dist₁ W₁.θ z ^ ((W₂.r : ℝ) - W₁.r)) := by gcongr
    refine ⟨4, ![S0', S1', S2, S3], fun l => ?_, fun z => ?_, fun l => ?_⟩
    · fin_cases l
      exacts [T0, T1, T2, T3]
    · by_cases h1 : W₁.A (Fin.init z) = 0
      · exact ⟨0, h1⟩
      by_cases h2 : W₂.A (Fin.init z) = 0
      · exact ⟨1, h2⟩
      by_cases h3 : |z (Fin.last n) - W₁.θ (Fin.init z)| ≤ τ (Fin.init z)
      · exact ⟨2, show z ∈ S2 from ⟨⟨h1, h2⟩, h3⟩⟩
      · exact ⟨3, show z ∈ S3 from ⟨⟨h1, h2⟩, fun h => h3 h.le⟩⟩
    · have hd0 : ∀ z ∈ C, 0 ≤ dist₁ W₁.θ z := fun z _ => dist₁_nonneg _ _
      rcases lt_or_gt_of_ne hs with hneg | hpos
      · fin_cases l
        · exact hf0
        · exact hg0
        · show Dom f g (C ∩ S2)
          right; right; right
          refine dom_of_monomial_le hB W₂ W₁ hθ.symm inter_subset_left (fun z hz => hz.2.1.2)
            (fun z hz => ?_)
          rw [hθ]
          refine (key z hz.1 hz.2.1.1 hz.2.1.2).2 ?_
          have hd := dist_pos_of_ne hB W₁ W₂ hθ hr hz.1
          exact Real.rpow_le_rpow_of_nonpos hd hz.2.2 hneg.le
        · show Dom f g (C ∩ S3)
          right; right; left
          refine dom_of_monomial_le hB W₁ W₂ hθ inter_subset_left (fun z hz => hz.2.1.1)
            (fun z hz => ?_)
          refine (key z hz.1 hz.2.1.1 hz.2.1.2).1 ?_
          exact Real.rpow_le_rpow_of_nonpos (hτpos _) (not_lt.mp hz.2.2) hneg.le
      · fin_cases l
        · exact hf0
        · exact hg0
        · show Dom f g (C ∩ S2)
          right; right; left
          refine dom_of_monomial_le hB W₁ W₂ hθ inter_subset_left (fun z hz => hz.2.1.1)
            (fun z hz => ?_)
          refine (key z hz.1 hz.2.1.1 hz.2.1.2).1 ?_
          exact Real.rpow_le_rpow (hd0 z hz.1) hz.2.2 hpos.le
        · show Dom f g (C ∩ S3)
          right; right; right
          refine dom_of_monomial_le hB W₂ W₁ hθ.symm inter_subset_left (fun z hz => hz.2.1.2)
            (fun z hz => ?_)
          rw [hθ]
          refine (key z hz.1 hz.2.1.1 hz.2.1.2).2 ?_
          exact Real.rpow_le_rpow (hτpos _).le (not_lt.mp hz.2.2) hpos.le

/-- Sums of reduced functions one dimension higher, given the composition claim. -/
theorem R_succ_add_of_aClaim (hA' : AClaim (n + 1)) {f g : Space (n + 1) → ℝ}
    (hf : R (n + 1) f) (hg : R (n + 1) g) : R (n + 1) (fun z => f z + g z) := by
  classical
  obtain ⟨k, D, hD, hcov, hCW⟩ := exists_common_center hB ![f, g]
    (fun i => by fin_cases i <;> simpa)
  have hreg (j : Fin k) : ∃ (kk : ℕ) (T : Fin kk → Set (Space (n + 1))),
      (∀ l, RSet (R (n + 1)) (T l)) ∧ (∀ z, ∃ l, z ∈ T l) ∧ ∀ l, Dom f g (D j ∩ T l) := by
    let CW := (hCW j).some
    let W₁ := (CW.W 0).congr (g := f) (fun z _ => by simp)
    let W₂ := (CW.W 1).congr (g := g) (fun z _ => by simp)
    exact dominance_regions hB W₁ W₂ ((CW.hW 1).trans (CW.hW 0).symm)
  choose kk T hT hTcov hTdom using hreg
  have hpiece (j : Fin k) (l : Fin (kk j)) : ∃ h, R (n + 1) h ∧
      ∀ z ∈ D j ∩ T j l, h z = f z + g z := by
    have hS : RSet (R (n + 1)) (D j ∩ T j l) := (rset_succ_of_rcyl hB (hD j)).inter (hT j l)
    rcases hTdom j l with h0 | h0 | ⟨K, hK⟩ | ⟨K, hK⟩
    · exact ⟨g, hg, fun z hz => by rw [h0 z hz, zero_add]⟩
    · exact ⟨f, hf, fun z hz => by rw [h0 z hz, add_zero]⟩
    · exact exists_sum_of_dom hB hA' hf hg hS hK
    · obtain ⟨h, hh, heq⟩ := exists_sum_of_dom hB hA' hg hf hS hK
      exact ⟨h, hh, fun z hz => by rw [heq z hz, add_comm]⟩
  choose h hh heq using hpiece
  let ι := Σ j, Fin (kk j)
  let e := Fintype.equivFin ι
  refine R_succ_glue hB (S := fun t => D (e.symm t).1 ∩ T (e.symm t).1 (e.symm t).2)
    (g := fun t => h (e.symm t).1 (e.symm t).2)
    (fun t => (rset_succ_of_rcyl hB (hD _)).inter (hT _ _)) (fun t => hh _ _) (fun z => ?_)
    (fun t z hz => (heq _ _ z hz).symm)
  obtain ⟨j, hj⟩ := hcov z
  obtain ⟨l, hl⟩ := hTcov j z
  refine ⟨e ⟨j, l⟩, ?_⟩
  show z ∈ D (e.symm (e ⟨j, l⟩)).1 ∩ T (e.symm (e ⟨j, l⟩)).1 (e.symm (e ⟨j, l⟩)).2
  rw [Equiv.symm_apply_apply]
  exact ⟨hj, hl⟩

end Steps2

end Hilbert16.SetCells.Reduced
