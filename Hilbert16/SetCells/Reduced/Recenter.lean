import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
/-!
# Recentering prepared writings

A factorization of a distance whose unit is affine in one monomial argument
bounded away from the zero of the affine function; recentering a writing
along such a factorization; and the collapse of a writing on a graph of a
reduced function to a writing with zero exponents around any center.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ} {P : (Space n → ℝ) → Prop}

/-- A factorization with unit `α + β · v` in one bounded monomial argument `v`. -/
noncomputable def DistFactor.affine {D : Set (Space (n + 1))} {d : Space (n + 1) → ℝ}
    {θ' : Space n → ℝ} (lam : Space n → ℝ) (hlam : P lam) (hlampos : ∀ x, 0 < lam x) (s : ℚ)
    (c : Space n → ℝ) (hc : P c) (q : ℚ) (α β κ K : ℝ) (hκ : 0 < κ)
    (hbound : ∀ z ∈ D, |c (Fin.init z) * dist₁ θ' z ^ (q : ℝ)| ≤ K)
    (hlow : ∀ z ∈ D, κ ≤ α + β * (c (Fin.init z) * dist₁ θ' z ^ (q : ℝ)))
    (heq : ∀ z ∈ D, d z = lam (Fin.init z) * dist₁ θ' z ^ (s : ℝ) *
      (α + β * (c (Fin.init z) * dist₁ θ' z ^ (q : ℝ)))) :
    DistFactor P D d θ' where
  lam := lam
  s := s
  M := 1
  c := fun _ => c
  q := fun _ => q
  E := fun v => α + β * v 0
  O := {v | κ / 2 < α + β * v 0}
  hlam := hlam
  hlampos := hlampos
  hc := fun _ => hc
  hO := isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (continuous_apply 0)))
  hE := fun v _ => analyticAt_const.add (analyticAt_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt v))
  hEpos := fun v hv => lt_trans (half_pos hκ) hv
  hbdd := isBounded_of_coord K (by
    rintro _ ⟨z, hz, rfl⟩ j
    fin_cases j
    exact hbound z hz)
  hclosure := by
    have hcl : IsClosed {v : Space 1 | κ ≤ α + β * v 0} :=
      isClosed_le continuous_const (continuous_const.add (continuous_const.mul (continuous_apply 0)))
    refine (closure_minimal ?_ hcl).trans (fun v hv => lt_of_lt_of_le (half_lt_self hκ) hv)
    rintro _ ⟨z, hz, rfl⟩
    exact hlow z hz
  heq := fun z hz => by
    rw [heq z hz]
    rfl

/-- The trivial factorization of a distance equal to the distance to the new center. -/
def DistFactor.ofEq (hP : ReducedAlgebra P) {D : Set (Space (n + 1))}
    {d : Space (n + 1) → ℝ} {θ' : Space n → ℝ} (h : ∀ z ∈ D, d z = dist₁ θ' z) :
    DistFactor P D d θ' where
  lam := fun _ => 1
  s := 1
  M := 0
  c := Fin.elim0
  q := Fin.elim0
  E := fun _ => 1
  O := univ
  hlam := hP.const 1
  hlampos := fun _ => one_pos
  hc := fun j => Fin.elim0 j
  hO := isOpen_univ
  hE := fun _ _ => analyticAt_const
  hEpos := fun _ _ => one_pos
  hbdd := (Set.toFinite _).isBounded
  hclosure := subset_univ _
  heq := fun z hz => by simp [h z hz]

/-- Recentering a writing along a factorization of its distance. -/
noncomputable def Writing.recenter (hP : ReducedAlgebra P) {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : Writing P C f) {θ' : Space n → ℝ} (hθ' : P θ')
    (F : DistFactor P C (fun z => dist₁ W.θ z) θ')
    (hne : ∀ z ∈ C, z (Fin.last n) ≠ θ' (Fin.init z)) : Writing P C f :=
  W.pullback hP id (fun _ => rfl) (fun _ hz => hz) hθ' F (Or.inl hne)

theorem Writing.recenter_θ (hP : ReducedAlgebra P) {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : Writing P C f) {θ' : Space n → ℝ} (hθ' : P θ')
    (F : DistFactor P C (fun z => dist₁ W.θ z) θ')
    (hne : ∀ z ∈ C, z (Fin.last n) ≠ θ' (Fin.init z)) : (W.recenter hP hθ' F hne).θ = θ' := rfl

/-- On a graph, a writing collapses to zero exponents around any center. -/
noncomputable def Writing.collapse (hP : ReducedAlgebra P) {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : Writing P C f) {φ : Space n → ℝ} (hφ : P φ)
    (hgraph : ∀ z ∈ C, z (Fin.last n) = φ (Fin.init z)) {θ' : Space n → ℝ} (hθ' : P θ') :
    Writing P C f :=
  let g := fun x => |φ x - W.θ x|
  have hg : P g := hP.abs (hP.sub hφ W.hθ)
  let hm := hP.exists_pos_modify hg
  let ĝ := hm.choose
  have hpow : ∀ z ∈ C, ∀ e : ℚ, (e = W.r ∨ ∃ j, e = W.q j) →
      dist₁ W.θ z ^ (e : ℝ) = ĝ (Fin.init z) ^ (e : ℝ) := by
    intro z hz e he
    have hd : dist₁ W.θ z = g (Fin.init z) := by simp only [dist₁, g, hgraph z hz]
    by_cases hpos : 0 < g (Fin.init z)
    · rw [hd]
      exact (congrArg (fun t => t ^ (e : ℝ)) (hm.choose_spec.2.2 _ hpos)).symm
    · have h0 : g (Fin.init z) = 0 := le_antisymm (not_lt.mp hpos) (abs_nonneg _)
      rcases W.hcenter with hne | ⟨hr, hq⟩
      · exfalso
        apply hne z hz
        rw [hgraph z hz]
        exact sub_eq_zero.mp (abs_eq_zero.mp h0)
      · have he0 : e = 0 := by
          rcases he with rfl | ⟨j, rfl⟩
          · exact hr
          · exact hq j
        simp [he0]
  { θ := θ'
    A := fun x => W.A x * ĝ x ^ (W.r : ℝ)
    r := 0
    M := W.M
    c := fun j x => W.c j x * ĝ x ^ (W.q j : ℝ)
    q := fun _ => 0
    V := W.V
    O := W.O
    hθ := hθ'
    hA := hP.mul _ _ W.hA (hP.rpow _ hm.choose_spec.1 hm.choose_spec.2.1 _)
    hc := fun j => hP.mul _ _ (W.hc j) (hP.rpow _ hm.choose_spec.1 hm.choose_spec.2.1 _)
    hO := W.hO
    hV := W.hV
    hVpos := W.hVpos
    hbdd := by
      have himg : monoArgs θ' (fun j x => W.c j x * ĝ x ^ (W.q j : ℝ)) (fun _ => 0) '' C =
          monoArgs W.θ W.c W.q '' C := by
        refine image_congr (fun z hz => funext fun j => ?_)
        simp only [monoArgs, Rat.cast_zero, Real.rpow_zero, mul_one]
        rw [hpow z hz _ (Or.inr ⟨j, rfl⟩)]
      rw [himg]
      exact W.hbdd
    hclosure := by
      have himg : monoArgs θ' (fun j x => W.c j x * ĝ x ^ (W.q j : ℝ)) (fun _ => 0) '' C =
          monoArgs W.θ W.c W.q '' C := by
        refine image_congr (fun z hz => funext fun j => ?_)
        simp only [monoArgs, Rat.cast_zero, Real.rpow_zero, mul_one]
        rw [hpow z hz _ (Or.inr ⟨j, rfl⟩)]
      rw [himg]
      exact W.hclosure
    hcenter := Or.inr ⟨rfl, fun _ => rfl⟩
    heq := fun z hz => by
      rw [W.heq z hz, hpow z hz _ (Or.inl rfl)]
      have hargs : monoArgs W.θ W.c W.q z =
          monoArgs θ' (fun j x => W.c j x * ĝ x ^ (W.q j : ℝ)) (fun _ => 0) z := by
        funext j
        simp only [monoArgs, Rat.cast_zero, Real.rpow_zero, mul_one]
        rw [hpow z hz _ (Or.inr ⟨j, rfl⟩)]
      rw [hargs]
      simp }

theorem Writing.collapse_θ (hP : ReducedAlgebra P) {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : Writing P C f) {φ : Space n → ℝ} (hφ : P φ)
    (hgraph : ∀ z ∈ C, z (Fin.last n) = φ (Fin.init z)) {θ' : Space n → ℝ} (hθ' : P θ') :
    (W.collapse hP hφ hgraph hθ').θ = θ' := rfl

end Hilbert16.SetCells.Reduced
