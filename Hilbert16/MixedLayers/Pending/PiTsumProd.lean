import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Logic.Equiv.Fin.Basic
/-!
# Sums of products over finite tuples
-/

noncomputable section

namespace Hilbert16.MixedLayers

open scoped ENNReal

/- Proof sketch. Induct on `r`. Split a tuple using `Fin.consEquiv`, split its
finite product with `finSuccEquiv` and `Fintype.prod_option`, then separate the
two sums with `ENNReal.tsum_prod` and the scalar tsum multiplication lemmas. -/
/-- The sum over all `r`-tuples of a product of one weight per entry is the
`r`-th power of the single-entry sum. -/
theorem ennreal_tsum_pi_prod {A : Type*} (r : ℕ) (u : A → ℝ≥0∞) :
    ∑' f : Fin r → A, ∏ i, u (f i) = (∑' a, u a) ^ r := by
  induction r with
  | zero =>
      simp
  | succ r ih =>
      let e : A × (Fin r → A) ≃ (Fin (r + 1) → A) :=
        Fin.consEquiv (fun _ : Fin (r + 1) => A)
      calc
        ∑' f : Fin (r + 1) → A, ∏ i, u (f i)
            = ∑' p : A × (Fin r → A), ∏ i, u (e p i) := by
                rw [← e.tsum_eq (fun f : Fin (r + 1) → A => ∏ i, u (f i))]
        _ = ∑' a : A, ∑' g : Fin r → A, u a * ∏ i, u (g i) := by
              rw [ENNReal.tsum_prod']
              apply tsum_congr
              intro a
              apply tsum_congr
              intro g
              simp only [e, Fin.consEquiv_apply]
              calc
                ∏ j : Fin (r + 1),
                    u (Fin.cons (α := fun _ : Fin (r + 1) => A) a g j) =
                    ∏ j : Option (Fin r),
                      u (Fin.cons (α := fun _ : Fin (r + 1) => A) a g
                        ((finSuccEquiv r).symm j)) :=
                  Fintype.prod_equiv (e := finSuccEquiv r)
                    (f := fun j : Fin (r + 1) =>
                      u (Fin.cons (α := fun _ : Fin (r + 1) => A) a g j))
                    (g := fun j : Option (Fin r) =>
                      u (Fin.cons (α := fun _ : Fin (r + 1) => A) a g
                        ((finSuccEquiv r).symm j)))
                    (by
                      intro j
                      change u (Fin.cons (α := fun _ : Fin (r + 1) => A) a g j) =
                        u (Fin.cons (α := fun _ : Fin (r + 1) => A) a g
                          ((finSuccEquiv r).symm ((finSuccEquiv r) j)))
                      exact congrArg (fun x : Fin (r + 1) =>
                        u (Fin.cons (α := fun _ : Fin (r + 1) => A) a g x))
                        ((finSuccEquiv r).symm_apply_apply j).symm)
                _ = u a * ∏ j : Fin r, u (g j) := by
                  rw [Fintype.prod_option]
                  simp
        _ = ∑' a : A, u a * (∑' g : Fin r → A, ∏ i, u (g i)) := by
              apply tsum_congr
              intro a
              exact ENNReal.tsum_mul_left
        _ = (∑' a : A, u a) * (∑' g : Fin r → A, ∏ i, u (g i)) :=
              ENNReal.tsum_mul_right
        _ = (∑' a : A, u a) ^ (r + 1) := by
              rw [ih, pow_succ']

end Hilbert16.MixedLayers
