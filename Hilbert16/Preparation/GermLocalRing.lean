import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Hilbert16.Preparation.Germs
import Hilbert16.Preparation.Statements
/-!
# The local ring of real analytic germs

Constants embed into the analytic germ ring, and evaluation at the origin
retracts this embedding. The ring is local, with maximal ideal consisting
precisely of germs vanishing at the origin.
-/

namespace Hilbert16.Preparation

/-- The embedding of real constants into the real analytic germ ring. -/
def analyticGermConst (n : ℕ) : ℝ →+* AnalyticGerm n where
  toFun c := analyticGermOf (fun _ => c) analyticAt_const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem analyticGermValue_const (n : ℕ) (c : ℝ) :
    analyticGermValue n (analyticGermConst n c) = c := rfl

/-- Evaluation is a retraction of the constant embedding. -/
theorem analyticGermValue_comp_const (n : ℕ) :
    (analyticGermValue n).comp (analyticGermConst n) = RingHom.id ℝ := by
  ext
  rfl

theorem analyticGermConst_injective (n : ℕ) :
    Function.Injective (analyticGermConst n) :=
  (show Function.LeftInverse (analyticGermValue n) (analyticGermConst n)
    from fun _ => rfl).injective

theorem analyticGermValue_surjective (n : ℕ) :
    Function.Surjective (analyticGermValue n) :=
  fun c => ⟨analyticGermConst n c, rfl⟩

instance analyticGermAlgebra (n : ℕ) : Algebra ℝ (AnalyticGerm n) :=
  (analyticGermConst n).toAlgebra

/-- The ring of real analytic germs is local. -/
instance analyticGermLocalRing (n : ℕ) : IsLocalRing (AnalyticGerm n) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro g
  by_cases hg : analyticGermValue n g = 0
  · right
    apply (analyticGerm_isUnit_iff _).mpr
    simp [hg]
  · exact Or.inl ((analyticGerm_isUnit_iff _).mpr hg)

/-- The maximal ideal is the kernel of evaluation at the origin. -/
theorem analyticGermValue_ker (n : ℕ) :
    RingHom.ker (analyticGermValue n) = IsLocalRing.maximalIdeal (AnalyticGerm n) :=
  IsLocalRing.ker_eq_maximalIdeal (analyticGermValue n) (analyticGermValue_surjective n)

@[simp]
theorem analyticGerm_mem_maximalIdeal_iff {n : ℕ} (g : AnalyticGerm n) :
    g ∈ IsLocalRing.maximalIdeal (AnalyticGerm n) ↔ analyticGermValue n g = 0 := by
  rw [← analyticGermValue_ker, RingHom.mem_ker]

end Hilbert16.Preparation
