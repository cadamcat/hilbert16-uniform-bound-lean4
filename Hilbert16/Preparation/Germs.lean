import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Topology.Germ
import Hilbert16.Preparation.Statements
/-!
# Real analytic germs at the origin

Real analytic germs form a subring of the ring of all function germs. Evaluation
at the origin is a ring homomorphism, and detects precisely the invertible germs.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- The subring of germs represented by a real analytic function at the origin. -/
def analyticGermRing (n : ℕ) : Subring (Germ (𝓝 (0 : Space n)) ℝ) where
  carrier := {g | ∃ f : Space n → ℝ, AnalyticAt ℝ f 0 ∧
    (f : Germ (𝓝 (0 : Space n)) ℝ) = g}
  zero_mem' := ⟨0, analyticAt_const, rfl⟩
  one_mem' := ⟨1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩

/-- Real analytic germs at the origin of a finite dimensional real space. -/
abbrev AnalyticGerm (n : ℕ) := analyticGermRing n

/-- The analytic germ represented by an analytic function. -/
def analyticGermOf {n : ℕ} (f : Space n → ℝ) (hf : AnalyticAt ℝ f 0) :
    AnalyticGerm n := ⟨f, f, hf, rfl⟩

/-- Equality of analytic germs is equality on a neighborhood of the origin. -/
theorem analyticGermOf_eq_iff {n : ℕ} (f g : Space n → ℝ)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    analyticGermOf f hf = analyticGermOf g hg ↔ f =ᶠ[𝓝 (0 : Space n)] g := by
  exact Subtype.ext_iff.trans Germ.coe_eq

/-- Evaluation of an analytic germ at its base point. -/
def analyticGermValue (n : ℕ) : AnalyticGerm n →+* ℝ :=
  Germ.valueRingHom.comp (analyticGermRing n).subtype

@[simp]
theorem analyticGermValue_of {n : ℕ} (f : Space n → ℝ) (hf : AnalyticAt ℝ f 0) :
    analyticGermValue n (analyticGermOf f hf) = f 0 := rfl

/-- An analytic germ is invertible exactly when it does not vanish at the origin. -/
theorem analyticGerm_isUnit_iff {n : ℕ} (g : AnalyticGerm n) :
    IsUnit g ↔ analyticGermValue n g ≠ 0 := by
  constructor
  · intro hg
    exact isUnit_iff_ne_zero.mp (hg.map (analyticGermValue n))
  · rcases g with ⟨g, f, hf, rfl⟩
    intro hval
    change f 0 ≠ 0 at hval
    let invGerm : AnalyticGerm n := analyticGermOf f⁻¹ (hf.inv hval)
    have hmul : analyticGermOf f hf * invGerm = 1 := by
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      filter_upwards [hf.continuousAt.eventually_ne hval] with x hx
      exact mul_inv_cancel₀ hx
    exact ⟨⟨analyticGermOf f hf, invGerm, hmul, by simpa [mul_comm] using hmul⟩, rfl⟩

end Hilbert16.Preparation
