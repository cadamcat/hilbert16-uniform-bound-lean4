import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Hilbert16.Blueprint.Elimination.CommonDomains.RootTube
import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-!
# Source and unknown blocks

The coordinates of `ℝ^(n+p)` split into a source block and an unknown block.
The block projections and inclusions are continuous linear maps of norm at
most one for the sup norm.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplayAux

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n p : ℕ}

/-- Inclusion of the source block. -/
def srcIncl (n p : ℕ) : Space n →L[ℝ] Space (n + p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => Fin.append a (0 : Space p)
      map_add' := fun a b => by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      map_smul' := fun c a => by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }

/-- Inclusion of the unknown block. -/
def unkIncl (n p : ℕ) : Space p →L[ℝ] Space (n + p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b => Fin.append (0 : Space n) b
      map_add' := fun a b => by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      map_smul' := fun c a => by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }

/-- Projection to the source block. -/
def srcProj (n p : ℕ) : Space (n + p) →L[ℝ] Space n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castAdd p j)

/-- Projection to the unknown block. -/
def unkProj (n p : ℕ) : Space (n + p) →L[ℝ] Space p :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd n j)

@[simp] theorem srcIncl_apply (a : Space n) : srcIncl n p a = Fin.append a (0 : Space p) := rfl
@[simp] theorem unkIncl_apply (b : Space p) : unkIncl n p b = Fin.append (0 : Space n) b := rfl
@[simp] theorem srcProj_apply (z : Space (n + p)) : srcProj n p z = sourceBlock z := rfl
@[simp] theorem unkProj_apply (z : Space (n + p)) : unkProj n p z = unknownBlock z := rfl

@[simp] theorem sourceBlock_append (a : Space n) (b : Space p) :
    sourceBlock (Fin.append a b) = a := by
  funext j; simp [sourceBlock]

@[simp] theorem unknownBlock_append (a : Space n) (b : Space p) :
    unknownBlock (Fin.append a b) = b := by
  funext j; simp [unknownBlock]

theorem append_blocks (z : Space (n + p)) : Fin.append (sourceBlock z) (unknownBlock z) = z :=
  Fin.append_castAdd_natAdd

theorem append_eq_add (a : Space n) (b : Space p) :
    Fin.append a b = srcIncl n p a + unkIncl n p b := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem append_sub_append (a a' : Space n) (b b' : Space p) :
    Fin.append a b - Fin.append a' b' = Fin.append (a - a') (b - b') := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem norm_append_le (a : Space n) (b : Space p) :
    ‖Fin.append a b‖ ≤ max ‖a‖ ‖b‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact (norm_le_pi_norm a j).trans (le_max_left _ _)
  · simp only [Fin.append_right]; exact (norm_le_pi_norm b j).trans (le_max_right _ _)

theorem norm_sourceBlock_le (z : Space (n + p)) : ‖sourceBlock z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm z _

theorem norm_unknownBlock_le (z : Space (n + p)) : ‖unknownBlock z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm z _

theorem le_norm_append_left (a : Space n) (b : Space p) : ‖a‖ ≤ ‖Fin.append a b‖ := by
  simpa using norm_sourceBlock_le (Fin.append a b)

theorem le_norm_append_right (a : Space n) (b : Space p) : ‖b‖ ≤ ‖Fin.append a b‖ := by
  simpa using norm_unknownBlock_le (Fin.append a b)

theorem sourceBlock_sub (z w : Space (n + p)) :
    sourceBlock (z - w) = sourceBlock z - sourceBlock w := rfl

theorem unknownBlock_sub (z w : Space (n + p)) :
    unknownBlock (z - w) = unknownBlock z - unknownBlock w := rfl

theorem norm_srcIncl_le : ‖srcIncl n p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    rw [one_mul, srcIncl_apply]
    exact (norm_append_le a 0).trans (by simp)

theorem norm_unkIncl_le : ‖unkIncl n p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b => by
    rw [one_mul, unkIncl_apply]
    exact (norm_append_le 0 b).trans (by simp)

theorem norm_srcProj_le : ‖srcProj n p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, srcProj_apply]; exact norm_sourceBlock_le z

theorem norm_unkProj_le : ‖unkProj n p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, unkProj_apply]; exact norm_unknownBlock_le z

theorem norm_srcIncl_comp_srcProj_le : ‖srcIncl n p ∘L srcProj n p‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := norm_srcIncl_le (n := n) (p := p)
  have h2 := norm_srcProj_le (n := n) (p := p)
  have h3 := norm_nonneg (srcIncl n p)
  nlinarith

/-- Iterated derivatives of a continuous linear map. -/
theorem norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (x : E) {l : ℕ} (hl : 1 ≤ l) :
    ‖iteratedFDeriv ℝ l A x‖ ≤ ‖A‖ := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have hfd : fderiv ℝ A = fun _ => A := by funext y; exact A.fderiv
  rw [hfd]
  rcases Nat.eq_zero_or_pos l' with h0 | hpos
  · subst h0; rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem rootTube_mono {x₀ : Space n} {R : Space n → Space p} {s s' u u' : ℝ}
    (hs : s ≤ s') (hu : u ≤ u') : rootTube x₀ R s u ⊆ rootTube x₀ R s' u' := by
  intro z hz
  exact ⟨ball_subset_ball hs hz.1, hz.2.trans hu⟩

theorem append_mem_rootTube {x₀ x : Space n} {R : Space n → Space p} {s u : ℝ} {v : Space p}
    (hx : x ∈ ball x₀ s) (hv : ‖v - R x‖ ≤ u) : Fin.append x v ∈ rootTube x₀ R s u := by
  refine ⟨?_, ?_⟩ <;> simpa

/-- A near-identity operator has an inverse of norm at most two. -/
theorem norm_inverse_le_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M : E →L[ℝ] E} (h : ‖M - 1‖ ≤ 1 / 2) : ‖M.inverse‖ ≤ 2 := by
  have h' : ‖1 - M‖ < 1 := by rw [norm_sub_rev]; linarith
  obtain ⟨e, he⟩ : M.IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub (1 - M) h'), by
      ext x; simp [Units.val_oneSub]⟩
  rw [← he, ContinuousLinearMap.inverse_equiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun y => ?_
  set v := e.symm y
  have hy : y = M v := by rw [← he]; simp [v]
  have hle : ‖v‖ ≤ ‖M v‖ + 1 / 2 * ‖v‖ := by
    have h1 : ‖v - M v‖ ≤ 1 / 2 * ‖v‖ := by
      have : v - M v = -((M - 1) v) := by simp
      rw [this, norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have := norm_sub_norm_le v (M v)
    linarith
  show ‖v‖ ≤ 2 * ‖y‖
  rw [hy]; linarith

end Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplayAux
