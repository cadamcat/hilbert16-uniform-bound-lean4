import Hilbert16.CleanRoom.Tools.StrictCurveComposition
/-! # The linear top term of the normalized strict width jet -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Function
open scoped Topology ContDiff

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

private theorem single_part_derivative {j : ℕ} (part : OrderedFinpartition j)
    (one : part.length = 1) (f : A → ℝ) (g : ℝ → A) :
    iteratedFDeriv ℝ part.length f (g 0) (fun i => iteratedDeriv (part.partSize i) g 0) =
      fderiv ℝ f (g 0) (iteratedDeriv j g 0) := by
  have sum := part.sum_partSize_eq
  rcases part with ⟨len,sz,positive,emb,mono,order,disjoint,cover⟩
  change len = 1 at one
  subst len
  change (∑ i : Fin 1, sz i) = j at sum
  rw [Fin.sum_univ_one] at sum
  change iteratedFDeriv ℝ 1 f (g 0) (fun i => iteratedDeriv (sz i) g 0) = _
  rw [iteratedFDeriv_one_apply,sum]

/-- Remove the unknown highest transverse derivative from the
normalized composed width jet. The coefficient of that unknown
and the remaining term both tend to zero. -/
theorem strict_composite_top_term (f : A → ℝ) (g : ℕ → ℝ → A) (σ τ : ℕ → ℝ)
    (v : A) (j : ℕ) (hj : 0 < j) (pos : ∀ a, 0 < σ a)
    (decay : Tendsto σ atTop (𝓝 0))
    (fSmooth : ∀ a, ContDiffAt ℝ j f (g a 0))
    (gSmooth : ∀ a, ContDiffAt ℝ j (g a) 0)
    (width : ∀ q, 0 < q → q ≤ j →
      Tendsto (fun a => iteratedFDeriv ℝ q f (g a 0)) atTop (𝓝 0))
    (limits : ℕ → A)
    (inner : ∀ q, 0 < q → q < j → Tendsto (fun a => (σ a)⁻¹ • iteratedDeriv q (g a) 0)
      atTop (𝓝 (limits q)))
    (other : Tendsto (fun a => (σ a)⁻¹ • (iteratedDeriv j (g a) 0 - τ a • v)) atTop (𝓝 0)) :
    ∃ c err : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ Tendsto err atTop (𝓝 0) ∧
      ∀ a, iteratedDeriv j (f ∘ g a) 0 / σ a = c a * (τ a / σ a) + err a := by
  let rest (a : ℕ) := (σ a)⁻¹ • (iteratedDeriv j (g a) 0 - τ a • v)
  let C (a : ℕ) := fderiv ℝ f (g a 0) v
  let B (a : ℕ) := fderiv ℝ f (g a 0) (rest a)
  have normD : Tendsto (fun a => ‖fderiv ℝ f (g a 0)‖) atTop (𝓝 0) := by
    simpa only [norm_iteratedFDeriv_one,norm_zero] using (width 1 one_pos hj).norm
  have cLimit : Tendsto C atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [zero_mul] using normD.mul_const ‖v‖)
    exact Eventually.of_forall fun a => (fderiv ℝ f (g a 0)).le_opNorm v
  have bLimit : Tendsto B atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [zero_mul,norm_zero] using normD.mul other.norm)
    exact Eventually.of_forall fun a => (fderiv ℝ f (g a 0)).le_opNorm (rest a)
  let term (part : OrderedFinpartition j) (a : ℕ) :=
    iteratedFDeriv ℝ part.length f (g a 0) (fun i => iteratedDeriv (part.partSize i) (g a) 0) / σ a
  let coefficient (part : OrderedFinpartition j) (a : ℕ) := if part.length=1 then C a else 0
  let error (part : OrderedFinpartition j) (a : ℕ) := if part.length=1 then B a else term part a
  have clim (part : OrderedFinpartition j) : Tendsto (coefficient part) atTop (𝓝 0) := by
    by_cases h : part.length = 1
    · simpa only [coefficient,h,if_true] using cLimit
    · simpa only [coefficient,h,if_false] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have elim (part : OrderedFinpartition j) : Tendsto (error part) atTop (𝓝 0) := by
    by_cases h : part.length=1
    · simpa only [error,h,if_true] using bLimit
    · have hp := part.length_pos hj
      simpa only [error,h,if_false,term] using strict_partition_vanishes f g σ j part (by omega) pos decay
        (width _ hp part.length_le) limits inner
  have decomp (part : OrderedFinpartition j) (a : ℕ) :
      term part a = coefficient part a * (τ a / σ a) + error part a := by
    by_cases h : part.length = 1
    · simp only [coefficient,error,h,if_true,term,single_part_derivative part h]
      have read : iteratedDeriv j (g a) 0 = σ a • rest a + τ a • v := by
        simp [rest,smul_smul,(pos a).ne']
      let D := fderiv ℝ f (g a 0)
      change D (iteratedDeriv j (g a) 0) / σ a = D v * (τ a / σ a) + D (rest a)
      calc D (iteratedDeriv j (g a) 0) / σ a = D (σ a • rest a + τ a • v) / σ a :=
          congrArg (fun z => D z / σ a) read
        _ = _ := by
          rw [map_add,map_smul,map_smul]
          simp only [smul_eq_mul]
          field_simp [(pos a).ne'] <;> simp only [map_smul,smul_eq_mul] <;> ring
    · simp [coefficient,error,h]
  refine ⟨fun a => ∑ part, coefficient part a,fun a => ∑ part, error part a,?_,?_,?_⟩
  · simpa using tendsto_finsetSum Finset.univ (fun part _ => clim part)
  · simpa using tendsto_finsetSum Finset.univ (fun part _ => elim part)
  · intro a
    rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition (fSmooth a) (gSmooth a) le_rfl,Finset.sum_div,
      Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun part _ => decomp part a

#print axioms strict_composite_top_term

end Hilbert16.CleanRoom
