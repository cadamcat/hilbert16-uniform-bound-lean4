import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetainedAffine
/-! # The retained affine change with passive coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {n l : ℕ} (σ : Fin n ↪ Fin l)

open Classical in
private def act (L : Space n →ₗ[ℝ] Space n) (x : Space l) (j : Fin l) : ℝ :=
  if h : j ∈ range σ then L (x ∘ σ) h.choose else x j

private theorem act_retained (L : Space n →ₗ[ℝ] Space n) (x : Space l) (i : Fin n) :
    act σ L x (σ i) = L (x ∘ σ) i := by
  have h : σ i ∈ range σ := ⟨i, rfl⟩
  rw [act, dif_pos h, σ.injective h.choose_spec]

private def extendLinear (L : Space n →ₗ[ℝ] Space n) : Space l →ₗ[ℝ] Space l where
  toFun := act σ L
  map_add' x y := by
    funext j
    by_cases h : j ∈ range σ
    · have eq : (x + y) ∘ σ = (x ∘ σ) + (y ∘ σ) := rfl
      simp [act, h, eq]
    · simp [act, h]
  map_smul' r x := by
    funext j
    by_cases h : j ∈ range σ
    · have eq : (r • x) ∘ σ = r • (x ∘ σ) := rfl
      simp [act, h, eq]
    · simp [act, h]

private theorem extend_leftInverse (L : Space n ≃ₗ[ℝ] Space n) :
    Function.LeftInverse (extendLinear σ L.symm.toLinearMap) (extendLinear σ L.toLinearMap) := by
  intro x
  have retained : act σ L.toLinearMap x ∘ σ = L (x ∘ σ) :=
    funext (act_retained σ L.toLinearMap x)
  funext j
  change act σ L.symm.toLinearMap (act σ L.toLinearMap x) j = x j
  by_cases h : j ∈ range σ
  · obtain ⟨i, rfl⟩ := h
    rw [act_retained, retained]
    exact congrFun (L.symm_apply_apply (x ∘ σ)) i
  · simp [act, h]

/-- Every affine change of the active block has a lift to the full retained chart.
The lift fixes the additional ordinary coordinates and changes the retained center
by the given affine rule. Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`. -/
theorem RetainedAffine.exists_extension (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (b' : Space l) (base : ∀ i, b' (σ i) = b i) :
    ∃ (c' : Space l) (L' : Space l ≃L[ℝ] Space l), RetainedAffine σ b c L b' c' L' := by
  classical
  let block : Space l ≃ₗ[ℝ] Space l :=
    { extendLinear σ L.toLinearEquiv.toLinearMap with
      invFun := extendLinear σ L.symm.toLinearEquiv.toLinearMap
      left_inv := extend_leftInverse σ L.toLinearEquiv
      right_inv := extend_leftInverse σ L.toLinearEquiv.symm }
  let c' : Space l := fun j => if h : j ∈ range σ then c h.choose else b' j
  refine ⟨c', block.toContinuousLinearEquiv, fun i => ⟨base i, ?_⟩, ?_, ?_⟩
  · have h : σ i ∈ range σ := ⟨i, rfl⟩
    change (if h : σ i ∈ range σ then c h.choose else b' (σ i)) = c i
    rw [dif_pos h, σ.injective h.choose_spec]
  · intro x i
    exact act_retained σ L.toLinearEquiv.toLinearMap x i
  · intro j h
    refine ⟨?_, fun x => ?_⟩
    · change b' j = (if h : j ∈ range σ then c h.choose else b' j)
      rw [dif_neg h]
    · change act σ L.toLinearEquiv.toLinearMap x j = x j
      simp [act, h]

/-- The inverse of the affine lift again keeps every passive coordinate.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`. -/
theorem RetainedAffine.inverse {b c : Space n} {L : Space n ≃L[ℝ] Space n}
    {b' c' : Space l} {L' : Space l ≃L[ℝ] Space l} (h : RetainedAffine σ b c L b' c' L') :
    RetainedAffine σ c b L.symm c' b' L'.symm := by
  refine ⟨fun i => (h.1 i).symm, ?_, ?_⟩
  · intro x i
    have eq : L (L'.symm x ∘ σ) = x ∘ σ := by
      funext j
      rw [← h.2.1, L'.apply_symm_apply] <;> rfl
    exact congrFun (L.injective (eq.trans (L.apply_symm_apply _).symm)) i
  · intro j hj
    obtain ⟨base, fixed⟩ := h.2.2 j hj
    exact ⟨base.symm, fun x => (fixed (L'.symm x)).symm.trans (congrFun (L'.apply_symm_apply x) j)⟩

#print axioms RetainedAffine.exists_extension
#print axioms RetainedAffine.inverse

end Hilbert16.CleanRoom
