import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.ReducedOnNN
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
/-!
# Constructing prepared writings

A writing is obtained from an identity `f = A · d ^ r · V(args)` once the
monomial arguments factor, on the set, through a map with bounded image
followed by a continuous map sending the closure of that image into the
domain of the unit. Also: analyticity of the coordinate maps used to move
between evaluation spaces.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- The closure of a continuous image of a bounded set lies in the image of the
closure. -/
theorem closure_image_subset_of_bounded {a b : ℕ} {X : Set (Space a)}
    (hX : Bornology.IsBounded X) {G : Space a → Space b} (hG : Continuous G) :
    closure (G '' X) ⊆ G '' closure X := by
  have hK : IsCompact (closure X) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hX.closure
  exact closure_minimal (image_mono subset_closure) (hK.image hG).isClosed

/-- A writing from an identity whose monomial arguments factor through a map with
bounded image. -/
def Writing.ofFactor {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    {θ A : Space n → ℝ} (hθ : R n θ) (hA : R n A) (r : ℚ) {M : ℕ}
    {c : Fin M → Space n → ℝ} (hc : ∀ j, R n (c j)) (q : Fin M → ℚ)
    {m : ℕ} (ψ : Space (n + 1) → Space m) (hψ : Bornology.IsBounded (ψ '' C))
    (G : Space m → Space M) (hG : Continuous G)
    (hargs : ∀ z ∈ C, monoArgs θ c q z = G (ψ z))
    {V : Space M → ℝ} {O : Set (Space M)} (hO : IsOpen O) (hV : AnalyticOnNhd ℝ V O)
    (hVpos : ∀ v ∈ O, 0 < V v) (hGO : ∀ w ∈ closure (ψ '' C), G w ∈ O)
    (hcenter : (∀ z ∈ C, z (Fin.last n) ≠ θ (Fin.init z)) ∨ (r = 0 ∧ ∀ j, q j = 0))
    (heq : ∀ z ∈ C, f z = A (Fin.init z) * dist₁ θ z ^ (r : ℝ) * V (monoArgs θ c q z)) :
    Writing (R n) C f :=
  have himg : monoArgs θ c q '' C ⊆ G '' closure (ψ '' C) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨ψ z, subset_closure (mem_image_of_mem ψ hz), (hargs z hz).symm⟩
  have hK : IsCompact (G '' closure (ψ '' C)) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hψ.closure).image hG
  { θ := θ
    A := A
    r := r
    M := M
    c := c
    q := q
    V := V
    O := O
    hθ := hθ
    hA := hA
    hc := hc
    hO := hO
    hV := hV
    hVpos := hVpos
    hbdd := hK.isBounded.subset himg
    hclosure := by
      refine (closure_minimal himg hK.isClosed).trans ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hGO w hw
    hcenter := hcenter
    heq := heq }

/-- Changing the sign of the last coordinate. -/
noncomputable def reflectLast {N : ℕ} (v : Space (N + 1)) : Space (N + 1) :=
  Fin.snoc (Fin.init v) (-v (Fin.last N))

@[simp] theorem reflectLast_reflectLast {N : ℕ} (v : Space (N + 1)) :
    reflectLast (reflectLast v) = v := by
  simp [reflectLast]

/-- The linear map changing the sign of the last coordinate. -/
noncomputable def reflectLastCLM (N : ℕ) : Space (N + 1) →L[ℝ] Space (N + 1) :=
  ContinuousLinearMap.pi (Fin.snoc
    (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) (Fin.castSucc i))
    (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) (Fin.last N)))

theorem reflectLastCLM_apply {N : ℕ} (v : Space (N + 1)) :
    reflectLastCLM N v = reflectLast v := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [reflectLastCLM, reflectLast]
  · simp [reflectLastCLM, reflectLast, Fin.init]

theorem continuous_reflectLast {N : ℕ} : Continuous (reflectLast : Space (N + 1) → Space (N + 1)) := by
  have : (reflectLast : Space (N + 1) → Space (N + 1)) = reflectLastCLM N :=
    funext fun v => (reflectLastCLM_apply v).symm
  rw [this]
  exact (reflectLastCLM N).continuous

theorem analyticAt_reflectLast {N : ℕ} (v : Space (N + 1)) :
    AnalyticAt ℝ (reflectLast : Space (N + 1) → Space (N + 1)) v := by
  have : (reflectLast : Space (N + 1) → Space (N + 1)) = reflectLastCLM N :=
    funext fun v => (reflectLastCLM_apply v).symm
  rw [this]
  exact (reflectLastCLM N).analyticAt v

/-- The linear map appending a zero coordinate. -/
noncomputable def snocZeroCLM (N : ℕ) : Space N →L[ℝ] Space (N + 1) :=
  ContinuousLinearMap.pi (Fin.snoc
    (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i) 0)

theorem snocZeroCLM_apply {N : ℕ} (v : Space N) :
    snocZeroCLM N v = (Fin.snoc v 0 : Space (N + 1)) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [snocZeroCLM]
  · simp [snocZeroCLM]

theorem analyticAt_snoc_zero {N : ℕ} (v : Space N) :
    AnalyticAt ℝ (fun v : Space N => (Fin.snoc v 0 : Space (N + 1))) v := by
  have : (fun v : Space N => (Fin.snoc v 0 : Space (N + 1))) = snocZeroCLM N :=
    funext fun v => (snocZeroCLM_apply v).symm
  rw [this]
  exact (snocZeroCLM N).analyticAt v

theorem continuous_snoc_zero {N : ℕ} :
    Continuous (fun v : Space N => (Fin.snoc v 0 : Space (N + 1))) := by
  have : (fun v : Space N => (Fin.snoc v 0 : Space (N + 1))) = snocZeroCLM N :=
    funext fun v => (snocZeroCLM_apply v).symm
  rw [this]
  exact (snocZeroCLM N).continuous

/-- Natural powers of reduced functions. -/
theorem ReducedAlgebra.pow {P : (Space n → ℝ) → Prop} (hP : ReducedAlgebra P)
    {f : Space n → ℝ} (hf : P f) (m : ℕ) : P (fun x => f x ^ m) := by
  induction m with
  | zero => simpa using hP.const 1
  | succ m ih => simpa [pow_succ] using hP.mul _ _ ih hf

/-- Rational powers of absolute values of reduced functions, with `0 ^ t = 0`. -/
theorem ReducedAlgebra.abs_rpow {P : (Space n → ℝ) → Prop} (hP : ReducedAlgebra P)
    {f : Space n → ℝ} (hf : P f) {t : ℚ} (ht : t ≠ 0) : P (fun x => |f x| ^ (t : ℝ)) := by
  classical
  obtain ⟨g, hg, hgpos, hgeq⟩ := hP.exists_pos_modify (hP.abs hf)
  have h := hP.ite (RSet.zero hf) (hP.const 0) (hP.rpow _ hg hgpos t)
  refine hP.congr h (fun x => ?_)
  by_cases hx : f x = 0
  · simp [hx, Real.zero_rpow (show (t : ℝ) ≠ 0 by exact_mod_cast ht)]
  · simp only [mem_setOf_eq, hx, ite_false]
    rw [hgeq x (abs_pos.mpr hx)]

/-- Rational powers of absolute values of reduced functions, any exponent. -/
theorem ReducedAlgebra.abs_rpow' {P : (Space n → ℝ) → Prop} (hP : ReducedAlgebra P)
    {f : Space n → ℝ} (hf : P f) (t : ℚ) : P (fun x => |f x| ^ (t : ℝ)) := by
  by_cases ht : t = 0
  · simpa [ht] using hP.const 1
  · exact hP.abs_rpow hf ht

end Hilbert16.SetCells.Reduced
