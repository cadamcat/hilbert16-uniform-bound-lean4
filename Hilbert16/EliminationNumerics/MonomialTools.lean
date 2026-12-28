import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
/-!
# Tools for logarithmic sensitivity estimates

Finite uniformization of power bounds, downward induction over triangular
indices, and elementary iterated-derivative bounds for linear combinations,
coordinate projections, components and the exponential.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric
open scoped Topology Nat

/-- Finitely many eventual power bounds, each monotone in its constant and
exponent, have a common constant and exponent. -/
theorem uniformize_bounds {ι : Type*} [Finite ι] (p : ι → Prop)
    (Q : ι → ℝ → ℕ → ℕ → Prop)
    (hmono : ∀ i K K' P P' q, 0 ≤ K → K ≤ K' → P ≤ P' → Q i K P q → Q i K' P' q)
    (h : ∀ i, p i → ∃ K, 0 ≤ K ∧ ∃ P : ℕ, ∀ᶠ q in atTop, Q i K P q) :
    ∃ K, 0 ≤ K ∧ ∃ P : ℕ, ∀ᶠ q in atTop, ∀ i, p i → Q i K P q := by
  classical
  have := Fintype.ofFinite ι
  have h' : ∀ i, ∃ K, 0 ≤ K ∧ ∃ P : ℕ, ∀ᶠ q in atTop, p i → Q i K P q := by
    intro i
    by_cases hp : p i
    · obtain ⟨K, hK, P, hP⟩ := h i hp
      exact ⟨K, hK, P, hP.mono fun q hq _ => hq⟩
    · exact ⟨0, le_rfl, 0, Eventually.of_forall fun q hq => absurd hq hp⟩
  choose K hK P hP using h'
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK i, ∑ i, P i, ?_⟩
  filter_upwards [Filter.eventually_all.2 hP] with q hq i hi
  exact hmono i (K i) _ (P i) _ q (hK i)
    (Finset.single_le_sum (f := K) (fun j _ => hK j) (Finset.mem_univ i))
    (Finset.single_le_sum (f := P) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) (hq i hi)

/-- Downward induction over the indices at or above a fixed index. -/
theorem downward_induction {m : ℕ} (first : Fin m) (Claim : Fin m → Prop)
    (hstep : ∀ i, first ≤ i → (∀ j, i < j → Claim j) → Claim i) :
    ∀ i, first ≤ i → Claim i := by
  suffices h : ∀ t : ℕ, ∀ i : Fin m, m ≤ i.val + t → first ≤ i → Claim i from
    fun i hi => h m i (by omega) hi
  intro t
  induction t with
  | zero => intro i hi; exact absurd hi (by omega)
  | succ t ih =>
    intro i hi hfi
    refine hstep i hfi fun j hij => ih j ?_ (le_trans hfi hij.le)
    have : i.val < j.val := hij
    omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_proj_le_one {p : ℕ} (i : Fin p) :
    ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_le_pi_norm y i

/-- Iterated derivatives of a finite real linear combination. -/
theorem norm_iteratedFDerivWithin_lincomb_le {ι : Type*} (u : Finset ι) (c : ι → ℝ)
    (f : ι → E → ℝ) {s : Set E} {x : E} {l : ℕ} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ∀ j ∈ u, ContDiffWithinAt ℝ l (f j) s x) :
    ‖iteratedFDerivWithin ℝ l (fun y => ∑ j ∈ u, c j * f j y) s x‖ ≤
      ∑ j ∈ u, |c j| * ‖iteratedFDerivWithin ℝ l (f j) s x‖ := by
  have hcd : ∀ j ∈ u, ContDiffWithinAt ℝ l (fun y => c j * f j y) s x := fun j hj =>
    contDiffWithinAt_const.mul (hf j hj)
  rw [iteratedFDerivWithin_fun_sum_apply hs hx hcd]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have h := iteratedFDerivWithin_const_smul_apply (a := c j) (hf j hj) hs hx
  have hfun : (fun y => c j * f j y) = c j • f j := by funext y; simp [smul_eq_mul]
  rw [hfun, h, norm_smul, Real.norm_eq_abs]

/-- Components have smaller iterated derivatives. -/
theorem norm_iteratedFDeriv_component_le {p : ℕ} {f : E → (Fin p → ℝ)} {x : E}
    {N : WithTop ℕ∞} (hf : ContDiffAt ℝ N f x) {l : ℕ} (hl : l ≤ N) (i : Fin p) :
    ‖iteratedFDeriv ℝ l (fun y => f y i) x‖ ≤ ‖iteratedFDeriv ℝ l f x‖ := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i).norm_iteratedFDeriv_comp_left hf hl
  have hp : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i)‖ ≤ 1 :=
    norm_proj_le_one i
  calc ‖iteratedFDeriv ℝ l (fun y => f y i) x‖
      = ‖iteratedFDeriv ℝ l ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i) ∘ f) x‖ :=
        rfl
    _ ≤ _ := h
    _ ≤ 1 * ‖iteratedFDeriv ℝ l f x‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ = _ := one_mul _

/-- Iterated derivatives of a coordinate projection. -/
theorem norm_iteratedFDeriv_coord_le {p : ℕ} (i : Fin p) (x : Fin p → ℝ) {l : ℕ}
    (hl : 1 ≤ l) : ‖iteratedFDeriv ℝ l (fun y : Fin p → ℝ => y i) x‖ ≤ 1 := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have hfd : fderiv ℝ (fun y : Fin p → ℝ => y i) =
      fun _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i) := by
    funext y
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i).fderiv
  rw [hfd]
  rcases Nat.eq_zero_or_pos l' with h0 | hpos
  · subst h0
    rw [norm_iteratedFDeriv_zero]
    exact norm_proj_le_one i
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp

/-- Iterated derivatives of the real exponential. -/
theorem norm_iteratedFDeriv_exp (l : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ l Real.exp t‖ = Real.exp t := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]

theorem exp_mem_half_two {t : ℝ} (ht : |t| ≤ 1 / 4) :
    1 / 2 ≤ Real.exp t ∧ Real.exp t ≤ 2 := by
  have h := Real.abs_exp_sub_one_le (le_trans ht (by norm_num))
  rw [abs_le] at h
  constructor <;> linarith

end Hilbert16.EliminationNumerics
