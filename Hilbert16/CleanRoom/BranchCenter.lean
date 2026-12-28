import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchCompose
import Hilbert16.CleanRoom.GraphInsert
import Hilbert16.CleanRoom.ImplicitRootBounds
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.EliminationNumerics.QuantitativeInverse
/-! # Implicit root bounds from eventual hypotheses

The quantitative inverse needs its hypotheses at every index. Hypotheses
that hold from some index on are completed by the trivial equation `v = 0`
with the zero at the origin before that index. The exponents are still
those fixed by the powers alone.
Source: `05-elimination.tex:184–218,419–428`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

/-- Derivative bounds of an implicit root by powers of the width, from
hypotheses that hold eventually. -/
theorem implicit_root_bounds_eventually (k a c : ℕ) (b : ℕ → ℕ) (hk : 1 ≤ k) :
    ∃ (rootExponent : ℕ) (derivativeExponent : ℕ → ℕ),
    ∀ {n p : ℕ} (r : NumericalWidth) (E : ℕ → Space (n + p) → Space p)
      (domain : ℕ → Set (Space (n + p))) (x₀ : ℕ → Space n) (v₀ : ℕ → Space p)
      (root : ℕ → Space n → Space p) {s C L : ℝ},
      0 < s → 0 < C → 0 ≤ L →
      (∀ᶠ q in atTop, IsOpen (domain q) ∧ AnalyticOnNhd ℝ (E q) (domain q) ∧
        ball (Fin.append (x₀ q) (v₀ q)) (s * r.value q ^ a) ⊆ domain q ∧
        E q (Fin.append (x₀ q) (v₀ q)) = 0 ∧
        (∃ e : Space p ≃L[ℝ] Space p,
          (e : Space p →L[ℝ] Space p) =
            fderiv ℝ (E q) (Fin.append (x₀ q) (v₀ q)) ∘L unkIncl n p ∧
          ‖(e.symm : Space p →L[ℝ] Space p)‖ ≤ C * (r.value q ^ c)⁻¹) ∧
        (∀ j, 1 ≤ j → j ≤ max k 2 →
          ∀ z ∈ ball (Fin.append (x₀ q) (v₀ q)) (s * r.value q ^ a),
            ‖iteratedFDeriv ℝ j (E q) z‖ ≤ C * (r.value q ^ b j)⁻¹)) →
      (∀ᶠ q in atTop, ∀ x ∈ ball (x₀ q) (s * r.value q ^ a),
        E q (Fin.append x (root q x)) = 0 ∧ ‖root q x - v₀ q‖ ≤ L * ‖x - x₀ q‖) →
      ∃ s' C' : ℝ, 0 < s' ∧ 0 < C' ∧ ∀ᶠ q in atTop,
        ∀ x ∈ ball (x₀ q) (s' * r.value q ^ rootExponent), ∀ j, 1 ≤ j → j ≤ k →
          ‖iteratedFDeriv ℝ j (root q) x‖ ≤ C' * (r.value q ^ derivativeExponent j)⁻¹ := by
  obtain ⟨R, dE, h⟩ := implicit_root_bounds k a c b hk
  refine ⟨R, dE, ?_⟩
  intro n p r E domain x₀ v₀ root s C L hs hC hL ev hroot
  obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.1 ev
  classical
  set C' : ℝ := max C 1 with hC'
  have hCC' : C ≤ C' := le_max_left _ _
  have h1C' : 1 ≤ C' := le_max_right _ _
  have rpos := r.positive
  have rle := r.small
  let U : Space (n + p) → Space p := unkProj n p
  have Uapp : ∀ x v, U (Fin.append x v) = v := fun x v => by
    simp only [U, unkProj_apply, unknownBlock_append]
  let E' : ℕ → Space (n + p) → Space p := fun q => if q₀ ≤ q then E q else U
  let dom' : ℕ → Set (Space (n + p)) := fun q => if q₀ ≤ q then domain q else univ
  let v₀' : ℕ → Space p := fun q => if q₀ ≤ q then v₀ q else 0
  let root' : ℕ → Space n → Space p := fun q => if q₀ ≤ q then root q else fun _ => 0
  have big : ∀ q (m : ℕ), C * (r.value q ^ m)⁻¹ ≤ C' * (r.value q ^ m)⁻¹ := fun q m =>
    mul_le_mul_of_nonneg_right hCC' (inv_nonneg.2 (pow_nonneg (rpos q).le _))
  have one : ∀ q (m : ℕ), 1 ≤ C' * (r.value q ^ m)⁻¹ := fun q m => by
    have := one_le_inv_pow (rpos q) (rle q) m
    nlinarith
  obtain ⟨s', K, hs', hK, ev'⟩ := h r E' dom' x₀ v₀' root' hs
    (lt_of_lt_of_le one_pos h1C') hL
    (fun q => by
      by_cases hq : q₀ ≤ q
      · simp only [dom', if_pos hq]; exact (hq₀ q hq).1
      · simp only [dom', if_neg hq]; exact isOpen_univ)
    (fun q => by
      by_cases hq : q₀ ≤ q
      · simp only [E', dom', if_pos hq]; exact (hq₀ q hq).2.1
      · simp only [E', dom', if_neg hq]; exact fun z _ => (unkProj n p).analyticAt z)
    (fun q => by
      by_cases hq : q₀ ≤ q
      · simp only [dom', v₀', if_pos hq]; exact (hq₀ q hq).2.2.1
      · simp only [dom', v₀', if_neg hq]; exact subset_univ _)
    (fun q => by
      by_cases hq : q₀ ≤ q
      · simp only [E', v₀', if_pos hq]; exact (hq₀ q hq).2.2.2.1
      · simp only [E', v₀', if_neg hq]; exact Uapp _ _)
    (fun q => by
      by_cases hq : q₀ ≤ q
      · simp only [E', v₀', if_pos hq]
        obtain ⟨e, he, hb⟩ := (hq₀ q hq).2.2.2.2.1
        exact ⟨e, he, hb.trans (big q c)⟩
      · simp only [E', v₀', if_neg hq]
        refine ⟨ContinuousLinearEquiv.refl ℝ (Space p), ?_, ?_⟩
        · have d : fderiv ℝ U (Fin.append (x₀ q) 0) = unkProj n p := (unkProj n p).fderiv
          rw [d]
          ext v i
          simp [unkIncl_apply, unkProj_apply, unknownBlock_append]
        · exact (ContinuousLinearMap.norm_id_le).trans (one q c))
    (fun q j hj1 hj z hz => by
      by_cases hq : q₀ ≤ q
      · simp only [E', v₀', if_pos hq] at hz ⊢
        exact ((hq₀ q hq).2.2.2.2.2 j hj1 hj z hz).trans (big q (b j))
      · simp only [E', v₀', if_neg hq] at hz ⊢
        exact ((norm_iteratedFDeriv_clm_le (unkProj n p) z hj1).trans norm_unkProj_le).trans
          (one q (b j)))
    (by
      filter_upwards [hroot, Filter.eventually_ge_atTop q₀] with q hq hq0
      simp only [E', v₀', root', if_pos hq0]
      exact hq)
  refine ⟨s', K, hs', hK, ?_⟩
  filter_upwards [ev', Filter.eventually_ge_atTop q₀] with q hq hq0
  simp only [root', if_pos hq0] at hq
  exact hq

section Center

variable {n p w : ℕ}

/-- Read the source block along a linear map and keep the unknown block. -/
def sourceAlong (Φ : Space n →L[ℝ] Space p) : Space (n + w) →L[ℝ] Space (p + w) :=
  (srcIncl p w).comp (Φ.comp (srcProj n w)) + (unkIncl p w).comp (unkProj n w)

theorem sourceAlong_append (Φ : Space n →L[ℝ] Space p) (x : Space n) (v : Space w) :
    sourceAlong Φ (Fin.append x v) = Fin.append (Φ x) v := by
  simp only [sourceAlong, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    srcProj_apply, unkProj_apply, sourceBlock_append, unknownBlock_append]
  rw [← append_eq_add]

theorem norm_sourceAlong_le (Φ : Space n →L[ℝ] Space p) (hΦ : ‖Φ‖ ≤ 1) :
    ‖sourceAlong (w := w) Φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, ← append_blocks z, sourceAlong_append]
    refine (norm_append_le _ _).trans (max_le ?_ ?_)
    · refine (Φ.le_opNorm _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) hΦ).trans ?_
      exact (le_norm_append_left _ _)
    · exact le_norm_append_right _ _

/-- The partial derivative in the unknown block. -/
theorem fderiv_append_right {E : Space (n + w) → Space p} {x : Space n} {v : Space w}
    (h : DifferentiableAt ℝ E (Fin.append x v)) :
    fderiv ℝ (fun u => E (Fin.append x u)) v = fderiv ℝ E (Fin.append x v) ∘L unkIncl n w := by
  have inner : HasFDerivAt (fun u : Space w => srcIncl n w x + unkIncl n w u) (unkIncl n w) v :=
    (unkIncl n w).hasFDerivAt.const_add _
  have e : (fun u => E (Fin.append x u)) = E ∘ fun u => srcIncl n w x + unkIncl n w u := by
    funext u
    simp only [Function.comp_apply, ← append_eq_add]
  have hv : srcIncl n w x + unkIncl n w v = Fin.append x v := (append_eq_add x v).symm
  rw [e]
  rw [← hv] at h
  have := (h.hasFDerivAt.comp v inner).fderiv
  rw [hv] at this
  exact this

end Center

section Data

variable {n p w : ℕ}

/-- An equation on the source block read along an affine map. -/
def alongField (F : Space (p + w) → Space w) (Φ : Space n →L[ℝ] Space p) (c : Space p)
    (z : Space (n + w)) : Space w :=
  F (sourceAlong Φ z + Fin.append c 0)

/-- The points whose reading along the affine map lies in a set. -/
def alongDomain (S : Set (Space (p + w))) (Φ : Space n →L[ℝ] Space p) (c : Space p) :
    Set (Space (n + w)) :=
  (fun z => sourceAlong Φ z + Fin.append c 0) ⁻¹' S

theorem along_append (Φ : Space n →L[ℝ] Space p) (c : Space p) (x : Space n) (v : Space w) :
    sourceAlong Φ (Fin.append x v) + Fin.append c 0 = Fin.append (Φ x + c) v := by
  rw [sourceAlong_append]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem alongField_append (F : Space (p + w) → Space w) (Φ : Space n →L[ℝ] Space p)
    (c : Space p) (x : Space n) (v : Space w) :
    alongField F Φ c (Fin.append x v) = F (Fin.append (Φ x + c) v) := by
  rw [alongField, along_append]

/-- The data of a regular center root read along an affine map of the source,
on source balls of a power fixed before the problem: an analytic equation and
root, the equation along the root, a Lipschitz root, a regular Jacobian with
a uniform inverse bound, bounded derivatives of the equation, and root
derivatives bounded by powers of the width. -/
theorem branch_center (k a : ℕ) :
    ∃ (a' : ℕ) (d : ℕ → ℕ), a ≤ a' ∧
    ∀ {n p w : ℕ} (P : RealRegularImplicitProblem p w) (B : RealOrdinaryBranch P)
      (r : NumericalWidth) (Φ : Space n →L[ℝ] Space p) (c₀ : ℕ → Space p) (α : ℕ → Space n)
      {s C M : ℝ}, 0 < s → 0 < C → 0 ≤ M → ‖Φ‖ ≤ 1 →
      (∀ᶠ q in atTop,
        MapsTo (fun x => Φ x + c₀ q) (ball (α q) (s * r.value q ^ a)) P.sourceDomain) →
      (∀ᶠ q in atTop, ∀ y ∈ ball (α q) (s * r.value q ^ a),
        ‖fderiv ℝ (fun z => P.equation (Fin.append (Φ z + c₀ q) (B.value (Φ y + c₀ q)))) y‖ ≤
          M) →
      (∀ᶠ q in atTop,
        ball (Fin.append (α q) (B.value (Φ (α q) + c₀ q))) (s * r.value q ^ a) ⊆
          alongDomain P.ambient Φ (c₀ q) ∧
        ∀ j, 1 ≤ j → j ≤ max k 2 + 1 →
          ∀ z ∈ ball (Fin.append (α q) (B.value (Φ (α q) + c₀ q))) (s * r.value q ^ a),
            ‖iteratedFDeriv ℝ j (alongField P.equation Φ (c₀ q)) z‖ ≤ C) →
      ∃ s' C' L : ℝ, 0 < s' ∧ s' ≤ s ∧ 0 < C' ∧ 0 ≤ L ∧ ∀ᶠ q in atTop,
        IsOpen (alongDomain P.ambient Φ (c₀ q)) ∧
        AnalyticOnNhd ℝ (alongField P.equation Φ (c₀ q)) (alongDomain P.ambient Φ (c₀ q)) ∧
        ball (Fin.append (α q) (B.value (Φ (α q) + c₀ q))) (s' * r.value q ^ a') ⊆
          alongDomain P.ambient Φ (c₀ q) ∧
        AnalyticOnNhd ℝ (fun x => B.value (Φ x + c₀ q)) (ball (α q) (s' * r.value q ^ a')) ∧
        (∀ x ∈ ball (α q) (s' * r.value q ^ a'),
          alongField P.equation Φ (c₀ q) (Fin.append x (B.value (Φ x + c₀ q))) = 0 ∧
          ‖B.value (Φ x + c₀ q) - B.value (Φ (α q) + c₀ q)‖ ≤ L * ‖x - α q‖) ∧
        (∀ x ∈ ball (α q) (s' * r.value q ^ a'), ∃ e : Space w ≃L[ℝ] Space w,
          fderiv ℝ (fun v => alongField P.equation Φ (c₀ q) (Fin.append x v))
              (B.value (Φ x + c₀ q)) = e.toContinuousLinearMap ∧
          ‖e.symm.toContinuousLinearMap‖ ≤ C') ∧
        (∀ j, 1 ≤ j → j ≤ max k 2 + 1 →
          ∀ z ∈ ball (Fin.append (α q) (B.value (Φ (α q) + c₀ q))) (s' * r.value q ^ a'),
            ‖iteratedFDeriv ℝ j (alongField P.equation Φ (c₀ q)) z‖ ≤ C') ∧
        (∀ j, 1 ≤ j → j ≤ max k 2 + 1 → ∀ x ∈ ball (α q) (s' * r.value q ^ a'),
          ‖iteratedFDeriv ℝ j (fun x => B.value (Φ x + c₀ q)) x‖ ≤
            C' * (r.value q ^ d j)⁻¹) := by
  obtain ⟨R, dE, hirb⟩ :=
    implicit_root_bounds_eventually (max k 2 + 1) a 0 (fun _ => 0) (by omega)
  refine ⟨max a R, dE, le_max_left _ _, ?_⟩
  intro n p w P B r Φ c₀ α s C M hs hC hM _hΦ hmaps hbound hjets
  have rpos := r.positive
  have rle := r.small
  set J₀ : ℝ := ‖P.linearization.symm.toContinuousLinearMap‖ with hJ₀
  set L : ℝ := 2 * J₀ * M with hL
  have hL0 : 0 ≤ L := by positivity
  set C₁ : ℝ := max C (2 * J₀ + 1) with hC₁
  have hC₁pos : 0 < C₁ := lt_of_lt_of_le hC (le_max_left _ _)
  let g : ℕ → Space (n + w) → Space (p + w) := fun q z => sourceAlong Φ z + Fin.append (c₀ q) 0
  have g_cont : ∀ q, Continuous (g q) := fun q => (sourceAlong Φ).continuous.add continuous_const
  have g_ana : ∀ q z, AnalyticAt ℝ (g q) z := fun q z =>
    ((sourceAlong Φ).analyticAt z).add analyticAt_const
  have hφ : ∀ q z, HasFDerivAt (fun x => Φ x + c₀ q) Φ z := fun q z =>
    Φ.hasFDerivAt.add_const _
  -- Facts on the source balls of power `a`, eventually.
  have facts : ∀ᶠ q in atTop,
      IsOpen (alongDomain P.ambient Φ (c₀ q)) ∧
      AnalyticOnNhd ℝ (alongField P.equation Φ (c₀ q)) (alongDomain P.ambient Φ (c₀ q)) ∧
      ball (Fin.append (α q) (B.value (Φ (α q) + c₀ q))) (s * r.value q ^ a) ⊆
        alongDomain P.ambient Φ (c₀ q) ∧
      AnalyticOnNhd ℝ (fun x => B.value (Φ x + c₀ q)) (ball (α q) (s * r.value q ^ a)) ∧
      (∀ x ∈ ball (α q) (s * r.value q ^ a),
        alongField P.equation Φ (c₀ q) (Fin.append x (B.value (Φ x + c₀ q))) = 0 ∧
        ‖B.value (Φ x + c₀ q) - B.value (Φ (α q) + c₀ q)‖ ≤ L * ‖x - α q‖) ∧
      (∀ x ∈ ball (α q) (s * r.value q ^ a), ∃ e : Space w ≃L[ℝ] Space w,
        fderiv ℝ (fun v => alongField P.equation Φ (c₀ q) (Fin.append x v))
            (B.value (Φ x + c₀ q)) = e.toContinuousLinearMap ∧
        ‖e.symm.toContinuousLinearMap‖ ≤ C₁) ∧
      (∀ j, 1 ≤ j → j ≤ max k 2 + 1 →
        ∀ z ∈ ball (Fin.append (α q) (B.value (Φ (α q) + c₀ q))) (s * r.value q ^ a),
          ‖iteratedFDeriv ℝ j (alongField P.equation Φ (c₀ q)) z‖ ≤ C₁) := by
    filter_upwards [hmaps, hbound, hjets] with q hmq hbq hjq
    have openD : IsOpen (alongDomain P.ambient Φ (c₀ q)) := P.ambient_open.preimage (g_cont q)
    have inDom : ball (Fin.append (α q) (B.value (Φ (α q) + c₀ q))) (s * r.value q ^ a) ⊆
        alongDomain P.ambient Φ (c₀ q) := hjq.1
    refine ⟨openD, fun z hz => AnalyticAt.comp (g := P.equation) (f := g q) (P.analytic _ hz)
        (g_ana q z), inDom,
      fun x hx => AnalyticAt.comp (g := B.value) (f := fun x => Φ x + c₀ q) (B.analytic _ (hmq hx))
        ((Φ.analyticAt x).add analyticAt_const),
      fun x hx => ⟨?_, ?_⟩, fun x hx => ?_, fun j hj1 hj z hz => ?_⟩
    · rw [alongField_append]
      exact B.equation _ (hmq hx)
    · exact branch_comp_norm_sub_le B (hφ q) (convex_ball _ _) hmq hbq hx
        (mem_ball_self (mul_pos hs (pow_pos (rpos q) a)))
    · have slice : (fun v => alongField P.equation Φ (c₀ q) (Fin.append x v)) =
          fun v => P.equation (Fin.append (Φ x + c₀ q) v) := by
        funext v
        exact alongField_append _ _ _ _ _
      refine ⟨B.jacobian (Φ x + c₀ q), ?_, ?_⟩
      · rw [slice]
        exact B.actual_jacobian _ (hmq hx)
      · exact (B.inverse_bound _ (hmq hx)).trans
          (le_trans (by linarith) (le_max_right _ _))
    · exact (hjq.2 j hj1 hj z hz).trans (le_max_left _ _)
  -- Root derivative bounds from the quantitative inverse.
  obtain ⟨s₂, C₂, hs₂, hC₂, roots⟩ := hirb r (fun q => alongField P.equation Φ (c₀ q))
    (fun q => alongDomain P.ambient Φ (c₀ q)) α (fun q => B.value (Φ (α q) + c₀ q))
    (fun q x => B.value (Φ x + c₀ q)) hs hC₁pos hL0
    (by
      filter_upwards [facts] with q hq
      obtain ⟨o, an, sub, -, eq, jac, jets⟩ := hq
      have mem := mem_ball_self (mul_pos hs (pow_pos (rpos q) a)) (x := α q)
      refine ⟨o, an, sub, (eq _ mem).1, ?_, fun j hj1 hj z hz => ?_⟩
      · obtain ⟨e, he, hb⟩ := jac _ mem
        refine ⟨e, ?_, by simpa only [pow_zero, inv_one, mul_one] using hb⟩
        have dif : DifferentiableAt ℝ (alongField P.equation Φ (c₀ q))
            (Fin.append (α q) (B.value (Φ (α q) + c₀ q))) :=
          (an _ (sub (mem_ball_self (mul_pos hs (pow_pos (rpos q) a))))).differentiableAt
        rw [← fderiv_append_right dif, he]
      · simp only [pow_zero, inv_one, mul_one]
        exact jets j hj1 (by omega) z hz)
    (by
      filter_upwards [facts] with q hq
      exact hq.2.2.2.2.1)
  set C' : ℝ := max C₁ C₂ with hC'
  refine ⟨min s s₂, C', L, lt_min hs hs₂, min_le_left _ _, lt_of_lt_of_le hC₁pos (le_max_left _ _),
    hL0, ?_⟩
  filter_upwards [facts, roots] with q hq hr
  obtain ⟨o, an, sub, ana, eq, jac, jets⟩ := hq
  have rq := rpos q
  have le1 : min s s₂ * r.value q ^ max a R ≤ s * r.value q ^ a :=
    mul_le_mul (min_le_left _ _) (pow_le_pow_of_le_one rq.le (rle q) (le_max_left _ _))
      (pow_nonneg rq.le _) hs.le
  have le2 : min s s₂ * r.value q ^ max a R ≤ s₂ * r.value q ^ R :=
    mul_le_mul (min_le_right _ _) (pow_le_pow_of_le_one rq.le (rle q) (le_max_right _ _))
      (pow_nonneg rq.le _) hs₂.le
  have sm : ∀ {y : Space n}, y ∈ ball (α q) (min s s₂ * r.value q ^ max a R) →
      y ∈ ball (α q) (s * r.value q ^ a) := fun hy => ball_subset_ball le1 hy
  have sm' : ∀ {z : Space (n + w)} {y : Space (n + w)},
      z ∈ ball y (min s s₂ * r.value q ^ max a R) → z ∈ ball y (s * r.value q ^ a) :=
    fun hz => ball_subset_ball le1 hz
  refine ⟨o, an, fun z hz => sub (sm' hz), ana.mono fun y hy => sm hy,
    fun x hx => eq x (sm hx), fun x hx => ?_, fun j hj1 hj z hz => ?_,
    fun j hj1 hj x hx => ?_⟩
  · obtain ⟨e, he, hb⟩ := jac x (sm hx)
    exact ⟨e, he, hb.trans (le_max_left _ _)⟩
  · exact (jets j hj1 hj z (sm' hz)).trans (le_max_left _ _)
  · exact (hr x (ball_subset_ball le2 hx) j hj1 hj).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (inv_nonneg.2 (pow_nonneg rq.le _)))

end Data

#print axioms implicit_root_bounds_eventually
#print axioms branch_center
#print axioms sourceAlong_append
#print axioms norm_sourceAlong_le
#print axioms fderiv_append_right

end Hilbert16.CleanRoom
