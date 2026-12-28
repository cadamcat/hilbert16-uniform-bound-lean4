import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.FlagBoundedCombination
import Hilbert16.Retest.FlagInsertion
/-!
# Primary clocks along a retest
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

private theorem flag_bounded_combination_eq_zero' {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (D : RealFlagCoordinates F n b) (v : Space m) (M : ℝ)
    (h : ∀ᶠ q in atTop, |∑ i, v i * D.scale (D.reference q) i| ≤ M) : v = 0 := by
  classical
  by_contra hv
  let support : Finset (Fin m) := Finset.univ.filter fun i => v i ≠ 0
  have hsupport : support.Nonempty := by
    by_contra hsupport
    apply hv
    funext i
    by_contra hi
    exact hsupport ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i : Fin m := support.min' hsupport
  have hi : v i ≠ 0 := (Finset.mem_filter.mp (support.min'_mem hsupport)).2
  have hbefore : ∀ j, j < i → v j = 0 := by
    intro j hji
    by_contra hvj
    have hle : i ≤ j := support.min'_le j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩)
    exact (not_le_of_gt hji) hle
  let f : ℕ → ℝ := fun q => ∑ j, v j * D.flag.scale q j
  have hterm : ∀ j : Fin m, Tendsto
      (fun q => v j * D.flag.scale q j / D.flag.scale q i) atTop
      (𝓝 (if j = i then v i else 0)) := by
    intro j
    rcases lt_trichotomy j i with hji | hji | hji
    · have h0 : (if j = i then v i else (0 : ℝ)) = 0 := by simp [ne_of_lt hji]
      rw [h0]
      have heq : (fun q => v j * D.flag.scale q j / D.flag.scale q i) = fun _ => 0 := by
        funext q
        simp [hbefore j hji]
      rw [heq]
      exact tendsto_const_nhds
    · subst j
      have h0 : (if i = i then v i else (0 : ℝ)) = v i := by simp
      rw [h0]
      have heq : (fun q => v i * D.flag.scale q i / D.flag.scale q i) = fun _ => v i := by
        funext q
        rw [mul_div_cancel_right₀ (v i) (D.flag.positive q i).ne']
      rw [heq]
      exact tendsto_const_nhds
    · have h0 : (if j = i then v i else (0 : ℝ)) = 0 := by simp [ne_of_gt hji]
      rw [h0]
      have heq : (fun q => v j * D.flag.scale q j / D.flag.scale q i) =
          fun q => v j * (D.flag.scale q j / D.flag.scale q i) := by
        funext q
        rw [mul_div_assoc]
      rw [heq]
      simpa using (D.flag.hierarchy i j hji).const_mul (v j)
  have hdiv (q : ℕ) : f q / D.flag.scale q i = ∑ j, v j * D.flag.scale q j / D.flag.scale q i := by
    dsimp [f]
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [div_eq_mul_inv]
  have hratio : Tendsto (fun q => f q / D.flag.scale q i) atTop (𝓝 (v i)) := by
    have heq : (fun q => f q / D.flag.scale q i) =
        fun q => ∑ j, v j * D.flag.scale q j / D.flag.scale q i := funext hdiv
    rw [heq]
    have hsum := tendsto_finsetSum Finset.univ (fun j _ => hterm j)
    have hRHS : (∑ j : Fin m, if j = i then v i else (0 : ℝ)) = v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi_not; exact (hi_not (Finset.mem_univ i)).elim
    rw [← hRHS]
    exact hsum
  have hratioAbs : Tendsto (fun q => |f q / D.flag.scale q i|) atTop (𝓝 |v i|) :=
    hratio.abs
  have hmul : Tendsto (fun q => D.flag.scale q i * |f q / D.flag.scale q i|)
      atTop atTop :=
    (D.flag.diverges i).atTop_mul_pos (abs_pos.mpr hi) hratioAbs
  have hpoint (q : ℕ) : |f q| = D.flag.scale q i * |f q / D.flag.scale q i| := by
    rw [abs_div, abs_of_pos (D.flag.positive q i)]
    field_simp [(D.flag.positive q i).ne']
  have hdiverges : Tendsto (fun q => |f q|) atTop atTop := by
    have heq : (fun q => |f q|) =
        fun q => D.flag.scale q i * |f q / D.flag.scale q i| := by
      funext q
      exact hpoint q
    rw [heq]
    exact hmul
  have hbound : ∀ᶠ q in atTop, |f q| ≤ M := by
    filter_upwards [h] with q hq
    have href : (∑ j, v j * D.scale (D.reference q) j) = f q := by
      dsimp [f]
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg (fun x : ℝ => v j * x) (congrFun (D.reference_scale q).symm j)
    rw [href] at hq
    exact hq
  obtain ⟨q, hqbound, hqlarge⟩ :=
    (hbound.and (hdiverges.eventually_gt_atTop M)).exists
  exact (not_lt_of_ge hqbound) hqlarge

private theorem retest_scale_sum_eq (R : RetestCoordinates D D') (c : Space m)
    (x : Space (n' + k')) (hx : x ∈ R.domain) :
    (∑ i : Fin m, c i * D.scale (R.oldCoordinates x) i) =
      ∑ j : Fin m', (exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))) j * D'.scale x j := by
  classical
  let ιc := exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))
  have h_scales : ∀ i : Fin m, D.scale (R.oldCoordinates x) i = D'.scale x (R.oldNode i) :=
    fun i => R.exact_scales x hx i
  have h_left : (∑ i : Fin m, c i * D.scale (R.oldCoordinates x) i) =
      ∑ i : Fin m, c i * D'.scale x (R.oldNode i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [h_scales i]
  rw [h_left]
  let s : Finset (Fin m') := Finset.univ.image R.oldNode
  have hs_sub : s ⊆ Finset.univ := Finset.subset_univ s
  have h_outside : ∀ j ∈ Finset.univ, j ∉ s → ιc j * D'.scale x j = 0 := by
    intro j _ hj
    have hj_not_range : j ∉ Set.range R.oldNode := by
      intro ⟨i, hi⟩
      apply hj
      rw [Finset.mem_image]
      exact ⟨i, Finset.mem_univ i, hi⟩
    have hj_zero : ιc j = 0 := R.exponent_zero_elsewhere c j hj_not_range
    rw [hj_zero, MulZeroClass.zero_mul]
  rw [← Finset.sum_subset hs_sub h_outside]
  have h_inj : Set.InjOn R.oldNode (Finset.univ : Finset (Fin m)) := by
    intro a _ b _ hab
    exact R.oldNode.injective hab
  rw [Finset.sum_image h_inj]
  apply Finset.sum_congr rfl
  intro i _
  have h_coord : ιc (R.oldNode i) = c i := R.exponent_coordinates c i
  rw [h_coord]

/- Proof sketch. For `x ∈ R.domain` (so `R.oldCoordinates x ∈ D.domain`, `x ∈ D'.domain`): `A.clock_identity`, `R.arguments_identity`, `A'.clock_identity` give `∑ c_i D.scale (old x) i + o (old t) = ∑ c'_i D'.scale x i + o' t'`, and `R.exact_scales` turns the left sum into `∑_i c_i D'.scale x (R.oldNode i) = ∑_{i'} ι(c)_{i'} D'.scale x i'` with `ι(c) = exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))` (`R.exponent_coordinates` on the range of `oldNode`, `R.exponent_zero_elsewhere` off it; split the sum over `range oldNode`). So `∑ (c' - ι c)_{i'} D'.scale x i'` is bounded by `o.bound + o'.bound`; at `x = D'.reference q` (eventually in `R.domain`, `R.reference_domain`) apply `flag_bounded_combination_eq_zero` to get `c' = ι c`, and then the ordinary values agree. -/
/-- A retest keeps a primary clock formula: the new primary coefficients are the inserted old ones and the ordinary clock inputs agree on the retest domain. Source: `07-regular.tex:652–657`; `05-elimination.tex:100–182`. -/
theorem retest_primary_clock {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (j : Fin 2) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (hr : A.clockExpression j = .primary r) (hr' : A'.clockExpression j = .primary r') :
    (A'.primary r').coefficient =
        exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m (A.primary r).coefficient)) ∧
      ∀ x ∈ R.domain, (A.primary r).ordinary.value (fun l => R.oldCoordinates x (Fin.castAdd k l)) =
        (A'.primary r').ordinary.value (fun l => x (Fin.castAdd k' l)) := by
  classical
  let c := (A.primary r).coefficient
  let c' := (A'.primary r').coefficient
  let ιc := exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))
  let o := (A.primary r).ordinary
  let o' := (A'.primary r').ordinary
  have h_eval_eq : ∀ x ∈ R.domain,
      (A.primary r).eval (R.oldCoordinates x) = (A'.primary r').eval x := by
    intro x hx
    have hx_D : R.oldCoordinates x ∈ D.domain := R.old_admissible x hx
    have hx_D' : x ∈ D'.domain := R.domain_inside hx
    have h1 := A.clock_identity (R.oldCoordinates x) hx_D j
    have h2 := A'.clock_identity x hx_D' j
    have h3 := R.arguments_identity x hx
    rw [h3] at h1
    have h_evals : (A.clockExpression j).eval (R.oldCoordinates x) =
        (A'.clockExpression j).eval x := by
      rw [← h1, h2]
    rw [hr] at h_evals
    rw [hr'] at h_evals
    exact h_evals
  have h_sum_agree : ∀ x ∈ R.domain,
      (∑ i : Fin m', ιc i * D'.scale x i) + o.value (fun l => R.oldCoordinates x (Fin.castAdd k l)) =
      (∑ i : Fin m', c' i * D'.scale x i) + o'.value (fun l => x (Fin.castAdd k' l)) := by
    intro x hx
    have he := h_eval_eq x hx
    dsimp [PrimaryCombination.eval] at he
    rw [← retest_scale_sum_eq R.toRetestCoordinates c x hx]
    exact he
  have h_coeff_sub : ∀ x ∈ R.domain,
      ∑ i : Fin m', (c' - ιc) i * D'.scale x i =
        o.value (fun l => R.oldCoordinates x (Fin.castAdd k l)) -
          o'.value (fun l => x (Fin.castAdd k' l)) := by
    intro x hx
    have hsa := h_sum_agree x hx
    have h_lin : (∑ i : Fin m', (c' - ιc) i * D'.scale x i) =
        (∑ i : Fin m', c' i * D'.scale x i) - (∑ i : Fin m', ιc i * D'.scale x i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [Pi.sub_apply]
      ring
    rw [h_lin]
    linarith
  have h_bound : ∀ᶠ q in atTop,
      |∑ i : Fin m', (c' - ιc) i * D'.scale (D'.reference q) i| ≤ o.bound + o'.bound := by
    filter_upwards [R.reference_domain] with q hq
    rw [h_coeff_sub (D'.reference q) hq]
    have h_old_in : R.oldCoordinates (D'.reference q) ∈ D.domain := R.old_admissible _ hq
    have h_old_ord : (fun l => R.oldCoordinates (D'.reference q) (Fin.castAdd k l)) ∈ D.ordinaryDomain :=
      h_old_in.1
    have h_ref_in : D'.reference q ∈ D'.domain := R.domain_inside hq
    have h_ref_ord : (fun l => D'.reference q (Fin.castAdd k' l)) ∈ D'.ordinaryDomain :=
      h_ref_in.1
    have ho_le := o.bounded _ h_old_ord
    have ho'_le := o'.bounded _ h_ref_ord
    have h_tri : |o.value (fun l => R.oldCoordinates (D'.reference q) (Fin.castAdd k l)) -
                  o'.value (fun l => D'.reference q (Fin.castAdd k' l))| ≤
                 |o.value (fun l => R.oldCoordinates (D'.reference q) (Fin.castAdd k l))| +
                 |o'.value (fun l => D'.reference q (Fin.castAdd k' l))| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (o.value (fun l => R.oldCoordinates (D'.reference q) (Fin.castAdd k l)))
                   0
                   (o'.value (fun l => D'.reference q (Fin.castAdd k' l)))
    linarith
  have h_zero : c' - ιc = 0 := flag_bounded_combination_eq_zero' D' (c' - ιc) (o.bound + o'.bound) h_bound
  have hc' : c' = ιc := by
    ext i
    have hi : (c' - ιc) i = 0 := congrFun h_zero i
    exact sub_eq_zero.mp hi
  refine ⟨hc', ?_⟩
  intro x hx
  have hsa := h_sum_agree x hx
  have h_eq_sums : (∑ i : Fin m', ιc i * D'.scale x i) = ∑ i : Fin m', c' i * D'.scale x i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hc']
  linarith

end Hilbert16.OneRateLayers
