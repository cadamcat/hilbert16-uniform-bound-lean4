import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology ContDiff

private def realTaylorSum (N : ℕ) (φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ r ∈ Finset.range (N + 1), (t : ℂ) ^ r / (r.factorial : ℂ) * realJet r φ 0

private def realTaylorRemainder (N : ℕ) (φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  φ t - realTaylorSum N φ t

private lemma realTaylorSum_zero (N : ℕ) (φ : ℝ → ℂ) : realTaylorSum N φ 0 = φ 0 := by
  classical
  unfold realTaylorSum
  rw [Finset.sum_eq_single 0]
  · simp [realJet]
  · intro r hr hne
    simp [hne]
  · simp

private lemma realJet_succ_eq_deriv (r : ℕ) (φ : ℝ → ℂ) :
    realJet (r + 1) φ = deriv (realJet r φ) := by
  simp only [realJet, Function.iterate_succ', Function.comp_apply]

private lemma realJet_succ_eq_derivArg (r : ℕ) (φ : ℝ → ℂ) :
    realJet (r + 1) φ = realJet r (deriv φ) := rfl

private lemma hasDerivAt_ofReal (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
  have h := Complex.ofRealCLM.hasDerivAt (x := x)
  have heq : (fun t : ℝ => (t : ℂ)) = (Complex.ofRealCLM : ℝ → ℂ) := by
    funext t
    exact (Complex.ofRealCLM_apply t).symm
  rw [heq]
  exact h

private lemma hasDerivAt_natPow_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (n + 1)) ((n + 1 : ℝ) * x ^ n) x := by
  induction n with
  | zero =>
      simpa using (hasDerivAt_id' x)
  | succ n ih =>
      have h := ih.mul (hasDerivAt_id x)
      convert h using 1
      · funext t
        simp [pow_succ, Nat.add_assoc]
      · simp [pow_succ, Nat.cast_succ, Nat.add_assoc]
        ring_nf

private lemma hasDerivAt_ofRealPow_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ (n + 1))
      (((n + 1 : ℝ) : ℂ) * (x : ℂ) ^ n) x := by
  induction n with
  | zero =>
      simpa using hasDerivAt_ofReal x
  | succ n ih =>
      have h := ih.mul (hasDerivAt_ofReal x)
      convert h using 1
      · funext t
        simp [pow_succ, Nat.add_assoc]
      · simp [pow_succ, Nat.cast_succ, Nat.add_assoc]
        ring_nf

private lemma hasFTaylorSeriesUpToOn_clm_comp {𝕜 E F G : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : ℕ∞ω} {f : E → F} {p : E → FormalMultilinearSeries 𝕜 E F} {s : Set E}
    (g : F →L[𝕜] G) (hf : HasFTaylorSeriesUpToOn n f p s) :
    HasFTaylorSeriesUpToOn n (g ∘ f) (fun x k => g.compContinuousMultilinearMap (p x k)) s where
  zero_eq x hx := congr_arg g (hf.zero_eq x hx)
  fderivWithin m hm x hx := by
    let T := ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin m => E) F G g
    have hT : HasFDerivAt T T (p x m) := T.hasFDerivAt
    exact hT.comp_hasFDerivWithinAt x (hf.fderivWithin m hm x hx)
  cont m hm := by
    let T := ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin m => E) F G g
    exact T.continuous.comp_continuousOn (hf.cont m hm)

private lemma contDiffOn_clm_comp {n : ℕ} {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {s : Set E} (g : F →L[ℝ] G) (hf : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ n (g ∘ f) s := by
  intro x hx m hm
  rcases hf x hx m hm with ⟨u, hu, p, hp⟩
  refine ⟨u, hu, (fun x k => g.compContinuousMultilinearMap (p x k)), ?_⟩
  exact hasFTaylorSeriesUpToOn_clm_comp g hp

private lemma contDiffOn_deriv_of_isOpen {n : ℕ} {φ : ℝ → ℂ} {S : Set ℝ}
    (hS : IsOpen S) (hφ : ContDiffOn ℝ (n + 1) φ S) :
    ContDiffOn ℝ n (deriv φ) S := by
  let e : ℂ ≃L[ℝ] (ℝ →L[ℝ] ℂ) := ContinuousLinearMap.toSpanSingletonCLE
  have hfd : ContDiffOn ℝ n (fderiv ℝ φ) S := hφ.fderiv_of_isOpen hS (by rfl)
  have heq : deriv φ = e.symm ∘ fderiv ℝ φ := by
    ext x
    apply e.injective
    change e (deriv φ x) = e (e.symm (fderiv ℝ φ x))
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    change ContinuousLinearMap.toSpanSingleton ℝ (deriv φ x) = fderiv ℝ φ x
    exact toSpanSingleton_deriv
  have hc : ContDiffOn ℝ n (e.symm ∘ fderiv ℝ φ) S := by
    exact contDiffOn_clm_comp (e.symm : (ℝ →L[ℝ] ℂ) →L[ℝ] ℂ) hfd
  exact hc.congr (fun x _ => by rw [heq])

private lemma hasDerivAt_realTaylorSum (N : ℕ) (φ : ℝ → ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => realTaylorSum N φ t)
      (∑ r ∈ Finset.range N, (x : ℂ) ^ r / (r.factorial : ℂ) * realJet (r + 1) φ 0) x := by
  induction N with
  | zero =>
      simpa [realTaylorSum, realJet] using (hasDerivAt_const x (φ 0))
  | succ N ih =>
      have hpow := hasDerivAt_ofRealPow_succ N x
      have hfactorial : ((N + 1).factorial : ℂ) =
          ((N + 1 : ℝ) : ℂ) * (N.factorial : ℂ) := by
        rw [Nat.factorial_succ]
        push_cast
        rfl
      have ha : ((N + 1 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero N)
      have hfact : (N.factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero N
      have hlast : HasDerivAt
          (fun t : ℝ => (t : ℂ) ^ (N + 1) / ((N + 1).factorial : ℂ) * realJet (N + 1) φ 0)
          ((x : ℂ) ^ N / (N.factorial : ℂ) * realJet (N + 1) φ 0) x := by
        have h := (hpow.div_const ((N + 1).factorial : ℂ)).mul_const (realJet (N + 1) φ 0)
        convert h using 1
        rw [hfactorial]
        field_simp [ha, hfact] <;> ring
      have hsum := ih.add hlast
      convert hsum using 1
      · funext t
        simp [realTaylorSum, Finset.sum_range_succ, Nat.succ_eq_add_one, add_assoc]
      · simp [Finset.sum_range_succ, Nat.succ_eq_add_one]

private lemma hasDerivAt_realTaylorRemainder_succ (N : ℕ) {φ : ℝ → ℂ} {S : Set ℝ}
    (hS : IsOpen S) (hφ : ContDiffOn ℝ (N + 1 + 1) φ S) {x : ℝ} (hx : x ∈ S) :
    HasDerivAt (fun t : ℝ => realTaylorRemainder (N + 1) φ t)
      (realTaylorRemainder N (deriv φ) x) x := by
  have hφx : ContDiffAt ℝ 1 φ x := by
    exact (hφ.contDiffAt (hS.mem_nhds hx)).of_le (by simp)
  have hφdiff : DifferentiableAt ℝ φ x := hφx.differentiableAt (by norm_num)
  have hφd : HasDerivAt φ (deriv φ x) x := hφdiff.hasDerivAt
  have hsum := hasDerivAt_realTaylorSum (N + 1) φ x
  have h := hφd.sub hsum
  convert h using 1
  · funext t
    rfl
  · simp [realTaylorRemainder, realTaylorSum, realJet_succ_eq_derivArg]

private lemma hasDerivAt_realTaylorRemainder_zero {φ : ℝ → ℂ} {S : Set ℝ}
    (hS : IsOpen S) (hφ : ContDiffOn ℝ 1 φ S) {x : ℝ} (hx : x ∈ S) :
    HasDerivAt (fun t : ℝ => realTaylorRemainder 0 φ t) (deriv φ x) x := by
  have hφx : ContDiffAt ℝ 1 φ x := hφ.contDiffAt (hS.mem_nhds hx)
  have hφdiff : DifferentiableAt ℝ φ x := hφx.differentiableAt (by norm_num)
  have hφd : HasDerivAt φ (deriv φ x) x := hφdiff.hasDerivAt
  have hsum0 : realTaylorSum 0 φ = fun _ => φ 0 := by
    funext t
    simp [realTaylorSum, realJet]
  have h := hφd.sub (hasDerivAt_const x (φ 0))
  convert h using 1
  · funext t
    simp [realTaylorRemainder, hsum0]
  · simp [realTaylorRemainder, realTaylorSum, realJet]

private lemma real_mul_mem_uIcc_zero {v s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    v * s ∈ Set.uIcc 0 v := by
  rcases le_total 0 v with hv | hv
  · rw [Set.uIcc_of_le hv]
    constructor
    · exact mul_nonneg hv hs.1
    · calc
        v * s ≤ v * 1 := mul_le_mul_of_nonneg_left hs.2 hv
        _ = v := by ring
  · rw [Set.uIcc_of_ge hv]
    constructor
    · calc
        v = v * 1 := by ring
        _ ≤ v * s := mul_le_mul_of_nonpos_left hs.2 hv
    · exact mul_nonpos_of_nonpos_of_nonneg hv hs.1

private lemma norm_image_le_of_norm_deriv_right_le_power_boundary
    {f f' : ℝ → ℂ} {n : ℕ} {u C : ℝ}
    (hf0 : f 0 = 0)
    (hf : ContinuousOn f (Set.Icc 0 u))
    (hf' : ∀ x ∈ Set.Ico 0 u, HasDerivWithinAt f (f' x) (Set.Ici x) x)
    (bound : ∀ x ∈ Set.Ico 0 u, ‖f' x‖ ≤ C * x ^ n / (n.factorial : ℝ)) :
    ∀ x ∈ Set.Icc 0 u, ‖f x‖ ≤ C * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let B : ℝ → ℝ := fun x => C * x ^ (n + 1) / ((n + 1).factorial : ℝ)
  have hB : ∀ x, HasDerivAt B (C * x ^ n / (n.factorial : ℝ)) x := by
    intro x
    have h := ((hasDerivAt_const x C).mul (hasDerivAt_natPow_succ n x)).div_const
      ((n + 1).factorial : ℝ)
    convert h using 1 <;> simp [B, Nat.factorial_succ, Nat.cast_add, Nat.cast_one] <;>
      field_simp <;> push_cast <;> ring_nf
  have h0 : ‖f 0‖ ≤ B 0 := by simp [B, hf0]
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary hf hf' h0 hB bound
  intro x hx
  simpa [B] using h hx

private theorem realTaylorRemainder_bound_aux (N : ℕ) {φ : ℝ → ℂ} {S : Set ℝ}
    (hS : IsOpen S) (hφ : ContDiffOn ℝ (N + 1) φ S) {v M : ℝ}
    (hseg : Set.uIcc 0 v ⊆ S)
    (hM : ∀ t ∈ Set.uIcc 0 v, ‖realJet (N + 1) φ t‖ ≤ M) :
    ∀ s ∈ Set.Icc 0 1,
      ‖realTaylorRemainder N φ (v * s)‖ ≤
        M * |v * s| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  induction N generalizing φ S v M hseg with
  | zero =>
      intro s hs
      have hM_nonneg : 0 ≤ M :=
        (norm_nonneg (realJet 1 φ 0)).trans (hM 0 (Set.left_mem_uIcc))
      let g : ℝ → ℂ := fun t => realTaylorRemainder 0 φ (v * t)
      have hsum_cont : Continuous (realTaylorSum 0 φ) := by
        unfold realTaylorSum
        fun_prop
      have hrem_cont : ContinuousOn (realTaylorRemainder 0 φ) S := by
        exact hφ.continuousOn.sub hsum_cont.continuousOn
      have hpath_cont : Continuous (fun t : ℝ => v * t) := continuous_const.mul continuous_id
      have hmaps : ∀ t ∈ Set.Icc 0 s, v * t ∈ S := by
        intro t ht
        exact hseg (real_mul_mem_uIcc_zero ⟨ht.1, ht.2.trans hs.2⟩)
      have hg_cont : ContinuousOn g (Set.Icc 0 s) := by
        exact hrem_cont.comp hpath_cont.continuousOn hmaps
      have hg_deriv : ∀ t ∈ Set.Ico 0 s,
          HasDerivWithinAt g ((v : ℂ) * deriv φ (v * t)) (Set.Ici t) t := by
        intro t ht
        have hxt : v * t ∈ S := hseg (real_mul_mem_uIcc_zero ⟨ht.1, ht.2.le.trans hs.2⟩)
        have houter := hasDerivAt_realTaylorRemainder_zero hS hφ hxt
        have hpath : HasDerivAt (fun y : ℝ => v * y) v t := by
          simpa [mul_comm] using (hasDerivAt_id t).const_mul v
        simpa [g, Function.comp_def] using (houter.scomp t hpath).hasDerivWithinAt
      have hg_bound : ∀ t ∈ Set.Ico 0 s,
          ‖(v : ℂ) * deriv φ (v * t)‖ ≤ M * |v| := by
        intro t ht
        have hxt : v * t ∈ Set.uIcc 0 v := real_mul_mem_uIcc_zero ⟨ht.1, ht.2.le.trans hs.2⟩
        have hderiv : ‖deriv φ (v * t)‖ ≤ M := by
          simpa [realJet] using hM (v * t) hxt
        calc
          ‖(v : ℂ) * deriv φ (v * t)‖ = |v| * ‖deriv φ (v * t)‖ := by
            simp [norm_mul, Complex.norm_real]
          _ ≤ |v| * M := mul_le_mul_of_nonneg_left hderiv (abs_nonneg v)
          _ = M * |v| := by ring
      have hfence := norm_image_le_of_norm_deriv_right_le_power_boundary
        (n := 0) (C := M * |v|)
        (by simp [g, realTaylorRemainder, realTaylorSum_zero])
        hg_cont hg_deriv (by
          intro t ht
          simpa [pow_zero, Nat.factorial_zero, one_div, mul_one] using hg_bound t ht)
      have hfinal := hfence s ⟨hs.1, le_rfl⟩
      convert hfinal using 1
      rw [abs_mul, abs_of_nonneg hs.1]
      ring
  | succ N ih =>
      intro s hs
      have hM_nonneg : 0 ≤ M :=
        (norm_nonneg (realJet (N + 2) φ 0)).trans (hM 0 (Set.left_mem_uIcc))
      have hφderiv : ContDiffOn ℝ (N + 1) (deriv φ) S :=
        contDiffOn_deriv_of_isOpen hS hφ
      have hMderiv : ∀ t ∈ Set.uIcc 0 v, ‖realJet (N + 1) (deriv φ) t‖ ≤ M := by
        intro t ht
        simpa [realJet_succ_eq_derivArg] using hM t ht
      have hlow := ih hS hφderiv hseg hMderiv
      let g : ℝ → ℂ := fun t => realTaylorRemainder (N + 1) φ (v * t)
      have hsum_cont : Continuous (realTaylorSum (N + 1) φ) := by
        unfold realTaylorSum
        fun_prop
      have hrem_cont : ContinuousOn (realTaylorRemainder (N + 1) φ) S := by
        exact hφ.continuousOn.sub hsum_cont.continuousOn
      have hpath_cont : Continuous (fun t : ℝ => v * t) := continuous_const.mul continuous_id
      have hmaps : ∀ t ∈ Set.Icc 0 s, v * t ∈ S := by
        intro t ht
        exact hseg (real_mul_mem_uIcc_zero ⟨ht.1, ht.2.trans hs.2⟩)
      have hg_cont : ContinuousOn g (Set.Icc 0 s) := by
        exact hrem_cont.comp hpath_cont.continuousOn hmaps
      have hg_deriv : ∀ t ∈ Set.Ico 0 s,
          HasDerivWithinAt g
            ((v : ℂ) * realTaylorRemainder N (deriv φ) (v * t)) (Set.Ici t) t := by
        intro t ht
        have hxt : v * t ∈ S := hseg (real_mul_mem_uIcc_zero ⟨ht.1, ht.2.le.trans hs.2⟩)
        have houter := hasDerivAt_realTaylorRemainder_succ N hS hφ hxt
        have hpath : HasDerivAt (fun y : ℝ => v * y) v t := by
          simpa [mul_comm] using (hasDerivAt_id t).const_mul v
        simpa [g, Function.comp_def] using (houter.scomp t hpath).hasDerivWithinAt
      have hg_bound : ∀ t ∈ Set.Ico 0 s,
          ‖(v : ℂ) * realTaylorRemainder N (deriv φ) (v * t)‖ ≤
            (M * |v| ^ (N + 2)) * t ^ (N + 1) / ((N + 1).factorial : ℝ) := by
        intro t ht
        have ht01 : t ∈ Set.Icc 0 1 := ⟨ht.1, ht.2.le.trans hs.2⟩
        have hlowt := hlow t ht01
        calc
          ‖(v : ℂ) * realTaylorRemainder N (deriv φ) (v * t)‖
              = |v| * ‖realTaylorRemainder N (deriv φ) (v * t)‖ := by
                simp [norm_mul, Complex.norm_real]
          _ ≤ |v| * (M * |v * t| ^ (N + 1) / ((N + 1).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hlowt (abs_nonneg v)
          _ = (M * |v| ^ (N + 2)) * t ^ (N + 1) / ((N + 1).factorial : ℝ) := by
                rw [abs_mul, abs_of_nonneg ht.1]
                ring
      have hfence := norm_image_le_of_norm_deriv_right_le_power_boundary
        (n := N + 1) (C := M * |v| ^ (N + 2))
        (by simp [g, realTaylorRemainder, realTaylorSum_zero])
        hg_cont hg_deriv (by
          intro t ht
          exact hg_bound t ht)
      have hfinal := hfence s ⟨hs.1, le_rfl⟩
      convert hfinal using 1
      rw [abs_mul, abs_of_nonneg hs.1, mul_pow]
      ring

/- Proof sketch. Induction on `N` for all `φ` (applied to `deriv φ` in the step;
`realJet (r + 1) φ = realJet r (deriv φ)`, `Function.iterate_succ_apply`). On the open `S`,
`realJet r φ` is differentiable for `r ≤ N` (`ContDiffOn` on an open set: `contDiffOn_succ_iff_deriv_of_isOpen`,
`ContDiffOn.differentiableOn`). The remainder `R t := φ t - ∑_{r ≤ N} t^r / r! · realJet r φ 0` has
derivative the remainder of order `N - 1` of `deriv φ`, bounded by `M |s|^N / N!` on the segment by
the induction hypothesis (base: `‖deriv φ‖ ≤ M` and `R = φ - φ 0`). Conclude with
`image_norm_le_of_norm_deriv_right_le_deriv_boundary` against `B s := M s^(N+1)/(N+1)!` for `0 ≤ v`
and the reflection `t ↦ φ (-t)` for `v < 0`. -/
/-- The Taylor remainder of a real-variable complex function along a segment. -/
theorem norm_sub_realTaylorSum_le {φ : ℝ → ℂ} {S : Set ℝ} (hS : IsOpen S) (N : ℕ)
    (hφ : ContDiffOn ℝ (N + 1) φ S) {v M : ℝ} (hseg : Set.uIcc 0 v ⊆ S)
    (hM : ∀ t ∈ Set.uIcc 0 v, ‖realJet (N + 1) φ t‖ ≤ M) :
    ‖φ v - ∑ r ∈ Finset.range (N + 1), (v : ℂ) ^ r / (r.factorial : ℂ) * realJet r φ 0‖ ≤
      M * |v| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  have h := realTaylorRemainder_bound_aux N hS hφ hseg hM 1 (by norm_num)
  simpa [realTaylorRemainder, realTaylorSum] using h

end Hilbert16.OneRateLayers.PathSupply
