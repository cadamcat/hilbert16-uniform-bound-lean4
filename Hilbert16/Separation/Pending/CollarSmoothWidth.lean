import Hilbert16.Blueprint.FlagGeometry
/-!
# A smooth width inside every good collar

Every good collar of an angular geometry contains the smooth width
`ε_j / (constant · Λ_j²)`, whose derivative and reciprocal are exponentially
bounded in the reference logarithm past the start of the room.
Source: 02-flags.tex:581–597; 03-separation.tex:280–290.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-! ### A small real-calculus toolkit

The imports available here expose the `ContDiff`/`HasFDerivAt` definitions and
characterisations but not the smoothness algebra, so the few facts needed are
rebuilt from scratch, for real functions on an open set. -/

section Toolkit

variable {s : Set ℝ}

/-- The real derivative is the Frechet derivative evaluated at `1`. -/
private lemma deriv_eq_fderiv_one {f : ℝ → ℝ} {x : ℝ} (hd : DifferentiableAt ℝ f x) :
    deriv f x = (fderiv ℝ f x) 1 := by
  have h2 : HasDerivAt f ((fderiv ℝ f x) 1) x :=
    hasFDerivAt_iff_hasDerivAt.mp hd.hasFDerivAt
  exact (HasDerivAt.unique h2 hd.hasDerivAt).symm

/-- A real function whose absolute value tends to zero tends to zero. -/
private lemma tendsto_abs_zero {f : ℝ → ℝ} {x : ℝ}
    (h : Tendsto (fun y => |f y|) (𝓝 x) (𝓝 0)) : Tendsto f (𝓝 x) (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  refine (h ε hε).mono fun y hy => ?_
  rw [Real.dist_eq, sub_zero] at hy ⊢
  rw [abs_abs] at hy
  exact hy

/-- `x ≤ exp x` for all real `x`. -/
private lemma le_exp_self (x : ℝ) : x ≤ Real.exp x := by
  have h := Real.log_le_sub_one_of_pos (Real.exp_pos x)
  rw [Real.log_exp] at h
  linarith

/-- Product rule for real functions. -/
private lemma hasDerivAt_mul' {f g : ℝ → ℝ} {x d e : ℝ}
    (hf : HasDerivAt f d x) (hg : HasDerivAt g e x) :
    HasDerivAt (fun y => f y * g y) (f x * e + d * g x) x := by
  have hfd : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ d) x :=
    hasDerivAt_iff_hasFDerivAt.mp hf
  have hgd : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ e) x :=
    hasDerivAt_iff_hasFDerivAt.mp hg
  have h := ContinuousLinearMap.hasFDerivAt_of_bilinear
    (ContinuousLinearMap.mul ℝ ℝ) hfd hgd
  have hv : ((ContinuousLinearMap.precompR ℝ (ContinuousLinearMap.mul ℝ ℝ)) (f x))
        (ContinuousLinearMap.toSpanSingleton ℝ e)
      + ((ContinuousLinearMap.precompL ℝ (ContinuousLinearMap.mul ℝ ℝ))
        (ContinuousLinearMap.toSpanSingleton ℝ d)) (g x)
      = ContinuousLinearMap.toSpanSingleton ℝ (f x * e + d * g x) := by
    ext t
    simp [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.mul_apply', smul_eq_mul]
  rw [hv] at h
  have h2 := hasFDerivAt_iff_hasDerivAt.mp h
  rwa [ContinuousLinearMap.toSpanSingleton_apply_one] at h2

/-- Product rule with a constant left factor. -/
private lemma hasDerivAt_const_mul {f : ℝ → ℝ} {x d : ℝ} (c : ℝ) (hf : HasDerivAt f d x) :
    HasDerivAt (fun y => c * f y) (c * d) x := by
  have h0 : HasDerivAt (fun _ : ℝ => c) (0:ℝ) x := hasDerivAt_const x c
  have h := hasDerivAt_mul' (f := fun _ : ℝ => c) (g := f) (x := x) (d := 0) (e := d) h0 hf
  simpa using h

/-- Reciprocal rule for real functions. -/
private lemma hasDerivAt_inv' {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) (hne : f x ≠ 0) :
    HasDerivAt (fun y => (f y)⁻¹) (-(f x)⁻¹ * (f x)⁻¹ * d) x := by
  set a : ℝ := f x with ha
  have hnorm : Tendsto (fun y => ‖y - x‖⁻¹ * |(f y - a) - (y - x) * d|) (𝓝 x) (𝓝 0) := by
    refine (hasDerivAt_iff_tendsto.mp hf).congr' (Filter.Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, Real.norm_eq_abs, ← ha]
  have hcont : Tendsto (fun y => f y) (𝓝 x) (𝓝 a) := hf.continuousAt.tendsto
  have hfa : Tendsto (fun y => (f y) * a) (𝓝 x) (𝓝 (a * a)) := hcont.mul tendsto_const_nhds
  have hfa0 : (a * a) ≠ 0 := mul_ne_zero hne hne
  have hinvfa : Tendsto (fun y => ((f y) * a)⁻¹) (𝓝 x) (𝓝 ((a * a)⁻¹)) := hfa.inv₀ hfa0
  have hq : Tendsto (fun y => ((f y - a) - (y - x) * d) / (y - x)) (𝓝 x) (𝓝 0) := by
    refine tendsto_abs_zero ?_
    have heq : (fun y => |((f y - a) - (y - x) * d) / (y - x)|)
        = fun y => ‖y - x‖⁻¹ * |(f y - a) - (y - x) * d| := by
      funext y
      rcases eq_or_ne (y - x) 0 with h0 | h0
      · rw [h0]
        simp
      · rw [abs_div, Real.norm_eq_abs, inv_mul_eq_div]
    rw [heq]
    exact hnorm
  have hB2 : Tendsto (fun y => d * (a * a)⁻¹
      - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹
      - d * ((f y) * a)⁻¹) (𝓝 x) (𝓝 0) := by
    have h1 : Tendsto (fun y => d * (a * a)⁻¹) (𝓝 x) (𝓝 (d * (a * a)⁻¹)) := tendsto_const_nhds
    have h2 : Tendsto (fun y => (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹)
        (𝓝 x) (𝓝 (0 * ((a * a)⁻¹))) := hq.mul hinvfa
    have h3 : Tendsto (fun y => d * ((f y) * a)⁻¹) (𝓝 x) (𝓝 (d * (a * a)⁻¹)) :=
      hinvfa.const_mul d
    have h4 : Tendsto (fun y => d * (a * a)⁻¹
        - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹) (𝓝 x)
        (𝓝 (d * (a * a)⁻¹ - 0 * ((a * a)⁻¹))) := h1.sub h2
    simpa using h4.sub h3
  have hfne : ∀ᶠ y in 𝓝 x, f y ≠ 0 := by
    have hsub : Tendsto (fun y => f y - a) (𝓝 x) (𝓝 0) := by
      have hca : Tendsto (fun _ : ℝ => a) (𝓝 x) (𝓝 a) := tendsto_const_nhds
      simpa using hcont.sub hca
    have h1 := Metric.tendsto_nhds.mp hsub |a| (abs_pos.mpr hne)
    refine h1.mono fun y hy => ?_
    have hlt : |f y - a| < |a| := by
      rw [Real.dist_eq, sub_zero] at hy
      exact hy
    intro h0
    rw [h0] at hlt
    simp at hlt
  have hfinal : (fun y => |d * (a * a)⁻¹
      - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹
      - d * ((f y) * a)⁻¹|)
      =ᶠ[𝓝 x] (fun y => ‖y - x‖⁻¹ * ‖(f y)⁻¹ - (f x)⁻¹
        - (y - x) • (-(f x)⁻¹ * (f x)⁻¹ * d)‖) := by
    filter_upwards [hfne] with y hy
    have hfy : f y ≠ 0 := hy
    show |d * (a * a)⁻¹ - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹
          - d * ((f y) * a)⁻¹|
        = ‖y - x‖⁻¹ * ‖(f y)⁻¹ - a⁻¹ - (y - x) • (-(a)⁻¹ * (a)⁻¹ * d)‖
    have hkey : (f y)⁻¹ - a⁻¹ + (y - x) * (a⁻¹ * a⁻¹ * d)
        = (y - x) * (d * (a * a)⁻¹
          - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹
          - d * ((f y) * a)⁻¹) := by
      rcases eq_or_ne (y - x) 0 with h0 | h0
      · have hyx : y = x := sub_eq_zero.mp h0
        rw [hyx, ← ha]
        simp
      · field_simp [hne, hfy, h0, hfa0]
        ring
    have hcalc : ‖y - x‖⁻¹ * ‖(f y)⁻¹ - a⁻¹ - (y - x) • (-(a)⁻¹ * (a)⁻¹ * d)‖
        = |d * (a * a)⁻¹ - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹
            - d * ((f y) * a)⁻¹| := by
      calc ‖y - x‖⁻¹ * ‖(f y)⁻¹ - a⁻¹ - (y - x) • (-(a)⁻¹ * (a)⁻¹ * d)‖
          = ‖y - x‖⁻¹ * |(f y)⁻¹ - a⁻¹ + (y - x) * (a⁻¹ * a⁻¹ * d)| := by
            congr 1
            rw [Real.norm_eq_abs, smul_eq_mul]
            congr 1
            ring
        _ = ‖y - x‖⁻¹ * |(y - x) * (d * (a * a)⁻¹
              - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹
              - d * ((f y) * a)⁻¹)| := by rw [hkey]
        _ = |y - x|⁻¹ * (|y - x| * |d * (a * a)⁻¹
              - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹
              - d * ((f y) * a)⁻¹|) := by rw [Real.norm_eq_abs, abs_mul]
        _ = |d * (a * a)⁻¹ - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹
              - d * ((f y) * a)⁻¹| := by
            rcases eq_or_ne (y - x) 0 with h0 | h0
            · have hyx : y = x := sub_eq_zero.mp h0
              rw [hyx, ← ha]
              simp
            · rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr h0), one_mul]
    exact hcalc.symm
  rw [hasDerivAt_iff_tendsto]
  refine Filter.Tendsto.congr' hfinal ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine (Metric.tendsto_nhds.mp hB2 ε hε).mono fun y hy => ?_
  have h2 : dist (|d * (a * a)⁻¹ - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹
      - d * ((f y) * a)⁻¹|) 0
      = |d * (a * a)⁻¹ - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹
        - d * ((f y) * a)⁻¹| := by
    simp [Real.dist_eq]
  have h3 : dist (d * (a * a)⁻¹
      - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹
      - d * ((f y) * a)⁻¹) 0
      = |d * (a * a)⁻¹ - (((f y - a) - (y - x) * d) / (y - x)) * ((f y) * a)⁻¹
        - d * ((f y) * a)⁻¹| := by
    simp [Real.dist_eq]
  rw [h2]
  rwa [h3] at hy

/-- On the reals, `toSpanSingleton` and `lsmul` agree. -/
private lemma toSpanSingleton_eq_lsmul (v : ℝ) :
    ContinuousLinearMap.toSpanSingleton ℝ v = ContinuousLinearMap.lsmul ℝ ℝ v := by
  ext r
  simp [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.lsmul_apply,
    mul_comm]

/-- The evaluation-at-one functional on real linear maps. -/
private def clmEval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun M => M 1
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  cont := continuous_id.clm_apply continuous_const

section Library

/-- Smoothness of constants. -/
private lemma smoothOn_const {s : Set ℝ} (hs : IsOpen s) :
    ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F),
      ContDiffOn ℝ n (fun _ : ℝ => c) s := by
  intro n
  induction n with
  | zero => intro F _ _ c; exact contDiffOn_zero.mpr continuousOn_const
  | succ k ih =>
    intro F _ _ c
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hs).mpr
      ⟨(differentiable_const c).differentiableOn, fun h => absurd h (by simp), ?_⟩
    have hfc : fderiv ℝ (fun _ : ℝ => c) = 0 := fderiv_const c
    rw [hfc]
    exact ih (ℝ →L[ℝ] F) (0 : ℝ →L[ℝ] F)

/-- Smoothness of sums. -/
private lemma smoothOn_add {s : Set ℝ} (hs : IsOpen s) :
    ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F},
      (∀ m : ℕ, m ≤ n → ContDiffOn ℝ m f s) →
      (∀ m : ℕ, m ≤ n → ContDiffOn ℝ m g s) →
      ContDiffOn ℝ n (fun x => f x + g x) s := by
  intro n
  induction n with
  | zero =>
    intro F _ _ f g hf hg
    exact contDiffOn_zero.mpr
      ((hf 0 (Nat.zero_le _)).continuousOn.add (hg 0 (Nat.zero_le _)).continuousOn)
  | succ k ih =>
    intro F _ _ f g hf hg
    rw [Nat.cast_succ]
    have hf' : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ m f s := fun m hm => hf m (Nat.le_succ_of_le hm)
    have hg' : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ m g s := fun m hm => hg m (Nat.le_succ_of_le hm)
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hs).mpr ⟨?_, fun h => absurd h (by simp), ?_⟩
    · intro x hx
      exact ((hf (k + 1) le_rfl).differentiableOn (by simp) x hx).add
        ((hg (k + 1) le_rfl).differentiableOn (by simp) x hx)
    · have hfd1 : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ m (fderiv ℝ f) s := fun m hm =>
        ((contDiffOn_succ_iff_fderiv_of_isOpen hs).mp (hf (m + 1)
          (Nat.succ_le_succ hm))).2.2
      have hfd2 : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ m (fderiv ℝ g) s := fun m hm =>
        ((contDiffOn_succ_iff_fderiv_of_isOpen hs).mp (hg (m + 1)
          (Nat.succ_le_succ hm))).2.2
      have hcomb : ContDiffOn ℝ k (fun x => fderiv ℝ f x + fderiv ℝ g x) s :=
        ih (ℝ →L[ℝ] F) hfd1 hfd2
      refine hcomb.congr fun x hx => ?_
      have hd1 : DifferentiableAt ℝ f x :=
        ((hf (k + 1) le_rfl).differentiableOn (by simp) x hx).differentiableAt (hs.mem_nhds hx)
      have hd2 : DifferentiableAt ℝ g x :=
        ((hg (k + 1) le_rfl).differentiableOn (by simp) x hx).differentiableAt (hs.mem_nhds hx)
      have h1 : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
        HasFDerivAt.add hd1.hasFDerivAt hd2.hasFDerivAt
      have h2 : HasFDerivAt (fun y => f y + g y) (fderiv ℝ (fun y => f y + g y) x) x :=
        (hd1.add hd2).hasFDerivAt
      exact (HasFDerivAt.unique h1 h2).symm

/-- Smoothness of bilinear maps applied to smooth functions. -/
private lemma smoothOn_bilinear {s : Set ℝ} (hs : IsOpen s) :
    ∀ (n : ℕ) (V W X : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X]
      (B : V →L[ℝ] W →L[ℝ] X) {f : ℝ → V} {g : ℝ → W},
      (∀ m : ℕ, m ≤ n → ContDiffOn ℝ m f s) →
      (∀ m : ℕ, m ≤ n → ContDiffOn ℝ m g s) →
      ContDiffOn ℝ n (fun x => B (f x) (g x)) s := by
  intro n
  induction n with
  | zero =>
    intro V W X _ _ _ _ _ _ B f g hf hg
    have hc : ContinuousOn (fun x => (B (f x)) (g x)) s := by
      exact ContinuousOn.clm_apply
        (B.continuous.comp_continuousOn ((hf 0 (Nat.zero_le _)).continuousOn))
        ((hg 0 (Nat.zero_le _)).continuousOn)
    exact contDiffOn_zero.mpr hc
  | succ k ih =>
    intro V W X _ _ _ _ _ _ B f g hf hg
    rw [Nat.cast_succ]
    have hf' : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ m f s := fun m hm => hf m (Nat.le_succ_of_le hm)
    have hg' : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ m g s := fun m hm => hg m (Nat.le_succ_of_le hm)
    have hfd1 : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ m (fderiv ℝ f) s := fun m hm =>
      ((contDiffOn_succ_iff_fderiv_of_isOpen hs).mp (hf (m + 1)
        (Nat.succ_le_succ hm))).2.2
    have hfd2 : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ m (fderiv ℝ g) s := fun m hm =>
      ((contDiffOn_succ_iff_fderiv_of_isOpen hs).mp (hg (m + 1)
        (Nat.succ_le_succ hm))).2.2
    have hfdAt : ∀ x : ℝ, x ∈ s →
        HasFDerivAt (fun y => B (f y) (g y))
          (((ContinuousLinearMap.precompR ℝ B) (f x)) (fderiv ℝ g x)
            + ((ContinuousLinearMap.precompL ℝ B) (fderiv ℝ f x)) (g x)) x := by
      intro x hx
      have hd1 : DifferentiableAt ℝ f x :=
        ((hf (k + 1) le_rfl).differentiableOn (by simp) x hx).differentiableAt (hs.mem_nhds hx)
      have hd2 : DifferentiableAt ℝ g x :=
        ((hg (k + 1) le_rfl).differentiableOn (by simp) x hx).differentiableAt (hs.mem_nhds hx)
      exact ContinuousLinearMap.hasFDerivAt_of_bilinear B hd1.hasFDerivAt hd2.hasFDerivAt
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hs).mpr ⟨?_, fun h => absurd h (by simp), ?_⟩
    · intro x hx
      exact (hfdAt x hx).differentiableAt.differentiableWithinAt
    · have hterm1 : ContDiffOn ℝ k
          (fun x => ((ContinuousLinearMap.precompR ℝ B) (f x)) (fderiv ℝ g x)) s :=
        ih V (ℝ →L[ℝ] W) (ℝ →L[ℝ] X) (ContinuousLinearMap.precompR ℝ B) hf' hfd2
      have hterm2 : ContDiffOn ℝ k
          (fun x => ((ContinuousLinearMap.precompL ℝ B) (fderiv ℝ f x)) (g x)) s :=
        ih (ℝ →L[ℝ] V) W (ℝ →L[ℝ] X) (ContinuousLinearMap.precompL ℝ B) hfd1 hg'
      have hsum := smoothOn_add hs k (ℝ →L[ℝ] X)
        (fun m hm => hterm1.of_le (by exact_mod_cast hm))
        (fun m hm => hterm2.of_le (by exact_mod_cast hm))
      refine hsum.congr fun x hx => ?_
      exact HasFDerivAt.fderiv (hfdAt x hx)

/-- Smoothness of a continuous linear map applied to a smooth function. -/
private lemma smoothOn_clm_comp {s : Set ℝ} (hs : IsOpen s) :
    ∀ (n : ℕ) (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (L : V →L[ℝ] W) {d : ℝ → V},
      (∀ m : ℕ, m ≤ n → ContDiffOn ℝ m d s) →
      ContDiffOn ℝ n (fun x => L (d x)) s := by
  intro n
  induction n with
  | zero =>
    intro V W _ _ _ _ L d hd
    exact contDiffOn_zero.mpr
      (L.continuous.comp_continuousOn ((hd 0 (Nat.zero_le _)).continuousOn))
  | succ k ih =>
    intro V W _ _ _ _ L d hd
    rw [Nat.cast_succ]
    have hfd : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ m (fderiv ℝ d) s := fun m hm =>
      ((contDiffOn_succ_iff_fderiv_of_isOpen hs).mp (hd (m + 1)
        (Nat.succ_le_succ hm))).2.2
    have hfdAt : ∀ x : ℝ, x ∈ s → HasFDerivAt (fun y => L (d y)) (L.comp (fderiv ℝ d x)) x := by
      intro x hx
      have hdd : HasFDerivAt d (fderiv ℝ d x) x :=
        (((hd (k + 1) le_rfl).differentiableOn (by simp) x hx).differentiableAt
          (hs.mem_nhds hx)).hasFDerivAt
      have hL : HasFDerivAt L L (d x) := L.hasFDerivAt
      exact HasFDerivAt.comp (g := L) (g' := L) (f := d) (f' := fderiv ℝ d x)
        (x := x) hL hdd
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hs).mpr ⟨?_, fun h => absurd h (by simp), ?_⟩
    · intro x hx
      exact (hfdAt x hx).differentiableAt.differentiableWithinAt
    · set hL2 : (ℝ →L[ℝ] V) →L[ℝ] (ℝ →L[ℝ] W) :=
        ContinuousLinearMap.compL ℝ ℝ V W L with hhL2
      have hterm : ContDiffOn ℝ k (fun x => hL2 (fderiv ℝ d x)) s :=
        ih (ℝ →L[ℝ] V) (ℝ →L[ℝ] W) hL2 hfd
      refine hterm.congr fun x hx => ?_
      rw [hhL2, ContinuousLinearMap.compL_apply]
      exact HasFDerivAt.fderiv (hfdAt x hx)

/-- Smoothness of the real derivative of a smooth function on an open set. -/
private lemma contDiffOn_deriv {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f s) :
    ContDiffOn ℝ n (fun x => deriv f x) s := by
  have hfd : ContDiffOn ℝ n (fderiv ℝ f) s :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hs).mp hf).2.2
  have hterm : ContDiffOn ℝ n (fun x => clmEval1 (fderiv ℝ f x)) s :=
    smoothOn_clm_comp hs n (ℝ →L[ℝ] ℝ) ℝ clmEval1 (d := fderiv ℝ f)
      (fun m hm => hfd.of_le (by exact_mod_cast hm))
  refine hterm.congr fun x hx => ?_
  have hd : DifferentiableAt ℝ f x :=
    ((hf.differentiableOn (by simp)) x hx).differentiableAt (hs.mem_nhds hx)
  rw [deriv_eq_fderiv_one hd]
  rfl

private def W0 : Type := ℝ →L[ℝ] ℝ

instance : NormedAddCommGroup W0 := inferInstanceAs (NormedAddCommGroup (ℝ →L[ℝ] ℝ))
instance : NormedSpace ℝ W0 := inferInstanceAs (NormedSpace ℝ (ℝ →L[ℝ] ℝ))

/-- Smoothness of the reciprocal of a nowhere-vanishing smooth real function. -/
private lemma smoothOn_inv {s : Set ℝ} (hs : IsOpen s) :
    ∀ (n : ℕ) {f : ℝ → ℝ}, (∀ m : ℕ, m ≤ n → ContDiffOn ℝ m f s) →
      (∀ x ∈ s, f x ≠ 0) → ContDiffOn ℝ n (fun x => (f x)⁻¹) s := by
  intro n
  induction n with
  | zero =>
    intro f hf hne
    exact contDiffOn_zero.mpr (ContinuousOn.inv₀ (hf 0 (Nat.zero_le _)).continuousOn hne)
  | succ k ih =>
    intro f hf hne
    rw [Nat.cast_succ]
    have hf' : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ m f s := fun m hm => hf m (Nat.le_succ_of_le hm)
    have hne0 : ((k : WithTop ℕ∞) + 1) ≠ 0 := by simp
    have hder : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ m (fun x => deriv f x) s := fun m hm =>
      contDiffOn_deriv hs (hf (m + 1) (Nat.succ_le_succ hm))
    have hfdAt : ∀ x : ℝ, x ∈ s →
        HasFDerivAt (fun y => (f y)⁻¹)
          (ContinuousLinearMap.toSpanSingleton ℝ
            (-(f x)⁻¹ * (f x)⁻¹ * deriv f x)) x := by
      intro x hx
      have hd : DifferentiableAt ℝ f x :=
        ((hf (k + 1) (le_refl _)).differentiableOn hne0 x hx).differentiableAt
          (hs.mem_nhds hx)
      exact hasDerivAt_iff_hasFDerivAt.mp (hasDerivAt_inv' hd.hasDerivAt (hne x hx))
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hs).mpr ⟨?_, fun h => absurd h (by simp), ?_⟩
    · intro x hx
      exact (hfdAt x hx).differentiableAt.differentiableWithinAt
    · have hZ : ContDiffOn ℝ k (fun x => (f x)⁻¹) s := ih hf' hne
      have hZZ : ContDiffOn ℝ k (fun x => (f x)⁻¹ * (f x)⁻¹) s :=
        smoothOn_bilinear hs k ℝ ℝ ℝ (ContinuousLinearMap.mul ℝ ℝ)
          (fun m hm => hZ.of_le (by exact_mod_cast hm))
          (fun m hm => hZ.of_le (by exact_mod_cast hm))
      have hZZD : ContDiffOn ℝ k (fun x => (f x)⁻¹ * (f x)⁻¹ * deriv f x) s :=
        smoothOn_bilinear hs k ℝ ℝ ℝ (ContinuousLinearMap.mul ℝ ℝ)
          (fun m hm => hZZ.of_le (by exact_mod_cast hm)) hder
      have hneg1 : ContDiffOn ℝ k (fun x => (-1:ℝ)) s :=
        smoothOn_const hs k ℝ (-1)
      have hinner : ContDiffOn ℝ k (fun x => -(f x)⁻¹ * (f x)⁻¹ * deriv f x) s := by
        have hneg := smoothOn_bilinear hs k ℝ ℝ ℝ (ContinuousLinearMap.mul ℝ ℝ)
          (fun m hm => hneg1.of_le (by exact_mod_cast hm))
          (fun m hm => hZZD.of_le (by exact_mod_cast hm))
        refine hneg.congr fun x _ => ?_
        simp [ContinuousLinearMap.mul_apply']
      have hcore : ContDiffOn ℝ k
          (fun x => ContinuousLinearMap.lsmul ℝ ℝ
            (-(f x)⁻¹ * (f x)⁻¹ * deriv f x)) s :=
        smoothOn_clm_comp hs k ℝ (ℝ →L[ℝ] ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
            (d := fun x => -(f x)⁻¹ * (f x)⁻¹ * deriv f x)
            (fun m hm => hinner.of_le (by exact_mod_cast hm))
      refine hcore.congr fun x hx => ?_
      rw [← toSpanSingleton_eq_lsmul]
      exact HasFDerivAt.fderiv (hfdAt x hx)


theorem exists_smooth_collar_width (G : AngularGeometry P) (sign : Bool) (j : Fin m) :
    ∃ (w : ℝ → ℝ) (c : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi (G.room sign j).start) ∧
      ∀ u, (G.room sign j).start < u →
        0 < w u ∧ w u ≤ (G.room sign j).collarWidth u ∧
        |deriv w u| ≤ Real.exp (c * P.referenceLog j u) ∧
        1 / w u ≤ Real.exp (c * P.referenceLog j u) := by
  have hconst : 0 < G.constant := G.constant_positive
  have hep : 0 < G.epsilon j := G.epsilon_positive j
  have hopen : IsOpen (Set.Ioi (G.room sign j).start) := isOpen_Ioi
  have hK0 : 0 ≤ ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the smoothness towers on the whole line
  have hlogU : ∀ n : ℕ, ContDiffOn ℝ n (P.referenceLog j) univ := fun n =>
    ((P.referenceLog_smooth j).of_le (by simp)).contDiffOn
  have hrateU : ∀ n : ℕ, ContDiffOn ℝ n (P.rate j) univ := by
    intro n
    have hfd : ∀ m : ℕ, m ≤ n → ContDiffOn ℝ m (fderiv ℝ (P.referenceLog j)) univ :=
      fun m hm => (by simpa only [fderivWithin_univ] using
        (hlogU (m + 1)).fderivWithin uniqueDiffOn_univ (le_refl _))
    have hterm := smoothOn_clm_comp isOpen_univ n (ℝ →L[ℝ] ℝ) ℝ clmEval1
      (d := fderiv ℝ (P.referenceLog j)) hfd
    refine hterm.congr fun x _ => ?_
    have hd : DifferentiableAt ℝ (P.referenceLog j) x :=
      ((hlogU (n + 1)).differentiableOn (by simp)) x (mem_univ x) |>.differentiableAt
        (isOpen_univ.mem_nhds (mem_univ x))
    show deriv (P.referenceLog j) x = clmEval1 (fderiv ℝ (P.referenceLog j) x)
    rw [deriv_eq_fderiv_one hd]
    rfl
  have hrate'U : ∀ n : ℕ, ContDiffOn ℝ n (fun x => deriv (P.rate j) x) univ := by
    intro n
    have hfd : ∀ m : ℕ, m ≤ n → ContDiffOn ℝ m (fderiv ℝ (P.rate j)) univ :=
      fun m hm => (by simpa only [fderivWithin_univ] using
        (hrateU (m + 1)).fderivWithin uniqueDiffOn_univ (le_refl _))
    have hterm := smoothOn_clm_comp isOpen_univ n (ℝ →L[ℝ] ℝ) ℝ clmEval1
      (d := fderiv ℝ (P.rate j)) hfd
    refine hterm.congr fun x _ => ?_
    have hd : DifferentiableAt ℝ (P.rate j) x :=
      ((hrateU (n + 1)).differentiableOn (by simp)) x (mem_univ x) |>.differentiableAt
        (isOpen_univ.mem_nhds (mem_univ x))
    show deriv (P.rate j) x = clmEval1 (fderiv ℝ (P.rate j) x)
    rw [deriv_eq_fderiv_one hd]
    rfl
  have hcontDeriv : Continuous (deriv (P.rate j)) := by
    have h1 : ContDiffOn ℝ 1 (fun x => deriv (P.rate j) x) univ :=
      contDiffOn_deriv isOpen_univ (n := 1) ((hrateU 2).of_le (by push_cast; norm_num))
    exact continuousOn_univ.mp h1.continuousOn
  -- the error is eventually below one
  have hev : ∀ᶠ u in atTop, G.error.value u < 1 :=
    (G.error.tends_zero).eventually
      (Filter.eventually_of_mem
        ((isOpen_Iio).mem_nhds (show (0:ℝ) ∈ Set.Iio 1 by norm_num))
        fun y hy => Set.mem_Iio.mp hy)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp hev
  have hcOn : ContinuousOn (deriv (P.rate j)) (Set.Icc (G.room sign j).start U) :=
    hcontDeriv.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcOn
  have hBpos : 0 < (G.constant ^ 3 / G.epsilon j) * (2:ℝ) ^ (G.polylogPower + G.polylogPower) :=
    mul_pos (div_pos (pow_pos hconst 3) hep)
      (pow_pos (show (0:ℝ) < 2 by norm_num) _)
  have hDpos : 0 < 2 * G.epsilon j * G.constant ^ 4 *
      (2:ℝ) ^ (G.polylogPower + G.polylogPower) :=
    mul_pos (mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) hep) (pow_pos hconst 4))
      (pow_pos (show (0:ℝ) < 2 by norm_num) _)
  refine ⟨fun u => G.epsilon j / (G.constant * (P.rate j u) ^ 2),
    max (|Real.log ((G.constant ^ 3 / G.epsilon j) *
      (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
      (max (|Real.log (2 * G.epsilon j * G.constant ^ 4 *
        (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
        (2 * G.epsilon j * G.constant ^ 2 * M)), ?_, ?_⟩
  · -- smoothness
    have hrateI : ∀ n : ℕ, ContDiffOn ℝ n (P.rate j) (Set.Ioi (G.room sign j).start) :=
      fun n => (hrateU n).mono (Set.subset_univ _)
    have hg2 : ∀ n : ℕ, ContDiffOn ℝ n (fun u => (P.rate j u) ^ 2)
        (Set.Ioi (G.room sign j).start) := by
      intro n
      refine (smoothOn_bilinear hopen n ℝ ℝ ℝ (ContinuousLinearMap.mul ℝ ℝ)
        (fun m _ => hrateI m) (fun m _ => hrateI m)).congr fun u _ => ?_
      show (P.rate j u) ^ 2 = ((ContinuousLinearMap.mul ℝ ℝ) (P.rate j u)) (P.rate j u)
      rw [pow_two, ContinuousLinearMap.mul_apply']
    have hginv : ∀ n : ℕ, ContDiffOn ℝ n (fun u => ((P.rate j u) ^ 2)⁻¹)
        (Set.Ioi (G.room sign j).start) := fun n =>
      smoothOn_inv hopen n
        (fun m _ => hg2 m)
        (fun u hu => pow_ne_zero 2
          (ne_of_gt (G.rates_positive sign j u (Set.mem_Ioi.mp hu))))
    refine (contDiffOn_iff_forall_nat_le.mpr fun n _ => ?_)
    refine (smoothOn_bilinear hopen n ℝ ℝ ℝ (ContinuousLinearMap.mul ℝ ℝ)
      (fun m _ => smoothOn_const hopen m ℝ (G.epsilon j / G.constant))
      (fun m _ => hginv m)).congr fun u _ => ?_
    show G.epsilon j / (G.constant * (P.rate j u) ^ 2)
        = (G.epsilon j / G.constant) * ((P.rate j u) ^ 2)⁻¹
    field_simp
  · -- the bounds
    intro u hu
    have hrpos : 0 < P.rate j u := G.rates_positive sign j u hu
    have hL1 : 1 < P.referenceLog j u := G.reference_positive sign j j u hu
    obtain ⟨hrateLB, hrateUB⟩ := G.real_rate_bounds sign j j u hu
    have hrate1c : (1:ℝ) / G.constant ≤ P.rate j u := by
      have h1 : (1:ℝ) / G.constant < P.referenceLog j u / G.constant :=
        (div_lt_iff₀ hconst).mpr (by field_simp; exact hL1)
      linarith [h1, hrateLB]
    have hcr : (1:ℝ) ≤ G.constant * P.rate j u := by
      rw [mul_comm]
      exact (div_le_iff₀ hconst).mp hrate1c
    have hpolyExp : ∀ L : ℝ, 1 ≤ L →
        L ^ 2 * ((1 + Real.log L) ^ G.polylogPower) ^ 2 ≤
          (2:ℝ) ^ (G.polylogPower + G.polylogPower) * Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * L) := by
      intro L hL
      have h0 : 0 ≤ L := by linarith
      have hL2 : (0:ℝ) ≤ L ^ 2 := pow_nonneg h0 2
      have hlogL : Real.log L ≤ L := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < L by linarith)
        linarith
      have h3 : (1 + Real.log L) ^ G.polylogPower ≤ (1 + L) ^ G.polylogPower :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg hL]) (by linarith) _
      have h3b : ((1 + Real.log L) ^ G.polylogPower) ^ 2 ≤ ((1 + L) ^ G.polylogPower) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (by linarith [Real.log_nonneg hL]) _) h3 2
      have h4 : (1 + L) ^ G.polylogPower ≤ (2 * L) ^ G.polylogPower :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have h5 : ((1 + L) ^ G.polylogPower) ^ 2 ≤ ((2 * L) ^ G.polylogPower) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (by linarith) _) h4 2
      have h6 : ((2 * L) ^ G.polylogPower) ^ 2 =
          (2:ℝ) ^ (G.polylogPower + G.polylogPower) *
            L ^ (G.polylogPower + G.polylogPower) := by
        rw [pow_two, ← pow_add, mul_pow]
      have h8 : L ^ (G.polylogPower + G.polylogPower + 2) ≤ Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * L) := by
        have h81 : L ≤ Real.exp L := le_exp_self L
        have h82 : L ^ (G.polylogPower + G.polylogPower + 2)
            ≤ (Real.exp L) ^ (G.polylogPower + G.polylogPower + 2) :=
          pow_le_pow_left₀ h0 h81 _
        have h83 : (Real.exp L) ^ (G.polylogPower + G.polylogPower + 2)
            = Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * L) := by
          rw [← Real.exp_nat_mul]
        rw [h83] at h82
        exact h82
      calc L ^ 2 * ((1 + Real.log L) ^ G.polylogPower) ^ 2
          ≤ L ^ 2 * ((2 * L) ^ G.polylogPower) ^ 2 :=
            mul_le_mul_of_nonneg_left (le_trans h3b h5) hL2
        _ = (2:ℝ) ^ (G.polylogPower + G.polylogPower) *
              L ^ (G.polylogPower + G.polylogPower + 2) := by rw [h6, pow_add]; ring
        _ ≤ (2:ℝ) ^ (G.polylogPower + G.polylogPower) * Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * L) :=
            mul_le_mul_of_nonneg_left h8 (pow_nonneg (by norm_num) _)
    have hsqr : (P.rate j u) ^ 2 ≤ G.constant ^ 2 *
        ((2:ℝ) ^ (G.polylogPower + G.polylogPower) * Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u)) := by
      have h2 : (P.rate j u) ^ 2 ≤ (G.constant * P.referenceLog j u *
          (1 + Real.log (P.referenceLog j u)) ^ G.polylogPower) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hrpos) hrateUB 2
      have h3 : (G.constant * P.referenceLog j u *
          (1 + Real.log (P.referenceLog j u)) ^ G.polylogPower) ^ 2
          = G.constant ^ 2 * (P.referenceLog j u) ^ 2 *
            ((1 + Real.log (P.referenceLog j u)) ^ G.polylogPower) ^ 2 := by
        rw [pow_two, pow_two, pow_two]
        ring
      rw [h3] at h2
      have h4 := hpolyExp (P.referenceLog j u) (le_of_lt hL1)
      have h5 : G.constant ^ 2 * ((P.referenceLog j u) ^ 2 *
            ((1 + Real.log (P.referenceLog j u)) ^ G.polylogPower) ^ 2) ≤
          G.constant ^ 2 * ((2:ℝ) ^ (G.polylogPower + G.polylogPower) *
            Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u)) :=
        mul_le_mul_of_nonneg_left h4 (pow_nonneg (le_of_lt hconst) 2)
      calc (P.rate j u) ^ 2 ≤ G.constant ^ 2 * (P.referenceLog j u) ^ 2 *
            ((1 + Real.log (P.referenceLog j u)) ^ G.polylogPower) ^ 2 := h2
        _ = G.constant ^ 2 * ((P.referenceLog j u) ^ 2 *
            ((1 + Real.log (P.referenceLog j u)) ^ G.polylogPower) ^ 2) :=
            mul_assoc _ _ _
        _ ≤ G.constant ^ 2 * ((2:ℝ) ^ (G.polylogPower + G.polylogPower) *
            Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u)) := h5
    have hkey : (1:ℝ) / (G.constant * (P.rate j u) ^ 3) ≤ G.constant ^ 2 := by
      have hden : 0 < G.constant * (P.rate j u) ^ 3 := mul_pos hconst (pow_pos hrpos 3)
      have hprod : G.constant ^ 2 * (G.constant * (P.rate j u) ^ 3)
          = (G.constant * P.rate j u) ^ 3 := by ring
      have hp2 : (1:ℝ) ≤ (G.constant * P.rate j u) ^ 2 := by nlinarith [hcr]
      have hp3 : (1:ℝ) ≤ (G.constant * P.rate j u) ^ 3 := by nlinarith [hcr, hp2]
      exact (div_le_iff₀ hden).mpr (by rw [hprod]; exact hp3)
    have hfac : 0 ≤ 2 * G.epsilon j * G.constant ^ 2 :=
      mul_nonneg (by linarith) (pow_nonneg (le_of_lt hconst) 2)
    -- the derivative of w
    have hdd : HasDerivAt (P.rate j) (deriv (P.rate j) u) u :=
      (((hrateU 1).differentiableOn (by simp)) u (mem_univ u)).differentiableAt
        (isOpen_univ.mem_nhds (mem_univ u)) |>.hasDerivAt
    have h2 : HasDerivAt (fun v => P.rate j v * P.rate j v)
        (2 * (P.rate j u) * deriv (P.rate j) u) u := by
      have h := hasDerivAt_mul' hdd hdd
      have hv2 : P.rate j u * deriv (P.rate j) u + deriv (P.rate j) u * P.rate j u
          = 2 * (P.rate j u) * deriv (P.rate j) u := by ring
      rwa [hv2] at h
    have hgd : HasDerivAt (fun v => G.constant * (P.rate j v * P.rate j v))
        (G.constant * (2 * (P.rate j u) * deriv (P.rate j) u)) u :=
      hasDerivAt_const_mul G.constant h2
    have hw'val : deriv (fun v => G.epsilon j / (G.constant * (P.rate j v) ^ 2)) u
        = -(2 * G.epsilon j / G.constant) * deriv (P.rate j) u / (P.rate j u) ^ 3 := by
      have hfeq : (fun v => G.epsilon j / (G.constant * (P.rate j v) ^ 2))
          = fun v => G.epsilon j / G.constant * ((P.rate j v * P.rate j v))⁻¹ := by
        funext v
        field_simp
      rw [hfeq]
      have hinv : HasDerivAt (fun v => ((P.rate j v * P.rate j v))⁻¹)
          (-(P.rate j u * P.rate j u)⁻¹ * (P.rate j u * P.rate j u)⁻¹ *
            (2 * (P.rate j u) * deriv (P.rate j) u)) u :=
        hasDerivAt_inv' h2 (mul_ne_zero (ne_of_gt hrpos) (ne_of_gt hrpos))
      have hwm : HasDerivAt (fun v => G.epsilon j / G.constant * ((P.rate j v * P.rate j v))⁻¹)
          ((G.epsilon j / G.constant) * (-(P.rate j u * P.rate j u)⁻¹ * (P.rate j u * P.rate j u)⁻¹ *
            (2 * (P.rate j u) * deriv (P.rate j) u))) u :=
        hasDerivAt_const_mul (G.epsilon j / G.constant) hinv
      have hv : (G.epsilon j / G.constant) * (-(P.rate j u * P.rate j u)⁻¹ * (P.rate j u * P.rate j u)⁻¹ *
            (2 * (P.rate j u) * deriv (P.rate j) u))
          = -(2 * G.epsilon j / G.constant) * deriv (P.rate j) u / (P.rate j u) ^ 3 := by
        field_simp
      rw [hwm.deriv, hv]
    have hdbound0 : |deriv (fun v => G.epsilon j / (G.constant * (P.rate j v) ^ 2)) u|
        ≤ 2 * G.epsilon j * G.constant ^ 2 * |deriv (P.rate j) u| := by
      have hrpos3 : 0 < (P.rate j u) ^ 3 := pow_pos hrpos 3
      have hcpos : 0 < 2 * G.epsilon j / G.constant := by positivity
      have hval : |deriv (fun v => G.epsilon j / (G.constant * (P.rate j v) ^ 2)) u|
          = (2 * G.epsilon j / G.constant) * |deriv (P.rate j) u| / (P.rate j u) ^ 3 := by
        rw [hw'val, abs_div, abs_mul, abs_neg, abs_of_pos hcpos, abs_pow, abs_of_pos hrpos]
      rw [hval]
      have hsplit : (2 * G.epsilon j / G.constant) * |deriv (P.rate j) u| / (P.rate j u) ^ 3
          = 2 * G.epsilon j * ((1:ℝ) / (G.constant * (P.rate j u) ^ 3)) *
            |deriv (P.rate j) u| := by
        field_simp
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkey (by positivity)) (abs_nonneg _)
    -- the absorption lemma for multiplicative constants
    have habsorb : ∀ A : ℝ, 0 < A →
        A * Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u) ≤
          Real.exp ((|Real.log A| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ)) * P.referenceLog j u) := by
      intro A hA
      rw [← Real.exp_log hA, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_exp]
      have h6 : Real.log A ≤ |Real.log A| * P.referenceLog j u := by
        nlinarith [le_abs_self (Real.log A), abs_nonneg (Real.log A), hL1]
      have h7 : (|Real.log A| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ)) * P.referenceLog j u
          = |Real.log A| * P.referenceLog j u + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u := add_mul _ _ _
      rw [h7]
      linarith [h6]
    -- the reciprocal bound
    have hrec : 1 / (G.epsilon j / (G.constant * (P.rate j u) ^ 2))
        ≤ Real.exp (max (|Real.log ((G.constant ^ 3 / G.epsilon j) *
          (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
          (max (|Real.log (2 * G.epsilon j * G.constant ^ 4 *
            (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
          (2 * G.epsilon j * G.constant ^ 2 * M)) * P.referenceLog j u) := by
      rw [one_div_div]
      have hB : G.constant * (P.rate j u) ^ 2 / G.epsilon j
          ≤ (G.constant ^ 3 / G.epsilon j) * (2:ℝ) ^ (G.polylogPower + G.polylogPower) *
            Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u) := by
        have h1 : G.constant * (P.rate j u) ^ 2 ≤
            (G.constant ^ 3 / G.epsilon j) * (2:ℝ) ^ (G.polylogPower + G.polylogPower) *
              Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u) *
              G.epsilon j := by
          calc G.constant * (P.rate j u) ^ 2
              ≤ G.constant * (G.constant ^ 2 * ((2:ℝ) ^ (G.polylogPower + G.polylogPower) *
                Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u))) :=
                mul_le_mul_of_nonneg_left hsqr (le_of_lt hconst)
            _ = (G.constant ^ 3 / G.epsilon j) * (2:ℝ) ^ (G.polylogPower + G.polylogPower) *
                  Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u) *
                  G.epsilon j := by
                  field_simp
        exact (div_le_iff₀ hep).mpr h1
      have hBexp := habsorb ((G.constant ^ 3 / G.epsilon j) *
        (2:ℝ) ^ (G.polylogPower + G.polylogPower)) hBpos
      refine le_trans (le_trans hB hBexp) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by linarith : (0:ℝ) ≤ P.referenceLog j u)))
    refine ⟨div_pos hep (mul_pos hconst (pow_pos hrpos 2)), G.collar_width_lower sign j u hu,
      ?_, hrec⟩
    rcases lt_or_ge U u with hUu | hUu
    · have hE1 : G.error.value u ≤ 1 := le_of_lt (hU u (le_of_lt hUu))
      have hd1 : |deriv (P.rate j) u| ≤ (P.rate j u) ^ 2 := by
        calc |deriv (P.rate j) u| ≤ G.error.value u * (P.rate j u) ^ 2 :=
            G.second_rate_small sign j j u hu
          _ ≤ 1 * (P.rate j u) ^ 2 :=
              mul_le_mul_of_nonneg_right hE1 (pow_nonneg (le_of_lt hrpos) 2)
          _ = (P.rate j u) ^ 2 := one_mul _
      have hd2 : |deriv (P.rate j) u| ≤ G.constant ^ 2 *
          ((2:ℝ) ^ (G.polylogPower + G.polylogPower) * Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u)) :=
        hd1.trans hsqr
      have hdb : |deriv (fun v => G.epsilon j / (G.constant * (P.rate j v) ^ 2)) u|
          ≤ 2 * G.epsilon j * G.constant ^ 4 *
            (2:ℝ) ^ (G.polylogPower + G.polylogPower) * Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u) := by
        calc |deriv (fun v => G.epsilon j / (G.constant * (P.rate j v) ^ 2)) u|
            ≤ 2 * G.epsilon j * G.constant ^ 2 * |deriv (P.rate j) u| := hdbound0
          _ ≤ 2 * G.epsilon j * G.constant ^ 2 * (G.constant ^ 2 *
                ((2:ℝ) ^ (G.polylogPower + G.polylogPower) *
                  Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u))) :=
                mul_le_mul_of_nonneg_left hd2 hfac
          _ = 2 * G.epsilon j * G.constant ^ 4 *
                (2:ℝ) ^ (G.polylogPower + G.polylogPower) *
                Real.exp (((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ) * P.referenceLog j u) := by ring
      refine le_trans hdb (le_trans (habsorb (2 * G.epsilon j * G.constant ^ 4 *
        (2:ℝ) ^ (G.polylogPower + G.polylogPower)) hDpos) ?_)
      refine Real.exp_le_exp.mpr ?_
      exact mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (by linarith : (0:ℝ) ≤ P.referenceLog j u)
    · have huM : u ∈ Set.Icc (G.room sign j).start U := ⟨le_of_lt hu, hUu⟩
      have hd1 : |deriv (P.rate j) u| ≤ M := by
        have h := hM u huM
        simpa using h
      refine le_trans hdbound0 (le_trans (mul_le_mul_of_nonneg_left hd1 hfac) ?_)
      refine le_trans (le_exp_self _) ?_
      refine Real.exp_le_exp.mpr ?_
      have hcX : 2 * G.epsilon j * G.constant ^ 2 * M ≤
          max (|Real.log ((G.constant ^ 3 / G.epsilon j) *
            (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
            (max (|Real.log (2 * G.epsilon j * G.constant ^ 4 *
              (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
            (2 * G.epsilon j * G.constant ^ 2 * M)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hc0 : 0 ≤ max (|Real.log ((G.constant ^ 3 / G.epsilon j) *
          (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
            (max (|Real.log (2 * G.epsilon j * G.constant ^ 4 *
              (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
            (2 * G.epsilon j * G.constant ^ 2 * M)) :=
        le_trans (add_nonneg (abs_nonneg _) hK0) (le_max_left _ _)
      calc 2 * G.epsilon j * G.constant ^ 2 * M
          ≤ max (|Real.log ((G.constant ^ 3 / G.epsilon j) *
              (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
              (max (|Real.log (2 * G.epsilon j * G.constant ^ 4 *
                (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
              (2 * G.epsilon j * G.constant ^ 2 * M)) := hcX
        _ = max (|Real.log ((G.constant ^ 3 / G.epsilon j) *
              (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
              (max (|Real.log (2 * G.epsilon j * G.constant ^ 4 *
                (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
              (2 * G.epsilon j * G.constant ^ 2 * M)) * 1 := (mul_one _).symm
        _ ≤ max (|Real.log ((G.constant ^ 3 / G.epsilon j) *
              (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
              (max (|Real.log (2 * G.epsilon j * G.constant ^ 4 *
                (2:ℝ) ^ (G.polylogPower + G.polylogPower))| + ((G.polylogPower + G.polylogPower + 2 : ℕ) : ℝ))
              (2 * G.epsilon j * G.constant ^ 2 * M)) * P.referenceLog j u :=
              mul_le_mul_of_nonneg_left (le_of_lt hL1) hc0

end Library

end Toolkit

end Hilbert16.Separation

end
