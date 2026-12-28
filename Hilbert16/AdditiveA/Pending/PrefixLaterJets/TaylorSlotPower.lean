import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Taylor coefficients of a slot power times an analytic function -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The unit directions along a list of coordinates, each with zero second component. -/
private def paramDirs {p n : ℕ} (l : List (Fin p)) :
    Fin l.length → (Fin p → ℂ) × (ℂ × ComplexSpace n) :=
  fun r => ((Pi.single (l.get r) (1 : ℂ) : Fin p → ℂ), (0 : ℂ × ComplexSpace n))

private theorem paramDirs_cons_zero {p n : ℕ} (t : Fin p) (l : List (Fin p)) :
    paramDirs (n := n) (t :: l) 0 =
      ((Pi.single t (1 : ℂ) : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) := by
  simp [paramDirs]

private theorem paramDirs_cons_tail {p n : ℕ} (t : Fin p) (l : List (Fin p)) :
    Fin.tail (paramDirs (n := n) (t :: l)) = paramDirs (n := n) l := by
  funext r
  change paramDirs (n := n) (t :: l) r.succ = paramDirs (n := n) l r
  simp [paramDirs]

/-- The derivative at `0` of the restriction of `G` to a line through `x`. -/
private theorem paramDeriv_affine_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : E → ℂ} {x d : E} (hG : DifferentiableAt ℂ G x) :
    deriv (fun ζ : ℂ => G (x + ζ • d)) 0 = fderiv ℂ G x d := by
  let L : ℂ → E := fun ζ => x + ζ • d
  have hL : HasDerivAt L d 0 := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id (0 : ℂ)).smul_const d).add_const x
  have hG' : HasFDerivAt G (fderiv ℂ G x) (L 0) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := (0 : ℂ)) hG' hL.hasFDerivAt
  calc
    deriv (fun ζ : ℂ => G (x + ζ • d)) 0 = deriv (G ∘ L) 0 := rfl
    _ = fderiv ℂ G x d := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem paramNorm_add_single_le {p : ℕ} {v : Fin p → ℂ} (t : Fin p) (ζ : ℂ) :
    ‖v + ζ • (Pi.single t (1 : ℂ) : Fin p → ℂ)‖ ≤ ‖v‖ + ‖ζ‖ := by
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Pi.norm_single, norm_one, mul_one, le_refl]

private theorem paramEarly_add_single {p : ℕ} {early : Fin p → Prop} {v : Fin p → ℂ}
    {t : Fin p} (ζ : ℂ) (hv : ∀ s, ¬ early s → v s = 0) (ht : early t) :
    ∀ s, ¬ early s → (v + ζ • (Pi.single t (1 : ℂ) : Fin p → ℂ)) s = 0 := by
  intro s hs
  have hst : s ≠ t := fun h => hs (by rw [h]; exact ht)
  simp [hst, hv s hs]

/-- Cauchy estimates along a list of early unit directions, one derivative at a time: at a point
whose early part has norm at most `r - k δ` (`k` the length of the list), the derivative of order
`k` in these directions is at most `M / δ ^ k`. -/
private theorem paramDerivBound_aux {n p : ℕ}
    (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ) (y : (Fin p → ℂ) × (ℂ × ComplexSpace n))
    (early : Fin p → Prop) {r M δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ v : Fin p → ℂ, (∀ t, ¬ early t → v t = 0) → ‖v‖ ≤ r →
      AnalyticAt ℂ f (y.1 + v, y.2))
    (hM : ∀ v : Fin p → ℂ, (∀ t, ¬ early t → v t = 0) → ‖v‖ ≤ r →
      ‖f (y.1 + v, y.2)‖ ≤ M) :
    ∀ l : List (Fin p), (∀ t ∈ l, early t) → ∀ v : Fin p → ℂ,
      (∀ t, ¬ early t → v t = 0) → ‖v‖ ≤ r - (l.length : ℝ) * δ →
      ‖iteratedFDeriv ℂ l.length f (y.1 + v, y.2) (paramDirs (n := n) l)‖ ≤
        M / δ ^ l.length := by
  intro l
  induction l with
  | nil =>
    intro _ v hv hvn
    have hvr : ‖v‖ ≤ r := by simpa using hvn
    show ‖iteratedFDeriv ℂ 0 f (y.1 + v, y.2) (paramDirs (n := n) [])‖ ≤ M / δ ^ 0
    rw [iteratedFDeriv_zero_apply, pow_zero, div_one]
    exact hM v hv hvr
  | cons t l ih =>
    intro hl v hv hvn
    have ht : early t := hl t List.mem_cons_self
    have hl' : ∀ s ∈ l, early s := fun s hs => hl s (List.mem_cons_of_mem t hs)
    show ‖iteratedFDeriv ℂ (l.length + 1) f (y.1 + v, y.2) (paramDirs (n := n) (t :: l))‖ ≤
      M / δ ^ (l.length + 1)
    have hexp : ((t :: l).length : ℝ) * δ = (l.length : ℝ) * δ + δ := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [hexp] at hvn
    have hkδ : (0 : ℝ) ≤ (l.length : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hvr : ‖v‖ ≤ r := by linarith
    -- moving along `ζ e_t` with `|ζ| ≤ δ` keeps the early part within `r - k δ`
    have hnorm_line : ∀ ζ : ℂ, ‖ζ‖ ≤ δ →
        ‖v + ζ • (Pi.single t (1 : ℂ) : Fin p → ℂ)‖ ≤ r - (l.length : ℝ) * δ := by
      intro ζ hζ
      have h1 := paramNorm_add_single_le (v := v) t ζ
      linarith
    have hdiffIter : ∀ v' : Fin p → ℂ, (∀ s, ¬ early s → v' s = 0) → ‖v'‖ ≤ r →
        DifferentiableAt ℂ (iteratedFDeriv ℂ l.length f) (y.1 + v', y.2) := by
      intro v' hv' hv'r
      have hC : ContDiffAt ℂ ((l.length + 1 : ℕ) : WithTop ℕ∞) f (y.1 + v', y.2) :=
        (hf v' hv' hv'r).contDiffAt
      exact hC.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show l.length < l.length + 1 by omega))
    have hGdiff : ∀ v' : Fin p → ℂ, (∀ s, ¬ early s → v' s = 0) → ‖v'‖ ≤ r →
        DifferentiableAt ℂ (fun w => iteratedFDeriv ℂ l.length f w (paramDirs (n := n) l))
          (y.1 + v', y.2) := fun v' hv' hv'r =>
      (hdiffIter v' hv' hv'r).continuousMultilinear_apply_const (paramDirs (n := n) l)
    have hpt : ∀ ζ : ℂ, (y.1 + v, y.2) +
        ζ • ((Pi.single t (1 : ℂ) : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) =
          (y.1 + (v + ζ • (Pi.single t (1 : ℂ) : Fin p → ℂ)), y.2) := by
      intro ζ
      ext <;> simp [add_assoc]
    -- the restriction to the line through `v` in direction `e_t`
    obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, ∀ ζ : ℂ, g ζ =
        iteratedFDeriv ℂ l.length f (y.1 + (v + ζ • (Pi.single t (1 : ℂ) : Fin p → ℂ)), y.2)
          (paramDirs (n := n) l) :=
      ⟨fun ζ => iteratedFDeriv ℂ l.length f (y.1 + (v + ζ • (Pi.single t (1 : ℂ) : Fin p → ℂ)), y.2)
        (paramDirs (n := n) l), fun ζ => rfl⟩
    have hgaff : g = fun ζ : ℂ =>
        (fun w => iteratedFDeriv ℂ l.length f w (paramDirs (n := n) l))
          ((y.1 + v, y.2) + ζ • ((Pi.single t (1 : ℂ) : Fin p → ℂ), (0 : ℂ × ComplexSpace n))) := by
      funext ζ
      simp only [hg, hpt]
    have hdiffg : ∀ ζ : ℂ, ‖ζ‖ ≤ δ → DifferentiableAt ℂ g ζ := by
      intro ζ hζ
      rw [hgaff]
      have hAt : DifferentiableAt ℂ (fun w => iteratedFDeriv ℂ l.length f w (paramDirs (n := n) l))
          ((y.1 + v, y.2) +
            ζ • ((Pi.single t (1 : ℂ) : Fin p → ℂ), (0 : ℂ × ComplexSpace n))) := by
        rw [hpt ζ]
        exact hGdiff _ (paramEarly_add_single ζ hv ht) ((hnorm_line ζ hζ).trans (by linarith))
      have hline : DifferentiableAt ℂ (fun ζ : ℂ =>
          (y.1 + v, y.2) + ζ • ((Pi.single t (1 : ℂ) : Fin p → ℂ), (0 : ℂ × ComplexSpace n))) ζ :=
        (differentiableAt_id.smul_const _).const_add _
      exact hAt.comp ζ hline
    have hderiv_g : deriv g 0 = fderiv ℂ (fun w => iteratedFDeriv ℂ l.length f w (paramDirs (n := n) l))
        (y.1 + v, y.2) ((Pi.single t (1 : ℂ) : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) := by
      rw [hgaff]
      exact paramDeriv_affine_zero
        (d := ((Pi.single t (1 : ℂ) : Fin p → ℂ), (0 : ℂ × ComplexSpace n)))
        (hGdiff v hv hvr)
    have hdisc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) δ) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hδ.ne']
      intro ζ hζ
      rw [Metric.mem_closedBall, dist_zero_right] at hζ
      exact (hdiffg ζ hζ).differentiableWithinAt
    have hC : ∀ ζ ∈ Metric.sphere (0 : ℂ) δ, ‖g ζ‖ ≤ M / δ ^ l.length := by
      intro ζ hζ
      rw [mem_sphere_zero_iff_norm] at hζ
      rw [hg ζ]
      exact ih hl' _ (paramEarly_add_single ζ hv ht) (hnorm_line ζ hζ.le)
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdisc hC
    have hsucc := (hdiffIter v hv hvr).iteratedFDeriv_succ_apply_left'
      (m := paramDirs (n := n) (t :: l))
    rw [paramDirs_cons_zero, paramDirs_cons_tail] at hsucc
    calc ‖iteratedFDeriv ℂ (l.length + 1) f (y.1 + v, y.2) (paramDirs (n := n) (t :: l))‖
        = ‖deriv g 0‖ := by rw [hsucc, hderiv_g]
      _ ≤ (M / δ ^ l.length) / δ := hcauchy
      _ = M / δ ^ (l.length + 1) := by rw [pow_succ, div_div]

/-- A function analytic and bounded by `M` on the closed polydisc of radius `r` in the early
coordinates about `y` has its Taylor coefficient of an early multi-index `β` bounded by
`M (|β| + 1)^|β| / r^|β|`. -/
private theorem tsNorm_smallTaylorCoeffParam_le {n p : ℕ}
    (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ) (y : (Fin p → ℂ) × (ℂ × ComplexSpace n))
    (early : Fin p → Prop) {r M : ℝ} (hr : 0 < r)
    (hf : ∀ v : Fin p → ℂ, (∀ t, ¬ early t → v t = 0) → ‖v‖ ≤ r →
      AnalyticAt ℂ f (y.1 + v, y.2))
    (hM : ∀ v : Fin p → ℂ, (∀ t, ¬ early t → v t = 0) → ‖v‖ ≤ r →
      ‖f (y.1 + v, y.2)‖ ≤ M)
    (β : Fin p → ℕ) (hβ : ∀ t, ¬ early t → β t = 0) :
    ‖smallTaylorCoeffParam f y β‖ ≤
      M * ((∑ t, (β t : ℝ)) + 1) ^ (∑ t, β t) / r ^ (∑ t, β t) := by
  -- the number of derivatives is the total order `∑ t, β t`
  have hlen : (multiIndexList β).length = ∑ t, β t := by
    simp [multiIndexList, List.length_flatMap, List.length_replicate, Fin.sum_univ_def]
  have hearly : ∀ t ∈ multiIndexList β, early t := by
    intro t ht
    unfold multiIndexList at ht
    obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp ht
    obtain ⟨hβs, rfl⟩ := List.mem_replicate.mp hs
    by_contra hnot
    exact hβs (hβ _ hnot)
  have hSR : (∑ t, (β t : ℝ)) = ((multiIndexList β).length : ℝ) := by
    rw [hlen, Nat.cast_sum]
  have hLpos : (0 : ℝ) < ((multiIndexList β).length : ℝ) + 1 := by positivity
  -- the radius per derivative: `δ = r / (N + 1)`, so that `N δ ≤ r` and `δ⁻ᴺ = (N + 1)ᴺ / rᴺ`
  have hδ : 0 < r / (((multiIndexList β).length : ℝ) + 1) := div_pos hr hLpos
  have hNδ : ((multiIndexList β).length : ℝ) * (r / (((multiIndexList β).length : ℝ) + 1)) ≤ r := by
    rw [← mul_div_assoc, div_le_iff₀ hLpos]
    nlinarith [hr]
  have hcore := paramDerivBound_aux f y early hδ hf hM (multiIndexList β) hearly 0
    (fun _ _ => rfl) (by rw [norm_zero]; linarith)
  rw [add_zero] at hcore
  have hfac : (1 : ℝ) ≤ ‖∏ t, ((β t).factorial : ℂ)‖ := by
    have hpos : 0 < ∏ t, (β t).factorial := Finset.prod_pos fun t _ => Nat.factorial_pos (β t)
    rw [← Nat.cast_prod, Complex.norm_natCast]
    exact_mod_cast hpos
  rw [hSR, ← hlen]
  unfold smallTaylorCoeffParam
  rw [norm_div]
  refine (div_le_self (norm_nonneg _) hfac).trans ?_
  refine hcore.trans (le_of_eq ?_)
  rw [div_pow, div_div_eq_mul_div]

/-- The slot scaling: multiplies the `t₀`-th coordinate of the first component by `c`. -/
private def tsScale {p n : ℕ} (t₀ : Fin p) (c : ℂ) :
    ((Fin p → ℂ) × (ℂ × ComplexSpace n)) →L[ℂ] ((Fin p → ℂ) × (ℂ × ComplexSpace n)) :=
  ContinuousLinearMap.prodMap
    (ContinuousLinearMap.pi fun t : Fin p =>
      (if t = t₀ then c else 1) • (ContinuousLinearMap.proj t : (Fin p → ℂ) →L[ℂ] ℂ))
    (ContinuousLinearMap.id ℂ (ℂ × ComplexSpace n))

private theorem tsScale_fst {p n : ℕ} (t₀ : Fin p) (c : ℂ)
    (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)) :
    (tsScale t₀ c y).1 = fun t => (if t = t₀ then c else 1) * y.1 t := by
  funext t
  by_cases h : t = t₀
  · subst h
    simp [tsScale]
  · simp [tsScale, h]

private theorem tsScale_snd {p n : ℕ} (t₀ : Fin p) (c : ℂ)
    (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)) :
    (tsScale t₀ c y).2 = y.2 := by
  simp [tsScale]

private theorem tsScale_fix {p n : ℕ} (t₀ : Fin p) (c : ℂ)
    (y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (hy₀ : y₀.1 t₀ = 0) :
    tsScale t₀ c y₀ = y₀ := by
  refine Prod.ext ?_ (tsScale_snd t₀ c y₀)
  rw [tsScale_fst]
  funext t
  by_cases h : t = t₀
  · subst h
    simp [hy₀]
  · simp [h]

private theorem tsScale_polydisc {p n : ℕ} (t₀ : Fin p) (c : ℂ)
    (y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (hy₀ : y₀.1 t₀ = 0) (v : Fin p → ℂ) :
    tsScale t₀ c (y₀.1 + v, y₀.2) =
      (y₀.1 + fun t => (if t = t₀ then c else 1) * v t, y₀.2) := by
  refine Prod.ext ?_ (tsScale_snd t₀ c _)
  rw [tsScale_fst]
  funext t
  by_cases h : t = t₀
  · subst h
    simp [hy₀]
  · simp [h]

private theorem tsScale_norm_le {p : ℕ} (t₀ : Fin p) {c : ℂ} (hc : ‖c‖ ≤ 1) (v : Fin p → ℂ) :
    ‖(fun t : Fin p => (if t = t₀ then c else 1) * v t)‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun t => ?_
  rw [norm_mul]
  have hs : ‖(if t = t₀ then c else 1)‖ ≤ 1 := by
    split_ifs
    · exact hc
    · simp
  calc ‖(if t = t₀ then c else 1)‖ * ‖v t‖ ≤ 1 * ‖v t‖ :=
        mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ = ‖v t‖ := one_mul _
    _ ≤ ‖v‖ := norm_le_pi_norm v t

/-- Scaling a unit direction of the first component multiplies it by the factor of its slot. -/
private theorem tsScale_single {p n : ℕ} (t₀ : Fin p) (c : ℂ) (a : Fin p) :
    tsScale t₀ c ((Pi.single a 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) =
      (if a = t₀ then c else 1) • ((Pi.single a 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) := by
  refine Prod.ext ?_ ?_
  · rw [tsScale_fst, Prod.smul_fst]
    funext t
    by_cases ht : t = a
    · subst ht
      simp
    · simp [ht]
  · rw [tsScale_snd, Prod.smul_snd, smul_zero]

/-- Each index occurs in `multiIndexList β` with multiplicity `β`. -/
private theorem tsMultiIndexList_count {p : ℕ} (β : Fin p → ℕ) (t : Fin p) :
    (multiIndexList β).count t = β t := by
  unfold multiIndexList
  rw [List.count_flatMap]
  simp only [Function.comp_def]
  rw [← Fin.sum_univ_def]
  rw [Finset.sum_eq_single t (fun s _ hs => ?_) (fun ht => absurd (Finset.mem_univ t) ht)]
  · simp [List.count_replicate_self]
  · rw [List.count_replicate]
    simp [beq_iff_eq, hs]

private theorem tsList_prod_map {p : ℕ} (g : Fin p → ℂ) (l : List (Fin p)) :
    ∏ r : Fin l.length, g (l.get r) = (l.map g).prod := by
  rw [← List.prod_ofFn, List.ofFn_comp', List.ofFn_get]

private theorem tsList_map_prod {p : ℕ} (t₀ : Fin p) (c : ℂ) (l : List (Fin p)) :
    (l.map fun t => if t = t₀ then c else 1).prod = c ^ l.count t₀ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.count_cons]
    by_cases h : a = t₀
    · subst h
      simp [pow_succ, mul_comm]
    · simp [h]

private theorem tsProd_slot {p : ℕ} (t₀ : Fin p) (c : ℂ) (β : Fin p → ℕ) :
    ∏ r : Fin (multiIndexList β).length,
        (if (multiIndexList β).get r = t₀ then c else 1) = c ^ β t₀ := by
  have h := tsList_prod_map (fun t => if t = t₀ then c else 1) (multiIndexList β)
  rw [h, tsList_map_prod, tsMultiIndexList_count]

/-- At a point whose slot `t₀` vanishes, the Taylor coefficients of `y_{t₀}^N φ(y)` of a multi-index
with `β t₀ < N` vanish.

Proof sketch: let `A := smallTaylorCoeffParam f y₀ β`, `f y := y.1 t₀ ^ N * φ y`. By compactness and
`hφ`, `φ` is bounded by some `M` on the closed polydisc `{(y₀.1 + v, y₀.2) : ‖v‖ ≤ r}`. For `c ∈ ℂ`,
`0 < ‖c‖ ≤ 1`, let `L_c` scale slot `t₀` by `c` (a continuous linear map on the product, fixing `y₀` as
`y₀.1 t₀ = 0`, with `‖L_c v‖ ≤ ‖v‖` on the slot part). Chain rule for a linear map
(`ContinuousLinearMap.iteratedFDeriv_comp_right` at `y₀`, `f` smooth near `y₀`): the coefficient of
`f ∘ L_c` at `y₀` is `c ^ (β t₀) · A` (each direction `(Pi.single t 1, 0)` is fixed by `L_c` except `t = t₀`,
which is multiplied by `c`; multilinearity). Also `f ∘ L_c = c ^ N • g_c`, `g_c y := y.1 t₀ ^ N * φ (L_c y)`,
so that coefficient is `c ^ N · A_c` with `A_c` the coefficient of `g_c` (`iteratedFDeriv_const_smul_apply`).
By `norm_smallTaylorCoeffParam_le` (`Pending/PrefixBallCauchy.lean:178`, `early := fun _ => True`, radius `r`),
`‖A_c‖ ≤ r ^ N M (|β| + 1)^|β| / r^|β| =: C` uniformly in `c` (`L_c` maps the polydisc into itself).
So `‖A‖ ≤ ‖c‖ ^ (N - β t₀) C` for all small `c ≠ 0`; letting `c → 0` gives `A = 0`.
Source: `07-regular.tex:436–447`. -/
theorem smallTaylorCoeffParam_slot_pow_mul_eq_zero {p : ℕ}
    (φ : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ) (t₀ : Fin p) (N : ℕ)
    (y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (hy₀ : y₀.1 t₀ = 0) {r : ℝ} (hr : 0 < r)
    (hφ : ∀ v : Fin p → ℂ, ‖v‖ ≤ r → AnalyticAt ℂ φ (y₀.1 + v, y₀.2))
    (β : Fin p → ℕ) (hβ : β t₀ < N) :
    smallTaylorCoeffParam (fun y => y.1 t₀ ^ N * φ y) y₀ β = 0 := by
  set f0 : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ := fun y => y.1 t₀ ^ N * φ y with hf0
  set G : ℂ → ((Fin p → ℂ) × (ℂ × ComplexSpace n)) → ℂ :=
    fun c y => y.1 t₀ ^ N * φ (tsScale t₀ c y) with hG
  have hφ0 : AnalyticAt ℂ φ y₀ := by simpa using hφ 0 (by simp [hr.le])
  have hproj : ∀ y : (Fin p → ℂ) × (ℂ × ComplexSpace n),
      AnalyticAt ℂ (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) => y.1 t₀) y :=
    fun y => ((ContinuousLinearMap.proj t₀ : (Fin p → ℂ) →L[ℂ] ℂ).analyticAt y.1).comp analyticAt_fst
  -- a bound for `φ` on the polydisc of radius `r` about `y₀.1`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ v : Fin p → ℂ, ‖v‖ ≤ r → ‖φ (y₀.1 + v, y₀.2)‖ ≤ M := by
    have hcont : ContinuousOn (fun v : Fin p → ℂ => φ (y₀.1 + v, y₀.2))
        (Metric.closedBall 0 r) := by
      intro v hv
      have hv' : ‖v‖ ≤ r := by simpa using hv
      have hcm : Continuous fun w : Fin p → ℂ => (y₀.1 + w, y₀.2) := by fun_prop
      have hcat : ContinuousAt (fun w : Fin p → ℂ => φ (y₀.1 + w, y₀.2)) v :=
        ContinuousAt.comp (g := φ) (f := fun w : Fin p → ℂ => (y₀.1 + w, y₀.2))
          (hφ v hv').continuousAt hcm.continuousAt
      exact hcat.continuousWithinAt
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin p → ℂ) r).exists_bound_of_continuousOn hcont
    exact ⟨M, fun v hv => hM v (by simpa using hv)⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp [hr.le]))
  -- `φ` is analytic on a neighbourhood `U` of `y₀`
  have hev : ∀ᶠ y in nhds y₀, AnalyticAt ℂ φ y := by
    simpa using (hφ 0 (by simp [hr.le])).eventually_analyticAt
  obtain ⟨U, hUsub, hUopen, hy₀U⟩ := mem_nhds_iff.mp hev
  have hf0an : AnalyticOnNhd ℂ f0 U := fun y hy => ((hproj y).pow N).mul (hUsub hy)
  have hf0cd : ∀ k : ℕ, ContDiffOn ℂ (k : WithTop ℕ∞) f0 U :=
    fun k => hf0an.contDiffOn hUopen.uniqueDiffOn
  -- chain rule for the slot scaling, which fixes `y₀`
  have hchain : ∀ c : ℂ, iteratedFDeriv ℂ (multiIndexList β).length (f0 ∘ tsScale t₀ c) y₀ =
      (iteratedFDeriv ℂ (multiIndexList β).length f0 y₀).compContinuousLinearMap
        fun _ => tsScale t₀ c := by
    intro c
    have hpre : IsOpen (tsScale t₀ c ⁻¹' U) := hUopen.preimage (tsScale t₀ c).continuous
    have hyU' : tsScale t₀ c y₀ ∈ U := by
      rw [tsScale_fix t₀ c y₀ hy₀]
      exact hy₀U
    have hyPre : y₀ ∈ tsScale t₀ c ⁻¹' U := hyU'
    have h1 := ContinuousLinearMap.iteratedFDerivWithin_comp_right (tsScale t₀ c)
      (hf0cd (multiIndexList β).length) hUopen.uniqueDiffOn hpre.uniqueDiffOn hyU' le_rfl
    rw [iteratedFDerivWithin_of_isOpen _ hpre hyPre,
      iteratedFDerivWithin_of_isOpen _ hUopen hyU', tsScale_fix t₀ c y₀ hy₀] at h1
    exact h1
  -- scaling the slot multiplies the coefficient by `c ^ (β t₀)`
  have hscale : ∀ c : ℂ, smallTaylorCoeffParam (f0 ∘ tsScale t₀ c) y₀ β =
      c ^ (β t₀) * smallTaylorCoeffParam f0 y₀ β := by
    intro c
    unfold smallTaylorCoeffParam
    rw [hchain c, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hdirs : ∀ r : Fin (multiIndexList β).length,
        tsScale t₀ c ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ),
          (0 : ℂ × ComplexSpace n)) =
          (if (multiIndexList β).get r = t₀ then c else 1) •
            ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) :=
      fun r => tsScale_single t₀ c _
    simp only [hdirs]
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp only [smul_eq_mul, tsProd_slot]
    rw [mul_div_assoc]
  -- the slot-scaled function is `c ^ N` times a fixed family `G c`
  have hGan : ∀ (c : ℂ) (x : (Fin p → ℂ) × (ℂ × ComplexSpace n)),
      AnalyticAt ℂ φ (tsScale t₀ c x) → AnalyticAt ℂ (G c) x :=
    fun c x hx => ((hproj x).pow N).mul (hx.comp ((tsScale t₀ c).analyticAt x))
  have hFS : ∀ c : ℂ, f0 ∘ tsScale t₀ c = c ^ N • G c := by
    intro c
    funext y
    have hslot : (tsScale t₀ c y).1 t₀ = c * y.1 t₀ := by
      rw [tsScale_fst]
      simp
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, hf0, hG]
    rw [hslot, mul_pow]
    ring
  have hconst : ∀ c : ℂ, smallTaylorCoeffParam (f0 ∘ tsScale t₀ c) y₀ β =
      c ^ N * smallTaylorCoeffParam (G c) y₀ β := by
    intro c
    have hGy : AnalyticAt ℂ (G c) y₀ :=
      hGan c y₀ (by rw [tsScale_fix t₀ c y₀ hy₀]; exact hφ0)
    unfold smallTaylorCoeffParam
    rw [hFS c, iteratedFDeriv_const_smul_apply hGy.contDiffAt, smul_apply,
      smul_eq_mul, mul_div_assoc]
  -- the Cauchy bound for `G c`, uniform in `|c| ≤ 1`
  have hbound : ∀ c : ℂ, ‖c‖ ≤ 1 →
      ‖smallTaylorCoeffParam (G c) y₀ β‖ ≤
        (r ^ N * M) * ((∑ t, (β t : ℝ)) + 1) ^ (∑ t, β t) / r ^ (∑ t, β t) := by
    intro c hc
    have hf : ∀ v : Fin p → ℂ, (∀ t, ¬ (fun _ : Fin p => True) t → v t = 0) → ‖v‖ ≤ r →
        AnalyticAt ℂ (G c) (y₀.1 + v, y₀.2) := by
      intro v _ hv
      apply hGan c
      rw [tsScale_polydisc t₀ c y₀ hy₀ v]
      exact hφ _ ((tsScale_norm_le t₀ hc v).trans hv)
    have hMc : ∀ v : Fin p → ℂ, (∀ t, ¬ (fun _ : Fin p => True) t → v t = 0) → ‖v‖ ≤ r →
        ‖G c (y₀.1 + v, y₀.2)‖ ≤ r ^ N * M := by
      intro v _ hv
      have hvt : ‖v t₀‖ ≤ r := (norm_le_pi_norm v t₀).trans hv
      have hfst : (y₀.1 + v, y₀.2).1 t₀ = v t₀ := by simp [hy₀]
      show ‖(y₀.1 + v, y₀.2).1 t₀ ^ N * φ (tsScale t₀ c (y₀.1 + v, y₀.2))‖ ≤ r ^ N * M
      rw [hfst, tsScale_polydisc t₀ c y₀ hy₀ v, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hvt N)
        (hM _ ((tsScale_norm_le t₀ hc v).trans hv)) (norm_nonneg _) (pow_nonneg hr.le N)
    exact tsNorm_smallTaylorCoeffParam_le (G c) y₀ (fun _ => True) hr hf hMc β
      (fun t h => absurd trivial h)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ c : ℂ, ‖c‖ ≤ 1 → ‖smallTaylorCoeffParam (G c) y₀ β‖ ≤ C :=
    ⟨_, hbound⟩
  -- for `c ≠ 0`: `A = c ^ (N - β t₀) * A_c`
  have hkey : ∀ c : ℂ, c ≠ 0 → smallTaylorCoeffParam f0 y₀ β =
      c ^ (N - β t₀) * smallTaylorCoeffParam (G c) y₀ β := by
    intro c hc0
    have h1 := hscale c
    have h2 := hconst c
    have hpow : c ^ N = c ^ (β t₀) * c ^ (N - β t₀) := by
      rw [← pow_add]
      congr 1
      omega
    apply mul_left_cancel₀ (pow_ne_zero (β t₀) hc0)
    rw [← h1, h2, hpow]
    ring
  have hdecay : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖smallTaylorCoeffParam f0 y₀ β‖ ≤ t * C := by
    intro t ht0 ht1
    have hc0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hc1 : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact ht1
    rw [hkey (t : ℂ) hc0, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have h3 : t ^ (N - β t₀) ≤ t := pow_le_of_le_one ht0.le ht1 (by omega)
    calc t ^ (N - β t₀) * ‖smallTaylorCoeffParam (G (t : ℂ)) y₀ β‖
        ≤ t * ‖smallTaylorCoeffParam (G (t : ℂ)) y₀ β‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ ≤ t * C := mul_le_mul_of_nonneg_left (hC _ hc1) ht0.le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (by simp))
  by_contra hne
  have hpos : 0 < ‖smallTaylorCoeffParam f0 y₀ β‖ := norm_pos_iff.mpr hne
  obtain ⟨t, ht0, ht1, hmul⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t * (2 * (C + 1)) ≤ ‖smallTaylorCoeffParam f0 y₀ β‖ :=
    ⟨min 1 (‖smallTaylorCoeffParam f0 y₀ β‖ / (2 * (C + 1))),
      lt_min one_pos (div_pos hpos (by linarith)), min_le_left _ _,
      (le_div_iff₀ (by linarith)).mp (min_le_right _ _)⟩
  have hle := hdecay t ht0 ht1
  nlinarith [mul_nonneg ht0.le hC0]

end Hilbert16.AdditiveA
