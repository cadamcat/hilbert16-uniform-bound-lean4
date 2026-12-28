import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-!
# Cauchy estimates for parameterized small-argument Taylor coefficients
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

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

/- Proof sketch. Let `N := ∑ t, β t = (multiIndexList β).length` and `δ := r / N` (`N = 0`: the
coefficient is `f y`, bounded by `M` at `v = 0`). The directions `(Pi.single t 1, 0)` with
`β t ≠ 0` are early (`hβ`) and have norm one. Induct on the number of derivatives: for
`i ≤ N`, every point `(y.1 + v, y.2)` with `v` early-supported and `‖v‖ ≤ r - i δ` has
`‖iteratedFDeriv ℂ i f (y.1 + v, y.2) (u₁, …, u_i)‖ ≤ M (1/δ)^i` for unit early directions, by the
one-variable Cauchy estimate on the disc of radius `δ` in the direction of the next derivative
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`; the disc stays in the polydisc since the
norm on `Fin p → ℂ` is the sup norm), as in `complexIndependentJet_bound_of_ball_local`
(`PrefixValues.lean`) and `layerValue_smallTaylorCoeff_bound`
(`OneRateLayers/Pending/LayerTaylorBound.lean`, proved). Analyticity at every point of the closed
polydisc (`hf`) makes the iterated derivatives analytic there (`AnalyticAt.iteratedFDeriv`). Then
divide by `∏ t, (β t)! ≥ 1` and use `(N / r)^N ≤ (N + 1)^N / r^N`. Source: `07-regular.tex:478–509`. -/
/-- A function analytic and bounded by `M` on the closed polydisc of radius `r` in the early
coordinates about `y` has its Taylor coefficient of an early multi-index `β` bounded by
`M (|β| + 1)^|β| / r^|β|`. Source: `07-regular.tex:478–509`. -/
theorem norm_smallTaylorCoeffParam_le {n p : ℕ}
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

end Hilbert16.AdditiveA
