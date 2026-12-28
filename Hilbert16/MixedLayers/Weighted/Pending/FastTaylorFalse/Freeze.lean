import Hilbert16.Blueprint.Controls
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseLate
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- Linear part of the projection that keeps the small coordinates in `e` and every ordinary
coordinate, and sends the other small coordinates to zero. -/
private def coeffFreezeLinear {p n : ℕ} (e : Fin p → Prop) [DecidablePred e] :
    ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ((Fin p → ℂ) × ComplexSpace n) :=
  (ContinuousLinearMap.pi fun t : Fin p =>
      if e t then ContinuousLinearMap.proj t else 0).prodMap
    (ContinuousLinearMap.id ℂ (ComplexSpace n))

/-- Constant term of the projection: the frozen small coordinates, with ordinary part zero. -/
private def coeffFreezeConst {p n : ℕ} (e : Fin p → Prop) [DecidablePred e] (c : Fin p → ℂ) :
    (Fin p → ℂ) × ComplexSpace n :=
  ((fun t => if e t then 0 else c t), 0)

private theorem coeffFreezeLinear_fst_apply {p n : ℕ} (e : Fin p → Prop) [DecidablePred e]
    (q : (Fin p → ℂ) × ComplexSpace n) (t : Fin p) :
    (coeffFreezeLinear e q).1 t = if e t then q.1 t else 0 := by
  unfold coeffFreezeLinear
  rw [ContinuousLinearMap.coe_prodMap', Prod.map_fst, ContinuousLinearMap.pi_apply]
  by_cases ht : e t
  · simp [ht, ContinuousLinearMap.proj_apply]
  · simp [ht]

private theorem coeffFreezeLinear_snd_apply {p n : ℕ} (e : Fin p → Prop) [DecidablePred e]
    (q : (Fin p → ℂ) × ComplexSpace n) :
    (coeffFreezeLinear e q).2 = q.2 := by
  unfold coeffFreezeLinear
  rw [ContinuousLinearMap.coe_prodMap', Prod.map_snd, ContinuousLinearMap.id_apply]

private theorem coeffFreeze_shift_apply {p n : ℕ} (e : Fin p → Prop) [DecidablePred e]
    (c : Fin p → ℂ) (q : (Fin p → ℂ) × ComplexSpace n) :
    coeffFreezeLinear e q + coeffFreezeConst e c =
      ((fun t => if e t then q.1 t else c t), q.2) := by
  apply Prod.ext
  · funext t
    rw [Prod.fst_add, Pi.add_apply, coeffFreezeLinear_fst_apply]
    by_cases ht : e t
    · simp [coeffFreezeConst, ht]
    · simp [coeffFreezeConst, ht]
  · rw [Prod.snd_add, coeffFreezeLinear_snd_apply]
    simp [coeffFreezeConst]

/-- A standard basis direction in a kept coordinate is fixed by the linear part. -/
private theorem coeffFreezeLinear_single {p n : ℕ} (e : Fin p → Prop) [DecidablePred e]
    {i : Fin p} (hi : e i) :
    coeffFreezeLinear (n := n) e ((Pi.single i (1 : ℂ)), (0 : ComplexSpace n)) =
      ((Pi.single i (1 : ℂ)), (0 : ComplexSpace n)) := by
  apply Prod.ext
  · funext t
    rw [coeffFreezeLinear_fst_apply]
    by_cases ht : t = i
    · subst ht
      simp [hi, Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne ht]
  · rw [coeffFreezeLinear_snd_apply]

/-- The affine projection onto the coordinates in `e`, fixing the center on the complement. -/
private def coeffFreezeAffine {p n : ℕ} (e : Fin p → Prop) [DecidablePred e] (c : Fin p → ℂ) :
    ((Fin p → ℂ) × ComplexSpace n) →ᴬ[ℂ] ((Fin p → ℂ) × ComplexSpace n) :=
  (coeffFreezeLinear (n := n) e).toContinuousAffineMap +ᵥ
    ContinuousAffineMap.const ℂ ((Fin p → ℂ) × ComplexSpace n) (coeffFreezeConst e c)

private theorem coeffFreezeAffine_coe {p n : ℕ} (e : Fin p → Prop) [DecidablePred e]
    (c : Fin p → ℂ) :
    ⇑(coeffFreezeAffine (n := n) e c) =
      fun q => coeffFreezeLinear e q + coeffFreezeConst e c := by
  funext q
  simp [coeffFreezeAffine, ContinuousLinearMap.coe_toContinuousAffineMap,
    ContinuousAffineMap.coe_const, vadd_eq_add]

private theorem coeffFreezeAffine_apply {p n : ℕ} (e : Fin p → Prop) [DecidablePred e]
    (c : Fin p → ℂ) (q : (Fin p → ℂ) × ComplexSpace n) :
    coeffFreezeAffine e c q = ((fun t => if e t then q.1 t else c t), q.2) := by
  rw [coeffFreezeAffine_coe]
  exact coeffFreeze_shift_apply e c q

private theorem coeffFreezeAffine_contLinear {p n : ℕ} (e : Fin p → Prop) [DecidablePred e]
    (c : Fin p → ℂ) :
    (coeffFreezeAffine (n := n) e c).contLinear = coeffFreezeLinear e := by
  simp [coeffFreezeAffine, ContinuousLinearMap.toContinuousAffineMap_contLinear,
    ContinuousAffineMap.const_contLinear, add_zero]

private theorem coeffFreezeAffine_contDiff {p n : ℕ} (e : Fin p → Prop) [DecidablePred e]
    (c : Fin p → ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (⇑(coeffFreezeAffine (n := n) e c)) := by
  rw [coeffFreezeAffine_coe]
  exact (coeffFreezeLinear e).contDiff.add contDiff_const

private theorem multiIndexList_pos {p : ℕ} {β : Fin p → ℕ} {i : Fin p}
    (hi : i ∈ multiIndexList β) : β i ≠ 0 := by
  simp only [multiIndexList, List.mem_flatMap, List.mem_replicate, List.mem_finRange,
    true_and] at hi
  obtain ⟨a, ha, hia⟩ := hi
  rw [hia]
  exact ha

/-- Freezing coordinates outside the support of a Taylor multi-index leaves its coefficient unchanged.
The affine map keeps the selected coordinates and all ordinary coordinates. Its linear part fixes
all directions in `multiIndexList β`, so the chain rule for the iterated derivative gives equality.
One may also copy the word induction for `frozenArg_jet_update` in `SmallTaylorOff`, replacing the
single-coordinate projection by the projection onto `e`. Only analyticity near the center is used.
Source: `08-mixed.tex:646–675,1299–1303`. -/
theorem fastTaylorFalse_coeff_freeze {p n : ℕ}
    (e : Fin p → Prop) [DecidablePred e]
    (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ)
    (hβ : ∀ t, β t ≠ 0 → e t) (hf : AnalyticAt ℂ f y) :
    smallTaylorCoeff (fun q => f ((fun t => if e t then q.1 t else y.1 t), q.2)) y β =
      smallTaylorCoeff f y β := by
  let N := (multiIndexList β).length
  let dirs : Fin N → (Fin p → ℂ) × ComplexSpace n :=
    fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))
  let φ := coeffFreezeAffine (n := n) e y.1
  have hψ : ∀ q, φ q = ((fun t => if e t then q.1 t else y.1 t), q.2) :=
    fun q => coeffFreezeAffine_apply e y.1 q
  have hφy : φ y = y := by
    rw [hψ]
    ext t <;> simp
  have hsupp : ∀ r : Fin N, e ((multiIndexList β).get r) := by
    intro r
    exact hβ _ (multiIndexList_pos (List.get_mem (multiIndexList β) r))
  have hdirs : (fun r => coeffFreezeLinear e (dirs r)) = dirs := by
    funext r
    simpa [dirs] using coeffFreezeLinear_single (n := n) e (hsupp r)
  have hfun : (fun q => f ((fun t => if e t then q.1 t else y.1 t), q.2)) = f ∘ ⇑φ := by
    funext q
    rw [Function.comp_apply, ← hψ q]
  obtain ⟨ρ, ρpos, hfan⟩ := hf.exists_ball_analyticOnNhd
  let s := Metric.ball y ρ
  have hsU : UniqueDiffOn ℂ s := (isOpen_ball : IsOpen s).uniqueDiffOn
  have hy : y ∈ s := mem_ball_self ρpos
  have hfOn : ContDiffOn ℂ N f s := hfan.contDiffOn hsU
  have hpreOpen : IsOpen (⇑φ ⁻¹' s) := isOpen_ball.preimage φ.continuous
  have hpreU : UniqueDiffOn ℂ (⇑φ ⁻¹' s) := hpreOpen.uniqueDiffOn
  have hypre : y ∈ ⇑φ ⁻¹' s := by
    change φ y ∈ s
    rw [hφy]
    exact hy
  have hw :=
    (hfOn.ftaylorSeriesWithin hsU).comp_continuousAffineMap φ
      |>.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := N) le_rfl hpreU hypre
  have hfAt : ContDiffAt ℂ N f y := hf.contDiffAt
  have hcompAt : ContDiffAt ℂ N (f ∘ ⇑φ) y := by
    have hfφ : ContDiffAt ℂ N f (φ y) := by
      rw [hφy]
      exact hf.contDiffAt
    exact hfφ.comp y (coeffFreezeAffine_contDiff e y.1).contDiffAt
  have hfat : iteratedFDerivWithin ℂ N f s y = iteratedFDeriv ℂ N f y :=
    iteratedFDerivWithin_eq_iteratedFDeriv hsU hfAt hy
  have hgat : iteratedFDerivWithin ℂ N (f ∘ ⇑φ) (⇑φ ⁻¹' s) y =
      iteratedFDeriv ℂ N (f ∘ ⇑φ) y :=
    iteratedFDerivWithin_eq_iteratedFDeriv hpreU hcompAt hypre
  dsimp only [ftaylorSeriesWithin] at hw
  rw [hφy, coeffFreezeAffine_contLinear e y.1, hfat, hgat] at hw
  have hjets : iteratedFDeriv ℂ N (f ∘ ⇑φ) y dirs = iteratedFDeriv ℂ N f y dirs := by
    rw [← hw, ContinuousMultilinearMap.compContinuousLinearMap_apply, hdirs]
  rw [hfun, smallTaylorCoeff, smallTaylorCoeff, hjets]

end Hilbert16.MixedLayers
