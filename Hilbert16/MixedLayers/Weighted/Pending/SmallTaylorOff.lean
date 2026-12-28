import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Cauchy bound for small-argument coefficients on a polydisc with one argument frozen
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- The coordinate projection that freezes the argument `t₀`: it keeps every other coordinate and
sends the `t₀` coordinate to `0`. -/
private def frozenArgProj {p : ℕ} (t₀ : Fin p) : (Fin p → ℂ) →L[ℂ] (Fin p → ℂ) :=
  ContinuousLinearMap.id ℂ (Fin p → ℂ) -
    (ContinuousLinearMap.proj t₀ : (Fin p → ℂ) →L[ℂ] ℂ).smulRight (Pi.single t₀ (1 : ℂ))

private theorem frozenArgProj_apply {p : ℕ} (t₀ : Fin p) (X : Fin p → ℂ) :
    frozenArgProj t₀ X = X - X t₀ • Pi.single t₀ (1 : ℂ) := by
  simp [frozenArgProj]

private theorem update_eq_frozenArgProj {p : ℕ} (t₀ : Fin p) (c : ℂ) (X : Fin p → ℂ) :
    Function.update X t₀ c = frozenArgProj t₀ X + c • Pi.single t₀ (1 : ℂ) := by
  rw [frozenArgProj_apply]
  funext t
  by_cases h : t = t₀
  · subst h
    simp
  · simp [h]

private theorem update_fun_eq_frozenArgProj {p : ℕ} (t₀ : Fin p) (c : ℂ) :
    (fun X : Fin p → ℂ => Function.update X t₀ c) =
      fun X => frozenArgProj t₀ X + c • Pi.single t₀ (1 : ℂ) :=
  funext fun X => update_eq_frozenArgProj t₀ c X

private theorem update_hasFDerivAt {p : ℕ} (t₀ : Fin p) (c : ℂ) (Z : Fin p → ℂ) :
    HasFDerivAt (fun X : Fin p → ℂ => Function.update X t₀ c) (frozenArgProj t₀) Z := by
  rw [update_fun_eq_frozenArgProj]
  exact (frozenArgProj t₀).hasFDerivAt.add_const _

private theorem update_analyticAt {p : ℕ} (t₀ : Fin p) (c : ℂ) (Z : Fin p → ℂ) :
    AnalyticAt ℂ (fun X : Fin p → ℂ => Function.update X t₀ c) Z := by
  rw [update_fun_eq_frozenArgProj]
  exact ((frozenArgProj t₀).analyticAt Z).add analyticAt_const

private theorem frozenArgProj_single {p : ℕ} {t₀ i : Fin p} (hi : i ≠ t₀) :
    frozenArgProj t₀ (Pi.single i (1 : ℂ)) = Pi.single i (1 : ℂ) := by
  rw [frozenArgProj_apply, Pi.single_eq_of_ne hi.symm, zero_smul, sub_zero]

/-- Jets in directions avoiding `t₀` are unchanged when the `t₀` argument is frozen. -/
private theorem frozenArg_jet_update {p : ℕ} {U₀ : Set (Fin p → ℂ)} (hU₀ : IsOpen U₀)
    {g : (Fin p → ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g U₀) (t₀ : Fin p) (c : ℂ) :
    ∀ word : List (Fin p), (∀ i ∈ word, i ≠ t₀) → ∀ Z : Fin p → ℂ,
      Function.update Z t₀ c ∈ U₀ →
      Hilbert16.Blueprint.Elimination.complexProfileJet word (fun X => g (Function.update X t₀ c)) Z =
        Hilbert16.Blueprint.Elimination.complexProfileJet word g (Function.update Z t₀ c) := by
  intro word
  induction word with
  | nil =>
    intro _ Z _
    rfl
  | cons i rest ih =>
    intro hword Z hZ
    have hi : i ≠ t₀ := hword i List.mem_cons_self
    have hrest : ∀ j ∈ rest, j ≠ t₀ := fun j hj => hword j (List.mem_cons_of_mem i hj)
    have hopen : IsOpen {X : Fin p → ℂ | Function.update X t₀ c ∈ U₀} :=
      hU₀.preimage (continuous_iff_continuousAt.2 fun X => (update_hasFDerivAt t₀ c X).continuousAt)
    have hev : Hilbert16.Blueprint.Elimination.complexProfileJet rest
        (fun X => g (Function.update X t₀ c)) =ᶠ[nhds Z]
        fun X => Hilbert16.Blueprint.Elimination.complexProfileJet rest g (Function.update X t₀ c) := by
      filter_upwards [hopen.mem_nhds hZ] with X hX
      exact ih hrest X hX
    have hJ : DifferentiableAt ℂ (Hilbert16.Blueprint.Elimination.complexProfileJet rest g)
        (Function.update Z t₀ c) :=
      (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hg rest _ hZ).differentiableAt
    have hcomp : HasFDerivAt
        (fun X => Hilbert16.Blueprint.Elimination.complexProfileJet rest g (Function.update X t₀ c))
        ((fderiv ℂ (Hilbert16.Blueprint.Elimination.complexProfileJet rest g)
          (Function.update Z t₀ c)).comp (frozenArgProj t₀)) Z :=
      hJ.hasFDerivAt.comp Z (update_hasFDerivAt t₀ c Z)
    show fderiv ℂ (Hilbert16.Blueprint.Elimination.complexProfileJet rest
        (fun X => g (Function.update X t₀ c))) Z (Pi.single i (1 : ℂ)) =
      fderiv ℂ (Hilbert16.Blueprint.Elimination.complexProfileJet rest g)
        (Function.update Z t₀ c) (Pi.single i (1 : ℂ))
    rw [hev.fderiv_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, frozenArgProj_single hi]

/-- The directions of a word of coordinate indices, as small-argument directions. -/
private def frozenArgDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem frozenArgDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    frozenArgDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [frozenArgDirs]

private theorem frozenArgDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (frozenArgDirs (n := n) (i :: w)) = frozenArgDirs w := by
  funext r
  change frozenArgDirs (n := n) (i :: w) r.succ = frozenArgDirs (n := n) w r
  simp [frozenArgDirs]

/-- A profile jet in the small arguments is the iterated derivative in those directions. -/
private theorem frozenArg_profileJet_slice {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    Hilbert16.Blueprint.Elimination.complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (frozenArgDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [Hilbert16.Blueprint.Elimination.complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[nhds X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (frozenArgDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (frozenArgDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (frozenArgDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := frozenArgDirs (n := n) (i :: rest))
    rw [frozenArgDirs_cons_zero, frozenArgDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

/-- The small-argument Taylor coefficient is the profile jet of the frozen ordinary slice. -/
private theorem frozenArg_coeff_eq_slice {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      Hilbert16.Blueprint.Elimination.complexProfileJet (multiIndexList β)
        (fun X => v (X, y.2)) y.1 / ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := frozenArg_profileJet_slice hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  unfold frozenArgDirs at h
  rw [← h]

/-- Cauchy bound for one small-argument coefficient whose multi-index does not involve the argument `t₀`, from a bound
on the closed polydisc of radius `ρ` in the other arguments with `t₀` and the ordinary inputs frozen. -/
theorem smallTaylorCoeff_norm_le_frozen {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin p → ℂ) × ComplexSpace n} {ρ M : ℝ} (hρ : 0 < ρ) (t₀ : Fin p)
    (hpoly : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = y0.2 → y.1 t₀ = y0.1 t₀ →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (β : Fin p → ℕ) (hβ : β t₀ = 0) :
    ‖smallTaylorCoeff v y0 β‖ ≤ M * ρ⁻¹ ^ (∑ t, β t) := by
  have hy0 : y0 ∈ room ∧ ‖v y0‖ ≤ M := by
    apply hpoly y0 rfl rfl
    intro t
    simpa using hρ.le
  have hyroom : y0 ∈ room := hy0.1
  have hU₀ : IsOpen {X : Fin p → ℂ | (X, y0.2) ∈ room} :=
    hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hg : AnalyticOnNhd ℂ (fun X : Fin p → ℂ => v (X, y0.2))
      {X : Fin p → ℂ | (X, y0.2) ∈ room} := by
    intro X hX
    exact (hv (X, y0.2) hX).comp₂ analyticAt_id analyticAt_const
  -- every direction of the multi-index differs from `t₀`
  have hne : ∀ i ∈ multiIndexList β, i ≠ t₀ := by
    intro i hi hit
    have hβi : β i ≠ 0 := by
      simp only [multiIndexList, List.mem_flatMap, List.mem_replicate, List.mem_finRange,
        true_and] at hi
      obtain ⟨a, ha, hia⟩ := hi
      rw [hia]
      exact ha
    exact hβi (by rw [hit]; exact hβ)
  have hWmem : y0.1 ∈ {Z : Fin p → ℂ |
      Function.update Z t₀ (y0.1 t₀) ∈ {X : Fin p → ℂ | (X, y0.2) ∈ room}} := by
    show (Function.update y0.1 t₀ (y0.1 t₀), y0.2) ∈ room
    rw [Function.update_eq_self]
    exact hyroom
  have hfz := frozenArg_jet_update hU₀ hg t₀ (y0.1 t₀) (multiIndexList β) hne y0.1 hWmem
  have hupd0 : Function.update y0.1 t₀ (y0.1 t₀) = y0.1 := Function.update_eq_self t₀ y0.1
  rw [hupd0] at hfz
  rw [frozenArg_coeff_eq_slice hroom hv hyroom β, ← hfz]
  -- the frozen slice is bounded on the closed polydisc
  have hbound : ∀ Y : Fin p → ℂ, (∀ i, ‖Y i - y0.1 i‖ ≤ ρ) →
      (Function.update Y t₀ (y0.1 t₀), y0.2) ∈ room ∧
        ‖v (Function.update Y t₀ (y0.1 t₀), y0.2)‖ ≤ M := by
    intro Y hY
    refine hpoly (Function.update Y t₀ (y0.1 t₀), y0.2) rfl ?_ ?_
    · simp
    · intro t
      rcases eq_or_ne t t₀ with rfl | ht
      · simpa using hρ.le
      · simpa [Function.update_of_ne ht] using hY t
  have hUp : ∀ Y : Fin p → ℂ, (∀ i, ‖Y i - y0.1 i‖ ≤ ρ) →
      Y ∈ {Z : Fin p → ℂ | Function.update Z t₀ (y0.1 t₀) ∈
        {X : Fin p → ℂ | (X, y0.2) ∈ room}} :=
    fun Y hY => (hbound Y hY).1
  have hMp : ∀ Y : Fin p → ℂ, (∀ i, ‖Y i - y0.1 i‖ ≤ ρ) →
      ‖(fun X : Fin p → ℂ => v (Function.update X t₀ (y0.1 t₀), y0.2)) Y‖ ≤ M :=
    fun Y hY => (hbound Y hY).2
  have hGan : AnalyticOnNhd ℂ (fun X : Fin p → ℂ => v (Function.update X t₀ (y0.1 t₀), y0.2))
      {Z : Fin p → ℂ | Function.update Z t₀ (y0.1 t₀) ∈
        {X : Fin p → ℂ | (X, y0.2) ∈ room}} :=
    fun Z hZ => AnalyticAt.comp (g := fun X : Fin p → ℂ => v (X, y0.2))
      (hg (Function.update Z t₀ (y0.1 t₀)) hZ) (update_analyticAt t₀ (y0.1 t₀) Z)
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le hGan
    (c := y0.1) (r := fun _ : Fin p => ρ) (fun _ => hρ) hUp hMp β
  refine le_trans hjet (le_of_eq ?_)
  simp [Finset.prod_pow_eq_pow_sum]

end Hilbert16.MixedLayers
