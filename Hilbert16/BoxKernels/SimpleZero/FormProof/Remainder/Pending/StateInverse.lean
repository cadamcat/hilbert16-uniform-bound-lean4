import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.RootBranch
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Inverse of the linearizer in the state
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric Filter
open scoped Topology

/-
Proof sketch:
Apply `exists_uniform_analytic_root` (RootBranch.lean) to `f(β, z) = lin(setStateC β z) - β last`,
`β ∈ ComplexSpace (k + r + 1)` (all of `(ω, X, v)`; `rbAppendCLM` appends the state `z`), centre
`β₀ = mkArgC (complexify ω₀) 0 0`, `z₀ = ζ₀`, on a radius `r₀ = min ρa (ρc / (4 (1 + Lr)))`: for
`β ∈ ball β₀ r₀`, `z ∈ ball ζ₀ r₀`, `setStateC β z` lies in the tube (`|root β - ζ₀| ≤ Lr r₀`), where
`lin` is analytic with `|f| ≤ C ρc + r₀ =: B`. `root β₀ = ζ₀` (the near bound at the centre), so
`f(β₀, ζ₀) = 0`, and `|∂_z f(β₀, ζ₀)| = |stateDeriv lin| ≥ 1/2`. With its `δ₁, δ₂ ≤ r₀/8`, take
`δ ≤ δ₁` with `(2 + Lr) δ < δ₂` and `Z = R` (the sup ball `ball β₀ δ` is `polyC (complexify ω₀) 0 δ`).
`|Z y - root y| ≤ δ₂ + Lr δ < ρc / 2`. Uniqueness: for `w` in the tube with `|lin w| < δ`, the state
`z = w last` solves `f(setStateC w (lin w), z) = 0` and `|z - ζ₀| ≤ 2 |lin w| + Lr δ < δ₂`.
Reality: for real `β`, `f(β, ·)` is real on the real axis near `ζ₀`, so `star (R β)` is also a root in
the ball (one-variable reflection), hence `R β` is real.
-/

private theorem re_ge_of_norm_sub_one {z : ℂ} (_him : z.im = 0) (hn : ‖z - 1‖ ≤ 1 / 2) :
    1 / 2 ≤ z.re := by
  have hle : |z.re - 1| ≤ ‖z - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (z - 1)
  have hbound := abs_le.mp (hle.trans hn)
  linarith [hbound.1]

private theorem analyticAt_update {n : ℕ} (w : ComplexSpace n) (j : Fin n) (z : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => Function.update w j t) z := by
  let e : ComplexSpace n := Pi.single j (1 : ℂ)
  have hscalar : AnalyticAt ℂ (fun t : ℂ => t - w j) z := analyticAt_id.sub analyticAt_const
  have hline : AnalyticAt ℂ (fun t : ℂ => w + (t - w j) • e) z :=
    analyticAt_const.add (hscalar.smul analyticAt_const)
  have heq : (fun t : ℂ => w + (t - w j) • e) = fun t => Function.update w j t := by
    funext t
    ext i
    by_cases hi : i = j
    · subst i
      simp [e, Pi.single_eq_same]
    · simp [e, hi]
  rw [← heq]
  exact hline

private def stateRepack (k r : ℕ) :
    ComplexSpace (k + r + 2) →L[ℂ] ComplexSpace (k + r + 1) :=
  ContinuousLinearMap.pi fun i : Fin (k + r + 1) =>
    if i = Fin.last (k + r) then
      ContinuousLinearMap.proj (Fin.last (k + r + 1))
    else
      ContinuousLinearMap.proj (Fin.castSucc i)

private theorem stateRepack_apply (k r : ℕ) (u : ComplexSpace (k + r + 2))
    (i : Fin (k + r + 1)) :
    stateRepack k r u i =
      if i = Fin.last (k + r) then u (Fin.last (k + r + 1)) else u (Fin.castSucc i) := by
  rw [stateRepack]
  simp only [ContinuousLinearMap.pi_apply]
  split_ifs with hi
  · simp [ContinuousLinearMap.proj_apply]
  · simp [ContinuousLinearMap.proj_apply]

private theorem castSucc_eq_castAdd (k r : ℕ) (i : Fin (k + r + 1)) :
    Fin.castSucc i = Fin.castAdd 1 i := by
  apply Fin.ext
  simp

private theorem mkArgC_last {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    mkArgC ω X z (Fin.last (k + r)) = z := by
  have hidx : Fin.last (k + r) = Fin.natAdd (k + r) (0 : Fin 1) := by
    apply Fin.ext
    simp
  rw [mkArgC, hidx, Fin.append_right]

private theorem argOrdC_mkArgC {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argOrdC (mkArgC ω X z) = ω := by
  funext i
  rw [argOrdC, mkArgC, Fin.append_left, Fin.append_left]

private theorem argProfC_mkArgC {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argProfC (mkArgC ω X z) = X := by
  funext j
  rw [argProfC, mkArgC, Fin.append_left, Fin.append_right]

private theorem stateDeriv_setState {k r : ℕ} (lin : ComplexSpace (k + r + 1) → ℂ)
    (w : ComplexSpace (k + r + 1)) (z : ℂ) :
    stateDeriv lin (setStateC w z) = deriv (fun t => lin (setStateC w t)) z := by
  unfold stateDeriv
  rw [setStateC_last]
  congr 1
  funext t
  rw [setStateC_setStateC]

private theorem complexify_setState {k r : ℕ} (x : Space (k + r + 1)) (t : ℝ) :
    complexify (Function.update x (Fin.last (k + r)) t) =
      setStateC (complexify x) (t : ℂ) := by
  ext i
  by_cases hi : i = Fin.last (k + r)
  · simp [complexify, setStateC, hi]
  · simp [complexify, setStateC, hi]

private theorem stateRepack_append (k r : ℕ) (β : ComplexSpace (k + r + 1)) (z : ℂ) :
    stateRepack k r (rbAppendCLM (k + r + 1) (β, z)) = setStateC β z := by
  ext i
  rw [stateRepack_apply, rbAppendCLM_apply]
  by_cases hi : i = Fin.last (k + r)
  · subst i
    have hidx : Fin.last (k + r + 1) = Fin.natAdd (k + r + 1) (0 : Fin 1) := by
      apply Fin.ext
      simp
    rw [hidx, Fin.append_right]
    simp [setStateC]
  · rw [ite_eq_right hi]
    rw [castSucc_eq_castAdd, Fin.append_left]
    simp [setStateC, hi]

private theorem append_castSucc_last (k r : ℕ) (β : ComplexSpace (k + r + 1)) (z : ℂ) :
    rbAppendCLM (k + r + 1) (β, z) (Fin.castSucc (Fin.last (k + r))) =
      β (Fin.last (k + r)) := by
  rw [rbAppendCLM_apply, castSucc_eq_castAdd, Fin.append_left]

private def stateInvF {k r : ℕ} (lin : ComplexSpace (k + r + 1) → ℂ)
    (u : ComplexSpace (k + r + 2)) : ℂ :=
  lin (stateRepack k r u) - u (Fin.castSucc (Fin.last (k + r)))

private theorem stateInvF_append {k r : ℕ} (lin : ComplexSpace (k + r + 1) → ℂ)
    (β : ComplexSpace (k + r + 1)) (z : ℂ) :
    stateInvF lin (rbAppendCLM (k + r + 1) (β, z)) =
      lin (setStateC β z) - β (Fin.last (k + r)) := by
  simp [stateInvF, stateRepack_append, append_castSucc_last]

private theorem sub_ord_coord {k r : ℕ} (ω₀ : ComplexSpace k) (y : ComplexSpace (k + r + 1))
    (i : Fin k) :
    (y - mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ)) (Fin.castAdd 1 (Fin.castAdd r i)) =
      argOrdC y i - ω₀ i := by
  rw [Pi.sub_apply, argOrdC]
  congr 1
  rw [mkArgC, Fin.append_left, Fin.append_left]

private theorem sub_prof_coord {k r : ℕ} (ω₀ : ComplexSpace k) (y : ComplexSpace (k + r + 1))
    (j : Fin r) :
    (y - mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ)) (Fin.castAdd 1 (Fin.natAdd k j)) =
      argProfC y j := by
  rw [Pi.sub_apply, argProfC]
  have hmk : mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ) (Fin.castAdd 1 (Fin.natAdd k j)) = 0 := by
    rw [mkArgC, Fin.append_left, Fin.append_right]
    simp
  rw [hmk, sub_zero]

private theorem sub_last_coord {k r : ℕ} (ω₀ : ComplexSpace k) (y : ComplexSpace (k + r + 1)) :
    (y - mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ)) (Fin.last (k + r)) =
      y (Fin.last (k + r)) := by
  rw [Pi.sub_apply, mkArgC_last]
  simp

private theorem castSucc_castAdd_one {k r : ℕ} (i : Fin k) :
    Fin.castSucc (Fin.castAdd r i : Fin (k + r)) =
      Fin.castAdd 1 (Fin.castAdd r i : Fin (k + r)) := by
  apply Fin.ext
  simp

private theorem castSucc_natAdd_one {k r : ℕ} (j : Fin r) :
    Fin.castSucc (Fin.natAdd k j : Fin (k + r)) =
      Fin.castAdd 1 (Fin.natAdd k j : Fin (k + r)) := by
  apply Fin.ext
  simp

private theorem blocks_of_ball {k r : ℕ} {ω₀ : ComplexSpace k} {ρ : ℝ} (hρ : 0 < ρ)
    {y : ComplexSpace (k + r + 1)}
    (hy : y ∈ ball (mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ)) ρ) :
    ‖argOrdC y - ω₀‖ < ρ ∧ ‖argProfC y‖ < ρ ∧ ‖y (Fin.last (k + r))‖ < ρ := by
  have hpi : ∀ i, ‖(y - mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ)) i‖ < ρ := by
    have hnorm : ‖y - mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ)‖ < ρ := by
      rw [mem_ball, dist_eq_norm] at hy
      exact hy
    exact (pi_norm_lt_iff hρ).mp hnorm
  refine ⟨?_, ?_, ?_⟩
  · rw [pi_norm_lt_iff hρ]
    intro i
    rw [Pi.sub_apply, ← sub_ord_coord ω₀ y i]
    exact hpi _
  · rw [pi_norm_lt_iff hρ]
    intro j
    rw [← sub_prof_coord ω₀ y j]
    exact hpi _
  · rw [← sub_last_coord ω₀ y]
    exact hpi _

private theorem mem_ball_of_blocks {k r : ℕ} {ω₀ : ComplexSpace k} {ρ : ℝ} (hρ : 0 < ρ)
    {y : ComplexSpace (k + r + 1)}
    (hO : ‖argOrdC y - ω₀‖ < ρ) (hP : ‖argProfC y‖ < ρ)
    (hL : ‖y (Fin.last (k + r))‖ < ρ) :
    y ∈ ball (mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ)) ρ := by
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]
  intro idx
  refine Fin.lastCases ?_ (fun j => ?_) idx
  · rw [sub_last_coord]
    simpa using hL
  · refine Fin.addCases ?_ ?_ j
    · intro i
      rw [castSucc_castAdd_one, sub_ord_coord, ← Pi.sub_apply]
      exact (pi_norm_lt_iff hρ).mp hO i
    · intro q
      rw [castSucc_natAdd_one, sub_prof_coord]
      exact (pi_norm_lt_iff hρ).mp hP q

/-- A real-valued holomorphic slice whose derivative stays in the disk `|ζ - 1| ≤ 1/2`
has a real zero within `δ₂` of `ζ₀`, once the value at `ζ₀` is smaller than `δ₂ / 4`. -/
private theorem real_slice_has_real_zero (s : ℂ → ℂ) (ζ₀ : ℝ) {δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    (hsAn : AnalyticOnNhd ℂ s (ball (ζ₀ : ℂ) δ₂))
    (hreal : ∀ t : ℝ, |t - ζ₀| < δ₂ → (s (t : ℂ)).im = 0)
    (hderiv : ∀ t : ℝ, |t - ζ₀| < δ₂ → ‖deriv s (t : ℂ) - 1‖ ≤ 1 / 2)
    (hcenter : ‖s (ζ₀ : ℂ)‖ < δ₂ / 4) :
    ∃ t : ℝ, |t - ζ₀| < δ₂ ∧ s (t : ℂ) = 0 := by
  let φ : ℝ → ℝ := fun t => (s (t : ℂ)).re
  have hball_of_abs : ∀ t : ℝ, |t - ζ₀| < δ₂ → (t : ℂ) ∈ ball (ζ₀ : ℂ) δ₂ := by
    intro t ht
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact ht
  have hderiv_im : ∀ t : ℝ, |t - ζ₀| < δ₂ → (deriv s (t : ℂ)).im = 0 := by
    intro t ht
    have htball : (t : ℂ) ∈ ball (ζ₀ : ℂ) δ₂ := hball_of_abs t ht
    have hsAt : HasDerivAt s (deriv s (t : ℂ)) (t : ℂ) :=
      (hsAn _ htball).differentiableAt.hasDerivAt
    have hR : HasDerivAt (fun y : ℝ => s (y : ℂ)) (deriv s (t : ℂ)) t := hsAt.comp_ofReal
    have htend : Tendsto (slope (fun y : ℝ => s (y : ℂ)) t) (𝓝[≠] t) (𝓝 (deriv s (t : ℂ))) :=
      hR.tendsto_slope
    have hIoo : Ioo (ζ₀ - δ₂) (ζ₀ + δ₂) ∈ 𝓝 t := by
      have habs := abs_lt.mp ht
      exact Ioo_mem_nhds (by linarith) (by linarith)
    have hnear : ∀ᶠ y in 𝓝[≠] t, |y - ζ₀| < δ₂ := by
      filter_upwards [nhdsWithin_le_nhds hIoo] with y hy
      rw [mem_Ioo] at hy
      exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have him_slope : ∀ᶠ y in 𝓝[≠] t, (slope (fun u : ℝ => s (u : ℂ)) t y).im = 0 := by
      filter_upwards [hnear] with y hy
      have hyim : (s (y : ℂ)).im = 0 := hreal y hy
      have htim : (s (t : ℂ)).im = 0 := hreal t ht
      rw [slope, vsub_eq_sub, Complex.smul_im]
      simp [Complex.sub_im, hyim, htim]
    have hlim : Tendsto (fun y => (slope (fun u : ℝ => s (u : ℂ)) t y).im) (𝓝[≠] t)
        (𝓝 (deriv s (t : ℂ)).im) :=
      (Complex.continuous_im.tendsto _).comp htend
    have hzero : Tendsto (fun y => (slope (fun u : ℝ => s (u : ℂ)) t y).im) (𝓝[≠] t) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [him_slope] with y hy
      exact hy.symm
    exact tendsto_nhds_unique hlim hzero
  have hre_ge : ∀ t : ℝ, |t - ζ₀| < δ₂ → 1 / 2 ≤ (deriv s (t : ℂ)).re := by
    intro t ht
    exact re_ge_of_norm_sub_one (hderiv_im t ht) (hderiv t ht)
  have hφderiv : ∀ t : ℝ, |t - ζ₀| < δ₂ → HasDerivAt φ (deriv s (t : ℂ)).re t := by
    intro t ht
    have htball : (t : ℂ) ∈ ball (ζ₀ : ℂ) δ₂ := hball_of_abs t ht
    have hsAt : HasDerivAt s (deriv s (t : ℂ)) (t : ℂ) :=
      (hsAn _ htball).differentiableAt.hasDerivAt
    simpa [φ] using hsAt.real_of_complex
  have hφcont_ball : ∀ t : ℝ, |t - ζ₀| ≤ δ₂ / 2 → ContinuousAt φ t := by
    intro t ht
    have htlt : |t - ζ₀| < δ₂ := by linarith [hδ₂]
    have htball : (t : ℂ) ∈ ball (ζ₀ : ℂ) δ₂ := hball_of_abs t htlt
    have hscont : ContinuousAt s (t : ℂ) := (hsAn _ htball).continuousAt
    exact Complex.continuous_re.continuousAt.comp (hscont.comp Complex.continuous_ofReal.continuousAt)
  let half : ℝ := δ₂ / 2
  have hhalf : 0 < half := by
    dsimp [half]
    linarith
  let a : ℝ := ζ₀ - half
  let b : ℝ := ζ₀ + half
  have hab : a < b := by
    dsimp [a, b]
    linarith
  have hφ0_abs : |φ ζ₀| < δ₂ / 4 := by
    have him : (s (ζ₀ : ℂ)).im = 0 := hreal ζ₀ (by simpa using hδ₂)
    have hsφ : s (ζ₀ : ℂ) = (φ ζ₀ : ℂ) := by
      rw [← Complex.re_add_im (s (ζ₀ : ℂ))]
      simp [φ, him]
    rw [hsφ] at hcenter
    simpa [Complex.norm_real, Real.norm_eq_abs] using hcenter
  have hright : 0 < φ b := by
    have hlt : ζ₀ < b := by
      dsimp [b]
      linarith
    have hcont : ContinuousOn φ (Icc ζ₀ b) := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      rw [mem_Icc] at ht
      have habs : |t - ζ₀| ≤ half := by
        rw [abs_le]
        constructor
        · linarith [ht.1]
        · dsimp [b, half] at ht ⊢
          linarith
      exact hφcont_ball t (by simpa [half] using habs)
    have hdiff : DifferentiableOn ℝ φ (Ioo ζ₀ b) := by
      intro t ht
      rw [mem_Ioo] at ht
      have habs : |t - ζ₀| < δ₂ := by
        rw [abs_lt]
        constructor
        · linarith [ht.1]
        · dsimp [b, half] at ht ⊢
          linarith [hδ₂]
      exact (hφderiv t habs).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hcderiv⟩ := exists_deriv_eq_slope φ hlt hcont hdiff
    have hcabs : |c - ζ₀| < δ₂ := by
      rw [mem_Ioo] at hc
      rw [abs_lt]
      constructor
      · linarith [hc.1]
      · dsimp [b, half] at hc ⊢
        linarith [hδ₂]
    have hslope : 1 / 2 ≤ (φ b - φ ζ₀) / (b - ζ₀) := by
      rw [← hcderiv]
      have hder : deriv φ c = (deriv s (c : ℂ)).re := (hφderiv c hcabs).deriv
      rw [hder]
      exact hre_ge c hcabs
    have hden : 0 < b - ζ₀ := sub_pos.mpr hlt
    have hinc : 1 / 2 * (b - ζ₀) ≤ φ b - φ ζ₀ := (le_div_iff₀ hden).mp hslope
    have hbζ : b - ζ₀ = half := by
      dsimp [b, half]
      ring
    have hφlow : -(δ₂ / 4) < φ ζ₀ := (abs_lt.mp hφ0_abs).1
    have hstep : δ₂ / 4 ≤ φ b - φ ζ₀ := by
      have hcoeff : (1 / 2) * (b - ζ₀) = δ₂ / 4 := by
        rw [hbζ]
        dsimp [half]
        ring
      linarith [hinc]
    linarith [hφlow, hstep]
  have hleft : φ a < 0 := by
    have hlt : a < ζ₀ := by
      dsimp [a]
      linarith
    have hcont : ContinuousOn φ (Icc a ζ₀) := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      rw [mem_Icc] at ht
      have habs : |t - ζ₀| ≤ half := by
        rw [abs_le]
        constructor
        · dsimp [a, half] at ht ⊢
          linarith
        · linarith [ht.2]
      exact hφcont_ball t (by simpa [half] using habs)
    have hdiff : DifferentiableOn ℝ φ (Ioo a ζ₀) := by
      intro t ht
      rw [mem_Ioo] at ht
      have habs : |t - ζ₀| < δ₂ := by
        rw [abs_lt]
        constructor
        · dsimp [a, half] at ht ⊢
          linarith [hδ₂]
        · linarith [ht.2]
      exact (hφderiv t habs).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hcderiv⟩ := exists_deriv_eq_slope φ hlt hcont hdiff
    have hcabs : |c - ζ₀| < δ₂ := by
      rw [mem_Ioo] at hc
      rw [abs_lt]
      constructor
      · dsimp [a, half] at hc ⊢
        linarith [hδ₂]
      · linarith [hc.2]
    have hslope : 1 / 2 ≤ (φ ζ₀ - φ a) / (ζ₀ - a) := by
      rw [← hcderiv]
      have hder : deriv φ c = (deriv s (c : ℂ)).re := (hφderiv c hcabs).deriv
      rw [hder]
      exact hre_ge c hcabs
    have hden : 0 < ζ₀ - a := sub_pos.mpr hlt
    have hinc : 1 / 2 * (ζ₀ - a) ≤ φ ζ₀ - φ a := (le_div_iff₀ hden).mp hslope
    have haζ : ζ₀ - a = half := by
      dsimp [a, half]
      ring
    have hφhigh : φ ζ₀ < δ₂ / 4 := (abs_lt.mp hφ0_abs).2
    have hstep : δ₂ / 4 ≤ φ ζ₀ - φ a := by
      have hcoeff : (1 / 2) * (ζ₀ - a) = δ₂ / 4 := by
        rw [haζ]
        dsimp [half]
        ring
      linarith [hinc]
    linarith [hφhigh, hstep]
  have hcontab : ContinuousOn φ (Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    rw [mem_Icc] at ht
    have habs : |t - ζ₀| ≤ half := by
      rw [abs_le]
      constructor
      · dsimp [a, half] at ht ⊢
        linarith
      · dsimp [b, half] at ht ⊢
        linarith
    exact hφcont_ball t (by simpa [half] using habs)
  have hzero_iv : (0 : ℝ) ∈ φ '' Icc a b := by
    have hmem : (0 : ℝ) ∈ Icc (φ a) (φ b) := ⟨le_of_lt hleft, le_of_lt hright⟩
    exact intermediate_value_Icc (le_of_lt hab) hcontab hmem
  obtain ⟨t, ht, htφ⟩ := hzero_iv
  rw [mem_Icc] at ht
  have hta : a < t := by
    apply lt_of_le_of_ne ht.1
    intro h
    have : φ a = 0 := by simpa [h] using htφ
    linarith
  have htb : t < b := by
    apply lt_of_le_of_ne ht.2
    intro h
    have : φ b = 0 := by simpa [h] using htφ
    linarith
  have htabs : |t - ζ₀| < δ₂ := by
    rw [abs_lt]
    constructor
    · dsimp [a, half] at hta ⊢
      linarith
    · dsimp [b, half] at htb ⊢
      linarith
  refine ⟨t, htabs, ?_⟩
  have htim : (s (t : ℂ)).im = 0 := hreal t htabs
  rw [Complex.ext_iff]
  exact ⟨by simpa [φ] using htφ, by simpa using htim⟩

/-- The state map `z ↦ ψ(ω, X, z)` has an analytic inverse `Z(ω, X, v)` for small
`v`, unique near the root, real on real points. Source: 10-terminal.tex:220–245. -/
theorem exists_state_inverse (ρa ρc C Lr : ℝ) (hρa : 0 < ρa) (hρc : 0 < ρc) (hC : 1 ≤ C)
    (hLr : 0 < Lr) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρa ∧
      ∀ (k r : ℕ) (ω₀ : Space k) (ζ₀ : ℝ) (root lin : ComplexSpace (k + r + 1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → root w = root w') →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa,
          ‖root w - ζ₀‖ ≤ Lr * max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖) →
        AnalyticOnNhd ℂ lin {w | w ∈ baseBoxC (complexify ω₀) ρa ∧
          ‖w (Fin.last _) - root w‖ < ρc} →
        (∀ w, w ∈ baseBoxC (complexify ω₀) ρa → ‖w (Fin.last _) - root w‖ < ρc →
          ‖stateDeriv lin w - 1‖ ≤ 1 / 2 ∧ ‖lin w‖ ≤ C * ‖w (Fin.last _) - root w‖ ∧
          ‖w (Fin.last _) - root w‖ ≤ 2 * ‖lin w‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa, lin (setStateC w (root w)) = 0) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρa →
          ‖complexify x (Fin.last _) - root (complexify x)‖ < ρc → (lin (complexify x)).im = 0) →
        ∃ Z : ComplexSpace (k + r + 1) → ℂ,
          AnalyticOnNhd ℂ Z (polyC (complexify ω₀) 0 δ) ∧
          (∀ y ∈ polyC (complexify ω₀) 0 δ,
            ‖Z y - root y‖ < ρc / 2 ∧ lin (setStateC y (Z y)) = y (Fin.last _)) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) δ, ‖w (Fin.last _) - root w‖ < ρc → ‖lin w‖ < δ →
            Z (setStateC w (lin w)) = w (Fin.last _)) ∧
          (∀ x : Space (k + r + 1), complexify x ∈ polyC (complexify ω₀) 0 δ →
            (Z (complexify x)).im = 0) := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let r₀ : ℝ := min ρa (ρc / (4 * (1 + Lr)))
  have hr₀ : 0 < r₀ := by
    dsimp [r₀]
    exact lt_min hρa (by positivity)
  have hr₀_ρa : r₀ ≤ ρa := min_le_left _ _
  have hr₀_tube : (1 + Lr) * r₀ ≤ ρc / 4 := by
    have hr₀le : r₀ ≤ ρc / (4 * (1 + Lr)) := min_le_right _ _
    have hpos : 0 ≤ 1 + Lr := by linarith
    calc (1 + Lr) * r₀ ≤ (1 + Lr) * (ρc / (4 * (1 + Lr))) :=
          mul_le_mul_of_nonneg_left hr₀le hpos
      _ = ρc / 4 := by field_simp
  let B : ℝ := C * ρc + r₀
  have hB : 0 < B := by
    dsimp [B]
    positivity
  obtain ⟨δ₁, δ₂, _Llift, hpack⟩ :=
    exists_uniform_analytic_root B r₀ (1 / 2) hB hr₀ (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨hδ₁, hδ₁le, hδ₂, hδ₂le, _hLlift, hIFT⟩ := hpack
  have hdenStep : 0 < 2 * (2 + Lr) := by positivity
  have hdenReal : 0 < 4 * (1 + C * Lr) := by positivity
  let δ : ℝ := min δ₁ (min (δ₂ / (2 * (2 + Lr))) (δ₂ / (4 * (1 + C * Lr))))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min hδ₁ (lt_min (div_pos hδ₂ hdenStep) (div_pos hδ₂ hdenReal))
  have hδ_δ₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_step : (2 + Lr) * δ ≤ δ₂ / 2 := by
    have hδle : δ ≤ δ₂ / (2 * (2 + Lr)) := (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 ≤ 2 + Lr := by linarith
    calc (2 + Lr) * δ ≤ (2 + Lr) * (δ₂ / (2 * (2 + Lr))) :=
          mul_le_mul_of_nonneg_left hδle hpos
      _ = δ₂ / 2 := by field_simp
  have hδ_real : (1 + C * Lr) * δ ≤ δ₂ / 4 := by
    have hδle : δ ≤ δ₂ / (4 * (1 + C * Lr)) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 ≤ 1 + C * Lr := by positivity
    calc (1 + C * Lr) * δ ≤ (1 + C * Lr) * (δ₂ / (4 * (1 + C * Lr))) :=
          mul_le_mul_of_nonneg_left hδle hpos
      _ = δ₂ / 4 := by field_simp
  have hδ_ρa : δ ≤ ρa := by
    calc δ ≤ δ₁ := hδ_δ₁
      _ ≤ r₀ / 8 := hδ₁le
      _ ≤ r₀ := by nlinarith [hr₀]
      _ ≤ ρa := hr₀_ρa
  have hδ_r₀ : δ ≤ r₀ / 8 := hδ_δ₁.trans hδ₁le
  have hsum_room : δ₂ + Lr * δ ≤ ρc / 32 := by
    have hLr0 : 0 ≤ Lr := hLr.le
    calc δ₂ + Lr * δ ≤ r₀ / 8 + Lr * (r₀ / 8) := by gcongr
      _ = (1 + Lr) * r₀ / 8 := by ring
      _ ≤ (ρc / 4) / 8 := by gcongr
      _ = ρc / 32 := by ring
  refine ⟨δ, hδ, hδ_ρa, ?_⟩
  intro k r ω₀ ζ₀ root lin hread hnear hlinAn hlinBd hlinRoot hlinReal
  let β₀ : ComplexSpace (k + r + 1) := mkArgC (complexify ω₀) (0 : ComplexSpace r) 0
  have hbase0 : β₀ ∈ baseBoxC (complexify ω₀) ρa := by
    refine ⟨?_, ?_⟩
    · rw [argOrdC_mkArgC]
      simpa using hρa
    · rw [argProfC_mkArgC]
      simpa using hρa
  have hroot0 : root β₀ = (ζ₀ : ℂ) := by
    have hle := hnear β₀ hbase0
    have hmax0 : max ‖argOrdC β₀ - complexify ω₀‖ ‖argProfC β₀‖ = 0 := by
      rw [argOrdC_mkArgC, argProfC_mkArgC]
      simp
    have : ‖root β₀ - ζ₀‖ ≤ 0 := by simpa [hmax0] using hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))
  let f : ComplexSpace (k + r + 2) → ℂ := stateInvF lin
  have htube : ∀ β : ComplexSpace (k + r + 1),
      β ∈ ball β₀ r₀ → ∀ z : ℂ, z ∈ ball (ζ₀ : ℂ) r₀ →
        setStateC β z ∈ baseBoxC (complexify ω₀) ρa ∧
          ‖z - root β‖ < ρc := by
    intro β hβ z hz
    have hblocks := blocks_of_ball hr₀ hβ
    have hbase : β ∈ baseBoxC (complexify ω₀) ρa :=
      ⟨lt_of_lt_of_le hblocks.1 hr₀_ρa, lt_of_lt_of_le hblocks.2.1 hr₀_ρa⟩
    have hrootβ : root (setStateC β z) = root β :=
      hread _ _ (argOrdC_setStateC β z) (argProfC_setStateC β z)
    have hbaseS : setStateC β z ∈ baseBoxC (complexify ω₀) ρa :=
      mem_baseBoxC_setStateC z hbase
    have hmax : max ‖argOrdC β - complexify ω₀‖ ‖argProfC β‖ < r₀ :=
      max_lt hblocks.1 hblocks.2.1
    have hrootlt : ‖root β - ζ₀‖ < Lr * r₀ :=
      lt_of_le_of_lt (hnear β hbase) (mul_lt_mul_of_pos_left hmax hLr)
    have hzlt : ‖z - ζ₀‖ < r₀ := by
      rw [mem_ball, dist_eq_norm] at hz
      exact hz
    have hdist : ‖z - root β‖ < (1 + Lr) * r₀ := by
      calc ‖z - root β‖ ≤ ‖z - ζ₀‖ + ‖ζ₀ - root β‖ := by
            have : z - root β = (z - ζ₀) + (ζ₀ - root β) := by ring
            rw [this]
            exact norm_add_le _ _
        _ = ‖z - ζ₀‖ + ‖root β - ζ₀‖ := by
            rw [show (ζ₀ - root β) = -(root β - ζ₀) by ring, norm_neg]
        _ < r₀ + Lr * r₀ := add_lt_add hzlt hrootlt
        _ = (1 + Lr) * r₀ := by ring
    have hdistρ : ‖z - root β‖ < ρc := lt_of_lt_of_le hdist (by linarith [hr₀_tube])
    exact ⟨hbaseS, hdistρ⟩
  have hFan : ∀ β : ComplexSpace (k + r + 1), β ∈ ball β₀ r₀ →
      ∀ z : ℂ, z ∈ ball (ζ₀ : ℂ) r₀ →
        AnalyticAt ℂ f (rbAppendCLM (k + r + 1) (β, z)) := by
    intro β hβ z hz
    obtain ⟨hbaseS, hdist⟩ := htube β hβ z hz
    have hpoint : setStateC β z ∈ {w | w ∈ baseBoxC (complexify ω₀) ρa ∧
        ‖w (Fin.last _) - root w‖ < ρc} := by
      refine ⟨hbaseS, ?_⟩
      rw [setStateC_last, hread _ _ (argOrdC_setStateC β z) (argProfC_setStateC β z)]
      exact hdist
    have hlinAt : AnalyticAt ℂ lin (setStateC β z) := hlinAn _ hpoint
    have hu : stateRepack k r (rbAppendCLM (k + r + 1) (β, z)) = setStateC β z :=
      stateRepack_append k r β z
    have hinner : AnalyticAt ℂ (⇑(stateRepack k r)) (rbAppendCLM (k + r + 1) (β, z)) :=
      (stateRepack k r).analyticAt _
    have houter : AnalyticAt ℂ lin (stateRepack k r (rbAppendCLM (k + r + 1) (β, z))) := by
      rw [hu]
      exact hlinAt
    have hcomp : AnalyticAt ℂ (fun u => lin (stateRepack k r u))
        (rbAppendCLM (k + r + 1) (β, z)) :=
      houter.comp hinner
    have hcoord : AnalyticAt ℂ
        (fun u : ComplexSpace (k + r + 2) => u (Fin.castSucc (Fin.last (k + r))))
        (rbAppendCLM (k + r + 1) (β, z)) := by
      let π : ComplexSpace (k + r + 2) →L[ℂ] ℂ :=
        ContinuousLinearMap.proj (Fin.castSucc (Fin.last (k + r)))
      have hclm := π.analyticAt (rbAppendCLM (k + r + 1) (β, z))
      have heq : (π : ComplexSpace (k + r + 2) → ℂ) =
          fun u => u (Fin.castSucc (Fin.last (k + r))) := by
        funext u
        exact ContinuousLinearMap.proj_apply _ u
      rw [← heq]
      exact hclm
    have hsub := hcomp.sub hcoord
    have heq : f = (fun u => lin (stateRepack k r u)) -
        fun u => u (Fin.castSucc (Fin.last (k + r))) := by
      funext u
      unfold f stateInvF
      simp [Pi.sub_apply]
    simpa [heq] using hsub
  have hFbd : ∀ β : ComplexSpace (k + r + 1), β ∈ ball β₀ r₀ →
      ∀ z : ℂ, z ∈ ball (ζ₀ : ℂ) r₀ →
        ‖f (rbAppendCLM (k + r + 1) (β, z))‖ ≤ B := by
    intro β hβ z hz
    obtain ⟨hbaseS, hdist⟩ := htube β hβ z hz
    have hrootEq : root (setStateC β z) = root β :=
      hread _ _ (argOrdC_setStateC β z) (argProfC_setStateC β z)
    have hmem : setStateC β z ∈ baseBoxC (complexify ω₀) ρa := hbaseS
    have hslot : ‖setStateC β z (Fin.last (k + r)) - root (setStateC β z)‖ < ρc := by
      rw [setStateC_last, hrootEq]
      exact hdist
    have hsize : ‖lin (setStateC β z)‖ ≤ C * ‖z - root β‖ := by
      have hbd := (hlinBd (setStateC β z) hmem hslot).2.1
      simpa [setStateC_last, hrootEq] using hbd
    have hlinlt : ‖lin (setStateC β z)‖ < C * ρc :=
      lt_of_le_of_lt hsize (mul_lt_mul_of_pos_left hdist hC0)
    have hlast : ‖β (Fin.last (k + r))‖ < r₀ := (blocks_of_ball hr₀ hβ).2.2
    have hsub : ‖lin (setStateC β z) - β (Fin.last (k + r))‖ ≤
        ‖lin (setStateC β z)‖ + ‖β (Fin.last (k + r))‖ := norm_sub_le _ _
    have hsum : ‖lin (setStateC β z)‖ + ‖β (Fin.last (k + r))‖ < C * ρc + r₀ :=
      add_lt_add hlinlt hlast
    unfold f
    rw [stateInvF_append]
    exact le_of_lt (lt_of_le_of_lt hsub hsum)
  have hFzero : f (rbAppendCLM (k + r + 1) (β₀, (ζ₀ : ℂ))) = 0 := by
    unfold f
    rw [stateInvF_append]
    have hlast0 : β₀ (Fin.last (k + r)) = 0 := by
      simpa using mkArgC_last (complexify ω₀) (0 : ComplexSpace r) (0 : ℂ)
    rw [hlast0, ← hroot0]
    simp [hlinRoot β₀ hbase0]
  have hFderiv : 1 / 2 ≤ ‖deriv (fun z => f (rbAppendCLM (k + r + 1) (β₀, z))) (ζ₀ : ℂ)‖ := by
    have hfun : (fun z => f (rbAppendCLM (k + r + 1) (β₀, z))) =
        fun z => lin (setStateC β₀ z) - β₀ (Fin.last (k + r)) := by
      funext z
      exact stateInvF_append lin β₀ z
    have hsliceAn : AnalyticAt ℂ (fun z => lin (setStateC β₀ z)) (ζ₀ : ℂ) := by
      have hmap : AnalyticAt ℂ (fun z => setStateC β₀ z) (ζ₀ : ℂ) := by
        simpa [setStateC] using analyticAt_update β₀ (Fin.last (k + r)) (ζ₀ : ℂ)
      have hpoint : setStateC β₀ (ζ₀ : ℂ) ∈ {w | w ∈ baseBoxC (complexify ω₀) ρa ∧
          ‖w (Fin.last _) - root w‖ < ρc} := by
        refine ⟨?_, ?_⟩
        · exact mem_baseBoxC_setStateC _ hbase0
        · rw [setStateC_last, hread _ _ (argOrdC_setStateC β₀ (ζ₀ : ℂ))
            (argProfC_setStateC β₀ (ζ₀ : ℂ)), hroot0]
          simpa using hρc
      exact (hlinAn _ hpoint).comp hmap
    have hHas : HasDerivAt (fun z => lin (setStateC β₀ z))
        (deriv (fun z => lin (setStateC β₀ z)) (ζ₀ : ℂ)) (ζ₀ : ℂ) :=
      hsliceAn.differentiableAt.hasDerivAt
    have hHasS : HasDerivAt (fun z => lin (setStateC β₀ z) - β₀ (Fin.last (k + r)))
        (deriv (fun z => lin (setStateC β₀ z)) (ζ₀ : ℂ)) (ζ₀ : ℂ) :=
      hHas.sub_const _
    have hder : deriv (fun z => f (rbAppendCLM (k + r + 1) (β₀, z))) (ζ₀ : ℂ) =
        stateDeriv lin (setStateC β₀ (ζ₀ : ℂ)) := by
      rw [hfun, hHasS.deriv, stateDeriv_setState]
    have hslot0 : ‖setStateC β₀ (ζ₀ : ℂ) (Fin.last (k + r)) -
        root (setStateC β₀ (ζ₀ : ℂ))‖ < ρc := by
      rw [setStateC_last, hread _ _ (argOrdC_setStateC _ _) (argProfC_setStateC _ _), hroot0]
      simpa using hρc
    have hbaseS : setStateC β₀ (ζ₀ : ℂ) ∈ baseBoxC (complexify ω₀) ρa :=
      mem_baseBoxC_setStateC _ hbase0
    have hsd : ‖stateDeriv lin (setStateC β₀ (ζ₀ : ℂ)) - 1‖ ≤ 1 / 2 :=
      (hlinBd _ hbaseS hslot0).1
    rw [hder]
    have hone : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - stateDeriv lin (setStateC β₀ (ζ₀ : ℂ))‖ +
        ‖stateDeriv lin (setStateC β₀ (ζ₀ : ℂ))‖ := by
      simpa [sub_add_cancel] using
        norm_add_le ((1 : ℂ) - stateDeriv lin (setStateC β₀ (ζ₀ : ℂ)))
          (stateDeriv lin (setStateC β₀ (ζ₀ : ℂ)))
    have hrev : ‖(1 : ℂ) - stateDeriv lin (setStateC β₀ (ζ₀ : ℂ))‖ =
        ‖stateDeriv lin (setStateC β₀ (ζ₀ : ℂ)) - 1‖ := by
      rw [show ((1 : ℂ) - stateDeriv lin (setStateC β₀ (ζ₀ : ℂ))) =
          -(stateDeriv lin (setStateC β₀ (ζ₀ : ℂ)) - 1) by ring, norm_neg]
    have : (1 : ℝ) ≤ ‖stateDeriv lin (setStateC β₀ (ζ₀ : ℂ)) - 1‖ +
        ‖stateDeriv lin (setStateC β₀ (ζ₀ : ℂ))‖ := by
      simpa [hrev, norm_one] using hone
    linarith
  obtain ⟨R, hRan, hRspec⟩ := hIFT f β₀ (ζ₀ : ℂ) hFan hFbd hFzero hFderiv
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hyball : y ∈ ball β₀ δ₁ := by
      have hyδ : y ∈ ball β₀ δ := by
        have hL : ‖y (Fin.last (k + r))‖ < δ := by simpa using hy.2.2
        exact mem_ball_of_blocks hδ hy.1 hy.2.1 hL
      rw [mem_ball] at hyδ ⊢
      exact lt_of_lt_of_le hyδ hδ_δ₁
    exact hRan y hyball
  · intro y hy
    have hyball : y ∈ ball β₀ δ₁ := by
      have hyδ : y ∈ ball β₀ δ := by
        have hL : ‖y (Fin.last (k + r))‖ < δ := by simpa using hy.2.2
        exact mem_ball_of_blocks hδ hy.1 hy.2.1 hL
      rw [mem_ball] at hyδ ⊢
      exact lt_of_lt_of_le hyδ hδ_δ₁
    have hspec := hRspec y hyball
    have hbase : y ∈ baseBoxC (complexify ω₀) ρa :=
      ⟨lt_of_lt_of_le hy.1 hδ_ρa, lt_of_lt_of_le hy.2.1 hδ_ρa⟩
    have hrootlt : ‖root y - ζ₀‖ < Lr * δ := by
      have hmax : max ‖argOrdC y - complexify ω₀‖ ‖argProfC y‖ < δ := max_lt hy.1 hy.2.1
      exact lt_of_le_of_lt (hnear y hbase) (mul_lt_mul_of_pos_left hmax hLr)
    have hZlt : ‖R y - ζ₀‖ < δ₂ := by
      rw [mem_ball, dist_eq_norm] at hspec
      exact hspec.1
    have hgap : ‖R y - root y‖ < ρc / 2 := by
      calc ‖R y - root y‖ ≤ ‖R y - ζ₀‖ + ‖ζ₀ - root y‖ := by
            have : R y - root y = (R y - ζ₀) + (ζ₀ - root y) := by ring
            rw [this]
            exact norm_add_le _ _
        _ = ‖R y - ζ₀‖ + ‖root y - ζ₀‖ := by
            rw [show (ζ₀ - root y) = -(root y - ζ₀) by ring, norm_neg]
        _ < δ₂ + ‖root y - ζ₀‖ := add_lt_add_left hZlt _
        _ < δ₂ + Lr * δ := by simpa [add_comm] using add_lt_add_left hrootlt δ₂
        _ ≤ ρc / 32 := hsum_room
        _ < ρc / 2 := by linarith
    have heq : lin (setStateC y (R y)) = y (Fin.last (k + r)) := by
      have hf0 := hspec.2.1
      unfold f at hf0
      rw [stateInvF_append] at hf0
      exact sub_eq_zero.mp hf0
    exact ⟨hgap, heq⟩
  · intro w hw hdist hlin
    have hbase : w ∈ baseBoxC (complexify ω₀) ρa :=
      ⟨lt_of_lt_of_le hw.1 hδ_ρa, lt_of_lt_of_le hw.2 hδ_ρa⟩
    let β : ComplexSpace (k + r + 1) := setStateC w (lin w)
    have hβblocks : ‖argOrdC β - complexify ω₀‖ < δ ∧ ‖argProfC β‖ < δ ∧
        ‖β (Fin.last (k + r))‖ < δ := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [β, argOrdC_setStateC] using hw.1
      · simpa [β, argProfC_setStateC] using hw.2
      · simpa [β, setStateC_last] using hlin
    have hβball : β ∈ ball β₀ δ₁ := by
      have hβδ : β ∈ ball β₀ δ :=
        mem_ball_of_blocks hδ hβblocks.1 hβblocks.2.1 hβblocks.2.2
      rw [mem_ball] at hβδ ⊢
      exact lt_of_lt_of_le hβδ hδ_δ₁
    have hstate : ‖w (Fin.last (k + r)) - ζ₀‖ < δ₂ := by
      have hpair := hlinBd w hbase hdist
      have hstatele : ‖w (Fin.last (k + r)) - root w‖ ≤ 2 * ‖lin w‖ := hpair.2.2
      have hrootle : ‖root w - ζ₀‖ ≤
          Lr * max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖ := hnear w hbase
      have hmax : max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖ < δ := max_lt hw.1 hw.2
      have hrootlt : ‖root w - ζ₀‖ < Lr * δ :=
        lt_of_le_of_lt hrootle (mul_lt_mul_of_pos_left hmax hLr)
      have htwolt : 2 * ‖lin w‖ < 2 * δ := mul_lt_mul_of_pos_left hlin (by norm_num)
      calc ‖w (Fin.last (k + r)) - ζ₀‖
          ≤ ‖w (Fin.last (k + r)) - root w‖ + ‖root w - ζ₀‖ := by
            have : w (Fin.last (k + r)) - ζ₀ =
                (w (Fin.last (k + r)) - root w) + (root w - ζ₀) := by ring
            rw [this]
            exact norm_add_le _ _
        _ ≤ 2 * ‖lin w‖ + ‖root w - ζ₀‖ := add_le_add_left hstatele _
        _ < 2 * δ + ‖root w - ζ₀‖ := add_lt_add_left htwolt _
        _ < 2 * δ + Lr * δ := by simpa [add_comm] using add_lt_add_left hrootlt (2 * δ)
        _ = (2 + Lr) * δ := by ring
        _ ≤ δ₂ / 2 := hδ_step
        _ < δ₂ := by linarith
    have hzball : (w (Fin.last (k + r))) ∈ ball (ζ₀ : ℂ) δ₂ := by
      rw [mem_ball, dist_eq_norm]
      exact hstate
    have hf0 : f (rbAppendCLM (k + r + 1) (β, w (Fin.last (k + r)))) = 0 := by
      unfold f
      rw [stateInvF_append]
      have hback : setStateC β (w (Fin.last (k + r))) = w := by
        ext i
        by_cases hi : i = Fin.last (k + r)
        · simp [β, setStateC, hi]
        · simp [β, setStateC, hi]
      rw [hback]
      simp [β, setStateC_last]
    have huniq := (hRspec β hβball).2.2.2.1 (w (Fin.last (k + r))) hzball hf0
    simpa [β] using huniq.symm
  · intro x hx
    let β : ComplexSpace (k + r + 1) := complexify x
    have hβball : β ∈ ball β₀ δ₁ := by
      have hL : ‖β (Fin.last (k + r))‖ < δ := by simpa [β] using hx.2.2
      have hβδ : β ∈ ball β₀ δ := mem_ball_of_blocks hδ hx.1 hx.2.1 hL
      rw [mem_ball] at hβδ ⊢
      exact lt_of_lt_of_le hβδ hδ_δ₁
    let s : ℂ → ℂ := fun z => lin (setStateC β z) - β (Fin.last (k + r))
    have hsAn : AnalyticOnNhd ℂ s (ball (ζ₀ : ℂ) δ₂) := by
      intro z hz
      have hzlt : ‖z - ζ₀‖ < δ₂ := by
        rw [mem_ball, dist_eq_norm] at hz
        exact hz
      have hbaseβ : β ∈ baseBoxC (complexify ω₀) ρa :=
        ⟨lt_of_lt_of_le hx.1 hδ_ρa, lt_of_lt_of_le hx.2.1 hδ_ρa⟩
      have hrootlt : ‖root β - ζ₀‖ < Lr * δ := by
        have hmax : max ‖argOrdC β - complexify ω₀‖ ‖argProfC β‖ < δ := max_lt hx.1 hx.2.1
        exact lt_of_le_of_lt (hnear β hbaseβ) (mul_lt_mul_of_pos_left hmax hLr)
      have hdist : ‖z - root β‖ < ρc := by
        calc ‖z - root β‖ ≤ ‖z - ζ₀‖ + ‖ζ₀ - root β‖ := by
              have : z - root β = (z - ζ₀) + (ζ₀ - root β) := by ring
              rw [this]
              exact norm_add_le _ _
          _ = ‖z - ζ₀‖ + ‖root β - ζ₀‖ := by
              rw [show (ζ₀ - root β) = -(root β - ζ₀) by ring, norm_neg]
          _ < δ₂ + Lr * δ := add_lt_add hzlt hrootlt
          _ ≤ ρc / 32 := hsum_room
          _ < ρc := by linarith
      have hpoint : setStateC β z ∈ {w | w ∈ baseBoxC (complexify ω₀) ρa ∧
          ‖w (Fin.last _) - root w‖ < ρc} := by
        refine ⟨mem_baseBoxC_setStateC z hbaseβ, ?_⟩
        · rw [setStateC_last, hread _ _ (argOrdC_setStateC β z) (argProfC_setStateC β z)]
          exact hdist
      have hmap : AnalyticAt ℂ (fun t => setStateC β t) z := by
        simpa [setStateC] using analyticAt_update β (Fin.last (k + r)) z
      exact ((hlinAn _ hpoint).comp hmap).sub analyticAt_const
    have hreal_slice : ∀ t : ℝ, |t - ζ₀| < δ₂ → (s (t : ℂ)).im = 0 := by
      intro t ht
      have hbaseβ : β ∈ baseBoxC (complexify ω₀) ρa :=
        ⟨lt_of_lt_of_le hx.1 hδ_ρa, lt_of_lt_of_le hx.2.1 hδ_ρa⟩
      have hrootlt : ‖root β - ζ₀‖ < Lr * δ := by
        have hmax : max ‖argOrdC β - complexify ω₀‖ ‖argProfC β‖ < δ := max_lt hx.1 hx.2.1
        exact lt_of_le_of_lt (hnear β hbaseβ) (mul_lt_mul_of_pos_left hmax hLr)
      have hdist : ‖(t : ℂ) - root β‖ < ρc := by
        have htlt : ‖(t : ℂ) - ζ₀‖ < δ₂ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact ht
        calc ‖(t : ℂ) - root β‖ ≤ ‖(t : ℂ) - ζ₀‖ + ‖ζ₀ - root β‖ := by
              have : (t : ℂ) - root β = ((t : ℂ) - ζ₀) + (ζ₀ - root β) := by ring
              rw [this]
              exact norm_add_le _ _
          _ = ‖(t : ℂ) - ζ₀‖ + ‖root β - ζ₀‖ := by
              rw [show (ζ₀ - root β) = -(root β - ζ₀) by ring, norm_neg]
          _ < δ₂ + Lr * δ := add_lt_add htlt hrootlt
          _ ≤ ρc / 32 := by linarith [hsum_room, hδ₂le, hδ_r₀]
          _ < ρc := by linarith
      have hxpt : complexify (Function.update x (Fin.last (k + r)) t) ∈
          baseBoxC (complexify ω₀) ρa := by
        rw [complexify_setState]
        exact mem_baseBoxC_setStateC (t : ℂ) hbaseβ
      have hslot : ‖complexify (Function.update x (Fin.last (k + r)) t) (Fin.last (k + r)) -
          root (complexify (Function.update x (Fin.last (k + r)) t))‖ < ρc := by
        rw [complexify_setState, setStateC_last,
          hread _ _ (argOrdC_setStateC β (t : ℂ)) (argProfC_setStateC β (t : ℂ))]
        exact hdist
      have himlin := hlinReal _ hxpt hslot
      have hlastReal : (β (Fin.last (k + r))).im = 0 := by
        simp [β, complexify]
      rw [complexify_setState] at himlin
      have : (lin (setStateC β (t : ℂ))).im = 0 := himlin
      simp [s, Complex.sub_im, this, hlastReal]
    have hderiv_slice : ∀ t : ℝ, |t - ζ₀| < δ₂ → ‖deriv s (t : ℂ) - 1‖ ≤ 1 / 2 := by
      intro t ht
      have hbaseβ : β ∈ baseBoxC (complexify ω₀) ρa :=
        ⟨lt_of_lt_of_le hx.1 hδ_ρa, lt_of_lt_of_le hx.2.1 hδ_ρa⟩
      have hrootlt : ‖root β - ζ₀‖ < Lr * δ := by
        have hmax : max ‖argOrdC β - complexify ω₀‖ ‖argProfC β‖ < δ := max_lt hx.1 hx.2.1
        exact lt_of_le_of_lt (hnear β hbaseβ) (mul_lt_mul_of_pos_left hmax hLr)
      have hdist : ‖(t : ℂ) - root β‖ < ρc := by
        have htlt : ‖(t : ℂ) - ζ₀‖ < δ₂ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact ht
        calc ‖(t : ℂ) - root β‖ ≤ ‖(t : ℂ) - ζ₀‖ + ‖ζ₀ - root β‖ := by
              have : (t : ℂ) - root β = ((t : ℂ) - ζ₀) + (ζ₀ - root β) := by ring
              rw [this]
              exact norm_add_le _ _
          _ = ‖(t : ℂ) - ζ₀‖ + ‖root β - ζ₀‖ := by
              rw [show (ζ₀ - root β) = -(root β - ζ₀) by ring, norm_neg]
          _ < δ₂ + Lr * δ := add_lt_add htlt hrootlt
          _ ≤ ρc / 32 := by linarith [hsum_room]
          _ < ρc := by linarith
      have hpoint : setStateC β (t : ℂ) ∈ baseBoxC (complexify ω₀) ρa ∧
          ‖setStateC β (t : ℂ) (Fin.last (k + r)) - root (setStateC β (t : ℂ))‖ < ρc := by
        refine ⟨mem_baseBoxC_setStateC _ hbaseβ, ?_⟩
        · rw [setStateC_last, hread _ _ (argOrdC_setStateC _ _) (argProfC_setStateC _ _)]
          exact hdist
      have hsd : ‖stateDeriv lin (setStateC β (t : ℂ)) - 1‖ ≤ 1 / 2 :=
        (hlinBd _ hpoint.1 hpoint.2).1
      have hAn : AnalyticAt ℂ (fun z => lin (setStateC β z)) (t : ℂ) := by
        have hmap : AnalyticAt ℂ (fun z => setStateC β z) (t : ℂ) := by
          simpa [setStateC] using analyticAt_update β (Fin.last (k + r)) (t : ℂ)
        have hmem : setStateC β (t : ℂ) ∈ {w | w ∈ baseBoxC (complexify ω₀) ρa ∧
            ‖w (Fin.last _) - root w‖ < ρc} := hpoint
        exact (hlinAn _ hmem).comp hmap
      have hHas : HasDerivAt (fun z => lin (setStateC β z))
          (deriv (fun z => lin (setStateC β z)) (t : ℂ)) (t : ℂ) :=
        hAn.differentiableAt.hasDerivAt
      have hHasS : HasDerivAt s (deriv (fun z => lin (setStateC β z)) (t : ℂ)) (t : ℂ) := by
        simpa [s] using hHas.sub_const (β (Fin.last (k + r)))
      rw [hHasS.deriv, ← stateDeriv_setState]
      exact hsd
    have hcenter : ‖s (ζ₀ : ℂ)‖ < δ₂ / 4 := by
      have hbaseβ : β ∈ baseBoxC (complexify ω₀) ρa :=
        ⟨lt_of_lt_of_le hx.1 hδ_ρa, lt_of_lt_of_le hx.2.1 hδ_ρa⟩
      have hrootlt : ‖root β - ζ₀‖ < Lr * δ := by
        have hmax : max ‖argOrdC β - complexify ω₀‖ ‖argProfC β‖ < δ := max_lt hx.1 hx.2.1
        exact lt_of_le_of_lt (hnear β hbaseβ) (mul_lt_mul_of_pos_left hmax hLr)
      have hdist0 : ‖(ζ₀ : ℂ) - root β‖ < ρc := by
        calc ‖(ζ₀ : ℂ) - root β‖ = ‖root β - ζ₀‖ := by
              rw [show ((ζ₀ : ℂ) - root β) = -(root β - ζ₀) by ring, norm_neg]
          _ < Lr * δ := hrootlt
          _ ≤ ρc := by
              have : Lr * δ ≤ δ₂ + Lr * δ := by linarith [hδ₂]
              linarith [hsum_room]
      have hpoint : setStateC β (ζ₀ : ℂ) ∈ baseBoxC (complexify ω₀) ρa ∧
          ‖setStateC β (ζ₀ : ℂ) (Fin.last (k + r)) - root (setStateC β (ζ₀ : ℂ))‖ < ρc := by
        refine ⟨mem_baseBoxC_setStateC _ hbaseβ, ?_⟩
        · rw [setStateC_last, hread _ _ (argOrdC_setStateC _ _) (argProfC_setStateC _ _)]
          exact hdist0
      have hsize : ‖lin (setStateC β (ζ₀ : ℂ))‖ ≤ C * ‖(ζ₀ : ℂ) - root β‖ := by
        have hbd := (hlinBd _ hpoint.1 hpoint.2).2.1
        simpa [setStateC_last, hread _ _ (argOrdC_setStateC _ _) (argProfC_setStateC _ _)] using hbd
      have hlinlt : ‖lin (setStateC β (ζ₀ : ℂ))‖ < C * Lr * δ := by
        have hcd : ‖(ζ₀ : ℂ) - root β‖ < Lr * δ := by
          rw [show ((ζ₀ : ℂ) - root β) = -(root β - ζ₀) by ring, norm_neg]
          exact hrootlt
        exact lt_of_le_of_lt hsize (by simpa [mul_assoc] using mul_lt_mul_of_pos_left hcd hC0)
      have hlastlt : ‖β (Fin.last (k + r))‖ < δ := by simpa [β] using hx.2.2
      have hsub : ‖s (ζ₀ : ℂ)‖ ≤ ‖lin (setStateC β (ζ₀ : ℂ))‖ + ‖β (Fin.last (k + r))‖ := by
        simpa [s] using norm_sub_le (lin (setStateC β (ζ₀ : ℂ))) (β (Fin.last (k + r)))
      have hsum : ‖lin (setStateC β (ζ₀ : ℂ))‖ + ‖β (Fin.last (k + r))‖ <
          (C * Lr + 1) * δ := by
        have : C * Lr * δ + δ = (C * Lr + 1) * δ := by ring
        linarith
      have hle : (C * Lr + 1) * δ ≤ (1 + C * Lr) * δ := by
        have : C * Lr + 1 = 1 + C * Lr := by ring
        linarith
      linarith [hδ_real]
    obtain ⟨t, ht, ht0⟩ :=
      real_slice_has_real_zero s ζ₀ hδ₂ hsAn hreal_slice hderiv_slice hcenter
    have htball : (t : ℂ) ∈ ball (ζ₀ : ℂ) δ₂ := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact ht
    have hf0 : f (rbAppendCLM (k + r + 1) (β, (t : ℂ))) = 0 := by
      unfold f
      rw [stateInvF_append]
      change s (t : ℂ) = 0
      exact ht0
    have huniq := (hRspec β hβball).2.2.2.1 (t : ℂ) htball hf0
    have hrealR : R β = (t : ℂ) := huniq.symm
    simp [β, hrealR, Complex.ofReal_im]

end Hilbert16.BoxKernels
