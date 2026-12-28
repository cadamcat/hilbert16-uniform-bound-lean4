import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Preparation.Statements
/-!
# The time-one map of an analytic scalar flow has nonzero state derivative

For an analytic local flow `Φ((p, x), t)` of a scalar equation `y' = f(p, t, y)`
on the unit interval, the state derivative `J(t) = ∂ₓ Φ((p₀, x), t)` solves the
variational equation `J' = ∂_y f · J` with `J(0) = 1`; hence `J(t) = exp ∫ ∂_y f`
never vanishes, and the time-one map has nonzero derivative in the initial
state. Source: 10-terminal.tex:764–844 (regular transverse coordinates).
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Preparation Set
open Filter MeasureTheory
open scoped Topology

private def flowStateEmbed : ℝ →L[ℝ] Space 1 :=
  ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ

private def flowStateProj : Space 1 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (0 : Fin 1)

private def scalarField {a : ℕ} (f : Space a × ℝ × Space 1 → Space 1)
    (p₀ : Space a) : ℝ × ℝ → ℝ :=
  fun q => flowStateProj (f (p₀, q.1, flowStateEmbed q.2))

private def scalarFlowPath {a : ℕ} (p₀ : Space a)
    (Φ : (Space a × Space 1) × ℝ → Space 1) : ℝ × ℝ → ℝ :=
  fun q => flowStateProj (Φ ((p₀, flowStateEmbed q.1), q.2))

private theorem flowStateProj_embed (x : ℝ) : flowStateProj (flowStateEmbed x) = x := by
  simp [flowStateProj, flowStateEmbed]

private theorem flowState_eq_embed_proj (x : Space 1) :
    x = flowStateEmbed (flowStateProj x) := by
  ext i
  fin_cases i
  rfl

private theorem scalarField_analyticAt {a : ℕ} {D : Set (Space a × ℝ × Space 1)}
    {f : Space a × ℝ × Space 1 → Space 1} (hf : AnalyticOnNhd ℝ f D)
    (p₀ : Space a) {t y : ℝ} (hmem : (p₀, t, flowStateEmbed y) ∈ D) :
    AnalyticAt ℝ (scalarField f p₀) (t, y) := by
  have hinput : AnalyticAt ℝ (fun q : ℝ × ℝ => (p₀, q.1, flowStateEmbed q.2)) (t, y) := by
    exact analyticAt_const.prod (analyticAt_fst.prod
      ((flowStateEmbed.analyticAt y).comp analyticAt_snd))
  have hf' : AnalyticAt ℝ f (p₀, t, flowStateEmbed y) := hf _ hmem
  have hcomp : AnalyticAt ℝ (fun q : ℝ × ℝ => f (p₀, q.1, flowStateEmbed q.2)) (t, y) :=
    AnalyticAt.comp (g := f) (f := fun q : ℝ × ℝ => (p₀, q.1, flowStateEmbed q.2))
      (x := (t, y)) hf' hinput
  have hproj : AnalyticAt ℝ flowStateProj (f (p₀, t, flowStateEmbed y)) :=
    flowStateProj.analyticAt _
  change AnalyticAt ℝ (fun q : ℝ × ℝ => flowStateProj
    (f (p₀, q.1, flowStateEmbed q.2))) (t, y)
  simpa only [Function.comp_def] using AnalyticAt.comp (g := flowStateProj)
    (f := fun q : ℝ × ℝ => f (p₀, q.1, flowStateEmbed q.2)) (x := (t, y)) hproj hcomp

private theorem scalar_state_variation {G F : ℝ × ℝ → ℝ} {x t : ℝ}
    (hG : AnalyticAt ℝ G (x, t)) (hF : AnalyticAt ℝ F (t, G (x, t)))
    (hode : ∀ᶠ r in 𝓝 x,
      HasDerivAt (fun s => G (r, s)) (F (t, G (r, t))) t) :
    HasDerivAt (fun s => fderiv ℝ G (x, s) (1, 0))
      (fderiv ℝ F (t, G (x, t)) (0, 1) * fderiv ℝ G (x, t) (1, 0)) t := by
  let B := fderiv ℝ (fderiv ℝ G) (x, t)
  have hnear : ∀ᶠ r in 𝓝 x, AnalyticAt ℝ G (r, t) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hG.eventually_analyticAt
  have hvelocity : (fun r => fderiv ℝ G (r, t) (0, 1)) =ᶠ[𝓝 x]
      (fun r => F (t, G (r, t))) := by
    filter_upwards [hnear, hode] with r hr hs
    have h := hr.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))
    exact h.unique hs
  have hstate : HasDerivAt (fun r => G (r, t))
      (fderiv ℝ G (x, t) (1, 0)) x :=
    hG.differentiableAt.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  have hcomp : HasDerivAt (fun r => F (t, G (r, t)))
      (fderiv ℝ F (t, G (x, t)) (0, fderiv ℝ G (x, t) (1, 0))) x :=
    hF.differentiableAt.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk hstate)
  have hcoef : fderiv ℝ F (t, G (x, t)) (0, fderiv ℝ G (x, t) (1, 0)) =
      fderiv ℝ F (t, G (x, t)) (0, 1) * fderiv ℝ G (x, t) (1, 0) := by
    have hvec : (0, fderiv ℝ G (x, t) (1, 0)) =
        fderiv ℝ G (x, t) (1, 0) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_smul]
    simp [mul_comm]
  have htime : HasDerivAt (fun s => fderiv ℝ G (x, s)) (B (0, 1)) t :=
    hG.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hparam : HasDerivAt (fun r => fderiv ℝ G (r, t)) (B (1, 0)) x :=
    hG.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  have htime' := htime.clm_apply (hasDerivAt_const t ((1, 0) : ℝ × ℝ))
  have hparam' := hparam.clm_apply (hasDerivAt_const x ((0, 1) : ℝ × ℝ))
  have hsym : B (0, 1) (1, 0) = B (1, 0) (0, 1) :=
    hG.contDiffAt.isSymmSndFDerivAt_of_omega (0, 1) (1, 0)
  have hderiv : deriv (fun r => fderiv ℝ G (r, t) (0, 1)) x =
      fderiv ℝ F (t, G (x, t)) (0, 1) * fderiv ℝ G (x, t) (1, 0) := by
    calc
      _ = fderiv ℝ F (t, G (x, t)) (0, fderiv ℝ G (x, t) (1, 0)) :=
        (hcomp.congr_of_eventuallyEq hvelocity).deriv
      _ = _ := hcoef
  have hparamderiv : B (1, 0) (0, 1) =
      deriv (fun r => fderiv ℝ G (r, t) (0, 1)) x := by
    rw [hparam'.deriv]
    simp
  have hcoef' : B (0, 1) (1, 0) =
      fderiv ℝ F (t, G (x, t)) (0, 1) * fderiv ℝ G (x, t) (1, 0) := by
    calc
      _ = B (1, 0) (0, 1) := hsym
      _ = deriv (fun r => fderiv ℝ G (r, t) (0, 1)) x := hparamderiv
      _ = _ := hderiv
  rw [hcoef'] at htime'
  simpa using htime'

private theorem scalar_linear_variation_ne {a w : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (haAnalytic : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ a t)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt w (a t * w t) t)
    (hw0 : w 0 = 1) : w 1 ≠ 0 := by
  let A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, a s
  let K : ℝ → ℝ := fun t => Real.exp (-A t) * w t
  have hA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt A (a t) t := by
    have hcont : ContinuousAt a t := (haAnalytic t ht).continuousAt
    have hsm : StronglyMeasurableAtFilter a (𝓝 t) volume := by
      obtain ⟨r, hr, har⟩ := (haAnalytic t ht).exists_ball_analyticOnNhd
      exact har.continuousOn.stronglyMeasurableAtFilter Metric.isOpen_ball
        t (Metric.mem_ball_self hr)
    have hint : IntervalIntegrable a volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      apply ha.mono
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) t := by
        rw [← uIcc_of_le ht.1]
        exact hs
      exact ⟨hs'.1, hs'.2.trans ht.2⟩
    simpa only [A] using
      (intervalIntegral.integral_hasStrictDerivAt_right hint hsm hcont).hasDerivAt
  have hK (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt K 0 t := by
    have h := (hA t ht).neg.exp
    convert h.mul (hw t ht) using 1 <;> dsimp [K] <;> ring
  have hKcont : ContinuousOn K (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hK t ht).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hKcont
    (fun t ht => (hK t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  have hK1 : Real.exp (-A 1) * w 1 = 1 := by
    simpa [K, A, hw0] using hconst 1 ⟨zero_le_one, le_rfl⟩
  have hw1 : w 1 = Real.exp (A 1) := by
    calc
      w 1 = (Real.exp (A 1) * Real.exp (-A 1)) * w 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (A 1) * (Real.exp (-A 1) * w 1) := by ring
      _ = Real.exp (A 1) := by rw [hK1]; simp
  rw [hw1]
  exact (Real.exp_pos _).ne'

/-
Proof sketch.
Put `G (x, t) := Φ ((p₀, fun _ => x), t) 0 : ℝ × ℝ → ℝ`. `G` is analytic at `(x₀, t)` for every
`t ∈ Icc 0 1` (composition of `hΦ` with an affine map), so `ContDiffAt ℝ ω G` and
`ContDiffAt.isSymmSndFDerivAt_of_omega` gives symmetric second derivatives there.
From `hode`, for `x` near `x₀` (`U` open) and `t ∈ Icc 0 1`:
`fderiv G (x, t) (0, 1) = F t (G (x, t))` with `F t y := f (p₀, t, fun _ => y) 0`.
Let `J t := fderiv G (x₀, t) (1, 0)`. Differentiate `t ↦ J t` (chain rule through
`fderiv G`), swap the two directions by symmetry, and differentiate `x ↦ F t (G (x, t))`:
`HasDerivAt J (a t * J t) t` with `a t := deriv (F t) (G (x₀, t))` (continuous on `Icc 0 1`).
`J 0 = 1` by `hinit`. Then `K t := J t * exp (-∫₀ᵗ a)` has derivative zero on `Icc 0 1`,
so `J t = exp (∫₀ᵗ a) ≠ 0`; at `t = 1` this is the claim.
-/
theorem flow_state_deriv_ne {a : ℕ} (D : Set (Space a × ℝ × Space 1))
    (f : Space a × ℝ × Space 1 → Space 1) (hf : AnalyticOnNhd ℝ f D)
    (U : Set (Space a × Space 1)) (Φ : (Space a × Space 1) × ℝ → Space 1)
    (hU : IsOpen U) (hΦ : AnalyticOnNhd ℝ Φ (U ×ˢ Icc (0 : ℝ) 1))
    (hinit : ∀ p x, (p, x) ∈ U → Φ ((p, x), 0) = x)
    (hode : ∀ p x, (p, x) ∈ U → ∀ t ∈ Icc (0 : ℝ) 1,
      (p, t, Φ ((p, x), t)) ∈ D ∧
      HasDerivAt (fun s => Φ ((p, x), s)) (f (p, t, Φ ((p, x), t))) t)
    (p₀ : Space a) (y₀ : ℝ) (h₀ : (p₀, fun _ : Fin 1 => y₀) ∈ U) :
    deriv (fun y : ℝ => Φ ((p₀, fun _ : Fin 1 => y), 1) 0) y₀ ≠ 0 := by
  let G : ℝ × ℝ → ℝ := scalarFlowPath p₀ Φ
  let F : ℝ × ℝ → ℝ := scalarField f p₀
  let J : ℝ → ℝ := fun t => fderiv ℝ G (y₀, t) (1, 0)
  let c : ℝ → ℝ := fun t => fderiv ℝ F (t, G (y₀, t)) (0, 1)
  have hinitial : ∀ᶠ x in 𝓝 y₀, (p₀, flowStateEmbed x) ∈ U :=
    (continuousAt_const.prodMk flowStateEmbed.continuous.continuousAt).eventually_mem
      (hU.mem_nhds h₀)
  have hG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AnalyticAt ℝ G (y₀, t) := by
    have hΦat : AnalyticAt ℝ Φ ((p₀, flowStateEmbed y₀), t) := hΦ _ ⟨h₀, ht⟩
    have hinput : AnalyticAt ℝ
        (fun q : ℝ × ℝ => ((p₀, flowStateEmbed q.1), q.2)) (y₀, t) := by
      exact (analyticAt_const.prod
        ((flowStateEmbed.analyticAt y₀).comp analyticAt_fst)).prod analyticAt_snd
    have hcomp : AnalyticAt ℝ
        (fun q : ℝ × ℝ => Φ ((p₀, flowStateEmbed q.1), q.2)) (y₀, t) :=
      AnalyticAt.comp (g := Φ)
        (f := fun q : ℝ × ℝ => ((p₀, flowStateEmbed q.1), q.2))
        (x := (y₀, t)) hΦat hinput
    change AnalyticAt ℝ (fun q : ℝ × ℝ => flowStateProj
      (Φ ((p₀, flowStateEmbed q.1), q.2))) (y₀, t)
    simpa only [Function.comp_def] using (AnalyticAt.comp (g := flowStateProj)
        (f := fun q : ℝ × ℝ => Φ ((p₀, flowStateEmbed q.1), q.2))
        (x := (y₀, t)) (flowStateProj.analyticAt _) hcomp)
  have hvector (x t : ℝ) : Φ ((p₀, flowStateEmbed x), t) =
      flowStateEmbed (G (x, t)) := by
    simpa only [G, scalarFlowPath] using
      (flowState_eq_embed_proj (Φ ((p₀, flowStateEmbed x), t)))
  have hinitial_value (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (p₀, t, flowStateEmbed (G (y₀, t))) ∈ D := by
    rw [← hvector y₀ t]
    exact (hode p₀ (flowStateEmbed y₀) h₀ t ht).1
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AnalyticAt ℝ F (t, G (y₀, t)) := by
    exact scalarField_analyticAt hf p₀ (hinitial_value t ht)
  have hodeNear (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∀ᶠ x in 𝓝 y₀,
        HasDerivAt (fun s => G (x, s)) (F (t, G (x, t))) t := by
    filter_upwards [hinitial] with x hx
    have hsol := hode p₀ (flowStateEmbed x) hx t ht
    have hcomp := (flowStateProj.hasFDerivAt).comp_hasDerivAt t hsol.2
    have hvec := hvector x t
    rw [hvec] at hcomp
    simpa only [G, scalarFlowPath, F, scalarField, Function.comp_def] using hcomp
  have hinitLine : (fun x => G (x, 0)) =ᶠ[𝓝 y₀] fun x => x := by
    filter_upwards [hinitial] with x hx
    have h := congrArg flowStateProj (hinit p₀ (flowStateEmbed x) hx)
    simpa only [G, scalarFlowPath, flowStateProj_embed] using h
  have hJ0 : J 0 = 1 := by
    have hline : HasDerivAt (fun x => G (x, 0))
        (fderiv ℝ G (y₀, 0) (1, 0)) y₀ := by
      simpa only [Function.comp_def, id_def] using
        (hG 0 ⟨le_rfl, zero_le_one⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt y₀
          ((hasDerivAt_id y₀).prodMk (hasDerivAt_const y₀ (0 : ℝ)))
    change fderiv ℝ G (y₀, 0) (1, 0) = 1
    exact (hline.congr_of_eventuallyEq hinitLine.symm).unique (hasDerivAt_id y₀)
  have hJ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt J (c t * J t) t := by
    simpa only [J, c] using scalar_state_variation (hG t ht) (hF t ht) (hodeNear t ht)
  have hcAnalytic (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AnalyticAt ℝ c t := by
    have hGline : AnalyticAt ℝ (fun s : ℝ => G (y₀, s)) t :=
      AnalyticAt.comp (g := G) (f := fun s : ℝ => (y₀, s)) (x := t)
        (hG t ht) (analyticAt_const.prod analyticAt_id)
    have hpath : AnalyticAt ℝ (fun s : ℝ => (s, G (y₀, s))) t :=
      analyticAt_id.prod hGline
    have hderiv : AnalyticAt ℝ (fderiv ℝ F) (t, G (y₀, t)) := (hF t ht).fderiv
    have hcomp : AnalyticAt ℝ (fun s : ℝ => fderiv ℝ F (s, G (y₀, s))) t :=
      AnalyticAt.comp (g := fderiv ℝ F) (f := fun s : ℝ => (s, G (y₀, s)))
        (x := t) hderiv hpath
    have happly : AnalyticAt ℝ
        (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
        (fderiv ℝ F (t, G (y₀, t))) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).analyticAt _
    simpa only [c, Function.comp_def] using AnalyticAt.comp
      (g := fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
      (f := fun s : ℝ => fderiv ℝ F (s, G (y₀, s))) (x := t) happly hcomp
  have hcContinuous : ContinuousOn c (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hcAnalytic t ht).continuousAt.continuousWithinAt
  have hJne : J 1 ≠ 0 := scalar_linear_variation_ne hcContinuous hcAnalytic hJ hJ0
  have htimeone : HasDerivAt (fun y : ℝ => G (y, 1)) (J 1) y₀ := by
    have hline : HasDerivAt (fun y : ℝ => G (y, 1))
        (fderiv ℝ G (y₀, 1) (1, 0)) y₀ := by
      simpa only [Function.comp_def, id_def] using
        (hG 1 ⟨le_of_lt (by norm_num), le_rfl⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt y₀
          ((hasDerivAt_id y₀).prodMk (hasDerivAt_const y₀ (1 : ℝ)))
    simpa only [J] using hline
  change deriv (fun y : ℝ => G (y, 1)) y₀ ≠ 0
  rw [htimeone.deriv]
  exact hJne

end Hilbert16.BoxKernels
