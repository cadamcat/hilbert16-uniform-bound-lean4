import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.Pending.BoundedFixedPoint
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.FieldSchwarz
import Hilbert16.AdditiveA.Pending.LateralDomainNorm
import Hilbert16.AdditiveA.Pending.LateralFieldAnalytic
import Hilbert16.AdditiveA.Pending.LateralFieldRoom
import Hilbert16.AdditiveA.Pending.LateralKernel
import Hilbert16.AdditiveA.Pending.LateralPrimitive
import Hilbert16.AdditiveA.Pending.LateralProfileRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The nonlinear lateral graph of the damped additive equation

On each standard lateral polygon the graph solves the damped additive
equation with zero data at the decaying vertex. Write the equation as
`v' = σ v + N (v)` with `N (v) = σ Z v + g (v) / w`, where `Z` is the clock
correction profile. The zero-data inverse of `v' - σ v` is
`h ↦ e ^ (σ w) ∫ e ^ (-σ w) h`, the primitive taken in the lateral variable with
zero value at the vertex; along monotone chains from that vertex it is bounded by
a fixed constant. Since the field vanishes at zero profiles, `N` and its state
Lipschitz constant are of the order of the profile amplitudes, so the operator is a
contraction on a small sup-norm ball of jointly holomorphic functions.
Source: `06-additive.tex:206–234,351–356`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem standard_vertex_mem_domain (G : AdditiveLateralGeometry) (upper : Bool) (q R ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) : ((ε * (G.factor * R) : ℝ) : ℂ) ∈ G.domain upper q R := by
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  rcases hε with rfl | rfl
  · left; right
    have : (((-1) * (G.factor * R) : ℝ) : ℂ) = -((G.factor * R : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
    exact Metric.mem_ball_self (x := -((G.factor * R : ℝ) : ℂ)) G.vertexRadius_positive
  · right
    have : (((1 : ℝ) * (G.factor * R) : ℝ) : ℂ) = ((G.factor * R : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
    exact Metric.mem_ball_self (x := ((G.factor * R : ℝ) : ℂ)) G.vertexRadius_positive

theorem exp_one_eighth_le : Real.exp (1 / 8) ≤ 3 := by
  have h1 : Real.exp (1 / 8) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
  have h2 := Real.exp_one_lt_three
  linarith

/-- The graph on one polygon, from explicit bounds for the clock correction and
for the field and its state Lipschitz constant on a small state disk.
Source: `06-additive.tex:206–234,351–356`. -/
theorem lateral_graph_of_estimates (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (ρ η : ℝ) (upper : Bool) (q R : ℝ) (hq : G.threshold < q)
    (hR : 4 * q < R) (hfield : LateralFieldRoom S G ρ η) {r A B L : ℝ} (hr : 0 < r)
    (hrS : r < S.stateRadius)
    (hA : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      ‖lateralSlowProfiles G S.slow upper q R x (Fin.last S.slow.count)‖ ≤ A)
    (hB : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R, ∀ v : ℂ, ‖v‖ ≤ r →
      ‖additiveAFieldValue G S upper q R x v‖ ≤ B)
    (hL : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R, ∀ v v' : ℂ, ‖v‖ ≤ r → ‖v'‖ ≤ r →
      ‖additiveAFieldValue G S upper q R x v - additiveAFieldValue G S upper q R x v'‖ ≤
        L * ‖v - v'‖) (hL0 : 0 ≤ L)
    (hsmall : 36 * (A + 256 * L) ≤ 1 / 2) (hsmallr : 36 * (A * r + 256 * B) ≤ r) :
    ∃ v : AdditiveLateralPoint S → ℂ,
      AnalyticOnNhd ℂ v (additiveAParameterDomain G S ρ η upper q R) ∧
      (∀ x ∈ additiveAParameterDomain G S ρ η upper q R, ‖v x‖ ≤ r) ∧
      (∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
        HasDerivAt (fun w => v (x.1, w, x.2.2)) (additiveAEquation G S upper q R x (v x)) x.2.1) ∧
      ∀ z a, z ∈ G.innerRoom upper q R →
        a ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρ η R →
        v (z, ((S.sign * (G.factor * R) : ℝ) : ℂ), a) = 0 := by
  classical
  set U := additiveAParameterDomain G S ρ η upper q R with hUdef
  set Ω := G.domain upper q R with hΩdef
  set Zr := G.innerRoom upper q R with hZr
  set Ar := radialProfileBox S.slow (complexify S.parameterCenter) ρ η R with hAr
  set σ : ℝ := S.sign with hσdef
  have hσ : σ = -1 ∨ σ = 1 := S.sign_choice
  obtain ⟨hZopen, hΩopen, hAopen, hprofan, hfieldan⟩ :=
    lateral_field_analytic S G ρ η upper q R hq hR hfield
  have hUopen : IsOpen U := hZopen.prod (hΩopen.prod hAopen)
  have hq1 : 1 < q := G.threshold_large.trans hq
  have hwpos : ∀ x ∈ U, 0 < ‖x.2.1‖ := fun x hx =>
    (by positivity : (0 : ℝ) < q / 256).trans (lateral_domain_norm G hG upper q R hq hR x.2.1 hx.2.1)
  have hwinv : ∀ x ∈ U, ‖x.2.1‖⁻¹ ≤ 256 := by
    intro x hx
    have h1 := lateral_domain_norm G hG upper q R hq hR x.2.1 hx.2.1
    rw [inv_le_comm₀ (hwpos x hx) (by norm_num)]
    linarith
  have hwne : ∀ x ∈ U, x.2.1 ≠ 0 := fun x hx => norm_pos_iff.mp (hwpos x hx)
  -- the clock correction and the nonlinearity
  let Zc : AdditiveLateralPoint S → ℂ := fun x =>
    lateralSlowProfiles G S.slow upper q R x (Fin.last S.slow.count)
  let N : (AdditiveLateralPoint S → ℂ) → AdditiveLateralPoint S → ℂ := fun v x =>
    (σ : ℂ) * Zc x * v x + additiveAFieldValue G S upper q R x (v x) / x.2.1
  let fv : (AdditiveLateralPoint S → ℂ) → AdditiveLateralPoint S → ℂ := fun v x =>
    Complex.exp (-(σ : ℂ) * x.2.1) * N v x
  have hprim := fun (f : AdditiveLateralPoint S → ℂ) (hf : AnalyticOnNhd ℂ f U) =>
    exists_lateral_primitive G hG upper q R hq hR σ hσ (E := ComplexSpace
      (S.slow.count + 1 + S.ordinaryDimension)) hZopen hAopen (f := f) hf
  let Prim : (AdditiveLateralPoint S → ℂ) → AdditiveLateralPoint S → ℂ := fun f =>
    if hf : AnalyticOnNhd ℂ f U then Classical.choose (hprim f hf) else 0
  have hPrim : ∀ f, AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ (Prim f) U ∧
      (∀ x ∈ U, HasDerivAt (fun w => Prim f (x.1, w, x.2.2)) (f x) x.2.1) ∧
      ∀ z ∈ Zr, ∀ a ∈ Ar, Prim f (z, ((σ * (G.factor * R) : ℝ) : ℂ), a) = 0 := by
    intro f hf
    have h := Classical.choose_spec (hprim f hf)
    simp only [Prim, dif_pos hf]
    exact h
  let T : (AdditiveLateralPoint S → ℂ) → AdditiveLateralPoint S → ℂ := fun v x =>
    Complex.exp ((σ : ℂ) * x.2.1) * Prim (fv v) x
  -- slices of the parameter domain
  have hslice : ∀ x ∈ U, ∀ w ∈ Ω, ((x.1, w, x.2.2) : AdditiveLateralPoint S) ∈ U :=
    fun x hx w hw => ⟨hx.1, hw, hx.2.2⟩
  have hslice_cont : ∀ x : AdditiveLateralPoint S,
      Continuous (fun w : ℂ => ((x.1, w, x.2.2) : AdditiveLateralPoint S)) := fun x =>
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hw_an : AnalyticOnNhd ℂ (fun x : AdditiveLateralPoint S => x.2.1) U := fun x _ =>
    (analyticAt_fst.comp analyticAt_snd)
  have hexp_an : ∀ c : ℂ, AnalyticOnNhd ℂ
      (fun x : AdditiveLateralPoint S => Complex.exp (c * x.2.1)) U := fun c x hx =>
    (analyticAt_cexp.comp ((analyticAt_const.mul (hw_an x hx))))
  -- the nonlinearity on bounded analytic states
  have hN_an : ∀ v, AnalyticOnNhd ℂ v U → (∀ x ∈ U, ‖v x‖ ≤ r) → AnalyticOnNhd ℂ (N v) U := by
    intro v hv hvb x hx
    have hfx : AnalyticAt ℂ (fun x : AdditiveLateralPoint S =>
        additiveAFieldValue G S upper q R x (v x)) x := by
      have hmem : ((x, v x) : AdditiveLateralPoint S × ℂ) ∈
          {y : AdditiveLateralPoint S × ℂ | y.1 ∈ U ∧ ‖y.2‖ < S.stateRadius} :=
        ⟨hx, (hvb x hx).trans_lt hrS⟩
      exact AnalyticAt.comp (g := fun y : AdditiveLateralPoint S × ℂ =>
          additiveAFieldValue G S upper q R y.1 y.2) (f := fun x => (x, v x))
        (hfieldan _ hmem) (analyticAt_id.prod (hv x hx))
    exact ((analyticAt_const.mul (hprofan _ x hx)).mul (hv x hx)).add
      (hfx.div (hw_an x hx) (hwne x hx))
  have hfv_an : ∀ v, AnalyticOnNhd ℂ v U → (∀ x ∈ U, ‖v x‖ ≤ r) →
      AnalyticOnNhd ℂ (fv v) U := fun v hv hvb x hx =>
    (hexp_an (-(σ : ℂ)) x hx).mul (hN_an v hv hvb x hx)
  have hN_bound : ∀ v, (∀ x ∈ U, ‖v x‖ ≤ r) → ∀ x ∈ U, ‖N v x‖ ≤ A * r + 256 * B := by
    intro v hvb x hx
    have hσn : ‖(σ : ℂ)‖ = 1 := by rcases hσ with h | h <;> simp [h]
    have h1 : ‖(σ : ℂ) * Zc x * v x‖ ≤ A * r := by
      rw [norm_mul, norm_mul, hσn, one_mul]
      exact mul_le_mul (hA x hx) (hvb x hx) (norm_nonneg _) ((norm_nonneg _).trans (hA x hx))
    have h2 : ‖additiveAFieldValue G S upper q R x (v x) / x.2.1‖ ≤ 256 * B := by
      rw [norm_div, div_eq_mul_inv, mul_comm]
      exact mul_le_mul (hwinv x hx) (hB x hx _ (hvb x hx)) (norm_nonneg _) (by norm_num)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hN_lip : ∀ v₁ v₂, (∀ x ∈ U, ‖v₁ x‖ ≤ r) → (∀ x ∈ U, ‖v₂ x‖ ≤ r) → ∀ δ : ℝ,
      (∀ x ∈ U, ‖v₁ x - v₂ x‖ ≤ δ) → ∀ x ∈ U, ‖N v₁ x - N v₂ x‖ ≤ (A + 256 * L) * δ := by
    intro v₁ v₂ hb₁ hb₂ δ hδ x hx
    have hσn : ‖(σ : ℂ)‖ = 1 := by rcases hσ with h | h <;> simp [h]
    have hAnn : 0 ≤ A := (norm_nonneg _).trans (hA x hx)
    have hLip := hL x hx _ _ (hb₁ x hx) (hb₂ x hx)
    have hLnn : 0 ≤ L * ‖v₁ x - v₂ x‖ := (norm_nonneg _).trans hLip
    have hδnn : 0 ≤ δ := (norm_nonneg _).trans (hδ x hx)
    have heq : N v₁ x - N v₂ x = (σ : ℂ) * Zc x * (v₁ x - v₂ x) +
        (additiveAFieldValue G S upper q R x (v₁ x) -
          additiveAFieldValue G S upper q R x (v₂ x)) / x.2.1 := by
      simp only [N]; ring
    rw [heq]
    have h1 : ‖(σ : ℂ) * Zc x * (v₁ x - v₂ x)‖ ≤ A * δ := by
      rw [norm_mul, norm_mul, hσn, one_mul]
      exact mul_le_mul (hA x hx) (hδ x hx) (norm_nonneg _) hAnn
    have h2 : ‖(additiveAFieldValue G S upper q R x (v₁ x) -
        additiveAFieldValue G S upper q R x (v₂ x)) / x.2.1‖ ≤ 256 * L * δ := by
      rw [norm_div, div_eq_mul_inv]
      calc _ ≤ (L * ‖v₁ x - v₂ x‖) * 256 :=
            mul_le_mul hLip (hwinv x hx) (inv_nonneg.mpr (norm_nonneg _)) hLnn
        _ ≤ (L * δ) * 256 := by
            gcongr
            exact hδ x hx
        _ = 256 * L * δ := by ring
    calc _ ≤ A * δ + 256 * L * δ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (A + 256 * L) * δ := by ring
  -- the kernel estimate in the form used below
  have hσ1 : ((σ * 1 : ℝ) : ℂ) = (σ : ℂ) := by push_cast; ring
  have hkernel : ∀ (h H : AdditiveLateralPoint S → ℂ) (M : ℝ), AnalyticOnNhd ℂ h U →
      (∀ x ∈ U, ‖h x‖ ≤ M) →
      (∀ x ∈ U, HasDerivAt (fun w => H (x.1, w, x.2.2))
        (Complex.exp (-(σ : ℂ) * x.2.1) * h x) x.2.1) →
      (∀ z ∈ Zr, ∀ a ∈ Ar, H (z, ((σ * (G.factor * R) : ℝ) : ℂ), a) = 0) →
      ∀ x ∈ U, ‖Complex.exp ((σ : ℂ) * x.2.1) * H x‖ ≤ 36 * M := by
    intro h H M hh hM hH h0 x hx
    have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
    have hb := lateral_kernel_bound G hG upper q R hq hR (k := 1) (ε := σ) le_rfl hσ
      (h := fun w => h (x.1, w, x.2.2)) (H := fun w => H (x.1, w, x.2.2)) (M := M)
      ((hh.continuousOn).comp (hslice_cont x).continuousOn (fun w hw => hslice x hx w hw))
      (fun w hw => hM _ (hslice x hx w hw))
      (fun w hw => by
        rw [hσ1]
        exact hH _ (hslice x hx w hw))
      (h0 x.1 hx.1 x.2.2 hx.2.2) x.2.1 hx.2.1
    rw [hσ1] at hb
    have he := exp_one_eighth_le
    calc ‖Complex.exp ((σ : ℂ) * x.2.1) * H x‖ ≤ 12 * Real.exp (1 / 8) * M / 1 := hb
      _ ≤ 36 * M := by rw [div_one]; nlinarith
  -- the operator maps the ball into itself and halves distances
  have hmaps : ∀ v : AdditiveLateralPoint S → ℂ, AnalyticOnNhd ℂ v U → (∀ x ∈ U, ‖v x‖ ≤ r) →
      AnalyticOnNhd ℂ (T v) U ∧ ∀ x ∈ U, ‖T v x‖ ≤ r := by
    intro v hv hvb
    obtain ⟨hPa, hPd, hP0⟩ := hPrim (fv v) (hfv_an v hv hvb)
    refine ⟨fun x hx => (hexp_an (σ : ℂ) x hx).mul (hPa x hx), fun x hx => ?_⟩
    have := hkernel (N v) (Prim (fv v)) (A * r + 256 * B) (hN_an v hv hvb) (hN_bound v hvb)
      (fun y hy => hPd y hy) hP0 x hx
    exact this.trans (by linarith)
  have hcontr : ∀ v₁ v₂ : AdditiveLateralPoint S → ℂ, AnalyticOnNhd ℂ v₁ U →
      (∀ x ∈ U, ‖v₁ x‖ ≤ r) → AnalyticOnNhd ℂ v₂ U → (∀ x ∈ U, ‖v₂ x‖ ≤ r) → ∀ δ : ℝ,
      (∀ x ∈ U, ‖v₁ x - v₂ x‖ ≤ δ) → ∀ x ∈ U, ‖T v₁ x - T v₂ x‖ ≤ δ / 2 := by
    intro v₁ v₂ hv₁ hb₁ hv₂ hb₂ δ hδ x hx
    obtain ⟨hPa₁, hPd₁, hP0₁⟩ := hPrim (fv v₁) (hfv_an v₁ hv₁ hb₁)
    obtain ⟨hPa₂, hPd₂, hP0₂⟩ := hPrim (fv v₂) (hfv_an v₂ hv₂ hb₂)
    have hδnn : 0 ≤ δ := (norm_nonneg _).trans (hδ x hx)
    have hk := hkernel (fun y => N v₁ y - N v₂ y) (fun y => Prim (fv v₁) y - Prim (fv v₂) y)
      ((A + 256 * L) * δ) (fun y hy => (hN_an v₁ hv₁ hb₁ y hy).sub (hN_an v₂ hv₂ hb₂ y hy))
      (hN_lip v₁ v₂ hb₁ hb₂ δ hδ)
      (fun y hy => by
        have := (hPd₁ y hy).sub (hPd₂ y hy)
        convert this using 1
        simp only [fv]; ring)
      (fun z hz a ha => by simp only [hP0₁ z hz a ha, hP0₂ z hz a ha, sub_self]) x hx
    have heq : T v₁ x - T v₂ x =
        Complex.exp ((σ : ℂ) * x.2.1) * (Prim (fv v₁) x - Prim (fv v₂) x) := by
      simp only [T]; ring
    rw [heq]
    refine hk.trans ?_
    nlinarith
  obtain ⟨v, hv, hvb, hfix⟩ :=
    exists_bounded_analytic_fixedPoint (P := AdditiveLateralPoint S) hUopen hr.le T hmaps hcontr
  refine ⟨v, hv, hvb, fun x hx => ?_, fun z a hz ha => ?_⟩
  · obtain ⟨_, hPd, _⟩ := hPrim (fv v) (hfv_an v hv hvb)
    have hev : (fun w => T v (x.1, w, x.2.2)) =ᶠ[nhds x.2.1] fun w => v (x.1, w, x.2.2) := by
      have hopen : IsOpen ((fun w : ℂ => ((x.1, w, x.2.2) : AdditiveLateralPoint S)) ⁻¹' U) :=
        hUopen.preimage (hslice_cont x)
      filter_upwards [hopen.mem_nhds (show x.2.1 ∈ _ from hx)] with w hw
      exact hfix _ hw
    have hexpd : HasDerivAt (fun w : ℂ => Complex.exp ((σ : ℂ) * w))
        ((σ : ℂ) * Complex.exp ((σ : ℂ) * x.2.1)) x.2.1 := by
      have := ((hasDerivAt_id x.2.1).const_mul (σ : ℂ)).cexp
      simpa [mul_comm] using this
    have hT := hexpd.mul (hPd x hx)
    have hTd : HasDerivAt (fun w => T v (x.1, w, x.2.2))
        ((σ : ℂ) * Complex.exp ((σ : ℂ) * x.2.1) * Prim (fv v) x +
          Complex.exp ((σ : ℂ) * x.2.1) * fv v x) x.2.1 := hT
    have hval : (σ : ℂ) * Complex.exp ((σ : ℂ) * x.2.1) * Prim (fv v) x +
        Complex.exp ((σ : ℂ) * x.2.1) * fv v x = additiveAEquation G S upper q R x (v x) := by
      have hTx : T v x = v x := hfix x hx
      have hexp : Complex.exp ((σ : ℂ) * x.2.1) * Complex.exp (-(σ : ℂ) * x.2.1) = 1 := by
        rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
      simp only [T] at hTx
      simp only [fv, N, additiveAEquation]
      calc (σ : ℂ) * Complex.exp ((σ : ℂ) * x.2.1) * Prim (fv v) x +
            Complex.exp ((σ : ℂ) * x.2.1) *
              (Complex.exp (-(σ : ℂ) * x.2.1) * ((σ : ℂ) * Zc x * v x +
                additiveAFieldValue G S upper q R x (v x) / x.2.1))
          = (σ : ℂ) * (Complex.exp ((σ : ℂ) * x.2.1) * Prim (fv v) x) +
            (Complex.exp ((σ : ℂ) * x.2.1) * Complex.exp (-(σ : ℂ) * x.2.1)) *
              ((σ : ℂ) * Zc x * v x +
                additiveAFieldValue G S upper q R x (v x) / x.2.1) := by ring
        _ = _ := by rw [hTx, hexp]; simp only [Zc, hσdef]; ring
    rw [← hval]
    exact hTd.congr_of_eventuallyEq hev.symm
  · obtain ⟨_, _, hP0⟩ := hPrim (fv v) (hfv_an v hv hvb)
    have hmem : ((z, ((σ * (G.factor * R) : ℝ) : ℂ), a) : AdditiveLateralPoint S) ∈ U :=
      ⟨hz, standard_vertex_mem_domain G upper q R σ hσ, ha⟩
    rw [← hfix _ hmem]
    simp only [T]
    rw [hP0 z hz a ha, mul_zero]

/-- The fixed fraction of the profile room below which the lateral graph exists. -/
def lateralGraphFraction (D : AdditiveARoomData) : ℝ :=
  1 / (2 ^ 23 * lateralProfileGrowth D.slow * (1 + |D.boundRatio|))

/-- The actual lateral graph exists once the profile amplitudes are below a
fixed fraction of the field's profile room; the fraction depends only on the
room data. The state room is one eighth of the field's state room.
Source: `06-additive.tex:206–234,351–356`. -/
theorem exists_lateral_graph : ∃ c : AdditiveARoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ (S : AdditiveASpec) (G : AdditiveLateralGeometry) (profileRadius parameterRadius : ℝ),
      StandardGeometry G → 0 < profileRadius →
      profileRadius ≤ c (additiveARoomData S) * min 1 S.profileRadius →
      0 < parameterRadius → parameterRadius < S.parameterRadius →
      Nonempty (LateralGraph S G profileRadius parameterRadius (S.stateRadius / 8)) := by
  refine ⟨lateralGraphFraction, fun D => ?_, ?_⟩
  · have := one_le_lateralProfileGrowth D.slow
    unfold lateralGraphFraction
    positivity
  intro S G ρ η hG hρ hρc hη hηS
  set g := lateralProfileGrowth S.slow with hgdef
  have hg : 1 ≤ g := one_le_lateralProfileGrowth S.slow
  have hρS := S.profileRadius_positive
  have hrS := S.stateRadius_positive
  have hbound := S.field.bound_positive
  set b : ℝ := S.field.bound / S.stateRadius with hbdef
  have hbpos : 0 < b := div_pos hbound hrS
  set κ : ℝ := 1 / (2 ^ 23 * (1 + |b|)) with hκdef
  have hκpos : 0 < κ := by positivity
  have hκsmall : κ ≤ 1 / 2 ^ 23 := by
    rw [hκdef]
    apply one_div_le_one_div_of_le (by positivity)
    have : 0 ≤ |b| := abs_nonneg b
    nlinarith
  have hbκ : b * κ ≤ 1 / 2 ^ 23 := by
    rw [hκdef, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : b ≤ |b| := le_abs_self b
    nlinarith
  have hc : lateralGraphFraction (additiveARoomData S) * g = κ := by
    unfold lateralGraphFraction additiveARoomData
    simp only [hκdef, hbdef, hgdef]
    have hg0 : lateralProfileGrowth S.slow ≠ 0 := by linarith
    field_simp
  have hmin1 : min 1 S.profileRadius ≤ 1 := min_le_left _ _
  have hmin2 : min 1 S.profileRadius ≤ S.profileRadius := min_le_right _ _
  have hcnn : 0 ≤ lateralGraphFraction (additiveARoomData S) := by
    unfold lateralGraphFraction; positivity
  have hu1 : ρ * g ≤ κ := by
    calc ρ * g ≤ lateralGraphFraction (additiveARoomData S) * min 1 S.profileRadius * g := by
          gcongr
      _ ≤ lateralGraphFraction (additiveARoomData S) * 1 * g := by gcongr
      _ = κ := by rw [mul_one, hc]
  have hu2 : ρ * g ≤ κ * S.profileRadius := by
    calc ρ * g ≤ lateralGraphFraction (additiveARoomData S) * min 1 S.profileRadius * g := by
          gcongr
      _ ≤ lateralGraphFraction (additiveARoomData S) * S.profileRadius * g := by gcongr
      _ = κ * S.profileRadius := by rw [← hc]; ring
  have hu0 : 0 < ρ * g := by positivity
  have hu14 : ρ * g < 1 / 4 := by
    have : (1 : ℝ) / 2 ^ 23 < 1 / 4 := by norm_num
    linarith
  have h2u : 2 * (ρ * g) < S.profileRadius := by
    have : κ * S.profileRadius ≤ S.profileRadius / 2 ^ 23 := by
      calc κ * S.profileRadius ≤ 1 / 2 ^ 23 * S.profileRadius := by gcongr
        _ = S.profileRadius / 2 ^ 23 := by ring
    have : S.profileRadius / 2 ^ 23 < S.profileRadius / 2 := by
      apply div_lt_div_of_pos_left hρS (by norm_num) (by norm_num)
    linarith
  -- the profiles are of the size of the amplitudes
  have hroomS : LateralProfileRoom S G ρ η := by
    apply lateral_profile_room S G hG ρ η hρ
    have : ρ * g < S.profileRadius := by linarith
    exact lt_min this hu14
  have hfield : LateralFieldRoom S G ρ η := lateral_field_room S G ρ η hηS hroomS
  let S' : AdditiveASpec :=
    { S with
      profileRadius := 2 * (ρ * g)
      profileRadius_positive := by positivity
      larger_room := fun X v η' hX hv hη' => S.larger_room X v η' (hX.trans h2u) hv hη' }
  have hroom' : LateralProfileRoom S' G ρ η := by
    apply lateral_profile_room S' G hG ρ η hρ
    show ρ * g < min (2 * (ρ * g)) (1 / 4)
    exact lt_min (by linarith) hu14
  have hprof : ∀ upper q R x, G.threshold < q → 4 * q < R →
      x ∈ additiveAParameterDomain G S ρ η upper q R →
      ‖lateralSlowProfiles G S.slow upper q R x‖ ≤ 2 * (ρ * g) := by
    intro upper q R x hq hR hx
    have := hroom' upper q R x hq hR hx
    exact (this.trans_le (min_le_left _ _)).le
  -- the graph on each polygon
  set r : ℝ := S.stateRadius / 8 / 16 with hrdef
  have hr : 0 < r := by positivity
  have hrS' : r < S.stateRadius := by rw [hrdef]; linarith
  have hr2 : r ≤ S.stateRadius / 2 := by rw [hrdef]; linarith
  have hslice : ∀ upper q R, G.threshold < q → 4 * q < R →
      ∃ v : AdditiveLateralPoint S → ℂ,
        AnalyticOnNhd ℂ v (additiveAParameterDomain G S ρ η upper q R) ∧
        (∀ x ∈ additiveAParameterDomain G S ρ η upper q R, ‖v x‖ ≤ r) ∧
        (∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
          HasDerivAt (fun w => v (x.1, w, x.2.2))
            (additiveAEquation G S upper q R x (v x)) x.2.1) ∧
        ∀ z a, z ∈ G.innerRoom upper q R →
          a ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρ η R →
          v (z, ((S.sign * (G.factor * R) : ℝ) : ℂ), a) = 0 := by
    intro upper q R hq hR
    set B : ℝ := S.field.bound * (2 * (ρ * g)) / S.profileRadius with hBdef
    set L : ℝ := 2 * S.field.bound * (2 * (ρ * g)) / (S.profileRadius * S.stateRadius)
      with hLdef
    have hXle : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
        ‖(fun i : Fin S.slow.count =>
          lateralSlowProfiles G S.slow upper q R x (Fin.castAdd 1 i))‖ ≤ 2 * (ρ * g) := by
      intro x hx
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
      exact (norm_le_pi_norm _ _).trans (hprof upper q R x hq hR hx)
    have hηle : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
        ‖(fun i : Fin S.ordinaryDimension => x.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
          complexify S.parameterCenter‖ < S.parameterRadius := fun x hx =>
      hx.2.2.2.trans hηS
    have hest : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R, ∀ v v' : ℂ, ‖v‖ ≤ r →
        ‖v'‖ ≤ r → _ := fun x hx v v' hv hv' =>
      field_profile_estimates S _ v v' _ ((hXle x hx).trans_lt h2u)
        (hv.trans hr2) (hv'.trans hr2) (hηle x hx)
    refine lateral_graph_of_estimates S G hG ρ η upper q R hq hR
      hfield (A := 2 * (ρ * g)) (B := B) (L := L) hr hrS'
      (fun x hx => (norm_le_pi_norm _ _).trans (hprof upper q R x hq hR hx))
      (fun x hx v hv => by
        refine ((hest x hx v v hv hv).1).trans ?_
        rw [hBdef]
        gcongr
        exact hXle x hx)
      (fun x hx v v' hv hv' => by
        refine ((hest x hx v v' hv hv').2).trans ?_
        rw [hLdef]
        gcongr
        exact hXle x hx)
      (by positivity) ?_ ?_
    · -- contraction constant
      have hL : L = 4 * b * (ρ * g / S.profileRadius) := by
        rw [hLdef, hbdef]; field_simp; ring
      have h1 : ρ * g / S.profileRadius ≤ κ := by
        rw [div_le_iff₀ hρS]; exact hu2
      have hL' : L ≤ 4 / 2 ^ 23 := by
        rw [hL]
        calc 4 * b * (ρ * g / S.profileRadius) ≤ 4 * b * κ := by gcongr
          _ = 4 * (b * κ) := by ring
          _ ≤ 4 * (1 / 2 ^ 23) := by gcongr
          _ = 4 / 2 ^ 23 := by ring
      have hA' : 2 * (ρ * g) ≤ 2 / 2 ^ 23 := by linarith
      have : (36 : ℝ) * (2 / 2 ^ 23 + 256 * (4 / 2 ^ 23)) ≤ 1 / 2 := by norm_num
      nlinarith
    · -- the ball is mapped into itself
      have hB : B = 2 * (b * S.stateRadius) * (ρ * g / S.profileRadius) := by
        rw [hBdef, hbdef]; field_simp
      have h1 : ρ * g / S.profileRadius ≤ κ := by
        rw [div_le_iff₀ hρS]; exact hu2
      have hB' : B ≤ 2 * S.stateRadius / 2 ^ 23 := by
        rw [hB]
        calc 2 * (b * S.stateRadius) * (ρ * g / S.profileRadius)
            ≤ 2 * (b * S.stateRadius) * κ := by gcongr
          _ = 2 * S.stateRadius * (b * κ) := by ring
          _ ≤ 2 * S.stateRadius * (1 / 2 ^ 23) := by gcongr
          _ = 2 * S.stateRadius / 2 ^ 23 := by ring
      have hA' : 2 * (ρ * g) ≤ 2 / 2 ^ 23 := by linarith
      have hAr : 2 * (ρ * g) * r ≤ 2 / 2 ^ 23 * r := by gcongr
      rw [hrdef] at hAr ⊢
      nlinarith
  -- choose the graph on every polygon
  classical
  let graph : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ := fun upper q R =>
    if h : G.threshold < q ∧ 4 * q < R then Classical.choose (hslice upper q R h.1 h.2) else 0
  have hgraph : ∀ upper q R (hq : G.threshold < q) (hR : 4 * q < R),
      graph upper q R = Classical.choose (hslice upper q R hq hR) := by
    intro upper q R hq hR
    simp only [graph, dif_pos (And.intro hq hR)]
  refine ⟨⟨graph, ?_, ?_, ?_, ?_⟩⟩
  · intro upper q R hq hR
    rw [hgraph upper q R hq hR]
    exact (Classical.choose_spec (hslice upper q R hq hR)).1
  · intro upper q R x hq hR hx
    rw [hgraph upper q R hq hR]
    exact (Classical.choose_spec (hslice upper q R hq hR)).2.1 x hx
  · intro upper q R x hq hR hx
    rw [hgraph upper q R hq hR]
    exact (Classical.choose_spec (hslice upper q R hq hR)).2.2.1 x hx
  · intro upper q R z a hq hR hz ha
    rw [hgraph upper q R hq hR]
    have h := (Classical.choose_spec (hslice upper q R hq hR)).2.2.2 z a hz ha
    have hv : ((if S.sign = -1 then -(G.factor * R : ℝ) else G.factor * R : ℝ) : ℂ) =
        ((S.sign * (G.factor * R) : ℝ) : ℂ) := by
      rcases S.sign_choice with hs | hs
      · rw [if_pos hs, hs]; push_cast; ring
      · rw [if_neg (by rw [hs]; norm_num), hs]; push_cast; ring
    rw [hv]
    exact h

end Hilbert16.AdditiveA
