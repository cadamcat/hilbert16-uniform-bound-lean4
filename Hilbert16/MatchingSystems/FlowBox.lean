import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Algebra.Order.ToIntervalMod
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Flows.AnalyticImplicit
import Hilbert16.Flows.Basic
import Hilbert16.MatchingSystems.Hyperbolicity
import Hilbert16.MatchingSystems.LinkVariation
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.Multiplier
import Hilbert16.Rotation.ParameterFlow
import Hilbert16.Rotation.PolynomialVariation
import Hilbert16.Rotation.StateVariation
/-!
# Local analytic equations of a simple periodic trajectory

A flow box at a point of a nonconstant periodic trajectory is an analytic local
diffeomorphism. Its inverse supplies a transverse coordinate whose zero set is the trajectory
near that point, because a simple closed trajectory meets a small ball only in one short arc.
-/

noncomputable section

namespace Hilbert16.MatchingSystems

open Hilbert16.Blueprint Hilbert16.Rotation Set Filter
open scoped Topology

/-- Differentiating an analytic flow in its initial point: the variation keeps the
divergence multiplier of its oriented area against the tangent. -/
theorem flow_variation_determinant {V : PolynomialVectorField} {z : ℝ → Plane}
    (hz : IsSolution V z) {L : ℝ} {U : Set (ℝ × Plane)} {Ψ : (ℝ × Plane) × ℝ → Plane}
    (hU : IsOpen U) (hbase : ((0 : ℝ), z 0) ∈ U) (hΨ : AnalyticOnNhd ℝ Ψ (U ×ˢ Icc (0 : ℝ) L))
    (hinit : ∀ x, ((0 : ℝ), x) ∈ U → Ψ (((0 : ℝ), x), 0) = x)
    (hode : ∀ x, ((0 : ℝ), x) ∈ U → ∀ t ∈ Icc (0 : ℝ) L,
      HasDerivAt (fun s => Ψ (((0 : ℝ), x), s)) (V.toFun (Ψ (((0 : ℝ), x), t))) t)
    (hΨbase : ∀ t ∈ Icc (0 : ℝ) L, Ψ (((0 : ℝ), z 0), t) = z t)
    {T : ℝ} (hT : 0 < T) (hTL : T ≤ L) (l : Plane) :
    determinant (V.toFun (z T)) (fderiv ℝ Ψ (((0 : ℝ), z 0), T) (((0 : ℝ), l), (0 : ℝ))) =
      Real.exp (∫ t in (0 : ℝ)..T, divergence V (z t)) * determinant (V.toFun (z 0)) l := by
  let H : ℝ × ℝ → Plane := fun q => Ψ (((0 : ℝ), z 0 + q.1 • l), q.2)
  have hHan : ∀ t ∈ Icc (0 : ℝ) L, AnalyticAt ℝ H (0, t) := by
    intro t ht
    have hin : AnalyticAt ℝ (fun q : ℝ × ℝ => (((0 : ℝ), z 0 + q.1 • l), q.2)) (0, t) :=
      (analyticAt_const.prod (analyticAt_const.add (analyticAt_fst.smul analyticAt_const))).prod
        analyticAt_snd
    exact AnalyticAt.comp_of_eq (hΨ (((0 : ℝ), z 0), t) ⟨hbase, ht⟩) hin (by simp)
  have hUev : ∀ᶠ r in 𝓝 (0 : ℝ), ((0 : ℝ), z 0 + r • l) ∈ U := by
    have hc : Continuous fun r : ℝ => ((0 : ℝ), z 0 + r • l) :=
      continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
    exact hc.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hbase))
  have hvar : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (fun s => fderiv ℝ H (0, s) (1, 0))
      (fderiv ℝ V.toFun (z t) (fderiv ℝ H (0, t) (1, 0))) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) L := ⟨ht.1, ht.2.trans hTL⟩
    have ho : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun u => H (r, u)) (V.toFun (H (r, t))) t := by
      filter_upwards [hUev] with r hr
      exact hode _ hr t ht'
    have hst := hasDerivAt_state_variation (hHan t ht') ho
    have hH0 : H (0, t) = z t := by simp [H, hΨbase t ht']
    rwa [hH0] at hst
  have hmult := determinant_variational_multiplier hz hT hvar
  have hu0 : fderiv ℝ H (0, 0) (1, 0) = l := by
    have hd : HasDerivAt (fun r => H (r, 0)) (fderiv ℝ H (0, 0) (1, 0)) 0 :=
      (hHan 0 ⟨le_rfl, hT.le.trans hTL⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt
        (f := fun r : ℝ => (r, (0 : ℝ))) 0
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0 : ℝ)))
    have heq : (fun r => H (r, 0)) =ᶠ[𝓝 0] fun r => z 0 + r • l := by
      filter_upwards [hUev] with r hr
      exact hinit _ hr
    have hl : HasDerivAt (fun r : ℝ => z 0 + r • l) l 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const l).const_add (z 0)
    exact hd.unique (hl.congr_of_eventuallyEq heq)
  have huT : fderiv ℝ H (0, T) (1, 0) = fderiv ℝ Ψ (((0 : ℝ), z 0), T) (((0 : ℝ), l), (0 : ℝ)) := by
    let k : ℝ × ℝ → (ℝ × Plane) × ℝ := fun q => (((0 : ℝ), z 0 + q.1 • l), q.2)
    let k' : ℝ × ℝ →L[ℝ] (ℝ × Plane) × ℝ :=
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight l)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hk : HasFDerivAt k k' (0, T) :=
      ((hasFDerivAt_const _ _).prodMk
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight l).hasFDerivAt.const_add (z 0))).prodMk
        hasFDerivAt_snd
    have hkpt : k (0, T) = (((0 : ℝ), z 0), T) := by simp [k]
    have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (((0 : ℝ), z 0), T)) (k (0, T)) := by
      rw [hkpt]; exact (hΨ _ ⟨hbase, ⟨hT.le, hTL⟩⟩).differentiableAt.hasFDerivAt
    have hH : HasFDerivAt H ((fderiv ℝ Ψ (((0 : ℝ), z 0), T)).comp k') (0, T) :=
      hΨd.comp (0, T) hk
    rw [hH.fderiv]
    simp [k']
  rw [huT, hu0] at hmult
  exact hmult

/-- A simple periodic trajectory meets a small ball around one of its points only in a short
arc through that point. -/
theorem local_arc {z : ℝ → Plane} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic z T)
    (hsimple : InjOn z (Ico 0 T)) (hcont : Continuous z) (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ t, dist (z t) (z t₀) < ε → ∃ s ∈ Ioo (t₀ - δ) (t₀ + δ), z s = z t := by
  set K := z '' Icc (t₀ + δ / 2) (t₀ + T - δ / 2) with hK
  have hKc : IsCompact K := isCompact_Icc.image hcont
  have hnot : z t₀ ∉ K := by
    rintro ⟨s, hs, hzs⟩
    have hret : z (t₀ + (s - t₀)) = z t₀ := by rw [add_sub_cancel]; exact hzs
    obtain ⟨n, hn, hseq⟩ := periodic_return_multiple hT hper hsimple
      (by linarith [hs.1] : 0 < s - t₀) hret
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [hs.2]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hKc.isClosed.isOpen_compl (z t₀) hnot
  refine ⟨ε, hε, fun t ht => ?_⟩
  set s := toIcoMod hT (t₀ - δ / 2) t with hs
  have hsmem := toIcoMod_mem_Ico hT (t₀ - δ / 2) t
  have hzs : z s = z t := by
    have h := self_sub_toIcoMod hT (t₀ - δ / 2) t
    have : s = t - toIcoDiv hT (t₀ - δ / 2) t • T := by rw [← h]; ring
    rw [this, zsmul_eq_mul]
    exact hper.sub_int_mul_eq _
  refine ⟨s, ⟨by linarith [hsmem.1], ?_⟩, hzs⟩
  by_contra hge'
  have hge := not_lt.mp hge'
  have hsK : z s ∈ K := ⟨s, ⟨by linarith, by linarith [hsmem.2]⟩, rfl⟩
  have hmem : z s ∈ Metric.ball (z t₀) ε := by rw [hzs]; exact ht
  exact hball hmem hsK

/-- A nonconstant simple periodic trajectory is, near each of its points, the zero set of an
analytic function. -/
theorem periodic_curve_local_equation {V : PolynomialVectorField} {z : ℝ → Plane} {T : ℝ}
    (hz : IsSolution V z) (hT : 0 < T) (hper : Function.Periodic z T)
    (hsimple : InjOn z (Ico 0 T)) (hnc : ∃ s t, z s ≠ z t) (t₀ : ℝ) :
    ∃ W : Set Plane, IsOpen W ∧ z t₀ ∈ W ∧ ∃ h : Plane → ℝ, AnalyticOnNhd ℝ h W ∧
      ∀ w ∈ W, h w = 0 ↔ w ∈ range z := by
  -- the analytic flow from the point one time unit earlier
  have hz' := IsSolution.shift hz (t₀ - 1)
  obtain ⟨U, Ψ, hU, hbase, hΨ, hinit, hode, hΨbase⟩ :=
    exists_analytic_rotation_flow V hz' (L := 2) (by norm_num)
  simp only [add_zero] at hbase hΨbase
  have hode0 : ∀ x, ((0 : ℝ), x) ∈ U → ∀ t ∈ Icc (0 : ℝ) 2,
      HasDerivAt (fun s => Ψ (((0 : ℝ), x), s)) (V.toFun (Ψ (((0 : ℝ), x), t))) t := by
    intro x hx t ht
    simpa [rotate_zero_toFun] using hode 0 x hx t ht
  set p₀ := z (t₀ - 1) with hp₀
  have hV0 : V.toFun p₀ ≠ 0 := solution_field_ne_zero hz hnc _
  set n := quarterTurn (V.toFun p₀) with hn
  have hdet0 : determinant (V.toFun p₀) n ≠ 0 :=
    (determinant_quarterTurn_pos (by intro h; apply hV0; rw [h]; rfl)).ne'
  -- the flow box
  let B : ℝ × ℝ → Plane := fun q => Ψ (((0 : ℝ), p₀ + q.2 • n), q.1)
  have hBpt : B (1, 0) = z t₀ := by
    simp only [B, zero_smul, add_zero]
    rw [hΨbase 1 ⟨by norm_num, by norm_num⟩]
    congr 1; ring
  have hΨat : AnalyticAt ℝ Ψ (((0 : ℝ), p₀), 1) := hΨ _ ⟨hbase, ⟨by norm_num, by norm_num⟩⟩
  have hBan : AnalyticAt ℝ B (1, 0) := by
    have hin : AnalyticAt ℝ (fun q : ℝ × ℝ => (((0 : ℝ), p₀ + q.2 • n), q.1)) (1, 0) :=
      (analyticAt_const.prod (analyticAt_const.add (analyticAt_snd.smul analyticAt_const))).prod
        analyticAt_fst
    exact AnalyticAt.comp_of_eq hΨat hin (by simp)
  set DΨ := fderiv ℝ Ψ (((0 : ℝ), p₀), 1) with hDΨ
  set DB := fderiv ℝ B (1, 0) with hDB
  have hDBapply : ∀ q : ℝ × ℝ, DB q = DΨ (((0 : ℝ), q.2 • n), q.1) := by
    let k' : ℝ × ℝ →L[ℝ] (ℝ × Plane) × ℝ :=
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight n)).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hk : HasFDerivAt (fun q : ℝ × ℝ => (((0 : ℝ), p₀ + q.2 • n), q.1)) k' (1, 0) :=
      ((hasFDerivAt_const _ _).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight n).hasFDerivAt.const_add p₀)).prodMk
        hasFDerivAt_fst
    have hΨd : HasFDerivAt Ψ DΨ ((fun q : ℝ × ℝ => (((0 : ℝ), p₀ + q.2 • n), q.1)) (1, 0)) := by
      simp only [zero_smul, add_zero]; exact hΨat.differentiableAt.hasFDerivAt
    have hBd : HasFDerivAt B (DΨ.comp k') (1, 0) := hΨd.comp (1, 0) hk
    intro q
    rw [hDB, hBd.fderiv]
    rfl
  have htangent : DΨ (((0 : ℝ), (0 : Plane)), (1 : ℝ)) = V.toFun (z t₀) := by
    have h1 : HasDerivAt (fun s => Ψ (((0 : ℝ), p₀), s))
        (DΨ (((0 : ℝ), (0 : Plane)), (1 : ℝ))) 1 :=
      hΨat.differentiableAt.hasFDerivAt.comp_hasDerivAt 1
        ((hasDerivAt_const 1 (((0 : ℝ), p₀))).prodMk (hasDerivAt_id 1))
    have h2 := hode0 p₀ hbase 1 ⟨by norm_num, by norm_num⟩
    rw [h1.unique h2, hΨbase 1 ⟨by norm_num, by norm_num⟩]
    congr 2; ring
  set u₁ := DΨ (((0 : ℝ), n), (0 : ℝ)) with hu₁
  have hdet1 : determinant (V.toFun (z t₀)) u₁ ≠ 0 := by
    have h := flow_variation_determinant hz' hU (by simpa using hbase) hΨ
      (fun x hx => hinit 0 x hx) hode0 (by simpa using hΨbase) (by norm_num : (0 : ℝ) < 1)
      (by norm_num) n
    simp only [add_zero, show t₀ - 1 + 1 = t₀ by ring] at h
    rw [hu₁, hDΨ, h]
    exact mul_ne_zero (Real.exp_pos _).ne' hdet0
  -- the flow box has invertible differential
  have hDBform : ∀ q : ℝ × ℝ, DB q = q.1 • V.toFun (z t₀) + q.2 • u₁ := by
    intro q
    rw [hDBapply, ← htangent, hu₁, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hinj : Function.Injective DB := by
    intro q q' hqq
    rw [hDBform, hDBform] at hqq
    have h1 := congrArg (determinant (V.toFun (z t₀))) hqq
    have h2 := congrArg (fun w => determinant w u₁) hqq
    simp only [determinant] at h1 h2 hdet1
    have e2 : q.2 = q'.2 := by
      apply mul_right_cancel₀ hdet1
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1
      linear_combination h1
    have e1 : q.1 = q'.1 := by
      apply mul_right_cancel₀ hdet1
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h2
      linear_combination h2
    exact Prod.ext e1 e2
  have hsurjB : Function.Surjective DB := by
    intro w
    refine ⟨(determinant w u₁ / determinant (V.toFun (z t₀)) u₁,
      determinant (V.toFun (z t₀)) w / determinant (V.toFun (z t₀)) u₁), ?_⟩
    rw [hDBform]
    set a := V.toFun (z t₀)
    simp only [determinant] at hdet1 ⊢
    refine Prod.ext ?_ ?_
    · change (w.1 * u₁.2 - w.2 * u₁.1) / (a.1 * u₁.2 - a.2 * u₁.1) * a.1 +
        (a.1 * w.2 - a.2 * w.1) / (a.1 * u₁.2 - a.2 * u₁.1) * u₁.1 = w.1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet1]
      ring
    · change (w.1 * u₁.2 - w.2 * u₁.1) / (a.1 * u₁.2 - a.2 * u₁.1) * a.2 +
        (a.1 * w.2 - a.2 * w.1) / (a.1 * u₁.2 - a.2 * u₁.1) * u₁.2 = w.2
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet1]
      ring
  -- the analytic inverse of the flow box
  have hBs : HasStrictFDerivAt B DB (1, 0) := hBan.hasStrictFDerivAt
  have hr : DB.range = ⊤ := (LinearMap.range_eq_top (f := (DB : ℝ × ℝ →ₗ[ℝ] Plane))).mpr hsurjB
  have hker : DB.ker.ClosedComplemented := DB.ker_closedComplemented_of_finiteDimensional_range
  let φ := hBs.implicitFunctionDataOfComplemented B DB hr hker
  have hsub : ∀ v : DB.ker, v = 0 := fun v => Subtype.ext (by
    have hv := v.2
    rw [LinearMap.mem_ker] at hv
    exact hinj (hv.trans (map_zero DB).symm))
  have hprodpt : φ.prodFun φ.pt = (z t₀, 0) := by
    rw [ImplicitFunctionData.prodFun_apply]
    exact Prod.ext hBpt (hsub _)
  have hprod : AnalyticAt ℝ φ.prodFun φ.pt := by
    change AnalyticAt ℝ (fun y => (B y, (Classical.choose hker) (y - (1, 0)))) (1, 0)
    exact hBan.prod (((Classical.choose hker).analyticAt _).comp
      (analyticAt_id.sub analyticAt_const))
  have hunc := Hilbert16.Flows.ImplicitFunctionData.analyticAt_implicitFunction_uncurry φ hprod
  let ι : Plane → ℝ × ℝ := fun w => φ.implicitFunction w 0
  have hιan : AnalyticAt ℝ ι (z t₀) := by
    have hin : AnalyticAt ℝ (fun w : Plane => (w, (0 : DB.ker))) (z t₀) :=
      analyticAt_id.prod analyticAt_const
    have h := AnalyticAt.comp_of_eq (g := Function.uncurry φ.implicitFunction) hunc hin
      hprodpt.symm
    exact h
  have htend : Tendsto (fun w : Plane => (w, (0 : DB.ker))) (𝓝 (z t₀))
      (𝓝 (φ.prodFun φ.pt)) := by
    rw [hprodpt]
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  have hleftinv : ∀ᶠ w in 𝓝 (z t₀), B (ι w) = w :=
    htend.eventually φ.leftFun_implicitFunction
  have hrightinv : ∀ᶠ q in 𝓝 ((1 : ℝ), (0 : ℝ)), ι (B q) = q := by
    filter_upwards [φ.implicitFunction_apply_image] with q hq
    have h0 : φ.rightFun q = 0 := hsub _
    rw [h0] at hq
    exact hq
  have hι0 : ι (z t₀) = (1, 0) := by rw [← hBpt]; exact hrightinv.self_of_nhds
  -- choice of the box and of the ball
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp hrightinv
  set δ := min δ₁ 1 with hδ
  have hδpos : 0 < δ := lt_min hδ₁ one_pos
  obtain ⟨ε, hε, harc⟩ := local_arc hT hper hsimple (Hilbert16.Flows.IsSolution.continuous hz)
    t₀ hδpos
  have hanev : ∀ᶠ w in 𝓝 (z t₀), AnalyticAt ℝ ι w := hιan.eventually_analyticAt
  obtain ⟨W₀, hW₀sub, hW₀open, hW₀mem⟩ := mem_nhds_iff.mp (hleftinv.and hanev)
  have hιcont : ContinuousOn ι W₀ := fun w hw => (hW₀sub hw).2.continuousAt.continuousWithinAt
  let W : Set Plane := (W₀ ∩ ι ⁻¹' Metric.ball ((1 : ℝ), (0 : ℝ)) δ) ∩ Metric.ball (z t₀) ε
  have hWopen : IsOpen W :=
    (hιcont.isOpen_inter_preimage hW₀open Metric.isOpen_ball).inter Metric.isOpen_ball
  have hWmem : z t₀ ∈ W :=
    ⟨⟨hW₀mem, by simp [hι0, hδpos]⟩, Metric.mem_ball_self hε⟩
  refine ⟨W, hWopen, hWmem, fun w => (ι w).2, ?_, ?_⟩
  · intro w hw
    exact (analyticAt_snd.comp (hW₀sub hw.1.1).2)
  · intro w hw
    obtain ⟨⟨hw₀, hwδ⟩, hwε⟩ := hw
    have hwB : B (ι w) = w := (hW₀sub hw₀).1
    have hdist := Metric.mem_ball.mp hwδ
    rw [Prod.dist_eq] at hdist
    have h1 : dist (ι w).1 1 < δ := lt_of_le_of_lt (le_max_left _ _) hdist
    constructor
    · intro hzero
      rw [Real.dist_eq] at h1
      have ht1 : (ι w).1 ∈ Icc (0 : ℝ) 2 := by
        constructor <;> linarith [abs_lt.mp h1, min_le_right δ₁ 1]
      refine ⟨t₀ - 1 + (ι w).1, ?_⟩
      have hpair : ι w = ((ι w).1, 0) := Prod.ext rfl hzero
      have hBt : B ((ι w).1, 0) = z (t₀ - 1 + (ι w).1) := by
        simp only [B, zero_smul, add_zero]
        exact hΨbase _ ht1
      have h2 : B ((ι w).1, 0) = w := by rw [← hpair]; exact hwB
      rw [← hBt, h2]
    · rintro ⟨t, rfl⟩
      obtain ⟨s, hs, hzs⟩ := harc t (Metric.mem_ball.mp hwε)
      have hq : ((s - t₀ + 1 : ℝ), (0 : ℝ)) ∈ Metric.ball ((1 : ℝ), (0 : ℝ)) δ₁ := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [sub_self, abs_zero]
        apply max_lt _ hδ₁
        rw [show s - t₀ + 1 - 1 = s - t₀ by ring, abs_lt]
        constructor <;> linarith [hs.1, hs.2, min_le_left δ₁ 1]
      have hBq : B ((s - t₀ + 1 : ℝ), (0 : ℝ)) = z t := by
        simp only [B, zero_smul, add_zero]
        rw [hΨbase _ ⟨by linarith [hs.1, min_le_right δ₁ 1],
          by linarith [hs.2, min_le_right δ₁ 1]⟩]
        rw [show t₀ - 1 + (s - t₀ + 1) = s by ring, hzs]
      have := hball₁ _ hq
      rw [hBq] at this
      show (ι (z t)).2 = 0
      rw [this]

end Hilbert16.MatchingSystems
