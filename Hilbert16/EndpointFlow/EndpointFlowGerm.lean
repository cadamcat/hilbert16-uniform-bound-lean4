import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Topology.Compactness.Compact
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.Flows.AnalyticImplicit
import Hilbert16.Flows.AnalyticReturn
import Hilbert16.Flows.Basic
import Hilbert16.Flows.ODEDependence
/-! # Physical endpoint flow germs -/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Hilbert16.EndpointFlow

open Hilbert16.Blueprint

def leftEndpointCLM : Space 4 →L[ℝ] Plane where
  toFun e := (e 0, e 1)
  map_add' e₁ e₂ := rfl
  map_smul' c e := rfl

def rightEndpointCLM : Space 4 →L[ℝ] Plane where
  toFun e := (e 2, e 3)
  map_add' e₁ e₂ := rfl
  map_smul' c e := rfl

@[simp] theorem leftEndpointCLM_apply (e : Space 4) :
    leftEndpointCLM e = leftEndpoint e := rfl

@[simp] theorem rightEndpointCLM_apply (e : Space 4) :
    rightEndpointCLM e = rightEndpoint e := rfl

theorem leftEndpoint_analyticAt (e : Space 4) :
    AnalyticAt ℝ leftEndpoint e :=
  leftEndpointCLM.analyticAt e

theorem rightEndpoint_analyticAt (e : Space 4) :
    AnalyticAt ℝ rightEndpoint e :=
  rightEndpointCLM.analyticAt e

def physicalClockCLM (horizontal : Bool) : Plane →L[ℝ] ℝ :=
  if horizontal then ContinuousLinearMap.fst ℝ ℝ ℝ
  else ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem physicalClockCLM_apply (horizontal : Bool) (z : Plane) :
    physicalClockCLM horizontal z = physicalClock horizontal z := by
  cases horizontal <;> rfl

theorem physicalClock_analyticAt (horizontal : Bool) (z : Plane) :
    AnalyticAt ℝ (physicalClock horizontal) z := by
  have heq : physicalClock horizontal = (physicalClockCLM horizontal).toFun := by
    ext w
    exact (physicalClockCLM_apply horizontal w).symm
  rw [heq]
  exact (physicalClockCLM horizontal).analyticAt z

/-- A real analytic scalar equation on `E × ℝ` with nonzero derivative in its second variable has a local
analytic root function in the first variable. -/
theorem exists_analytic_implicit_root_normed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E × ℝ → ℝ} {u : E × ℝ}
    (hf : AnalyticAt ℝ f u)
    (hinv : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible)
    (hzero : f u = 0) :
    ∃ τ : E → ℝ, AnalyticAt ℝ τ u.1 ∧ τ u.1 = u.2 ∧
      ∀ᶠ s in 𝓝 u.1, f (s, τ s) = 0 := by
  let df := hf.hasStrictFDerivAt
  let φ := df.implicitFunctionDataOfProdDomain hinv
  let τ := df.implicitFunctionOfProdDomain hinv
  have hprod : AnalyticAt ℝ φ.prodFun φ.pt := by
    change AnalyticAt ℝ (fun z : E × ℝ => (f z, z.1)) u
    exact hf.prod analyticAt_fst
  have huncurry :=
    Hilbert16.Flows.ImplicitFunctionData.analyticAt_implicitFunction_uncurry φ hprod
  have hproject : AnalyticAt ℝ
      (fun z : ℝ × E => (φ.implicitFunction.uncurry z).2) (f u, u.1) := by
    exact AnalyticAt.comp (g := fun z : E × ℝ => z.2)
      (f := φ.implicitFunction.uncurry) (x := (f u, u.1))
      (analyticAt_snd (𝕜 := ℝ) (p := φ.implicitFunction.uncurry (f u, u.1))) huncurry
  have hparam : AnalyticAt ℝ (fun s : E => (f u, s)) u.1 :=
    analyticAt_const.prod analyticAt_id
  have hτ' : AnalyticAt ℝ (fun s => (φ.implicitFunction (f u) s).2) u.1 := by
    change AnalyticAt ℝ
      ((fun z : ℝ × E => (φ.implicitFunction.uncurry z).2) ∘
        fun s : E => (f u, s)) u.1
    exact AnalyticAt.comp (g := fun z : ℝ × E => (φ.implicitFunction.uncurry z).2)
      (f := fun s : E => (f u, s)) (x := u.1) hproject hparam
  have hτ : AnalyticAt ℝ τ u.1 := by
    change AnalyticAt ℝ (fun s => (φ.implicitFunction (f u) s).2) u.1
    exact hτ'
  have hbase : φ.implicitFunction (f u) u.1 = u := by
    simpa [φ, df] using φ.implicitFunction_apply_image.self_of_nhds
  have hτbase : τ u.1 = u.2 := by
    change (φ.implicitFunction (f u) u.1).2 = u.2
    rw [hbase]
  have hroot : ∀ᶠ s in 𝓝 u.1, f (s, τ s) = f u := by
    simpa [τ] using df.eventually_apply_implicitFunctionOfProdDomain hinv
  refine ⟨τ, hτ, hτbase, ?_⟩
  filter_upwards [hroot] with s hs
  simpa [hzero] using hs

theorem inr_fderiv_isInvertible_of_hasDerivAt_normed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {u : E × ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f u)
    (hline : HasDerivAt (fun t => f (u.1, t)) c u.2)
    (hc : c ≠ 0) :
    ((fderiv ℝ f u) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
  let A : ℝ →L[ℝ] ℝ := (fderiv ℝ f u) ∘L ContinuousLinearMap.inr ℝ E ℝ
  have hcomp : HasFDerivAt (fun t : ℝ => f (u.1, t)) A u.2 := by
    have hmap : HasFDerivAt (fun t : ℝ => (u.1, t))
        (ContinuousLinearMap.inr ℝ E ℝ) u.2 :=
      hasFDerivAt_prodMk_right u.1 u.2
    have h := hf.hasFDerivAt.comp u.2 hmap
    simpa only [Function.comp_def, A] using h
  have hA : A 1 = c := by
    exact hcomp.hasDerivAt.unique hline
  change A.IsInvertible
  rw [← ContinuousLinearMap.toSpanSingleton_apply_map_one (R₁ := ℝ) A, hA]
  apply Hilbert16.Flows.ContinuousLinearMap.isInvertible_of_apply_one_ne_zero
  simp [hc]

/-- Analytic solution family along a finite reference solution of a polynomial vector field. -/
theorem exists_analytic_flow_along_solution
    (V : PolynomialVectorField) (curve : ℝ → Plane)
    (solution : IsSolution V curve) (start finish : ℝ) (ordered : start < finish) :
    ∃ (U : Set Plane) (η : ℝ) (flow : Plane × ℝ → Plane),
      IsOpen U ∧ curve start ∈ U ∧ 0 < η ∧
      AnalyticOnNhd ℝ flow (U ×ˢ Ioo (-η) (finish - start + η)) ∧
      (∀ y ∈ U, flow (y, 0) = y) ∧
      (∀ y ∈ U, ∀ t ∈ Ioo (-η) (finish - start + η),
        HasDerivAt (fun s => flow (y, s)) (V.toFun (flow (y, t))) t) ∧
      ∀ t ∈ Icc 0 (finish - start),
        flow (curve start, t) = curve (start + t) := by
  let L := finish - start
  have hL : 0 < L := sub_pos.mpr ordered
  let f : ℝ × ℝ × Plane → Plane := fun r => L • V.toFun r.2.2
  have hf : AnalyticOnNhd ℝ f Set.univ := by
    intro r _
    have hproj : AnalyticAt ℝ (fun z : ℝ × ℝ × Plane => z.2.2) r :=
      (analyticAt_snd (𝕜 := ℝ)).comp (analyticAt_snd (𝕜 := ℝ))
    have hV : AnalyticAt ℝ (fun z : ℝ × ℝ × Plane => V.toFun z.2.2) r :=
      AnalyticAt.comp_of_eq (Flows.PolynomialVectorField.analyticAt V r.2.2) hproj rfl
    have hsmul : AnalyticAt ℝ (fun z : ℝ × ℝ × Plane => L • V.toFun z.2.2) r :=
      (analyticAt_const (v := L)).smul hV
    exact hsmul
  let z : ℝ → Plane := fun t => curve (start + t * L)
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (f (0, t, z t)) t := by
    intro t _
    have hlin : HasDerivAt (fun u => start + u * L) L t := by
      have h1 : HasDerivAt (fun u => u * L) (1 * L) t :=
        hasDerivAt_id' t |>.mul_const L
      simp only [one_mul] at h1
      exact h1.const_add start
    have hc := solution (start + t * L)
    have hcomp := hc.scomp t hlin
    simpa only [Function.comp_def, f, z] using hcomp
  obtain ⟨U', η', Φ, hU', hU'0, hη', hΦa, hΦ0, hΦode, hΦz⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along isOpen_univ hf (0 : ℝ) z (fun _ _ => mem_univ _) hz
  let ι : Plane → ℝ × Plane := fun y => (0, y)
  have hιc : Continuous ι := continuous_const.prodMk continuous_id
  let U : Set Plane := ι ⁻¹' U'
  have hU : IsOpen U := hU'.preimage hιc
  have hU0 : curve start ∈ U := by
    change (0, curve start) ∈ U'
    have hz0 : z 0 = curve start := by simp [z]
    rw [← hz0]
    exact hU'0
  let η := η' * L
  have hη : 0 < η := mul_pos hη' hL
  let m : Plane × ℝ → (ℝ × Plane) × ℝ := fun p => ((0, p.1), p.2 / L)
  have hma : ∀ p : Plane × ℝ, AnalyticAt ℝ m p := by
    intro p
    let projT : Plane × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Plane ℝ
    have ht : AnalyticAt ℝ (fun q : Plane × ℝ => q.2 / L) p := by
      have heq : (fun q : Plane × ℝ => q.2 / L) = (L⁻¹ • projT).toFun := by
        ext q
        simp [projT, div_eq_inv_mul]
      rw [heq]
      exact (L⁻¹ • projT).analyticAt p
    exact (analyticAt_const.prod analyticAt_fst).prod ht
  let flow : Plane × ℝ → Plane := fun p => Φ (m p)
  have hflow_analytic : AnalyticOnNhd ℝ flow (U ×ˢ Ioo (-η) (L + η)) := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    have hs' : s / L ∈ Ioo (-η') (1 + η') := by
      constructor
      · rw [lt_div_iff₀ hL]
        have : -η' * L = -η := by ring
        linarith [hs.1]
      · rw [div_lt_iff₀ hL]
        have : (1 + η') * L = L + η := by ring
        linarith [hs.2]
    have hmem : m (y, s) ∈ U' ×ˢ Ioo (-η') (1 + η') := ⟨hy, hs'⟩
    exact (hΦa (m (y, s)) hmem).comp (hma (y, s))
  have hflow_0 : ∀ y ∈ U, flow (y, 0) = y := by
    intro y hy
    change Φ ((0, y), 0 / L) = y
    rw [zero_div]
    exact hΦ0 (0, y) hy
  have hflow_ode : ∀ y ∈ U, ∀ t ∈ Ioo (-η) (L + η),
      HasDerivAt (fun s => flow (y, s)) (V.toFun (flow (y, t))) t := by
    intro y hy t ht
    have ht' : t / L ∈ Ioo (-η') (1 + η') := by
      constructor
      · rw [lt_div_iff₀ hL]
        have : -η' * L = -η := by ring
        linarith [ht.1]
      · rw [div_lt_iff₀ hL]
        have : (1 + η') * L = L + η := by ring
        linarith [ht.2]
    have hode := (hΦode (0, y) hy (t / L) ht').2
    have hdiv : HasDerivAt (fun s : ℝ => s / L) L⁻¹ t := by
      have h := (hasDerivAt_id' t).mul_const L⁻¹
      simpa [div_eq_mul_inv] using h
    have hcomp := hode.scomp t hdiv
    have hsmul : L⁻¹ • f ((0, y).1, t / L, Φ ((0, y), t / L)) =
        V.toFun (flow (y, t)) := by
      dsimp [f, flow, m]
      rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    rw [hsmul] at hcomp
    exact hcomp
  have hflow_ref : ∀ t ∈ Icc 0 L, flow (curve start, t) = curve (start + t) := by
    intro t ht
    have ht' : t / L ∈ Icc 0 1 := by
      constructor
      · exact div_nonneg ht.1 hL.le
      · exact (div_le_iff₀ hL).mpr (by simpa using ht.2)
    change Φ ((0, curve start), t / L) = curve (start + t)
    have hz0 : z 0 = curve start := by simp [z]
    rw [← hz0]
    rw [hΦz (t / L) ht']
    simp only [z]
    congr 1
    rw [div_mul_cancel₀ t hL.ne']
  exact ⟨U, η, flow, hU, hU0, hη, hflow_analytic, hflow_0, hflow_ode, hflow_ref⟩

/-- An open tube around a compact reference solution stays in an open region. -/
theorem exists_tube_region_of_reference
    (curve : ℝ → Plane) (start finish : ℝ) (ordered : start < finish)
    (region : Set Plane) (region_open : IsOpen region)
    (reference : ∀ t ∈ Icc start finish, curve t ∈ region)
    (U : Set Plane) (hU : IsOpen U) (hU0 : curve start ∈ U)
    (η : ℝ) (hη : 0 < η)
    (flow0 : Plane × ℝ → Plane)
    (hflow_analytic : AnalyticOnNhd ℝ flow0 (U ×ˢ Ioo (-η) (finish - start + η)))
    (hflow_ref : ∀ t ∈ Icc 0 (finish - start), flow0 (curve start, t) = curve (start + t)) :
    ∃ (δ : ℝ) (V_plane : Set Plane),
      0 < δ ∧ δ < η ∧ IsOpen V_plane ∧ curve start ∈ V_plane ∧ V_plane ⊆ U ∧
      ∀ y ∈ V_plane, ∀ t ∈ Icc 0 (finish - start + δ), flow0 (y, t) ∈ region := by
  let L := finish - start
  have hL : 0 < L := sub_pos.mpr ordered
  have hLmem : (curve start, L) ∈ U ×ˢ Ioo (-η) (L + η) :=
    ⟨hU0, ⟨by linarith, by linarith⟩⟩
  have hcont : ContinuousAt flow0 (curve start, L) :=
    (hflow_analytic (curve start, L) hLmem).continuousAt
  have hcurve_cont : ContinuousAt (fun t => flow0 (curve start, t)) L :=
    hcont.comp (continuousAt_const.prodMk continuousAt_id)
  have href_end : curve finish ∈ region :=
    reference finish ⟨ordered.le, le_rfl⟩
  have hflow_end : flow0 (curve start, L) = curve finish := by
    have := hflow_ref L ⟨hL.le, le_rfl⟩
    have heq : start + L = finish := by ring
    rw [heq] at this
    exact this
  have hreg_nhds : (fun t => flow0 (curve start, t)) ⁻¹' region ∈ 𝓝 L := by
    apply hcurve_cont.preimage_mem_nhds
    rw [hflow_end]
    exact region_open.mem_nhds href_end
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.mp hreg_nhds
  let δ := min (ε₁ / 2) (η / 2)
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδη : δ < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hK_region : ∀ t ∈ Icc 0 (L + δ), flow0 (curve start, t) ∈ region := by
    intro t ht
    cases le_total t L with
    | inl hle =>
      rw [hflow_ref t ⟨ht.1, hle⟩]
      have h1 : start ≤ start + t := by linarith [ht.1]
      have h2 : start + t ≤ finish := by linarith [hle]
      exact reference (start + t) ⟨h1, h2⟩
    | inr hge =>
      apply hball₁
      rw [Metric.mem_ball, Real.dist_eq]
      have hpos : 0 ≤ t - L := sub_nonneg.mpr hge
      rw [abs_of_nonneg hpos]
      have htle : t - L ≤ δ := by linarith [ht.2]
      have hδlt : δ < ε₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      linarith
  let K := Icc 0 (L + δ)
  have hKcomp : IsCompact K := isCompact_Icc
  have hsingle : IsCompact ({curve start} : Set Plane) := isCompact_singleton
  have hU_Ioo_open : IsOpen (U ×ˢ Ioo (-η) (L + η)) := hU.prod isOpen_Ioo
  have hflow0_cont : ContinuousOn flow0 (U ×ˢ Ioo (-η) (L + η)) :=
    fun p hp => (hflow_analytic p hp).continuousAt.continuousWithinAt
  let W : Set (Plane × ℝ) := (U ×ˢ Ioo (-η) (L + η)) ∩ (flow0 ⁻¹' region)
  have hW_open : IsOpen W :=
    hflow0_cont.isOpen_inter_preimage hU_Ioo_open region_open
  have hKW : {curve start} ×ˢ K ⊆ W := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    simp only [mem_singleton_iff] at hy
    subst hy
    refine ⟨⟨hU0, ?_⟩, hK_region t ht⟩
    constructor
    · linarith [ht.1]
    · linarith [ht.2, hδη]
  obtain ⟨V_plane, V_time, hV_plane_o, -, hV_plane_sub, hK_sub, hprod_sub⟩ :=
    generalized_tube_lemma hsingle hKcomp hW_open hKW
  have hstart_in : curve start ∈ V_plane :=
    hV_plane_sub (mem_singleton (curve start))
  let V' := V_plane ∩ U
  have hV'o : IsOpen V' := hV_plane_o.inter hU
  have hstart_in' : curve start ∈ V' := ⟨hstart_in, hU0⟩
  refine ⟨δ, V', hδpos, hδη, hV'o, hstart_in', inter_subset_right, ?_⟩
  intro y hy t ht
  have hWmem : (y, t) ∈ W := by
    apply hprod_sub
    exact ⟨hy.1, hK_sub ht⟩
  exact hWmem.2

@[simp] theorem leftEndpoint_endpointPair (x y : Plane) :
    leftEndpoint (endpointPair x y) = x := by
  ext <;> rfl

@[simp] theorem rightEndpoint_endpointPair (x y : Plane) :
    rightEndpoint (endpointPair x y) = y := by
  ext <;> rfl

end Hilbert16.EndpointFlow

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Blueprint
open Hilbert16.EndpointFlow
open Set Filter Metric
open scoped Topology

theorem endpoint_flow_germ_proof (V : PolynomialVectorField) (curve : ℝ → Plane)
    (solution : IsSolution V curve) (start finish : ℝ) (ordered : start < finish)
    (region : Set Plane) (region_open : IsOpen region)
    (reference : ∀ t ∈ Icc start finish, curve t ∈ region) (horizontal : Bool)
    (transverse : physicalClock horizontal (V.toFun (curve finish)) ≠ 0) :
    ∃ G : EndpointFlowGerm V (endpointPair (curve start) (curve finish)),
      G.horizontalClock = horizontal ∧
      G.time (endpointPair (curve start) (curve finish)) = finish - start ∧
      (∀ t ∈ Icc (0 : ℝ) (finish - start),
        G.flow (endpointPair (curve start) (curve finish)) t = curve (start + t)) ∧
      (∀ x ∈ G.room, ∀ t ∈ Icc (0 : ℝ) (G.time x), G.flow x t ∈ region) := by
  let L := finish - start
  have hL : 0 < L := sub_pos.mpr ordered
  let e₀ := endpointPair (curve start) (curve finish)
  have he₀_left : leftEndpoint e₀ = curve start := leftEndpoint_endpointPair _ _
  have he₀_right : rightEndpoint e₀ = curve finish := rightEndpoint_endpointPair _ _
  obtain ⟨U_flow, η_flow, flow0, hU_flow, hU_flow0, hη_flow, hflow_an, hflow_0, hflow_ode, hflow_ref⟩ :=
    exists_analytic_flow_along_solution V curve solution start finish ordered
  obtain ⟨δ_tube, V_plane, hδpos, hδη, hV_o, hstart_V, hVU, htube_reg⟩ :=
    exists_tube_region_of_reference curve start finish ordered region region_open reference
      U_flow hU_flow hU_flow0 η_flow hη_flow flow0 hflow_an hflow_ref
  let f_hit : Space 4 × ℝ → ℝ := fun (x, τ) =>
    physicalClock horizontal (flow0 (leftEndpoint x, τ)) - physicalClock horizontal (rightEndpoint x)
  let u₀ : Space 4 × ℝ := (e₀, L)
  have hL_mem : L ∈ Ioo (-η_flow) (L + η_flow) := ⟨by linarith, by linarith⟩
  have hf_hit_zero : f_hit u₀ = 0 := by
    dsimp [f_hit, u₀]
    rw [he₀_left, he₀_right]
    have hflow_L : flow0 (curve start, L) = curve finish := by
      have := hflow_ref L ⟨hL.le, le_rfl⟩
      have heq : start + L = finish := by ring
      rw [heq] at this
      exact this
    rw [hflow_L, sub_self]
  let pCLM : Space 4 × ℝ →L[ℝ] Plane × ℝ :=
    (leftEndpointCLM.comp (ContinuousLinearMap.fst ℝ (Space 4) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (Space 4) ℝ)
  have hflow0_at : AnalyticAt ℝ flow0 (curve start, L) :=
    hflow_an (curve start, L) ⟨hU_flow0, hL_mem⟩
  have hp_at : AnalyticAt ℝ pCLM u₀ := pCLM.analyticAt u₀
  have hcomp_flow : AnalyticAt ℝ (fun (p : Space 4 × ℝ) => flow0 (leftEndpoint p.1, p.2)) u₀ :=
    AnalyticAt.comp_of_eq hflow0_at hp_at (Prod.ext he₀_left rfl)
  have hcomp_clock1 : AnalyticAt ℝ (fun (p : Space 4 × ℝ) =>
      physicalClock horizontal (flow0 (leftEndpoint p.1, p.2))) u₀ := by
    have hclock : AnalyticAt ℝ (physicalClock horizontal) (flow0 (curve start, L)) :=
      physicalClock_analyticAt horizontal _
    exact AnalyticAt.comp_of_eq hclock hcomp_flow rfl
  let rightClockCLM : Space 4 × ℝ →L[ℝ] ℝ :=
    (physicalClockCLM horizontal).comp (rightEndpointCLM.comp (ContinuousLinearMap.fst ℝ (Space 4) ℝ))
  have hcomp_clock2 : AnalyticAt ℝ (fun (p : Space 4 × ℝ) =>
      physicalClock horizontal (rightEndpoint p.1)) u₀ := by
    have heq : (fun (p : Space 4 × ℝ) => physicalClock horizontal (rightEndpoint p.1)) =
        rightClockCLM.toFun := by
      ext ⟨x, τ⟩
      simp [rightClockCLM]
    rw [heq]
    exact rightClockCLM.analyticAt u₀
  have hf_hit_an : AnalyticAt ℝ f_hit u₀ := by
    change AnalyticAt ℝ (fun p =>
      physicalClock horizontal (flow0 (leftEndpoint p.1, p.2)) -
      physicalClock horizontal (rightEndpoint p.1)) u₀
    exact hcomp_clock1.sub hcomp_clock2
  have hline : HasDerivAt (fun t => f_hit (u₀.1, t))
      (physicalClock horizontal (V.toFun (curve finish))) u₀.2 := by
    dsimp [u₀]
    have heq : (fun t => f_hit (e₀, t)) =
        (fun t => physicalClock horizontal (flow0 (curve start, t)) -
          physicalClock horizontal (curve finish)) := by
      ext t
      simp [f_hit, he₀_left, he₀_right]
    rw [heq]
    have hflow_ode_L : HasDerivAt (fun s => flow0 (curve start, s))
        (V.toFun (flow0 (curve start, L))) L :=
      hflow_ode (curve start) hU_flow0 L hL_mem
    have hflow_L : flow0 (curve start, L) = curve finish := by
      have := hflow_ref L ⟨hL.le, le_rfl⟩
      have heq2 : start + L = finish := by ring
      rw [heq2] at this
      exact this
    rw [hflow_L] at hflow_ode_L
    have hclock_deriv : HasDerivAt (fun t => physicalClock horizontal (flow0 (curve start, t)))
        (physicalClock horizontal (V.toFun (curve finish))) L := by
      have hclm := (physicalClockCLM horizontal).hasFDerivAt.comp_hasDerivAt L hflow_ode_L
      have heq3 : (fun t => physicalClock horizontal (flow0 (curve start, t))) =
          ⇑(physicalClockCLM horizontal) ∘ fun s => flow0 (curve start, s) := by
        funext t
        exact (physicalClockCLM_apply horizontal _).symm
      rw [heq3]
      have heq4 : physicalClock horizontal (V.toFun (curve finish)) =
          (physicalClockCLM horizontal) (V.toFun (curve finish)) :=
        (physicalClockCLM_apply horizontal _).symm
      rw [heq4]
      exact hclm
    exact hclock_deriv.sub_const (physicalClock horizontal (curve finish))
  have hinv := inr_fderiv_isInvertible_of_hasDerivAt_normed hf_hit_an.differentiableAt hline transverse
  obtain ⟨τ, hτ_an, hτ_0, hhit_ev⟩ := exists_analytic_implicit_root_normed hf_hit_an hinv hf_hit_zero
  have hτ_e₀ : τ e₀ = L := hτ_0
  have hτ_cont : ContinuousAt τ e₀ := hτ_an.continuousAt
  have hτ_pos_ev : ∀ᶠ x in 𝓝 e₀, 0 < τ x := by
    apply hτ_cont.eventually (Ioi_mem_nhds (by rw [hτ_e₀]; exact hL))
  have hτ_upper_ev : ∀ᶠ x in 𝓝 e₀, τ x < L + δ_tube := by
    apply hτ_cont.eventually (Iio_mem_nhds (by rw [hτ_e₀]; linarith))
  have hleft_ev : ∀ᶠ x in 𝓝 e₀, leftEndpoint x ∈ V_plane := by
    apply (leftEndpointCLM.continuous.continuousAt (x := e₀)).eventually
    rw [leftEndpointCLM_apply, he₀_left]
    exact hV_o.mem_nhds hstart_V
  have hendpoint_an_at : AnalyticAt ℝ (fun x => flow0 (leftEndpoint x, τ x)) e₀ := by
    have hleft_at : AnalyticAt ℝ leftEndpoint e₀ := leftEndpoint_analyticAt e₀
    have hpair_at : AnalyticAt ℝ (fun x => (leftEndpoint x, τ x)) e₀ := hleft_at.prod hτ_an
    have hflow_pt : AnalyticAt ℝ flow0 (curve start, L) :=
      hflow_an (curve start, L) ⟨hU_flow0, hL_mem⟩
    have hpeq : (fun x => (leftEndpoint x, τ x)) e₀ = (curve start, L) := Prod.ext he₀_left hτ_e₀
    exact AnalyticAt.comp_of_eq hflow_pt hpair_at hpeq
  have hendpoint_an_ev : ∀ᶠ x in 𝓝 e₀, AnalyticAt ℝ (fun x' => flow0 (leftEndpoint x', τ x')) x :=
    hendpoint_an_at.eventually_analyticAt
  have htrans_ev : ∀ᶠ x in 𝓝 e₀, physicalClock horizontal (V.toFun (flow0 (leftEndpoint x, τ x))) ≠ 0 := by
    have hV_an : AnalyticAt ℝ (fun x => V.toFun (flow0 (leftEndpoint x, τ x))) e₀ :=
      AnalyticAt.comp_of_eq (Flows.PolynomialVectorField.analyticAt V (flow0 (leftEndpoint e₀, τ e₀)))
        hendpoint_an_at rfl
    have hclock_an : AnalyticAt ℝ (fun x => physicalClock horizontal (V.toFun (flow0 (leftEndpoint x, τ x)))) e₀ :=
      AnalyticAt.comp_of_eq (physicalClock_analyticAt horizontal (V.toFun (flow0 (leftEndpoint e₀, τ e₀))))
        hV_an rfl
    have hclock_cont : ContinuousAt (fun x => physicalClock horizontal (V.toFun (flow0 (leftEndpoint x, τ x)))) e₀ :=
      hclock_an.continuousAt
    have hbase_val : physicalClock horizontal (V.toFun (flow0 (leftEndpoint e₀, τ e₀))) =
        physicalClock horizontal (V.toFun (curve finish)) := by
      rw [he₀_left, hτ_e₀]
      have := hflow_ref L ⟨hL.le, le_rfl⟩
      have heq : start + L = finish := by ring
      rw [heq] at this
      rw [this]
    have hnhd : {y : ℝ | y ≠ 0} ∈ 𝓝 (physicalClock horizontal (V.toFun (flow0 (leftEndpoint e₀, τ e₀)))) := by
      rw [hbase_val]
      exact isOpen_compl_singleton.mem_nhds transverse
    exact hclock_cont.eventually hnhd
  have htime_an_ev : ∀ᶠ x in 𝓝 e₀, AnalyticAt ℝ τ x := hτ_an.eventually_analyticAt
  have hall_ev : ∀ᶠ x in 𝓝 e₀,
      leftEndpoint x ∈ V_plane ∧
      AnalyticAt ℝ τ x ∧
      0 < τ x ∧
      τ x < L + δ_tube ∧
      f_hit (x, τ x) = 0 ∧
      physicalClock horizontal (V.toFun (flow0 (leftEndpoint x, τ x))) ≠ 0 ∧
      AnalyticAt ℝ (fun x' => flow0 (leftEndpoint x', τ x')) x := by
    filter_upwards [hleft_ev, htime_an_ev, hτ_pos_ev, hτ_upper_ev, hhit_ev, htrans_ev, hendpoint_an_ev]
    intro x h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall_ev
  let room := Metric.ball e₀ ε
  let flow : Space 4 → ℝ → Plane := fun x s => flow0 (leftEndpoint x, s)
  refine ⟨{
    room := room
    room_open := isOpen_ball
    contains := mem_ball_self hε
    horizontalClock := horizontal
    time := τ
    time_analytic := fun x hx => (hball hx).2.1
    time_positive := fun x hx => (hball hx).2.2.1
    flow := flow
    initial := by
      intro x hx
      have hV := (hball hx).1
      have hU : leftEndpoint x ∈ U_flow := hVU hV
      exact hflow_0 (leftEndpoint x) hU
    solution := by
      intro x hx t ht
      have hV := (hball hx).1
      have hU : leftEndpoint x ∈ U_flow := hVU hV
      have hτ_up := (hball hx).2.2.2.1
      have ht_Ioo : t ∈ Ioo (-η_flow) (L + η_flow) := by
        constructor
        · linarith [ht.1, hη_flow]
        · linarith [ht.2, hτ_up, hδη]
      exact hflow_ode (leftEndpoint x) hU t ht_Ioo
    hitting := by
      intro x hx
      have hhit := (hball hx).2.2.2.2.1
      dsimp [f_hit] at hhit
      exact sub_eq_zero.mp hhit
    transverse_hit := by
      intro x hx
      exact (hball hx).2.2.2.2.2.1
    endpoint_analytic := by
      intro x hx
      exact (hball hx).2.2.2.2.2.2
  }, rfl, hτ_0, ?_, ?_⟩
  · intro t ht
    change flow0 (leftEndpoint e₀, t) = curve (start + t)
    rw [he₀_left]
    exact hflow_ref t ht
  · intro x hx t ht
    have hV := (hball hx).1
    have hτ_up := (hball hx).2.2.2.1
    have ht_tube : t ∈ Icc 0 (L + δ_tube) := by
      constructor
      · exact ht.1
      · linarith [ht.2, hτ_up]
    exact htube_reg (leftEndpoint x) hV t ht_tube

#print axioms Hilbert16.Blueprint.Packages.endpoint_flow_germ_proof

end Hilbert16.Blueprint.Packages
