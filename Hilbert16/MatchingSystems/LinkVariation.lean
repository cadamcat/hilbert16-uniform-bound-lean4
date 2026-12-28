import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Flows.RealAnalyticFlow
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.Multiplier
import Hilbert16.Rotation.ParameterFlow
import Hilbert16.Rotation.StateVariation
/-!
# Differential of one endpoint flow mismatch

At a matching subarc of a polynomial trajectory, the mismatch between a proposed right
endpoint and the flow from a proposed left endpoint to the clock line of the right endpoint
has an explicit differential. Its product with the oriented area of the tangent and the
state direction is the area of the right variation minus the divergence multiplier of the
subarc times the area of the left variation.
-/

noncomputable section

namespace Hilbert16.MatchingSystems

open Hilbert16.Blueprint Hilbert16.Rotation Set Filter
open scoped Topology

/-- The physical clock as a continuous linear functional. -/
def clockFunctional (horizontal : Bool) : Plane →L[ℝ] ℝ :=
  if horizontal then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

theorem clockFunctional_apply (horizontal : Bool) (z : Plane) :
    clockFunctional horizontal z = physicalClock horizontal z := by
  cases horizontal <;> simp [clockFunctional, physicalClock]

/-- The unit vector of the coordinate complementary to the physical clock. -/
def stateDirection (horizontal : Bool) : Plane := if horizontal then (0, 1) else (1, 0)

theorem sub_eq_state_smul (horizontal : Bool) {r w : Plane}
    (h : physicalClock horizontal r = physicalClock horizontal w) :
    r - w = (physicalClock (!horizontal) r - physicalClock (!horizontal) w) •
      stateDirection horizontal := by
  rcases r with ⟨r₁, r₂⟩
  rcases w with ⟨w₁, w₂⟩
  cases horizontal <;> simp_all [physicalClock, stateDirection]

theorem determinant_stateDirection_ne_zero {horizontal : Bool} {v : Plane}
    (hv : physicalClock horizontal v ≠ 0) :
    determinant v (stateDirection horizontal) ≠ 0 := by
  rcases v with ⟨v₁, v₂⟩
  cases horizontal <;> simp_all [physicalClock, stateDirection, determinant]

theorem determinant_add_right (v u w : Plane) :
    determinant v (u + w) = determinant v u + determinant v w := by
  simp [determinant]; ring

theorem determinant_sub_right (v u w : Plane) :
    determinant v (u - w) = determinant v u - determinant v w := by
  simp [determinant]; ring

theorem determinant_smul_right (v u : Plane) (c : ℝ) :
    determinant v (c • u) = c * determinant v u := by
  simp [determinant]; ring

theorem determinant_self_smul (v : Plane) (c : ℝ) : determinant v (c • v) = 0 := by
  simp [determinant]; ring

@[simp] theorem leftEndpoint_endpointPair (x y : Plane) : leftEndpoint (endpointPair x y) = x := by
  simp [leftEndpoint, endpointPair]

@[simp] theorem rightEndpoint_endpointPair (x y : Plane) :
    rightEndpoint (endpointPair x y) = y := by
  simp [rightEndpoint, endpointPair]

/-- The left endpoint as a continuous linear map. -/
def leftEndpointCLM : Space 4 →L[ℝ] Plane :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)

/-- The right endpoint as a continuous linear map. -/
def rightEndpointCLM : Space 4 →L[ℝ] Plane :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)

@[simp] theorem leftEndpointCLM_apply (x : Space 4) : leftEndpointCLM x = leftEndpoint x := rfl

@[simp] theorem rightEndpointCLM_apply (x : Space 4) : rightEndpointCLM x = rightEndpoint x := rfl

theorem rotate_zero_toFun (V : PolynomialVectorField) : (rotate V 0).toFun = V.toFun := by
  funext z
  simp [rotate_toFun]


theorem polynomial_contDiff_one (V : PolynomialVectorField) : ContDiff ℝ 1 V.toFun :=
  (Hilbert16.Flows.PolynomialVectorField.contDiff V).of_le (by norm_num)

theorem IsSolution.shift {V : PolynomialVectorField} {z : ℝ → Plane} (hz : IsSolution V z)
    (a : ℝ) : IsSolution V (fun t => z (a + t)) := by
  intro t
  simpa [Function.comp_def] using (hz (a + t)).scomp t ((hasDerivAt_id t).const_add a)

/-- The differential of one endpoint flow mismatch at a matching subarc. -/
theorem link_mismatch_derivative {V : PolynomialVectorField} {z : ℝ → Plane}
    (hz : IsSolution V z) {a b : ℝ} (hab : a < b) {e₀ : Space 4}
    (hleft : leftEndpoint e₀ = z a) (hright : rightEndpoint e₀ = z b)
    (G : EndpointFlowGerm V e₀) (hduration : G.time e₀ = b - a)
    (hfollows : ∀ t ∈ Icc (0 : ℝ) (b - a), G.flow e₀ t = z (a + t)) :
    DifferentiableAt ℝ G.mismatch e₀ ∧ G.mismatch e₀ = 0 ∧
    determinant (V.toFun (z b)) (stateDirection G.horizontalClock) ≠ 0 ∧
    ∀ δ : Space 4,
      fderiv ℝ G.mismatch e₀ δ *
          determinant (V.toFun (z b)) (stateDirection G.horizontalClock) =
        determinant (V.toFun (z b)) (rightEndpoint δ) -
          Real.exp (∫ t in a..b, divergence V (z t)) *
            determinant (V.toFun (z a)) (leftEndpoint δ) := by
  have hV := polynomial_contDiff_one V
  have hroom : e₀ ∈ G.room := G.contains
  have hΦe₀ : G.flow e₀ (G.time e₀) = z b := by
    have hf := hfollows (b - a) ⟨by linarith, le_rfl⟩
    rw [show a + (b - a) = b by ring] at hf
    rw [hduration, hf]
  have hΦan : AnalyticAt ℝ (fun x => G.flow x (G.time x)) e₀ := G.endpoint_analytic e₀ hroom
  have htime : AnalyticAt ℝ G.time e₀ := G.time_analytic e₀ hroom
  -- the analytic flow along the subarc
  have hz' := IsSolution.shift hz a
  obtain ⟨U, Ψ, hU, hbase, hΨ, hinit, hode, hΨbase⟩ :=
    exists_analytic_rotation_flow V hz' (L := b - a + 1) (by linarith)
  simp only [add_zero] at hbase hΨbase
  have hode0 : ∀ x, (0, x) ∈ U → ∀ t ∈ Icc (0 : ℝ) (b - a + 1),
      HasDerivAt (fun s => Ψ ((0, x), s)) (V.toFun (Ψ ((0, x), t))) t := by
    intro x hx t ht
    simpa [rotate_zero_toFun] using hode 0 x hx t ht
  -- identification of the endpoint map with the analytic flow
  have hleftcont : Continuous fun x : Space 4 => ((0 : ℝ), leftEndpoint x) :=
    continuous_const.prodMk leftEndpointCLM.continuous
  have hev : ∀ᶠ x in 𝓝 e₀, x ∈ G.room ∧ ((0 : ℝ), leftEndpoint x) ∈ U ∧
      G.time x < b - a + 1 := by
    have hr : ∀ᶠ x in 𝓝 e₀, x ∈ G.room := G.room_open.mem_nhds hroom
    have hu : ∀ᶠ x in 𝓝 e₀, ((0 : ℝ), leftEndpoint x) ∈ U :=
      hleftcont.continuousAt.eventually_mem (hU.mem_nhds (by simpa [hleft] using hbase))
    refine hr.and (hu.and ?_)
    have hlt : G.time e₀ < b - a + 1 := by rw [hduration]; linarith
    exact htime.continuousAt.eventually (gt_mem_nhds hlt)
  have hΦeq : (fun x => G.flow x (G.time x)) =ᶠ[𝓝 e₀]
      fun x => Ψ (((0 : ℝ), leftEndpoint x), G.time x) := by
    filter_upwards [hev] with x ⟨hxr, hxU, hxt⟩
    have hpos := G.time_positive x hxr
    have hsol : ∀ t ∈ Icc (0 : ℝ) (G.time x),
        HasDerivAt (fun s => Ψ ((0, leftEndpoint x), s))
          (V.toFun (Ψ ((0, leftEndpoint x), t))) t :=
      fun t ht => hode0 _ hxU t ⟨ht.1, ht.2.trans hxt.le⟩
    have heqOn := Hilbert16.Flows.PolynomialVectorField.eqOn_of_hasDerivAt_Icc V hV
      (γ := G.flow x) (δ := fun s => Ψ ((0, leftEndpoint x), s)) (a := 0) (b := G.time x)
      (fun t ht => (G.solution x hxr t ht).continuousAt.continuousWithinAt)
      (fun t ht => G.solution x hxr t (Ico_subset_Icc_self ht))
      (fun t ht => (hsol t ht).continuousAt.continuousWithinAt)
      (fun t ht => hsol t (Ico_subset_Icc_self ht))
      (by rw [G.initial x hxr, hinit 0 _ hxU])
    exact heqOn ⟨hpos.le, le_rfl⟩
  have hpoint : (((0 : ℝ), leftEndpoint e₀), G.time e₀) = (((0 : ℝ), z a), b - a) := by
    rw [hleft, hduration]
  have hΨmem : (((0 : ℝ), z a), b - a) ∈ U ×ˢ Icc (0 : ℝ) (b - a + 1) :=
    ⟨hbase, ⟨by linarith, by linarith⟩⟩
  have hΨat : AnalyticAt ℝ Ψ (((0 : ℝ), z a), b - a) := hΨ _ hΨmem
  set DΨ := fderiv ℝ Ψ (((0 : ℝ), z a), b - a) with hDΨ
  set Dτ := fderiv ℝ G.time e₀ with hDτ
  let g' : Space 4 →L[ℝ] (ℝ × Plane) × ℝ :=
    ((0 : Space 4 →L[ℝ] ℝ).prod leftEndpointCLM).prod Dτ
  have hg : HasFDerivAt (fun x : Space 4 => (((0 : ℝ), leftEndpoint x), G.time x)) g' e₀ :=
    ((hasFDerivAt_const (0 : ℝ) e₀).prodMk leftEndpointCLM.hasFDerivAt).prodMk
      htime.differentiableAt.hasFDerivAt
  have hΦderiv : HasFDerivAt (fun x => G.flow x (G.time x)) (DΨ.comp g') e₀ := by
    have hΨd : HasFDerivAt Ψ DΨ (((0 : ℝ), leftEndpoint e₀), G.time e₀) := by
      rw [hpoint]; exact hΨat.differentiableAt.hasFDerivAt
    exact (hΨd.comp e₀ hg).congr_of_eventuallyEq hΦeq
  -- the tangent direction of the flow
  have htangent : DΨ (((0 : ℝ), (0 : Plane)), (1 : ℝ)) = V.toFun (z b) := by
    have h1 : HasDerivAt (fun s => Ψ (((0 : ℝ), z a), s))
        (DΨ (((0 : ℝ), (0 : Plane)), (1 : ℝ))) (b - a) := by
      have := hΨat.differentiableAt.hasFDerivAt.comp_hasDerivAt (b - a)
        ((hasDerivAt_const (b - a) (((0 : ℝ), z a))).prodMk (hasDerivAt_id (b - a)))
      exact this
    have h2 := hode0 (z a) hbase (b - a) ⟨by linarith, by linarith⟩
    rw [h1.unique h2, hΨbase (b - a) ⟨by linarith, by linarith⟩]
    rw [show a + (b - a) = b by ring]
  -- the differential of the mismatch and of the hitting relation
  have hmis : HasFDerivAt G.mismatch
      ((clockFunctional (!G.horizontalClock)).comp rightEndpointCLM -
        (clockFunctional (!G.horizontalClock)).comp (DΨ.comp g')) e₀ := by
    have h1 := (clockFunctional (!G.horizontalClock)).hasFDerivAt.comp e₀
      rightEndpointCLM.hasFDerivAt
    have h2 := (clockFunctional (!G.horizontalClock)).hasFDerivAt.comp e₀ hΦderiv
    convert h1.sub h2 using 1
    funext x
    simp [EndpointFlowGerm.mismatch, clockFunctional_apply]
  have hhit : ∀ δ, physicalClock G.horizontalClock (DΨ (g' δ)) =
      physicalClock G.horizontalClock (rightEndpoint δ) := by
    have h1 := (clockFunctional G.horizontalClock).hasFDerivAt.comp e₀ hΦderiv
    have h2 := (clockFunctional G.horizontalClock).hasFDerivAt.comp e₀
      rightEndpointCLM.hasFDerivAt
    have heq : (⇑(clockFunctional G.horizontalClock) ∘ fun x => G.flow x (G.time x)) =ᶠ[𝓝 e₀]
        (⇑(clockFunctional G.horizontalClock) ∘ ⇑rightEndpointCLM) := by
      filter_upwards [G.room_open.mem_nhds hroom] with x hx
      simp [clockFunctional_apply, G.hitting x hx]
    have hu := (h1.congr_of_eventuallyEq heq.symm).unique h2
    intro δ
    have := congrArg (fun L : Space 4 →L[ℝ] ℝ => L δ) hu
    simpa [clockFunctional_apply] using this
  -- the homogeneous state variation along the subarc
  have hsv : ∀ l : Plane, determinant (V.toFun (z b)) (DΨ (((0 : ℝ), l), (0 : ℝ))) =
      Real.exp (∫ t in a..b, divergence V (z t)) * determinant (V.toFun (z a)) l := by
    intro l
    let H : ℝ × ℝ → Plane := fun q => Ψ (((0 : ℝ), z a + q.1 • l), q.2)
    have hHan : ∀ t ∈ Icc (0 : ℝ) (b - a + 1), AnalyticAt ℝ H (0, t) := by
      intro t ht
      have hin : AnalyticAt ℝ (fun q : ℝ × ℝ => (((0 : ℝ), z a + q.1 • l), q.2)) (0, t) :=
        (analyticAt_const.prod (analyticAt_const.add (analyticAt_fst.smul analyticAt_const))).prod
          analyticAt_snd
      exact AnalyticAt.comp_of_eq (hΨ (((0 : ℝ), z a), t) ⟨hbase, ht⟩) hin (by simp)
    have hUev : ∀ᶠ r in 𝓝 (0 : ℝ), ((0 : ℝ), z a + r • l) ∈ U := by
      have hc : Continuous fun r : ℝ => ((0 : ℝ), z a + r • l) :=
        continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
      exact hc.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hbase))
    have hvar : ∀ t ∈ Icc (0 : ℝ) (b - a), HasDerivAt (fun s => fderiv ℝ H (0, s) (1, 0))
        (fderiv ℝ V.toFun (z (a + t)) (fderiv ℝ H (0, t) (1, 0))) t := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) (b - a + 1) := ⟨ht.1, by linarith [ht.2]⟩
      have ho : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun u => H (r, u)) (V.toFun (H (r, t))) t := by
        filter_upwards [hUev] with r hr
        exact hode0 _ hr t ht'
      have hst := hasDerivAt_state_variation (hHan t ht') ho
      have hH0 : H (0, t) = z (a + t) := by simp [H, hΨbase t ht']
      rwa [hH0] at hst
    have hmult := determinant_variational_multiplier hz' (by linarith : (0 : ℝ) < b - a) hvar
    have hu0 : fderiv ℝ H (0, 0) (1, 0) = l := by
      have hd : HasDerivAt (fun r => H (r, 0)) (fderiv ℝ H (0, 0) (1, 0)) 0 :=
        (hHan 0 ⟨le_rfl, by linarith⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt
          (f := fun r : ℝ => (r, (0 : ℝ))) 0
          ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0 : ℝ)))
      have heq : (fun r => H (r, 0)) =ᶠ[𝓝 0] fun r => z a + r • l := by
        filter_upwards [hUev] with r hr
        exact hinit 0 _ hr
      have hl : HasDerivAt (fun r : ℝ => z a + r • l) l 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const l).const_add (z a)
      exact hd.unique (hl.congr_of_eventuallyEq heq)
    have huT : fderiv ℝ H (0, b - a) (1, 0) = DΨ (((0 : ℝ), l), (0 : ℝ)) := by
      let k : ℝ × ℝ → (ℝ × Plane) × ℝ := fun q => (((0 : ℝ), z a + q.1 • l), q.2)
      let k' : ℝ × ℝ →L[ℝ] (ℝ × Plane) × ℝ :=
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight l)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hk : HasFDerivAt k k' (0, b - a) :=
        ((hasFDerivAt_const _ _).prodMk
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight l).hasFDerivAt.const_add (z a))).prodMk
          hasFDerivAt_snd
      have hkpt : k (0, b - a) = (((0 : ℝ), z a), b - a) := by simp [k]
      have hΨd : HasFDerivAt Ψ DΨ (k (0, b - a)) := by
        rw [hkpt]; exact hΨat.differentiableAt.hasFDerivAt
      have hH : HasFDerivAt H (DΨ.comp k') (0, b - a) := hΨd.comp (0, b - a) hk
      rw [hH.fderiv]
      simp [k']
    have hint : ∫ t in (0 : ℝ)..(b - a), divergence V (z (a + t)) =
        ∫ t in a..b, divergence V (z t) := by
      rw [intervalIntegral.integral_comp_add_left (fun t => divergence V (z t)) a]
      simp
    rw [huT, hu0, hint, show a + (b - a) = b by ring, add_zero] at hmult
    exact hmult
  refine ⟨hmis.differentiableAt, ?_, ?_, ?_⟩
  · simp [EndpointFlowGerm.mismatch, hΦe₀, hright]
  · apply determinant_stateDirection_ne_zero
    have := G.transverse_hit e₀ hroom
    rwa [hΦe₀] at this
  · intro δ
    rw [hmis.fderiv]
    have hw : DΨ (g' δ) = DΨ (((0 : ℝ), leftEndpoint δ), (0 : ℝ)) +
        (Dτ δ) • V.toFun (z b) := by
      rw [← htangent, ← map_smul, ← map_add]
      congr 1
      simp [g']
    have hsub := sub_eq_state_smul G.horizontalClock (hhit δ).symm
    have h1 : determinant (V.toFun (z b)) (rightEndpoint δ) -
        determinant (V.toFun (z b)) (DΨ (g' δ)) =
        (physicalClock (!G.horizontalClock) (rightEndpoint δ) -
          physicalClock (!G.horizontalClock) (DΨ (g' δ))) *
          determinant (V.toFun (z b)) (stateDirection G.horizontalClock) := by
      rw [← determinant_sub_right, hsub, determinant_smul_right]
    have h2 : determinant (V.toFun (z b)) (DΨ (g' δ)) =
        Real.exp (∫ t in a..b, divergence V (z t)) *
          determinant (V.toFun (z a)) (leftEndpoint δ) := by
      rw [hw, determinant_add_right, determinant_self_smul, add_zero, hsv]
    change (clockFunctional (!G.horizontalClock) (rightEndpointCLM δ) -
      clockFunctional (!G.horizontalClock) (DΨ (g' δ))) * _ = _
    rw [clockFunctional_apply, clockFunctional_apply, rightEndpointCLM_apply, ← h1, h2]

end Hilbert16.MatchingSystems
