import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Flows.RealAnalyticFlow
/-!
# Continuous solution families along compact trajectories

Short local flow families can be concatenated along a reference solution. The resulting family is
continuous on a neighborhood of the initial point for the whole concatenated time interval.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace Hilbert16.Flows

/-- A continuous family of trajectories near one reference solution on a closed time interval. -/
structure ContinuousFlowTube (V : PolynomialVectorField) (γ : ℝ → Plane) (T : ℝ) where
  neighborhood : Set Plane
  neighborhood_mem : neighborhood ∈ 𝓝 (γ 0)
  center_mem : γ 0 ∈ neighborhood
  duration_nonneg : 0 ≤ T
  flow : Plane × ℝ → Plane
  flow_continuous : ContinuousOn flow (neighborhood ×ˢ Icc (0 : ℝ) T)
  flow_initial : ∀ x ∈ neighborhood, flow (x, 0) = x
  flow_reference : ∀ t ∈ Icc (0 : ℝ) T, flow (γ 0, t) = γ t
  flow_deriv : ∀ x ∈ neighborhood, ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivAt (fun s => flow (x, s)) (V.toFun (flow (x, t))) t

namespace ContinuousFlowTube

/-- Concatenate two continuous solution families whose reference trajectories meet at the seam. -/
def append {γ : ℝ → Plane} {T₁ T₂ : ℝ}
    {V : PolynomialVectorField}
    (A : ContinuousFlowTube V γ T₁)
    (B : ContinuousFlowTube V (fun t => γ (T₁ + t)) T₂)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    ContinuousFlowTube V γ (T₁ + T₂) := by
  classical
  let endpoint : Plane → Plane := fun x => A.flow (x, T₁)
  have hEndpointOn : ContinuousOn endpoint A.neighborhood := by
    have hinput : ContinuousOn (fun x : Plane => (x, T₁)) A.neighborhood :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps : MapsTo (fun x : Plane => (x, T₁)) A.neighborhood
        (A.neighborhood ×ˢ Icc (0 : ℝ) T₁) := by
      intro x hx
      exact ⟨hx, ⟨hT₁, le_rfl⟩⟩
    change ContinuousOn (A.flow ∘ fun x : Plane => (x, T₁)) A.neighborhood
    exact A.flow_continuous.comp hinput hmaps
  have hEndpoint : ContinuousAt endpoint (γ 0) :=
    hEndpointOn.continuousAt A.neighborhood_mem
  have hEndpointBase : endpoint (γ 0) = γ T₁ := by
    exact A.flow_reference T₁ ⟨hT₁, le_rfl⟩
  have hEndpointTargetMem : B.neighborhood ∈ 𝓝 (endpoint (γ 0)) := by
    rw [hEndpointBase]
    simpa only [add_zero] using B.neighborhood_mem
  have hEndpointNear : {x | endpoint x ∈ B.neighborhood} ∈ 𝓝 (γ 0) := by
    exact hEndpoint.eventually_mem hEndpointTargetMem
  let U : Set Plane := A.neighborhood ∩ {x | endpoint x ∈ B.neighborhood}
  have hUmem : U ∈ 𝓝 (γ 0) := by
    exact inter_mem A.neighborhood_mem hEndpointNear
  have hUcenter : γ 0 ∈ U := by
    refine ⟨A.center_mem, ?_⟩
    change endpoint (γ 0) ∈ B.neighborhood
    rw [hEndpointBase]
    simpa using B.center_mem
  let left : Plane × ℝ → Plane := A.flow
  let right : Plane × ℝ → Plane := fun p => B.flow (endpoint p.1, p.2 - T₁)
  let split : Set (Plane × ℝ) := Set.univ ×ˢ Iic T₁
  let H : Plane × ℝ → Plane := fun p => if p.2 ≤ T₁ then left p else right p
  have hsplit : H = split.piecewise left right := by
    funext p
    by_cases hp : p.2 ≤ T₁ <;> simp [H, split, hp]
  have hsplitClosed : IsClosed split := isClosed_univ.prod isClosed_Iic
  have hsplitFrontier : frontier split = Set.univ ×ˢ frontier (Iic T₁) := by
    simp [split]
  have hsplitFrontierTime {p : Plane × ℝ} (hp : p ∈ frontier split) : p.2 = T₁ := by
    rw [hsplitFrontier] at hp
    exact frontier_Iic_subset T₁ hp.2
  have hDomainSubset : U ⊆ A.neighborhood := Set.inter_subset_left
  have hHcontinuous : ContinuousOn H (U ×ˢ Icc (0 : ℝ) (T₁ + T₂)) := by
    rw [hsplit]
    apply ContinuousOn.piecewise
    · intro p hp
      have hp' : p ∈ U ×ˢ Icc (0 : ℝ) (T₁ + T₂) ∩ frontier split := hp
      have htime : p.2 = T₁ := hsplitFrontierTime hp'.2
      have hxB : endpoint p.1 ∈ B.neighborhood := hp'.1.1.2
      rcases p with ⟨x, t⟩
      change t = T₁ at htime
      subst t
      change endpoint x ∈ B.neighborhood at hxB
      change A.flow (x, T₁) = B.flow (endpoint x, T₁ - T₁)
      rw [sub_self, B.flow_initial (endpoint x) hxB]
    · apply A.flow_continuous.mono
      intro p hp
      rcases hp with ⟨⟨hxU, ht⟩, hpclose⟩
      rw [hsplitClosed.closure_eq] at hpclose
      exact ⟨hDomainSubset hxU, ⟨ht.1, hpclose.2⟩⟩
    · have hsplitCompClosure : closure splitᶜ = Set.univ ×ˢ Ici T₁ := by
        have hcompl : splitᶜ = Set.univ ×ˢ Ioi T₁ := by
          ext p
          simp [split]
        rw [hcompl, closure_prod_eq]
        simp
      have hinputCont : ContinuousOn
          (fun p : Plane × ℝ => (endpoint p.1, p.2 - T₁))
          (U ×ˢ Icc (0 : ℝ) (T₁ + T₂) ∩ closure splitᶜ) := by
        have hendpointCont : ContinuousOn (fun p : Plane × ℝ => endpoint p.1)
            (U ×ˢ Icc (0 : ℝ) (T₁ + T₂) ∩ closure splitᶜ) := by
          exact hEndpointOn.comp' continuousOn_fst (fun p hp => hDomainSubset hp.1.1)
        have htimeCont : ContinuousOn (fun p : Plane × ℝ => p.2 - T₁)
            (U ×ˢ Icc (0 : ℝ) (T₁ + T₂) ∩ closure splitᶜ) :=
          continuousOn_snd.sub continuousOn_const
        exact hendpointCont.prodMk htimeCont
      have hinputMaps : MapsTo (fun p : Plane × ℝ => (endpoint p.1, p.2 - T₁))
          (U ×ˢ Icc (0 : ℝ) (T₁ + T₂) ∩ closure splitᶜ)
          (B.neighborhood ×ˢ Icc (0 : ℝ) T₂) := by
        intro p hp
        have hxB : endpoint p.1 ∈ B.neighborhood := hp.1.1.2
        rw [hsplitCompClosure] at hp
        have htT₁ : T₁ ≤ p.2 := hp.2.2
        have hsum : p.2 ≤ T₁ + T₂ := hp.1.2.2
        exact ⟨hxB, ⟨by linarith, by linarith⟩⟩
      change ContinuousOn (B.flow ∘ fun p : Plane × ℝ => (endpoint p.1, p.2 - T₁))
        (U ×ˢ Icc (0 : ℝ) (T₁ + T₂) ∩ closure splitᶜ)
      exact B.flow_continuous.comp hinputCont hinputMaps
  have hHinitial : ∀ x ∈ U, H (x, 0) = x := by
    intro x hx
    have hzero : (0 : ℝ) ≤ T₁ := hT₁
    simp [H, left, hzero, A.flow_initial x (hDomainSubset hx)]
  have hHreference : ∀ t ∈ Icc (0 : ℝ) (T₁ + T₂), H (γ 0, t) = γ t := by
    intro t ht
    by_cases hleft : t ≤ T₁
    · have htA : t ∈ Icc (0 : ℝ) T₁ := ⟨ht.1, hleft⟩
      simp [H, left, hleft, A.flow_reference t htA]
    · have htB : t - T₁ ∈ Icc (0 : ℝ) T₂ := by
        have htgt : T₁ < t := lt_of_not_ge hleft
        constructor
        · exact le_of_lt (sub_pos.mpr htgt)
        · linarith [ht.2]
      have hendpoint : endpoint (γ 0) = γ T₁ := hEndpointBase
      have hbaseB := B.flow_reference (t - T₁) htB
      have hsum : T₁ + (t - T₁) = t := by ring
      simp only [H, hleft, right]
      rw [hendpoint]
      simpa [hsum] using hbaseB
  have hHderiv : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) (T₁ + T₂),
      HasDerivAt (fun s => H (x, s)) (V.toFun (H (x, t))) t := by
    intro x hx t ht
    by_cases hlt : t < T₁
    · have htA : t ∈ Icc (0 : ℝ) T₁ := ⟨ht.1, le_of_lt hlt⟩
      have hAderiv := A.flow_deriv x (hDomainSubset hx) t htA
      have heq : (fun s => H (x, s)) =ᶠ[𝓝 t] (fun s => A.flow (x, s)) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        change s < T₁ at hs
        simp [H, left, le_of_lt hs]
      have h := hAderiv.congr_of_eventuallyEq heq
      simpa [H, left, le_of_lt hlt] using h
    · by_cases hgt : T₁ < t
      · have htB : t - T₁ ∈ Icc (0 : ℝ) T₂ := by
          constructor <;> linarith [ht.2]
        have hxB : endpoint x ∈ B.neighborhood := hx.2
        have hBderiv := B.flow_deriv (endpoint x) hxB (t - T₁) htB
        have hshift : HasDerivAt (fun s : ℝ => s - T₁) 1 t := by
          simpa using (hasDerivAt_id t).sub_const T₁
        have hrightDeriv :
            HasDerivAt (fun s => B.flow (endpoint x, s - T₁))
              (V.toFun (B.flow (endpoint x, t - T₁))) t := by
          simpa [Function.comp_def] using hBderiv.scomp t hshift
        have heq : (fun s => H (x, s)) =ᶠ[𝓝 t]
            (fun s => B.flow (endpoint x, s - T₁)) := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs
          change T₁ < s at hs
          simp [H, right, not_le_of_gt hs]
        have h := hrightDeriv.congr_of_eventuallyEq heq
        simpa [H, right, not_le_of_gt hgt] using h
      · have htime : t = T₁ := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst t
        let γH : ℝ → Plane := fun s => H (x, s)
        let γL : ℝ → Plane := fun s => A.flow (x, s)
        let γR : ℝ → Plane := fun s => B.flow (endpoint x, s - T₁)
        have hleftValue : γH T₁ = γL T₁ := by
          simp [γH, γL, H, left]
        have hleftBase : γL T₁ = endpoint x := rfl
        have hBinitial : B.flow (endpoint x, 0) = endpoint x :=
          B.flow_initial (endpoint x) hx.2
        have hrightBase : γR T₁ = endpoint x := by
          dsimp [γR]
          rw [sub_self, hBinitial]
        have hrightValue : γH T₁ = γR T₁ := hleftValue.trans (hleftBase.trans hrightBase.symm)
        have hleftDeriv := A.flow_deriv x (hDomainSubset hx) T₁
          ⟨hT₁, le_rfl⟩
        have hleftEq : γH =ᶠ[𝓝[Iic T₁] T₁] γL := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          change s ≤ T₁ at hs
          simp [γH, γL, H, left, hs]
        have hleftWithin : HasDerivWithinAt γH (V.toFun (γH T₁)) (Iic T₁) T₁ := by
          have h := hleftDeriv.hasDerivWithinAt.congr_of_eventuallyEq hleftEq hleftValue
          simpa [hleftValue] using h
        have hBzero := B.flow_deriv (endpoint x) hx.2 0 ⟨le_rfl, hT₂⟩
        have hshift : HasDerivAt (fun s : ℝ => s - T₁) 1 T₁ := by
          simpa using (hasDerivAt_id T₁).sub_const T₁
        have hrightDeriv : HasDerivAt γR (V.toFun (γR T₁)) T₁ := by
          have h := HasDerivAt.scomp_of_eq T₁ hBzero hshift (by simp)
          simpa [γR, Function.comp_def, hBinitial] using h
        have hrightEq : γH =ᶠ[𝓝[Ici T₁] T₁] γR := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          change T₁ ≤ s at hs
          by_cases hseam : s = T₁
          · subst s
            exact hrightValue
          · have hslt : T₁ < s := lt_of_le_of_ne hs (Ne.symm hseam)
            simp [γH, γR, H, right, not_le_of_gt hslt]
        have hrightWithin : HasDerivWithinAt γH (V.toFun (γH T₁)) (Ici T₁) T₁ := by
          have h := hrightDeriv.hasDerivWithinAt.congr_of_eventuallyEq hrightEq hrightValue
          simpa [hrightValue] using h
        have hsets : Iic T₁ ∪ Ici T₁ = (Set.univ : Set ℝ) := by
          ext s
          simp
        have hunion : HasDerivWithinAt γH (V.toFun (γH T₁)) Set.univ T₁ := by
          simpa [hsets] using hleftWithin.union hrightWithin
        have hglobal := hunion.hasDerivAt univ_mem
        simpa [γH] using hglobal
  refine ⟨U, hUmem, hUcenter, add_nonneg hT₁ hT₂, H, hHcontinuous,
    hHinitial, hHreference, hHderiv⟩

/-- At the end of a positive second segment, the concatenated tube is the second tube applied to
the first tube's endpoint. -/
theorem append_flow_endpoint {γ : ℝ → Plane} {T₁ T₂ : ℝ}
    {V : PolynomialVectorField}
    (A : ContinuousFlowTube V γ T₁)
    (B : ContinuousFlowTube V (fun t => γ (T₁ + t)) T₂)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 < T₂) (x : Plane) :
    (A.append B hT₁ hT₂.le).flow (x, T₁ + T₂) =
      B.flow (A.flow (x, T₁), T₂) := by
  classical
  simp [append, show ¬ T₁ + T₂ ≤ T₁ by linarith, add_sub_cancel_left]

/-- A positive-time analytic flow chart gives a continuous trajectory family along its reference
solution segment. -/
def of_chart_containing_reference
    {V : PolynomialVectorField} {γ : ℝ → Plane} {s T : ℝ} {x₀ : Plane}
    (hγ : IsSolution V γ)
    (C : PositiveAnalyticFlowChart V x₀) (hstart : γ s ∈ C.stateNeighborhood)
    (hT : 0 < T) (hTle : T ≤ C.timeRadius) :
    ContinuousFlowTube V (fun t => γ (s + t)) T := by
  let ψ : Plane × ℝ → Plane := fun p => C.flow (p.2, p.1)
  let U : Set Plane := C.stateNeighborhood
  have hUmem : U ∈ 𝓝 (γ (s + 0)) := by
    simpa [U] using C.stateNeighborhood_open.mem_nhds hstart
  have hUcenter : γ (s + 0) ∈ U := by
    simpa [U] using hstart
  have hCcontinuous : ContinuousOn C.flow (Icc (0 : ℝ) T ×ˢ U) := by
    intro p hp
    apply (C.flow_analytic p ?_).continuousAt.continuousWithinAt
    exact ⟨⟨hp.1.1, hp.1.2.trans hTle⟩, hp.2⟩
  have hswapContinuous : ContinuousOn (fun p : Plane × ℝ => (p.2, p.1))
      (U ×ˢ Icc (0 : ℝ) T) := continuousOn_snd.prodMk continuousOn_fst
  have hswapMaps : MapsTo (fun p : Plane × ℝ => (p.2, p.1))
      (U ×ˢ Icc (0 : ℝ) T) (Icc (0 : ℝ) T ×ˢ U) := by
    intro p hp
    exact ⟨hp.2, hp.1⟩
  have hψcontinuous : ContinuousOn ψ (U ×ˢ Icc (0 : ℝ) T) := by
    change ContinuousOn (C.flow ∘ fun p : Plane × ℝ => (p.2, p.1))
      (U ×ˢ Icc (0 : ℝ) T)
    exact hCcontinuous.comp hswapContinuous hswapMaps
  have hψinitial : ∀ x ∈ U, ψ (x, 0) = x := by
    intro x hx
    exact C.flow_initial x hx
  have hψreference : ∀ t ∈ Icc (0 : ℝ) T,
      ψ (γ (s + 0), t) = γ (s + t) := by
    intro t ht
    have htChart : t ∈ Icc (0 : ℝ) C.timeRadius := ⟨ht.1, ht.2.trans hTle⟩
    have hmatch := C.matches_solution
      (V.contDiff.of_le (by norm_num)) hγ hstart htChart
    simpa [ψ] using hmatch
  have hψderiv : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun u => ψ (x, u)) (V.toFun (ψ (x, t))) t := by
    intro x hx t ht
    have htChart : t ∈ Icc (0 : ℝ) C.timeRadius := ⟨ht.1, ht.2.trans hTle⟩
    simpa [ψ] using C.flow_deriv x hx t htChart
  exact ⟨U, hUmem, hUcenter, le_of_lt hT, ψ, hψcontinuous, hψinitial,
    hψreference, hψderiv⟩

/-- A chart centered at the reference point is a special case of a chart containing it. -/
def of_positive_analytic_chart
    {V : PolynomialVectorField} {γ : ℝ → Plane} {s T : ℝ}
    (hγ : IsSolution V γ)
    (C : PositiveAnalyticFlowChart V (γ s))
    (hT : 0 < T) (hTle : T ≤ C.timeRadius) :
    ContinuousFlowTube V (fun t => γ (s + t)) T :=
  of_chart_containing_reference hγ C C.center_mem hT hTle

end ContinuousFlowTube

/-- Restrict a local analytic flow chart to the zero-length interval at a reference point. -/
def ContinuousFlowTube.of_chart_zero_duration
    {V : PolynomialVectorField} {γ : ℝ → Plane} {s : ℝ} {x₀ : Plane}
    (C : PositiveAnalyticFlowChart V x₀) (hstart : γ s ∈ C.stateNeighborhood) :
    ContinuousFlowTube V (fun t => γ (s + t)) 0 := by
  let U := C.stateNeighborhood
  let ψ : Plane × ℝ → Plane := fun p => C.flow (p.2, p.1)
  have hUmem : U ∈ 𝓝 (γ (s + 0)) := by
    simpa [U] using C.stateNeighborhood_open.mem_nhds hstart
  have hUcenter : γ (s + 0) ∈ U := by
    simpa [U] using hstart
  have hCcontinuous : ContinuousOn C.flow (Icc (0 : ℝ) 0 ×ˢ U) := by
    intro p hp
    apply (C.flow_analytic p ?_).continuousAt.continuousWithinAt
    exact ⟨⟨hp.1.1, hp.1.2.trans C.timeRadius_pos.le⟩, hp.2⟩
  have hswapContinuous : ContinuousOn (fun p : Plane × ℝ => (p.2, p.1))
      (U ×ˢ Icc (0 : ℝ) 0) := continuousOn_snd.prodMk continuousOn_fst
  have hswapMaps : MapsTo (fun p : Plane × ℝ => (p.2, p.1))
      (U ×ˢ Icc (0 : ℝ) 0) (Icc (0 : ℝ) 0 ×ˢ U) := by
    intro p hp
    exact ⟨hp.2, hp.1⟩
  have hψcontinuous : ContinuousOn ψ (U ×ˢ Icc (0 : ℝ) 0) := by
    change ContinuousOn (C.flow ∘ fun p : Plane × ℝ => (p.2, p.1))
      (U ×ˢ Icc (0 : ℝ) 0)
    exact hCcontinuous.comp hswapContinuous hswapMaps
  have hψinitial : ∀ x ∈ U, ψ (x, 0) = x := by
    intro x hx
    exact C.flow_initial x hx
  have hψreference : ∀ t ∈ Icc (0 : ℝ) 0, ψ (γ (s + 0), t) = γ (s + t) := by
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    simpa [ψ] using C.flow_initial (γ s) hstart
  have hψderiv : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 0,
      HasDerivAt (fun u => ψ (x, u)) (V.toFun (ψ (x, t))) t := by
    intro x hx t ht
    have htC : t ∈ Icc (0 : ℝ) C.timeRadius :=
      ⟨ht.1, ht.2.trans C.timeRadius_pos.le⟩
    simpa [ψ] using C.flow_deriv x hx t htC
  exact ⟨U, hUmem, hUcenter, le_rfl, ψ, hψcontinuous, hψinitial,
    hψreference, hψderiv⟩

/-- A finite analytic flow chain along a reference solution gives a continuous solution tube for
nearby initial points over the chain's full duration. -/
theorem AnalyticFlowChain.exists_continuous_tube
    {V : PolynomialVectorField} {γ : ℝ → Plane}
    (hγ : IsSolution V γ) {s : ℝ} {x y : Plane}
    (C : AnalyticFlowChain V x y) (hstart : x = γ s) :
    ∃ tube : ContinuousFlowTube V (fun t => γ (s + t)) C.duration,
      ∀ z ∈ tube.neighborhood,
        tube.flow (z, C.duration) = C.transfer z := by
  induction C with
  | nil =>
      let C₀ : PositiveAnalyticFlowChart V (γ s) :=
        Classical.choice (PolynomialVectorField.exists_positive_analytic_flow_chart V (γ s))
      let tube := ContinuousFlowTube.of_chart_zero_duration C₀ C₀.center_mem
      refine ⟨tube, ?_⟩
      intro z hz
      have hinitial := tube.flow_initial z hz
      simpa [AnalyticFlowChain.duration, AnalyticFlowChain.transfer] using hinitial
  | append init last hseg ih =>
      obtain ⟨A, hAendpoint⟩ := ih
      have hinitEnd := AnalyticFlowChain.finish_eq_of_start_eq hγ init hstart
      have hlastStart : last.start = γ (s + init.duration) := hseg.trans hinitEnd
      have hchartStart : γ (s + init.duration) ∈ last.chart.stateNeighborhood := by
        rw [← hlastStart]
        exact last.start_mem
      let shifted : ℝ → Plane := fun u => γ (s + u)
      have hshifted : IsSolution V shifted := by
        intro u
        simpa [shifted, Function.comp_def] using
          (hγ (s + u)).scomp u ((hasDerivAt_id u).const_add s)
      have hchartShifted : shifted init.duration ∈ last.chart.stateNeighborhood := by
        simpa [shifted] using hchartStart
      let B := ContinuousFlowTube.of_chart_containing_reference hshifted last.chart
        hchartShifted last.time_pos last.time_mem.2
      let tube : ContinuousFlowTube V (fun t => γ (s + t))
          (init.duration + last.time) :=
        A.append B A.duration_nonneg last.time_pos.le
      refine ⟨tube, ?_⟩
      intro z hz
      have hz' : z ∈ (A.append B A.duration_nonneg last.time_pos.le).neighborhood := by
        simpa [tube] using hz
      change z ∈ A.neighborhood ∧
        A.flow (z, init.duration) ∈ B.neighborhood at hz'
      rcases hz' with ⟨hzA, hzB⟩
      have hjoinEndpoint := ContinuousFlowTube.append_flow_endpoint A B A.duration_nonneg
        last.time_pos z
      have hprefix := hAendpoint z hzA
      have hlastMap : B.flow (init.transfer z, last.time) = last.map (init.transfer z) := by
        rfl
      calc
        tube.flow (z, init.duration + last.time) =
            (A.append B A.duration_nonneg last.time_pos.le).flow
              (z, init.duration + last.time) := rfl
        _ = B.flow (A.flow (z, init.duration), last.time) := hjoinEndpoint
        _ = B.flow (init.transfer z, last.time) := by rw [hprefix]
        _ = last.map (init.transfer z) := hlastMap
        _ = (AnalyticFlowChain.append init last hseg).transfer z := rfl

/-- The analytic period flow agrees near one return with a continuous solution tube built from the
same finite chart decomposition. -/
theorem PolynomialVectorField.exists_analytic_period_flow_with_tube
    (V : PolynomialVectorField) {γ : ℝ → Plane} {T : ℝ}
    (hγ : IsSolution V γ) (hT : 0 < T) (hperiodic : Function.Periodic γ T) :
    ∃ Φ : ℝ × Plane → Plane,
      AnalyticAt ℝ Φ (T, γ 0) ∧ Φ (T, γ 0) = γ 0 ∧
        ∃ ε : ℝ, 0 < ε ∧ ∃ tube : ContinuousFlowTube V γ (T + ε),
          ∀ᶠ p in 𝓝 (T, γ 0), Φ p = tube.flow (p.2, p.1) := by
  obtain ⟨x, x₀, δ, prechain, C, hxchart, hδpos, hδlt, hduration, hreturn⟩ :=
    V.exists_analytic_period_flow_chain hγ hT hperiodic
  let d : ℝ := prechain.duration
  have hduration : d + δ = T := by simpa [d] using hduration
  have hxbase : x = γ d := by
    simpa [d, zero_add] using
      (AnalyticFlowChain.finish_eq_of_start_eq hγ prechain rfl)
  have hdnonneg : 0 ≤ d := by simpa [d] using prechain.duration_nonneg
  let input : ℝ × Plane → ℝ × Plane := fun p =>
    (p.1 - d, prechain.transfer p.2)
  have htimeAnalytic : AnalyticAt ℝ (fun p : ℝ × Plane => p.1 - d) (T, γ 0) :=
    analyticAt_fst.sub analyticAt_const
  have hstateAnalytic : AnalyticAt ℝ
      (fun p : ℝ × Plane => prechain.transfer p.2) (T, γ 0) :=
    AnalyticAt.comp (g := prechain.transfer) (f := fun p : ℝ × Plane => p.2)
      (x := (T, γ 0)) prechain.transfer_analyticAt analyticAt_snd
  have hinput : AnalyticAt ℝ input (T, γ 0) := by
    change AnalyticAt ℝ
      (fun p : ℝ × Plane => (p.1 - d, prechain.transfer p.2)) (T, γ 0)
    exact htimeAnalytic.prod hstateAnalytic
  have hTminus : T - d = δ := by linarith [hduration]
  have hinputBase : input (T, γ 0) = (δ, x) := by
    change (T - d, prechain.transfer (γ 0)) = (δ, x)
    exact Prod.ext hTminus prechain.transfer_base
  have hlastAnalytic : AnalyticAt ℝ C.flow (δ, x) :=
    C.flow_analytic (δ, x) ⟨⟨hδpos.le, hδlt.le⟩, hxchart⟩
  have houter : AnalyticAt ℝ C.flow (input (T, γ 0)) := by
    rw [hinputBase]
    exact hlastAnalytic
  let Φ : ℝ × Plane → Plane := fun p => C.flow (input p)
  have hΦ : AnalyticAt ℝ Φ (T, γ 0) := by
    change AnalyticAt ℝ (C.flow ∘ input) (T, γ 0)
    exact AnalyticAt.comp (g := C.flow) (f := input) (x := (T, γ 0)) houter hinput
  have hΦbase : Φ (T, γ 0) = γ 0 := by
    dsimp [Φ, input]
    rw [hTminus, prechain.transfer_base]
    exact hreturn
  let ε : ℝ := min δ (C.timeRadius - δ) / 2
  have hε : 0 < ε := half_pos (lt_min hδpos (sub_pos.mpr hδlt))
  have hεδ : ε < δ := by
    dsimp [ε]
    exact (half_lt_self (lt_min hδpos (sub_pos.mpr hδlt))).trans_le (min_le_left _ _)
  have hεgap : ε < C.timeRadius - δ := by
    dsimp [ε]
    exact (half_lt_self (lt_min hδpos (sub_pos.mpr hδlt))).trans_le (min_le_right _ _)
  have hstartC : γ d ∈ C.stateNeighborhood := by
    rw [← hxbase]
    exact hxchart
  have hBtime : 0 < δ + ε := add_pos hδpos hε
  have hBtimeLe : δ + ε ≤ C.timeRadius := by linarith
  obtain ⟨A0, hA0endpoint⟩ :=
    AnalyticFlowChain.exists_continuous_tube hγ (s := 0) prechain rfl
  have hγzero : (fun t => γ (0 + t)) = γ := by
    funext t
    simp
  let A : ContinuousFlowTube V γ d := {
    neighborhood := A0.neighborhood
    neighborhood_mem := by simpa [hγzero] using A0.neighborhood_mem
    center_mem := by simpa [hγzero] using A0.center_mem
    duration_nonneg := A0.duration_nonneg
    flow := A0.flow
    flow_continuous := A0.flow_continuous
    flow_initial := A0.flow_initial
    flow_reference := by
      intro t ht
      simpa [hγzero] using A0.flow_reference t ht
    flow_deriv := A0.flow_deriv }
  have hAendpoint : ∀ z ∈ A.neighborhood, A.flow (z, d) = prechain.transfer z := by
    intro z hz
    exact hA0endpoint z hz
  let B : ContinuousFlowTube V (fun t => γ (d + t)) (δ + ε) :=
    ContinuousFlowTube.of_chart_containing_reference hγ C hstartC hBtime hBtimeLe
  let joined := A.append B A.duration_nonneg hBtime.le
  have hjoinedDuration : d + (δ + ε) = T + ε := by linarith [hduration]
  let tube : ContinuousFlowTube V γ (T + ε) := {
    neighborhood := joined.neighborhood
    neighborhood_mem := joined.neighborhood_mem
    center_mem := joined.center_mem
    duration_nonneg := by linarith [hT, hε]
    flow := joined.flow
    flow_continuous := by
      simpa only [← hjoinedDuration] using joined.flow_continuous
    flow_initial := joined.flow_initial
    flow_reference := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) (d + (δ + ε)) := by
        simpa only [← hjoinedDuration] using ht
      exact joined.flow_reference t ht'
    flow_deriv := by
      intro z hz t ht
      have ht' : t ∈ Icc (0 : ℝ) (d + (δ + ε)) := by
        simpa only [← hjoinedDuration] using ht
      exact joined.flow_deriv z hz t ht' }
  have hwindow : Ioo (T - ε) (T + ε) ∈ 𝓝 T :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have htimeNear : {p : ℝ × Plane | p.1 ∈ Ioo (T - ε) (T + ε)} ∈ 𝓝 (T, γ 0) :=
    continuousAt_fst.eventually_mem hwindow
  have hstateNear : {p : ℝ × Plane | p.2 ∈ tube.neighborhood} ∈ 𝓝 (T, γ 0) :=
    continuousAt_snd.eventually_mem tube.neighborhood_mem
  have hnear : ∀ᶠ p in 𝓝 (T, γ 0), Φ p = tube.flow (p.2, p.1) := by
    filter_upwards [htimeNear, hstateNear] with p hpt hpz
    have htimegt : d < p.1 := by
      have hlow : d < T - ε := by linarith [hduration, hεδ]
      exact hlow.trans hpt.1
    have hz : p.2 ∈ (A.append B A.duration_nonneg hBtime.le).neighborhood := by
      change p.2 ∈ joined.neighborhood at hpz
      exact hpz
    change p.2 ∈ A.neighborhood ∧ A.flow (p.2, d) ∈ B.neighborhood at hz
    have happend : tube.flow (p.2, p.1) = B.flow (A.flow (p.2, d), p.1 - d) := by
      change (if p.1 ≤ d then A.flow (p.2, p.1)
        else B.flow (A.flow (p.2, d), p.1 - d)) = _
      simp [not_le_of_gt htimegt]
    have hBflow : B.flow (A.flow (p.2, d), p.1 - d) =
        C.flow (p.1 - d, prechain.transfer p.2) := by
      rw [hAendpoint p.2 hz.1]
      rfl
    dsimp [Φ, input]
    rw [happend, hBflow]
  exact ⟨Φ, hΦ, hΦbase, ε, hε, tube, hnear⟩

/-- A periodic solution admits a continuous family of trajectories for all nearby initial points
over one full period. -/
theorem PolynomialVectorField.exists_continuous_period_tube
    (V : PolynomialVectorField) {γ : ℝ → Plane} {T : ℝ}
    (hγ : IsSolution V γ) (hT : 0 < T) (hperiodic : Function.Periodic γ T) :
    Nonempty (ContinuousFlowTube V γ T) := by
  let orbit : Set Plane := Set.range γ
  have horbitCompact : IsCompact orbit := periodicOrbit_isCompact hγ hT hperiodic
  let chart : ∀ x : orbit, PositiveAnalyticFlowChart V x.1 := fun x =>
    Classical.choice (PolynomialVectorField.exists_positive_analytic_flow_chart V x.1)
  let coverU : orbit → Set Plane := fun x => (chart x).stateNeighborhood
  have hcoverOpen : ∀ x, IsOpen (coverU x) := fun x => (chart x).stateNeighborhood_open
  have hcover : orbit ⊆ ⋃ x : orbit, coverU x := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, (chart ⟨x, hx⟩).center_mem⟩
  obtain ⟨cover, hfiniteCover⟩ :=
    horbitCompact.elim_finite_subcover coverU hcoverOpen hcover
  have hzeroCover := hfiniteCover (show γ 0 ∈ orbit from ⟨0, rfl⟩)
  obtain ⟨c₀, hc₀, -⟩ := Set.mem_iUnion₂.mp hzeroCover
  have hcoverNonempty : cover.Nonempty := ⟨c₀, hc₀⟩
  let minTime := cover.inf' hcoverNonempty (fun c => (chart c).timeRadius)
  have hminTime : 0 < minTime := by
    rw [Finset.lt_inf'_iff]
    intro c hc
    exact (chart c).timeRadius_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (T / minTime)
  have hNposReal : 0 < (N : ℝ) := by
    have hratio : 0 < T / minTime := div_pos hT hminTime
    linarith
  have hNpos : 0 < N := by exact_mod_cast hNposReal
  let step : ℝ := T / (N : ℝ)
  have hstepPos : 0 < step := div_pos hT hNposReal
  have hprod : T < minTime * (N : ℝ) := by
    have := (div_lt_iff₀ hminTime).1 hN
    simpa [mul_comm] using this
  have hstepLt : step < minTime := (div_lt_iff₀ hNposReal).2 hprod
  have hstepN : step * (N : ℝ) = T := by
    dsimp [step]
    exact div_mul_cancel₀ T (by exact_mod_cast (Nat.ne_of_gt hNpos))
  let time (n : ℕ) : ℝ := step * (n : ℝ)
  have htimeSucc (n : ℕ) : time (n + 1) = time n + step := by
    simp [time, Nat.cast_add, mul_add, add_comm]
  let coverWitness (n : ℕ) :=
    Set.mem_iUnion₂.mp (hfiniteCover (show γ (time n) ∈ orbit from ⟨time n, rfl⟩))
  let coverPoint (n : ℕ) : orbit := Classical.choose (coverWitness n)
  have hcoverPoint (n : ℕ) : coverPoint n ∈ cover :=
    (Classical.choose_spec (coverWitness n)).1
  have hpointCovered (n : ℕ) : γ (time n) ∈ coverU (coverPoint n) :=
    (Classical.choose_spec (coverWitness n)).2
  let chartAt (n : ℕ) := chart (coverPoint n)
  have hchartRadius (n : ℕ) (hn : n < N) : step < (chartAt n).timeRadius := by
    exact hstepLt.trans_le (Finset.inf'_le _ (hcoverPoint n))
  let localTube (n : ℕ) (hn : n < N) :
      ContinuousFlowTube V (fun t => γ (time n + t)) step :=
    ContinuousFlowTube.of_chart_containing_reference hγ (chartAt n) (hpointCovered n) hstepPos
      (le_of_lt (hchartRadius n hn))
  have htime0 : time 0 = 0 := by simp [time]
  have htimeN : time N = T := by
    dsimp [time]
    exact hstepN
  have hbuild : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      Nonempty (ContinuousFlowTube V γ (time n)) := by
    intro n
    induction n with
    | zero =>
        intro hn _
        omega
    | succ n ih =>
        intro hn1 hnN
        have hnlt : n < N := by omega
        let B := localTube n hnlt
        by_cases hn0 : n = 0
        · subst n
          exact ⟨by simpa [time] using B⟩
        · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
          obtain ⟨A⟩ := ih (by omega) (Nat.le_of_lt hnlt)
          have htimepos : 0 < time n := by
            dsimp [time]
            exact mul_pos hstepPos (by exact_mod_cast hnpos)
          have hjoined := A.append B htimepos.le (le_of_lt hstepPos)
          exact ⟨by simpa [htimeSucc] using hjoined⟩
  obtain ⟨tube⟩ := hbuild N hNpos (le_rfl)
  exact ⟨by simpa [htimeN] using tube⟩

/-- A periodic solution has a nearby solution family on a slightly longer interval than one
period. -/
theorem PolynomialVectorField.exists_continuous_extended_period_tube
    (V : PolynomialVectorField) {γ : ℝ → Plane} {T : ℝ}
    (hγ : IsSolution V γ) (hT : 0 < T) (hperiodic : Function.Periodic γ T) :
    ∃ ε : ℝ, 0 < ε ∧ Nonempty (ContinuousFlowTube V γ (T + ε)) := by
  obtain ⟨A⟩ := V.exists_continuous_period_tube hγ hT hperiodic
  let C : PositiveAnalyticFlowChart V (γ T) :=
    Classical.choice (PolynomialVectorField.exists_positive_analytic_flow_chart V (γ T))
  let ε := C.timeRadius / 2
  have hε : 0 < ε := half_pos C.timeRadius_pos
  have hεle : ε ≤ C.timeRadius := by
    dsimp [ε]
    linarith [C.timeRadius_pos]
  let B : ContinuousFlowTube V (fun t => γ (T + t)) ε :=
    ContinuousFlowTube.of_chart_containing_reference hγ C C.center_mem hε hεle
  have hjoined := ContinuousFlowTube.append A B hT.le (le_of_lt hε)
  exact ⟨ε, hε, ⟨hjoined⟩⟩

end Hilbert16.Flows
