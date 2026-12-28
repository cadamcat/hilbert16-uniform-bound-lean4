import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeNormal
import Hilbert16.MixedLayers.FastRecipe
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private theorem isOpen_fastEndpointOrdinaryRoom (S : MixedSpec) {rv reta : ℝ} :
    IsOpen (fastEndpointOrdinaryRoom S rv reta) := by
  have hEq : fastEndpointOrdinaryRoom S rv reta =
      Metric.ball (S.stateCenter : ℂ) rv ×ˢ
        Metric.ball (complexify S.parameterCenter) reta := by
    ext y
    simp [fastEndpointOrdinaryRoom, Metric.mem_ball, dist_eq_norm]
  rw [hEq]
  exact Metric.isOpen_ball.prod Metric.isOpen_ball

private theorem iteratedDeriv_fst_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (ℂ × E)} (hW : IsOpen W) {G : ℂ × E → ℂ}
    (hG : AnalyticOnNhd ℂ G W) (x : E) (hx : (0, x) ∈ W) (j : ℕ) :
    iteratedDeriv j (fun z => G (z, x)) 0 =
      iteratedFDeriv ℂ j G (0, x) (fun _ => (1, 0)) := by
  let a : ℂ × E := (0, x)
  let S : Set (ℂ × E) := (fun z : ℂ × E => z + a) ⁻¹' W
  let L : ℂ →L[ℂ] ℂ × E := ContinuousLinearMap.inl ℂ ℂ E
  let T : ℂ × E → ℂ := fun z => G (z + a)
  have hSopen : IsOpen S := by
    change IsOpen ((fun z : ℂ × E => z + a) ⁻¹' W)
    exact hW.preimage (continuous_id.add continuous_const)
  have hPreopen : IsOpen (L ⁻¹' S) := hSopen.preimage L.continuous
  have haS : (0 : ℂ × E) ∈ S := by
    change (0 : ℂ × E) + a ∈ W
    simpa [a] using hx
  have hL0 : L 0 ∈ S := by
    change L 0 + a ∈ W
    simpa [L, a] using hx
  have hT : ContDiffOn ℂ j T S := by
    intro z hz
    have hzW : z + a ∈ W := hz
    have hshift : AnalyticAt ℂ (fun y : ℂ × E => y + a) z := by fun_prop
    have hanalytic : AnalyticAt ℂ T z := by
      change AnalyticAt ℂ (G ∘ fun y : ℂ × E => y + a) z
      exact AnalyticAt.comp (f := fun y : ℂ × E => y + a) (hG (z + a) hzW) hshift
    exact hanalytic.contDiffAt.contDiffWithinAt
  have hcomp := L.iteratedFDerivWithin_comp_right (f := T) hT hSopen.uniqueDiffOn
    hPreopen.uniqueDiffOn hL0 (i := j) le_rfl
  have hTwithin :
      iteratedFDerivWithin ℂ j T S (0, 0) = iteratedFDeriv ℂ j T (0, 0) :=
    iteratedFDerivWithin_of_isOpen j hSopen (x := (0, 0)) (by
      change (0 : ℂ × E) + a ∈ W
      simpa [a] using hx)
  have hLinewithin :
      iteratedFDerivWithin ℂ j (T ∘ L) (L ⁻¹' S) 0 =
        iteratedFDeriv ℂ j (T ∘ L) 0 :=
    iteratedFDerivWithin_of_isOpen j hPreopen (x := 0) (by simpa using haS)
  have hEval := congrArg (fun f => f (fun _ : Fin j => (1 : ℂ))) hcomp
  have hcompEval :
      iteratedFDeriv ℂ j (T ∘ L) 0 (fun _ : Fin j => (1 : ℂ)) =
        iteratedFDeriv ℂ j T (0, 0) (fun _ : Fin j => (1, 0)) := by
    rw [← hLinewithin, ← hTwithin]
    simpa [L, ContinuousMultilinearMap.compContinuousLinearMap_apply] using hEval
  have hslice : (fun z : ℂ => G (z, x)) = T ∘ L := by
    funext z
    simp [T, L, a]
  calc
    iteratedDeriv j (fun z => G (z, x)) 0 =
        iteratedFDeriv ℂ j (fun z => G (z, x)) 0 (fun _ : Fin j => (1 : ℂ)) := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
    _ = iteratedFDeriv ℂ j (T ∘ L) 0 (fun _ : Fin j => (1 : ℂ)) := by rw [hslice]
    _ = iteratedFDeriv ℂ j T 0 (fun _ : Fin j => (1, 0)) := hcompEval
    _ = iteratedFDeriv ℂ j G (0, x) (fun _ : Fin j => (1, 0)) := by
      have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℂ) (f := G) j a (0 : ℂ × E)
      have heval := congrArg
        (fun f : ContinuousMultilinearMap ℂ (fun _ : Fin j => ℂ × E) ℂ =>
          f (fun _ : Fin j => (1, 0))) hshift
      simpa [T, a] using heval

private theorem analyticOnNhd_iteratedDeriv_fst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (ℂ × E)} (hW : IsOpen W) {G : ℂ × E → ℂ}
    (hG : AnalyticOnNhd ℂ G W) (j : ℕ) :
    AnalyticOnNhd ℂ (fun x => iteratedDeriv j (fun z => G (z, x)) 0)
      {x | (0, x) ∈ W} := by
  let A : Set E := {x | (0, x) ∈ W}
  let v : Fin j → ℂ × E := fun _ => (1, 0)
  let ev : (ContinuousMultilinearMap ℂ (fun _ : Fin j => ℂ × E) ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => f v
        map_add' := by intro f g; simp
        map_smul' := by intro c f; simp }
      (∏ i, ‖v i‖) (by intro f; simpa [mul_comm] using (f.le_opNorm v))
  have hAopen : IsOpen A := by
    change IsOpen ((fun x : E => ((0 : ℂ), x)) ⁻¹' W)
    exact hW.preimage (ContinuousLinearMap.inr ℂ ℂ E).continuous
  have hder : AnalyticOnNhd ℂ
      (fun y : ℂ × E => iteratedFDeriv ℂ j G y v) W := by
    have hc := ev.comp_analyticOnNhd (hG.iteratedFDeriv_of_isOpen hW j)
    have hEq : W.EqOn (fun y : ℂ × E => ev (iteratedFDeriv ℂ j G y))
        (fun y => iteratedFDeriv ℂ j G y v) := by
      intro y hy
      simp [ev, LinearMap.mkContinuous_apply]
    exact AnalyticOnNhd.congr hW hc hEq
  have hpair : AnalyticOnNhd ℂ (fun x : E => ((0 : ℂ), x)) A := by
    have hp := (ContinuousLinearMap.inr ℂ ℂ E).analyticOnNhd (s := A)
    have hpEq : A.EqOn (fun x : E => ContinuousLinearMap.inr ℂ ℂ E x)
        (fun x => ((0 : ℂ), x)) := by
      intro x hx
      simp [ContinuousLinearMap.inr_apply]
    exact AnalyticOnNhd.congr hAopen hp hpEq
  have hcomp := hder.comp hpair (by intro x hx; exact hx)
  have hEq : A.EqOn (fun x : E => iteratedFDeriv ℂ j G (0, x) v)
      (fun x => iteratedDeriv j (fun z => G (z, x)) 0) := by
    intro x hx
    exact (iteratedDeriv_fst_slice hW hG x hx j).symm
  have hcomp' : AnalyticOnNhd ℂ
      (fun x : E => iteratedFDeriv ℂ j G (0, x) v) A := by
    simpa [A, Function.comp_def] using hcomp
  exact AnalyticOnNhd.congr hAopen hcomp' hEq

private theorem eventuallyEq_iteratedDeriv_eq
    {f g : ℂ → ℂ} {x : ℂ} (hfg : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedDeriv n f x = iteratedDeriv n g x := by
  have hiter : ∀ n, iteratedDeriv n f =ᶠ[𝓝 x] iteratedDeriv n g := by
    intro n
    induction n with
    | zero => simpa [iteratedDeriv_zero] using hfg
    | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv
  exact (hiter n).eq_of_nhds

/-- Inverse-slope normality of the endpoint factors on fixed radii gives the fixed-degree coefficient
datum. Source: `08-mixed.tex:1084–1118,1130–1135`. -/
theorem fastEndpointCoefficientData_of_normal (S : MixedSpec) (degree ell q : ℕ) (rE rv reta : ℝ)
    (hE : 0 < rE) (hv : 0 < rv) (heta : 0 < reta)
    (hN : InverseSlopeNormal S
      (fun μ : MixedFastIndex S × MixedFastIndex S => additiveFastDegree μ.1 + additiveFastDegree μ.2)
      rE rv reta (fun μ c y => fastEndpointFactor S degree ell μ.1 μ.2 y.2 y.1 c)) :
    Nonempty (FastEndpointCoefficientData S degree ell q rE rv reta) := by
  classical
  obtain ⟨B, hBnonneg, hBsum, hBbound⟩ := hN.2 q
  have hroomOpen : IsOpen (fastEndpointOrdinaryRoom S rv reta) :=
    isOpen_fastEndpointOrdinaryRoom S
  have hanalytic : ∀ μ,
      AnalyticOnNhd ℂ (fastEndpointInfinityCoefficient S degree ell q μ)
        (fastEndpointOrdinaryRoom S rv reta) := by
    intro μ
    obtain ⟨rho, hrho, g, hg, hidentity⟩ := hN.1 μ
    let U := fastEndpointOrdinaryRoom S rv reta
    let W : Set (ℂ × FastEndpointOrdinaryPoint S) := Metric.ball 0 rho ×ˢ U
    have hWopen : IsOpen W := Metric.isOpen_ball.prod hroomOpen
    have hdomain : {y : FastEndpointOrdinaryPoint S | ((0 : ℂ), y) ∈ W} = U := by
      ext y
      simp [W, U, hrho]
    have hslice : AnalyticOnNhd ℂ
        (fun y : FastEndpointOrdinaryPoint S => iteratedDeriv q (fun h => g (h, y)) 0) U := by
      have htmp := analyticOnNhd_iteratedDeriv_fst hWopen hg q
      simpa [hdomain] using htmp
    have hdiv : AnalyticOnNhd ℂ
        (fun y : FastEndpointOrdinaryPoint S =>
          iteratedDeriv q (fun h => g (h, y)) 0 / (q.factorial : ℂ)) U := by
      refine hslice.div
        (analyticOnNhd_const : AnalyticOnNhd ℂ
          (fun _ : FastEndpointOrdinaryPoint S => (q.factorial : ℂ)) U) ?_
      intro y hy
      exact_mod_cast q.factorial_ne_zero
    have heq : U.EqOn (fastEndpointInfinityCoefficient S degree ell q μ)
        (fun y : FastEndpointOrdinaryPoint S =>
          iteratedDeriv q (fun h => g (h, y)) 0 / (q.factorial : ℂ)) := by
      intro y hy
      let f : ℂ → ℂ := fun c => fastEndpointFactor S degree ell μ.1 μ.2 y.2 y.1 c
      have hcont : ContinuousAt (fun h : ℂ => g (h, y)) 0 := by
        have h0 : (0 : ℂ) ∈ Metric.ball 0 rho := Metric.mem_ball_self hrho
        have hp : ContinuousAt (fun h : ℂ => (h, y)) 0 := by fun_prop
        exact ContinuousAt.comp (g := g) (f := fun h : ℂ => (h, y))
          (hg (0, y) ⟨h0, hy⟩).continuousAt hp
      have hEq : (fun z : ℂ => f z⁻¹) =ᶠ[𝓝[≠] (0 : ℂ)]
          (fun z => g (z, y)) := by
        have hball : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball 0 rho :=
          Filter.Eventually.filter_mono inf_le_left (Metric.ball_mem_nhds 0 hrho)
        filter_upwards [hball, eventually_mem_nhdsWithin] with z hz hne
        have hz0 : z ≠ 0 := by simpa using hne
        exact (hidentity z y hz hz0 hy).symm
      have hlim : Filter.limUnder (𝓝[≠] (0 : ℂ)) (fun z => f z⁻¹) = g (0, y) := by
        have htend : Tendsto (fun z : ℂ => f z⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 (g (0, y))) :=
          hcont.tendsto.mono_left inf_le_left |>.congr' hEq.symm
        exact htend.limUnder_eq
      have hext : fastInfinityExtension f =ᶠ[𝓝 (0 : ℂ)] (fun h => g (h, y)) := by
        filter_upwards [Metric.ball_mem_nhds 0 hrho] with h hh
        by_cases h0 : h = 0
        · subst h
          have hzero : fastInfinityExtension f 0 = g (0, y) := by
            simpa [fastInfinityExtension, f] using hlim
          simpa using hzero
        · have hnonzero : fastInfinityExtension f h = f h⁻¹ := by
            simp [fastInfinityExtension, h0]
          rw [hnonzero]
          exact (hidentity h y hh h0 hy).symm
      have hderiv := eventuallyEq_iteratedDeriv_eq hext q
      unfold fastEndpointInfinityCoefficient
      change iteratedDeriv q (fastInfinityExtension f) 0 / (q.factorial : ℂ) = _
      rw [hderiv]
    exact AnalyticOnNhd.congr hroomOpen hdiv heq.symm
  refine ⟨{
    amplitude_positive := hE
    state_positive := hv
    parameter_positive := heta
    majorant := B
    nonnegative := hBnonneg
    summable := hBsum
    analytic := hanalytic
    bounded := ?_
  }⟩
  intro μ y hy
  simpa [fastEndpointInfinityCoefficient] using hBbound μ y hy

end Hilbert16.MixedLayers
