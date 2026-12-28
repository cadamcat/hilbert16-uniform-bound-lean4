import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Complex local identity from agreement on real inputs

Source: `08-mixed.tex:1381–1405`. -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The real inclusion into the complexes has derivative one. -/
private theorem terminal_hasDerivAt_ofRealCLM_coe :
    HasDerivAt (⇑Complex.ofRealCLM) 1 (0 : ℝ) := by
  have h2 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))
  simpa [Complex.ofRealCLM_apply, Complex.ofReal_one] using h2

/-- Restricting a complex-differentiable function to the real line through `x` in direction `v`
gives derivative `f' v` at `0`. -/
private theorem terminal_hasDerivAt_real_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {f' : E →L[ℂ] F} {x v : E}
    (h : HasFDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => f (x + (Complex.ofRealCLM t) • v)) (f' v) 0 := by
  have hsm : HasDerivAt (fun t : ℝ => (Complex.ofRealCLM t) • v) ((1 : ℂ) • v) 0 :=
    terminal_hasDerivAt_ofRealCLM_coe.smul_const v
  have hadd : HasDerivAt (fun t : ℝ => x + (Complex.ofRealCLM t) • v) ((1 : ℂ) • v) 0 :=
    hsm.const_add x
  have hxy : x = (fun t : ℝ => x + (Complex.ofRealCLM t) • v) 0 := by
    simp [Complex.ofRealCLM_apply]
  have hR : HasFDerivAt f (f'.restrictScalars ℝ) x := h.restrictScalars ℝ
  have hcomp : HasDerivAt (f ∘ fun t : ℝ => x + (Complex.ofRealCLM t) • v)
      ((f'.restrictScalars ℝ) ((1 : ℂ) • v)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hR hadd hxy
  simpa [Function.comp_def, one_smul] using hcomp

/-- First derivatives agree: two holomorphic functions agreeing on real points of a ball have equal
complex derivatives at a real point of the ball. -/
private theorem terminal_fderiv_agree_of_real_agree {n : ℕ} {c : ComplexSpace n} {r : ℝ}
    {x₀ : Space n} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {F G : ComplexSpace n → M}
    {F' G' : ComplexSpace n →L[ℂ] M}
    (hF : HasFDerivAt F F' (fun j => ((x₀ j : ℝ) : ℂ)))
    (hG : HasFDerivAt G G' (fun j => ((x₀ j : ℝ) : ℂ)))
    (hmem : (fun j => ((x₀ j : ℝ) : ℂ)) ∈ Metric.ball c r)
    (hagree : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
      F (fun j => ((x j : ℝ) : ℂ)) = G (fun j => ((x j : ℝ) : ℂ))) :
    F' = G' := by
  have hdir : ∀ i : Fin n,
      F' (Pi.single i 1) = G' (Pi.single i 1) := by
    intro i
    set s : Space n := Pi.single i 1 with hs
    set y : ℝ → Space n := fun t j => x₀ j + t * s j with hy
    have hcast : ∀ t : ℝ, (fun j => (((y t j : ℝ)) : ℂ)) =
        (fun j => ((x₀ j : ℝ) : ℂ)) + (Complex.ofRealCLM t) • Pi.single i (1 : ℂ) := by
      intro t
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply]
      by_cases hj : j = i
      · subst hj
        simp only [hy, hs, Pi.single_eq_same]
        push_cast
        ring
      · simp only [hy, hs, Pi.single_eq_of_ne hj]
        push_cast
        ring
    have hcurve : HasDerivAt
        (fun t : ℝ => (fun j => ((x₀ j : ℝ) : ℂ)) + (Complex.ofRealCLM t) • Pi.single i (1 : ℂ))
        ((1 : ℂ) • Pi.single i (1 : ℂ)) 0 :=
      (terminal_hasDerivAt_ofRealCLM_coe.smul_const _).const_add _
    have hcont : ContinuousAt (fun t : ℝ => (fun j => (((y t j : ℝ)) : ℂ))) 0 := by
      rw [funext hcast]
      exact hcurve.continuousAt
    have hy0 : (fun j => (((y 0 j : ℝ)) : ℂ)) = (fun j => ((x₀ j : ℝ) : ℂ)) := by
      funext j
      simp [hy]
    have hmem0 : (fun j => (((y 0 j : ℝ)) : ℂ)) ∈ Metric.ball c r := by
      rw [hy0]
      exact hmem
    have hmem_ev : ∀ᶠ t in nhds (0 : ℝ),
        (fun j => (((y t j : ℝ)) : ℂ)) ∈ Metric.ball c r :=
      hcont.eventually (Metric.isOpen_ball.mem_nhds hmem0)
    have hag_ev : (fun t : ℝ => F (fun j => (((y t j : ℝ)) : ℂ))) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => G (fun j => (((y t j : ℝ)) : ℂ))) := by
      filter_upwards [hmem_ev] with t ht
      exact hagree (y t) ht
    have hfun : (fun t : ℝ => F ((fun j => ((x₀ j : ℝ) : ℂ)) +
        (Complex.ofRealCLM t) • Pi.single i (1 : ℂ)))
        = (fun t : ℝ => F (fun j => (((y t j : ℝ)) : ℂ))) := by
      funext t
      rw [hcast t]
    have hFline : HasDerivAt (fun t : ℝ => F (fun j => (((y t j : ℝ)) : ℂ)))
        (F' (Pi.single i 1)) 0 := by
      have h0 := terminal_hasDerivAt_real_line hF (v := Pi.single i (1 : ℂ))
      rwa [hfun] at h0
    have hGline : HasDerivAt (fun t : ℝ => G (fun j => (((y t j : ℝ)) : ℂ)))
        (G' (Pi.single i 1)) 0 := by
      have h0 := terminal_hasDerivAt_real_line hG (v := Pi.single i (1 : ℂ))
      have hgun : (fun t : ℝ => G ((fun j => ((x₀ j : ℝ) : ℂ)) +
          (Complex.ofRealCLM t) • Pi.single i (1 : ℂ)))
          = (fun t : ℝ => G (fun j => (((y t j : ℝ)) : ℂ))) := by
        funext t
        rw [hcast t]
      rwa [hgun] at h0
    have hGline' : HasDerivAt (fun t : ℝ => F (fun j => (((y t j : ℝ)) : ℂ)))
        (G' (Pi.single i 1)) 0 :=
      hGline.congr_of_eventuallyEq hag_ev
    exact hFline.unique hGline'
  have hexpand : ∀ L : ComplexSpace n →L[ℂ] M, ∀ v : ComplexSpace n,
      L v = ∑ i, (v i) • L (Pi.single i 1) := by
    intro L v
    have hb := (Pi.basisFun ℂ (Fin n)).sum_repr v
    conv_lhs => rw [← hb]
    simp only [map_sum, map_smul, Pi.basisFun_apply, Pi.basisFun_repr]
  apply ContinuousLinearMap.ext
  intro v
  rw [hexpand F' v, hexpand G' v]
  apply Finset.sum_congr rfl
  intro i _
  rw [hdir i]

/-- All iterated derivatives agree at a real point of a ball, to every order. -/
private theorem terminal_iteratedFDeriv_agree_of_real_agree {n : ℕ} {c : ComplexSpace n} {r : ℝ}
    {x₀ : Space n}
    (hmem : (fun j => ((x₀ j : ℝ) : ℂ)) ∈ Metric.ball c r)
    (k : ℕ) {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [CompleteSpace M]
    {Φ Ψ : ComplexSpace n → M}
    (hΦ : AnalyticOnNhd ℂ Φ (Metric.ball c r))
    (hΨ : AnalyticOnNhd ℂ Ψ (Metric.ball c r))
    (hag : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
      Φ (fun j => ((x j : ℝ) : ℂ)) = Ψ (fun j => ((x j : ℝ) : ℂ))) :
    iteratedFDeriv ℂ k Φ (fun j => ((x₀ j : ℝ) : ℂ)) =
      iteratedFDeriv ℂ k Ψ (fun j => ((x₀ j : ℝ) : ℂ)) := by
  revert M Φ Ψ hΦ hΨ hag
  induction k with
  | zero =>
    intro M _ _ _ Φ Ψ hΦ hΨ hag
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply]
    exact hag x₀ hmem
  | succ k ih =>
    intro M _ _ _ Φ Ψ hΦ hΨ hag
    have hag_deriv : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
        fderiv ℂ Φ (fun j => ((x j : ℝ) : ℂ)) =
          fderiv ℂ Ψ (fun j => ((x j : ℝ) : ℂ)) := by
      intro x hx
      exact terminal_fderiv_agree_of_real_agree
        ((hΦ _ hx).differentiableAt.hasFDerivAt)
        ((hΨ _ hx).differentiableAt.hasFDerivAt)
        hx hag
    have hIH := ih (M := ComplexSpace n →L[ℂ] M)
      (Φ := fun y => fderiv ℂ Φ y) (Ψ := fun y => fderiv ℂ Ψ y)
      hΦ.fderiv hΨ.fderiv hag_deriv
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right, hIH]

/-- Local identity theorem: two holomorphic functions agreeing on real points of a ball agree on a
complex neighbourhood of each real point of the ball. Each function is the sum of its Taylor series at
that point, and the two series coincide termwise. -/
theorem terminalAnalytic_eventuallyEq_of_real_agree {n : ℕ} {c : ComplexSpace n} {r : ℝ}
    {x₀ : Space n} {F G : ComplexSpace n → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.ball c r))
    (hGan : AnalyticOnNhd ℂ G (Metric.ball c r))
    (hmem : (fun j => ((x₀ j : ℝ) : ℂ)) ∈ Metric.ball c r)
    (hagree : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
      F (fun j => ((x j : ℝ) : ℂ)) = G (fun j => ((x j : ℝ) : ℂ))) :
    F =ᶠ[nhds (fun j => ((x₀ j : ℝ) : ℂ))] G := by
  obtain ⟨_, _, hF⟩ := hFan _ hmem
  obtain ⟨_, _, hG⟩ := hGan _ hmem
  have eF : ∀ᶠ y in nhds (0 : ComplexSpace n),
      HasSum (fun n_ => ((Nat.factorial n_ : ℂ))⁻¹ •
        iteratedFDeriv ℂ n_ F (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y))
        (F ((fun j => ((x₀ j : ℝ) : ℂ)) + y)) := by
    filter_upwards [Metric.eball_mem_nhds (0 : ComplexSpace n) hF.r_pos] with y hy
    exact hF.hasSum_iteratedFDeriv hy
  have eG : ∀ᶠ y in nhds (0 : ComplexSpace n),
      HasSum (fun n_ => ((Nat.factorial n_ : ℂ))⁻¹ •
        iteratedFDeriv ℂ n_ G (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y))
        (G ((fun j => ((x₀ j : ℝ) : ℂ)) + y)) := by
    filter_upwards [Metric.eball_mem_nhds (0 : ComplexSpace n) hG.r_pos] with y hy
    exact hG.hasSum_iteratedFDeriv hy
  have h0 : ∀ᶠ y in nhds (0 : ComplexSpace n),
      F ((fun j => ((x₀ j : ℝ) : ℂ)) + y) =
        G ((fun j => ((x₀ j : ℝ) : ℂ)) + y) := by
    filter_upwards [eF, eG] with y hFy hGy
    have hterms : ∀ n_ : ℕ, ((Nat.factorial n_ : ℂ))⁻¹ •
          iteratedFDeriv ℂ n_ F (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y) =
          ((Nat.factorial n_ : ℂ))⁻¹ •
            iteratedFDeriv ℂ n_ G (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y) := by
      intro n_
      rw [terminal_iteratedFDeriv_agree_of_real_agree hmem n_ hFan hGan hagree]
    rw [← funext hterms] at hGy
    exact hFy.unique hGy
  have hsub : Tendsto (fun z : ComplexSpace n => z - (fun j => ((x₀ j : ℝ) : ℂ)))
      (nhds (fun j => ((x₀ j : ℝ) : ℂ))) (nhds 0) := by
    have h2 : Tendsto (fun z : ComplexSpace n => z - (fun j => ((x₀ j : ℝ) : ℂ)))
        (nhds (fun j => ((x₀ j : ℝ) : ℂ)))
        (nhds ((fun j => ((x₀ j : ℝ) : ℂ)) - (fun j => ((x₀ j : ℝ) : ℂ)))) :=
      tendsto_id.sub tendsto_const_nhds
    simpa using h2
  have hshift := hsub.eventually h0
  have hfin : ∀ᶠ z in nhds (fun j => ((x₀ j : ℝ) : ℂ)), F z = G z := by
    simpa using hshift
  exact hfin


end Hilbert16.MixedLayers
