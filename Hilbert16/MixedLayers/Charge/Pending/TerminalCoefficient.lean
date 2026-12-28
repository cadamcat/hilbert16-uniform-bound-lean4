import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Pending.TerminalLeafBall
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Terminal coefficients of a charge chart on its plan rooms -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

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
private theorem terminal_eventuallyEq_of_real_agree {n : ℕ} {c : ComplexSpace n} {r : ℝ}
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

/-- The first index of a nonzero exponent tuple lies below the length of the tuple. -/
private theorem terminal_flagFirstIndex_lt {p : ℕ} {ν : Space p}
    (hpos : 0 < exponentOfCoordinates p ν) : flagFirstIndex ν < p := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < p, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra hno
    have h0 : ν = 0 := funext fun l => by
      by_contra hl
      exact hno ⟨l.val, l.isLt, hl⟩
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  unfold flagFirstIndex
  rw [dif_pos hex]
  obtain ⟨hl, -⟩ := Nat.find_spec hex
  exact hl

/-- At a band where every argument is early, the point of evaluation keeps only the ordinary part. -/
private theorem terminal_pointAt_of_early {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (x : ComplexSpace (n + k)) (h : ∀ t, P.Early j t) :
    P.pointAt j x = ((fun _ => (0 : ℂ)), complexOrdinaryPart x) := by
  simp [FlagPresentation.pointAt, h]

/-- The map `w ↦ (w, 0)` into the ordinary and free coordinates is holomorphic. -/
private theorem terminal_appendZero_analyticAt (w : ComplexSpace n) :
    AnalyticAt ℂ (fun w' : ComplexSpace n => Fin.append w' (0 : ComplexSpace k)) w := by
  refine AnalyticAt.pi fun i => ?_
  induction i using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact (ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticAt w
  | right j =>
    simp only [Fin.append_right, Pi.zero_apply]
    exact analyticAt_const

/-- The terminal value of a charge chart is holomorphic at every point of its box room: its band-`m`
extraction is evaluated at a point whose arguments are all early, hence in the extraction domain. -/
private theorem terminal_leafValue_analyticAt (X : MixedChargeChart G c₀ word A) (e : Space m)
    {w : ComplexSpace n} (hw : w ∈ X.boxRoom) : AnalyticAt ℂ (X.leafValue e) w := by
  by_cases hν : 0 ≤ mixedLeadCharge A e
  · have hfun : X.leafValue e = fun w' =>
        (X.pres _ hν).extract m le_rfl e (Fin.append w' (0 : ComplexSpace k)) := by
      funext w'
      simp only [MixedChargeChart.leafValue, dif_pos hν]
    have hord : complexOrdinaryPart (Fin.append w (0 : ComplexSpace k)) = w := by
      funext i
      exact Fin.append_left w 0 i
    have hearly : ∀ t, (X.pres _ hν).Early m t := fun t =>
      terminal_flagFirstIndex_lt ((X.pres _ hν).exponent_positive t)
    have hdom : Fin.append w (0 : ComplexSpace k) ∈ (X.pres _ hν).extractDomain m := by
      obtain ⟨δ, -, hδ⟩ := X.extract_small _ hν
      obtain ⟨hr1, hr2⟩ := hδ m (Fin.append w (0 : ComplexSpace k)) (by rw [hord]; exact hw)
        (fun t ht => absurd (hearly t) ht)
      have hpt := terminal_pointAt_of_early (X.pres _ hν) m (Fin.append w (0 : ComplexSpace k)) hearly
      have hpt' := terminal_pointAt_of_early ((X.pres _ hν).restrictBall X.radius X.radius_pos) m
        (Fin.append w (0 : ComplexSpace k)) hearly
      rw [FlagPresentation.extractDomain, Set.mem_setOf_eq]
      refine ⟨hr1.1, ?_⟩
      rw [hpt]
      rw [hpt'] at hr2
      exact hr2.1
    rw [hfun]
    have hext := (X.pres _ hν).analyticOnNhd_extract m le_rfl e _ hdom
    exact AnalyticAt.comp (f := fun w' : ComplexSpace n => Fin.append w' (0 : ComplexSpace k)) (x := w)
      hext (terminal_appendZero_analyticAt w)
  · have hfun : X.leafValue e = fun _ => 0 := by
      funext w'
      simp only [MixedChargeChart.leafValue, dif_neg hν]
    rw [hfun]
    exact analyticAt_const

/-- An ordinary germ built from a real-analytic function is that function's germ. -/
private theorem terminal_ordinaryGermAt_eq_ofFun {g : Space n → ℂ} (hg : AnalyticAt ℝ g b) :
    ordinaryGermAt b g = ComplexOrdinaryGerm.ofFun g hg := by
  unfold ordinaryGermAt
  exact dif_pos hg

/-- A holomorphic representative of a coefficient germ equal to `ofFun g` agrees with `g` on real points
near the base point. -/
private theorem terminal_eventuallyEq_of_coefficient_germ {c : ComplexOrdinaryGerm b}
    (U : OrdinaryCoefficient n b c) {g : Space n → ℂ} (hg : AnalyticAt ℝ g b)
    (hc : c = ComplexOrdinaryGerm.ofFun g hg) :
    (fun t : Space n => U.value (fun j => ((t j : ℝ) : ℂ))) =ᶠ[nhds b] g := by
  subst hc
  have h2 : ((fun t : Space n => U.value (fun j => ((t j : ℝ) : ℂ))) : Filter.Germ (nhds b) ℂ) =
      ((g : Space n → ℂ) : Filter.Germ (nhds b) ℂ) := U.coefficient_germ
  exact Filter.Germ.coe_eq.mp h2

/-- **Terminal coefficients on the plan room**: at every point of the plan room of a request, the
representative of a requested terminal coefficient is defined and equals the chart's band-`m` extraction.
Source: `08-mixed.tex:1381–1405`; `04-calculus.tex:245–277`. -/
theorem MixedChargeChart.coefficient_eq_leafValue_of_requested (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array) (W : PacketRequest m n k b)
    (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m) (hα : W.RequestedMainLabel sign α)
    {w : ComplexSpace n} (hw : w ∈ X.planRoom array W) :
    w ∈ ((X.jet array).coefficient sign (α.terminalExponent h)).domain ∧
      ((X.jet array).coefficient sign (α.terminalExponent h)).value w =
        X.leafValue (α.terminalExponent h) w := by
  subst harray
  obtain ⟨-, hwLeaf, -⟩ := hw
  set e := α.terminalExponent h with he
  set U := (X.jet X.array).coefficient sign e with hUdef
  set V := connectedComponentIn (U.domain ∩ X.boxRoom) (fun j => (b j : ℂ)) with hVdef
  have hwV : w ∈ V := by
    rcases hα with listed | ⟨use, used, _, rfl, rfl, _⟩
    · have hroom := Set.mem_iInter₂.mp hwLeaf.2 (sign, α) listed
      dsimp only at hroom
      rwa [dif_pos h] at hroom
    · have hroom := Set.mem_iInter₂.mp hwLeaf.1 use used
      rwa [dif_pos h] at hroom
  have hbmem : (fun j => (b j : ℂ)) ∈ U.domain ∩ X.boxRoom := ⟨U.contains_germ, X.germ_mem_boxRoom⟩
  have hVopen : IsOpen V := (U.domain_open.inter X.boxRoom_open).connectedComponentIn
  have hVpre : IsPreconnected V := isPreconnected_connectedComponentIn
  have hVb : (fun j => (b j : ℂ)) ∈ V := mem_connectedComponentIn hbmem
  have hVsub : V ⊆ U.domain ∩ X.boxRoom := connectedComponentIn_subset _ _
  have hF : AnalyticOnNhd ℂ U.value V := fun x hx => U.analytic x (hVsub hx).1
  have hG : AnalyticOnNhd ℂ (X.leafValue e) V := fun x hx =>
    terminal_leafValue_analyticAt X e (hVsub hx).2
  -- the terminal value is real-analytic at the base point, so the leaf germ is an ordinary germ
  have hcoe : AnalyticAt ℝ (fun t : Space n => (fun j => ((t j : ℝ) : ℂ))) b :=
    AnalyticAt.pi fun j => (Complex.ofRealCLM.analyticAt _).comp
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt _)
  have hG_real : AnalyticAt ℝ (X.leafValue e) (fun j => ((b j : ℝ) : ℂ)) :=
    (terminal_leafValue_analyticAt X e X.germ_mem_boxRoom).restrictScalars
  have hreal : AnalyticAt ℝ (fun t : Space n => X.leafValue e (fun j => ((t j : ℝ) : ℂ))) b :=
    AnalyticAt.comp (g := X.leafValue e) (f := fun t : Space n => (fun j => ((t j : ℝ) : ℂ)))
      (x := b) hG_real hcoe
  have hc : ((X.jet X.array).tree.array sign).coeff (exponentOfCoordinates m e) =
      ComplexOrdinaryGerm.ofFun (fun t : Space n => X.leafValue e (fun j => ((t j : ℝ) : ℂ))) hreal := by
    rw [(X.jet X.array).tree_array, X.leaf sign e]
    exact terminal_ordinaryGermAt_eq_ofFun hreal
  have hgerm : (fun t : Space n => U.value (fun j => ((t j : ℝ) : ℂ))) =ᶠ[nhds b]
      (fun t : Space n => X.leafValue e (fun j => ((t j : ℝ) : ℂ))) :=
    terminal_eventuallyEq_of_coefficient_germ U hreal hc
  -- real agreement on a small ball around the base point, inside V
  have hgerm' : ∀ᶠ y in nhds b, U.value (fun j => ((y j : ℝ) : ℂ)) =
      X.leafValue e (fun j => ((y j : ℝ) : ℂ)) := hgerm
  obtain ⟨ε, hε, hεgerm⟩ := Metric.eventually_nhds_iff.mp hgerm'
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.mp hVopen _ hVb
  have hrpos : 0 < min ε₁ ε := lt_min hε₁ hε
  have hsub : Metric.ball (fun j => (b j : ℂ)) (min ε₁ ε) ⊆ V :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  have hagree : ∀ x : Space n,
      (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball (fun j => (b j : ℂ)) (min ε₁ ε) →
      U.value (fun j => ((x j : ℝ) : ℂ)) = X.leafValue e (fun j => ((x j : ℝ) : ℂ)) := by
    intro x hx
    have hd : dist (fun j => ((x j : ℝ) : ℂ)) (fun j => (b j : ℂ)) < min ε₁ ε := hx
    have hxb : dist x b ≤ dist (fun j => ((x j : ℝ) : ℂ)) (fun j => (b j : ℂ)) := by
      refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
      have hj := dist_le_pi_dist (fun j => ((x j : ℝ) : ℂ)) (fun j => (b j : ℂ)) j
      simpa only [Complex.isometry_ofReal.dist_eq] using hj
    exact hεgerm (lt_of_le_of_lt hxb (lt_of_lt_of_le hd (min_le_right _ _)))
  have hFG := terminal_eventuallyEq_of_real_agree (x₀ := b)
    (c := fun j => (b j : ℂ)) (hF.mono hsub) (hG.mono hsub) (Metric.mem_ball_self hrpos) hagree
  have hEq : EqOn U.value (X.leafValue e) V :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG hVpre hVb hFG
  exact ⟨(hVsub hwV).1, hEq hwV⟩

/-- Read a terminal coefficient through the listed-label branch of its plan. -/
theorem MixedChargeChart.coefficient_eq_leafValue (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array) (W : PacketRequest m n k b)
    (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m) (hα : (sign, α) ∈ W.labels)
    {w : ComplexSpace n} (hw : w ∈ X.planRoom array W) :
    w ∈ ((X.jet array).coefficient sign (α.terminalExponent h)).domain ∧
      ((X.jet array).coefficient sign (α.terminalExponent h)).value w =
        X.leafValue (α.terminalExponent h) w :=
  X.coefficient_eq_leafValue_of_requested array harray W sign α h (Or.inl hα) hw

#print axioms MixedChargeChart.coefficient_eq_leafValue_of_requested

end Hilbert16.MixedLayers
