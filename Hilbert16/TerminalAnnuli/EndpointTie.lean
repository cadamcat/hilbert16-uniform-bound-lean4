import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointIntegrals.EndpointIdentities
import Hilbert16.EndpointIntegrals.FlowConstancy
import Hilbert16.TerminalAnnuli.AnalyticDividedDifference
/-!
# Endpoint identities from mismatches vanishing along the actual flow

Let `M(x, z)` be analytic near the reference endpoint pair and its right
endpoint, and vanish whenever `z` is the hit point of the actual flow from
the proposed left endpoint. The proposed right endpoint differs from that
hit point only in the transverse physical coordinate, by the physical
mismatch. A jointly analytic divided difference then writes
`M(x, x_R)` as an analytic multiple of the physical mismatch, with a
nonzero factor whenever `M` has nonzero transverse derivative.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Divided differences at an arbitrary base point. -/
theorem exists_analyticDividedDifference_at {f : E → ℝ} {b : E} (hf : AnalyticAt ℝ f b) :
    ∃ D : E × E → (E →L[ℝ] ℝ), AnalyticAt ℝ D (b, b) ∧
      ∀ᶠ z in 𝓝 (b, b), f z.2 - f z.1 = D z (z.2 - z.1) := by
  have hg : AnalyticAt ℝ (fun y : E => f (y + b)) 0 := by
    have h1 : AnalyticAt ℝ (fun y : E => y + b) 0 := analyticAt_id.add analyticAt_const
    have h2 : AnalyticAt ℝ f ((fun y : E => y + b) 0) := by simpa using hf
    exact AnalyticAt.comp (g := f) (f := fun y : E => y + b) h2 h1
  obtain ⟨G, hG, hid⟩ := exists_analyticDividedDifference hg
  set φ : E × E → E × E := fun z => (z.1 - b, z.2 - b) with hφ
  have hφan : AnalyticAt ℝ φ (b, b) :=
    (analyticAt_fst.sub analyticAt_const).prod (analyticAt_snd.sub analyticAt_const)
  have hφb : φ (b, b) = 0 := by simp [hφ]
  refine ⟨fun z => G (φ z), ?_, ?_⟩
  · have hG' : AnalyticAt ℝ G (φ (b, b)) := by rw [hφb]; exact hG
    exact hG'.comp hφan
  · have ht : Tendsto φ (𝓝 (b, b)) (𝓝 0) := by
      rw [← hφb]; exact hφan.continuousAt.tendsto
    filter_upwards [ht.eventually hid] with z hz
    simpa [hφ] using hz

/-- The diagonal value of a divided difference is the derivative. -/
theorem dividedDifference_diag {f : E → ℝ} {b : E} {D : E × E → (E →L[ℝ] ℝ)}
    (hf : DifferentiableAt ℝ f b) (hD : ContinuousAt D (b, b))
    (hid : ∀ᶠ z in 𝓝 (b, b), f z.2 - f z.1 = D z (z.2 - z.1)) (w : E) :
    D (b, b) w = fderiv ℝ f b w := by
  set line : ℝ → E × E := fun t => (b, b + t • w) with hline
  have hline0 : line 0 = (b, b) := by simp [hline]
  have hlc : Continuous line := continuous_const.prodMk (continuous_const.add
    (continuous_id.smul continuous_const))
  set h : ℝ → ℝ := fun t => D (line t) w with hh
  have hhc : ContinuousAt h 0 := by
    have hD' : ContinuousAt D (line 0) := by rw [hline0]; exact hD
    exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.comp
      (hD'.comp hlc.continuousAt)
  -- the derivative of f along the line
  have hpath : HasDerivAt (fun t : ℝ => b + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add b
  have hf' : HasFDerivAt f (fderiv ℝ f b) (b + (0 : ℝ) • w) := by
    simpa using hf.hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ => f (b + t • w)) (fderiv ℝ f b w) 0 :=
    hf'.comp_hasDerivAt (0 : ℝ) hpath
  rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
  -- the slope equals `h` near zero
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f (b + t • w) - f b = t * h t := by
    have ht : Tendsto line (𝓝 0) (𝓝 (b, b)) := by
      rw [← hline0]; exact hlc.continuousAt.tendsto
    filter_upwards [ht.eventually hid] with t hz
    simp only [hline] at hz
    rw [hz, hh]
    simp only [hline, add_sub_cancel_left, map_smul, smul_eq_mul]
  have hslope : Tendsto h (𝓝[≠] 0) (𝓝 (fderiv ℝ f b w)) := by
    apply hderiv.congr'
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht htne
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [ht, ← mul_assoc, inv_mul_cancel₀ htne, one_mul]
  have hlim : Tendsto h (𝓝[≠] 0) (𝓝 (h 0)) := hhc.tendsto.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique hlim hslope
  simpa [hh, hline0] using heq

end General

theorem rightEndpoint_analyticAt (x : Space 4) : AnalyticAt ℝ rightEndpoint x := by
  have h2 : AnalyticAt ℝ (fun x : Space 4 => x 2) x :=
    (ContinuousLinearMap.proj 2 : Space 4 →L[ℝ] ℝ).analyticAt x
  have h3 : AnalyticAt ℝ (fun x : Space 4 => x 3) x :=
    (ContinuousLinearMap.proj 3 : Space 4 →L[ℝ] ℝ).analyticAt x
  exact h2.prod h3

/-- A mismatch vanishing at the actual hit point is an analytic multiple of
the physical mismatch, with nonzero factor when its transverse derivative at
the reference right endpoint is nonzero. -/
theorem tied_of_flow_vanishing {V : PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) (M : Space 4 × Plane → ℝ)
    (hM : AnalyticAt ℝ M (e, rightEndpoint e)) (hactual : hitPoint G e = rightEndpoint e)
    (hzero : ∀ᶠ x in 𝓝 e, M (x, hitPoint G x) = 0)
    (hreg : fderiv ℝ M (e, rightEndpoint e) (0, perpDirection G.horizontalClock) ≠ 0) :
    ∃ room : Set (Space 4), IsOpen room ∧ e ∈ room ∧ room ⊆ G.room ∧
      ∃ factor : Space 4 → ℝ, AnalyticOnNhd ℝ factor room ∧ (∀ x ∈ room, factor x ≠ 0) ∧
        ∀ x ∈ room, M (x, rightEndpoint x) = factor x * G.mismatch x := by
  set b : Space 4 × Plane := (e, rightEndpoint e) with hb
  obtain ⟨D, hDan, hid⟩ := exists_analyticDividedDifference_at hM
  set dir : Space 4 × Plane := (0, perpDirection G.horizontalClock) with hdir
  set pair : Space 4 → (Space 4 × Plane) × (Space 4 × Plane) :=
    fun x => ((x, hitPoint G x), (x, rightEndpoint x)) with hpair
  set factor : Space 4 → ℝ := fun x => D (pair x) dir with hfactor
  have hpair_e : pair e = (b, b) := by simp [hpair, hb, hactual]
  have hpair_an : ∀ x ∈ G.room, AnalyticAt ℝ pair x := fun x hx =>
    (analyticAt_id.prod (hitPoint_analyticOn G x hx)).prod
      (analyticAt_id.prod (rightEndpoint_analyticAt x))
  have hpair_t : Tendsto pair (𝓝 e) (𝓝 (b, b)) := by
    rw [← hpair_e]; exact (hpair_an e G.contains).continuousAt.tendsto
  -- the factor at the reference pair is the transverse derivative
  have hdiag : D (b, b) dir = fderiv ℝ M b dir :=
    dividedDifference_diag hM.differentiableAt hDan.continuousAt hid dir
  have hfe : factor e ≠ 0 := by
    simp only [hfactor, hpair_e, hdiag]; exact hreg
  have hfcont : ContinuousAt factor e := by
    have hD' : ContinuousAt D (pair e) := by rw [hpair_e]; exact hDan.continuousAt
    exact (ContinuousLinearMap.apply ℝ ℝ dir).continuous.continuousAt.comp
      (hD'.comp (hpair_an e G.contains).continuousAt)
  -- all required properties hold eventually
  have hS : ∀ᶠ x in 𝓝 e, x ∈ G.room ∧ AnalyticAt ℝ D (pair x) ∧ factor x ≠ 0 ∧
      M (x, hitPoint G x) = 0 ∧
      M (pair x).2 - M (pair x).1 = D (pair x) ((pair x).2 - (pair x).1) := by
    filter_upwards [G.room_open.mem_nhds G.contains,
      hpair_t.eventually hDan.eventually_analyticAt, hfcont.eventually_ne hfe, hzero,
      hpair_t.eventually hid] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨room, hsub, hopen, hmem⟩ := mem_nhds_iff.mp hS
  refine ⟨room, hopen, hmem, fun x hx => (hsub hx).1, factor, ?_, fun x hx => (hsub hx).2.2.1, ?_⟩
  · intro x hx
    obtain ⟨h1, h2, _⟩ := hsub hx
    exact (ContinuousLinearMap.apply ℝ ℝ dir).analyticAt _ |>.comp (h2.comp (hpair_an x h1))
  · intro x hx
    obtain ⟨h1, _, _, h4, h5⟩ := hsub hx
    have hdiff : (pair x).2 - (pair x).1 = G.mismatch x • dir := by
      have hsplit := sub_eq_perp_smul G.horizontalClock (hitting_clock_eq G h1).symm
      simp only [hpair, hdir, Prod.mk_sub_mk, sub_self, mismatch_eq, Prod.smul_mk, smul_zero]
      rw [hsplit]
    simp only [hpair] at h5 h4
    rw [h4, sub_zero] at h5
    rw [h5]
    rw [show ((x, rightEndpoint x) : Space 4 × Plane) - (x, hitPoint G x) =
      G.mismatch x • dir from hdiff, map_smul, smul_eq_mul, mul_comm]

#print axioms exists_analyticDividedDifference_at
#print axioms dividedDifference_diag
#print axioms tied_of_flow_vanishing

end Hilbert16.TerminalAnnuli
