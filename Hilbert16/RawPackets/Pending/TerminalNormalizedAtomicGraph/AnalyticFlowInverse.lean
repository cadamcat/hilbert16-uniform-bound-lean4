import Hilbert16.Flows.AnalyticDependence
import Hilbert16.Flows.LocalAnalyticFlow
/-! # Analytic left inverses of scalar flow maps -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric
open scoped Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- Reversing the actual trajectory constructs an analytic local left
inverse of the flow in its initial state. The inverse is obtained from
analytic ODE existence and uniqueness, without a regularity premise.
Source: 07-regular.tex:68–81. -/
theorem analytic_scalar_flow_left_inverse {D : Set (P × ℝ × ℝ)}
    {f : P × ℝ × ℝ → ℝ} (hD : IsOpen D) (hf : AnalyticOnNhd ℝ f D)
    {U : Set (P × ℝ)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {Φ : (P × ℝ) × ℝ → ℝ} (hΦ : AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-ε) (1 + ε)))
    (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
      (w.1, s, Φ (w, s)) ∈ D ∧
      HasDerivAt (fun s => Φ (w, s)) (f (w.1, s, Φ (w, s))) s)
    (w : P × ℝ) (hw : w ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ I : ℝ → ℝ, AnalyticAt ℝ I (Φ (w, t)) ∧
      ∀ᶠ x in 𝓝 w.2, I (Φ ((w.1, x), t)) = x := by
  let m : P × ℝ × ℝ → P × ℝ × ℝ := fun q => (q.1, t * (1 - q.2.1), q.2.2)
  have hm (q : P × ℝ × ℝ) : AnalyticAt ℝ m q :=
    analyticAt_fst.prod ((analyticAt_const.mul
      (analyticAt_const.sub (analyticAt_fst.comp analyticAt_snd))).prod
      (analyticAt_snd.comp analyticAt_snd))
  let g : P × ℝ × ℝ → ℝ := fun q => -t * f (m q)
  have hg : AnalyticOnNhd ℝ g (m ⁻¹' D) := fun q hq =>
    analyticAt_const.mul ((hf _ hq).comp (hm q))
  have htime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : t * (1 - s) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht.1 (by linarith [hs.2]),
      (mul_le_mul_of_nonneg_left (show 1 - s ≤ 1 by linarith [hs.1]) ht.1).trans
        (by simpa using ht.2)⟩
  have hder (v : P × ℝ) (hv : v ∈ U) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u => Φ (v, t * (1 - u)))
        (g (v.1, s, Φ (v, t * (1 - s)))) s := by
    have hd := (solution v hv _ (htime s hs)).2.comp s
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul t)
    convert hd using 1
    · rfl
    · dsimp [g, m]
      ring
  let z : ℝ → ℝ := fun s => Φ (w, t * (1 - s))
  have hroom (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (w.1, s, z s) ∈ m ⁻¹' D :=
    (solution w hw _ (htime s hs)).1
  obtain ⟨V, δ, Ψ, hV, hV₀, hδ, hΨ, hΨ₀, hΨode, _⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (hD.preimage
      (continuous_iff_continuousAt.mpr fun q => (hm q).continuousAt)) hg w.1 z hroom
      (fun s hs => hder w hw s hs)
  have h01 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s ∈ Ioo (-δ) (1 + δ) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hΦt : AnalyticAt ℝ (fun x : ℝ => Φ ((w.1, x), t)) w.2 :=
    (hΦ (w, t) ⟨hw, by constructor <;> linarith [ht.1, ht.2]⟩).comp
      (f := fun x : ℝ => ((w.1, x), t))
      ((analyticAt_const.prod analyticAt_id).prod analyticAt_const)
  have hVbase : (w.1, Φ (w, t)) ∈ V := by simpa [z] using hV₀
  let I : ℝ → ℝ := fun y => Ψ ((w.1, y), 1)
  have hI : AnalyticAt ℝ I (Φ (w, t)) :=
    (hΨ ((w.1, Φ (w, t)), 1) ⟨hVbase, h01 1 (by norm_num)⟩).comp
      (f := fun y : ℝ => ((w.1, y), (1 : ℝ)))
      ((analyticAt_const.prod analyticAt_id).prod analyticAt_const)
  refine ⟨I, hI, ?_⟩
  have hnearU : ∀ᶠ x in 𝓝 w.2, (w.1, x) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (hU.mem_nhds hw)
  have hnearV : ∀ᶠ x in 𝓝 w.2, (w.1, Φ ((w.1, x), t)) ∈ V :=
    (continuousAt_const.prodMk hΦt.continuousAt).eventually (hV.mem_nhds hVbase)
  filter_upwards [hnearU, hnearV] with x hx hxV
  have heq : EqOn (fun s => Ψ ((w.1, Φ ((w.1, x), t)), s))
      (fun s => Φ ((w.1, x), t * (1 - s))) (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice hg w.1)
    · exact HasDerivAt.continuousOn fun s hs => (hΨode _ hxV s (h01 s hs)).2
    · intro s hs
      exact (hΨode _ hxV s (h01 s hs)).1
    · intro s hs
      exact (hΨode _ hxV s (h01 s (Ico_subset_Icc_self hs))).2.hasDerivWithinAt
    · exact HasDerivAt.continuousOn fun s hs => hder (w.1, x) hx s hs
    · intro s hs
      exact (hder (w.1, x) hx s (Ico_subset_Icc_self hs)).hasDerivWithinAt
    · simpa only [sub_zero, mul_one] using hΨ₀ _ hxV
  have he := heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  simpa only [I, sub_self, mul_zero, initial _ hx] using he

/-- The initial-state derivative of an analytic scalar flow is nonzero.
The analytic backward flow gives the left inverse used in the chain rule.
Source: 07-regular.tex:68–81. -/
theorem analytic_scalar_flow_derivative_ne_zero {D : Set (P × ℝ × ℝ)}
    {f : P × ℝ × ℝ → ℝ} (hD : IsOpen D) (hf : AnalyticOnNhd ℝ f D)
    {U : Set (P × ℝ)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {Φ : (P × ℝ) × ℝ → ℝ} (hΦ : AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-ε) (1 + ε)))
    (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
      (w.1, s, Φ (w, s)) ∈ D ∧
      HasDerivAt (fun s => Φ (w, s)) (f (w.1, s, Φ (w, s))) s)
    (w : P × ℝ) (hw : w ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun x : ℝ => Φ ((w.1, x), t)) w.2 ≠ 0 := by
  obtain ⟨I, hI, hleft⟩ := analytic_scalar_flow_left_inverse hD hf hU hε hΦ initial solution w hw t ht
  have hF : DifferentiableAt ℝ (fun x : ℝ => Φ ((w.1, x), t)) w.2 :=
    ((hΦ (w, t) ⟨hw, by constructor <;> linarith [ht.1, ht.2]⟩).comp
      (f := fun x : ℝ => ((w.1, x), t))
      ((analyticAt_const.prod analyticAt_id).prod analyticAt_const)).differentiableAt
  have hleft' : (fun x => I (Φ ((w.1, x), t))) =ᶠ[𝓝 w.2] id := hleft
  have hd := (hI.differentiableAt.hasDerivAt.comp w.2 hF.hasDerivAt).congr_of_eventuallyEq hleft'.symm
  have hprod := hd.unique (hasDerivAt_id w.2)
  intro hzero
  simp only [hzero, mul_zero] at hprod
  exact zero_ne_one hprod

end Hilbert16.RawPackets
