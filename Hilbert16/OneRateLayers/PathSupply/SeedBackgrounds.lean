import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartReferenceProjectionJets
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.OneRateLayers.PathSupply.Pending.LineJet
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.PathSupply.Pending.TaylorRemainder
/-!
# Controlled chart backgrounds along ordinary functions

A holomorphic function on a neighbourhood of a vertical segment is compared with
the Taylor continuation of its real jets by its derivative of the next order.
Along ordinary functions whose values on a strip of half width one stay in one
compact subset of the chart domain, the Cauchy estimates bound these derivatives
on the strip of half width one half by one constant, so the chart backgrounds are
controlled backgrounds of every order with a constant depending only on the order
and the compact set.

Source: `02-flags.tex:338–364,389–406`; `04-calculus.tex:141–173`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

/-- Taylor comparison along a vertical segment for a holomorphic function whose real
reference jets are its real jets. Source: `02-flags.tex:389–406`. -/
theorem holomorphic_taylor_comparison {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {ref : ℝ → ℂ} {u : ℝ}
    (href : ref =ᶠ[𝓝 u] fun w => g w) (J : ℕ) {M v : ℝ}
    (hseg : ∀ t ∈ Set.uIcc 0 v, (u : ℂ) + Complex.I * t ∈ U)
    (hM : ∀ t ∈ Set.uIcc 0 v, ‖iteratedDeriv (J + 1) g ((u : ℂ) + Complex.I * t)‖ ≤ M)
    (a : ℕ) (ha : a ≤ J) :
    ‖realJet a (fun w : ℝ => g ((u : ℂ) + Complex.I * w)) v -
      realJet a (realTaylor J ref u) v‖ ≤ M * |v| ^ (J + 1 - a) := by
  have hu0 : (u : ℂ) ∈ U := by simpa using hseg 0 Set.left_mem_uIcc
  have hga := hg.analyticOnNhd hU
  -- the real jets of the reference
  have h3 : ∀ r, realJet r ref u = iteratedDeriv r g u := by
    intro r
    have h := realJet_comp_line hU hg 0 1 r u (by simpa using hu0)
    simp only [zero_add, one_mul, one_pow] at h
    rw [realJet_congr_nhds href r, h]
  -- the vertical function of the `a`-th derivative
  set N := J - a with hN
  have hJa : J + 1 - a = N + 1 := by omega
  set φ : ℝ → ℂ := fun t => iteratedDeriv a g ((u : ℂ) + Complex.I * t) with hφ
  set S : Set ℝ := {t | (u : ℂ) + Complex.I * t ∈ U} with hS
  have hSo : IsOpen S := hU.preimage (by fun_prop)
  have hgd : DifferentiableOn ℂ (iteratedDeriv a g) U := (by rw [iteratedDeriv_eq_iterate]; exact (hga.iterated_deriv a).differentiableOn)
  have hjφ : ∀ r t, t ∈ S → realJet r φ t = Complex.I ^ r * iteratedDeriv (r + a) g
      ((u : ℂ) + Complex.I * t) := by
    intro r t ht
    rw [realJet_comp_line hU hgd (u : ℂ) Complex.I r t ht, iteratedDeriv_eq_iterate,
      iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  have h0S : (0 : ℝ) ∈ S := by simpa [hS] using hu0
  have hcd : ContDiffOn ℝ (N + 1) φ S := by
    have h1 : ContDiffOn ℂ (N + 1) (iteratedDeriv a g) U := (by rw [iteratedDeriv_eq_iterate]; exact (hga.iterated_deriv a).contDiffOn hU.uniqueDiffOn)
    have h2 : ContDiff ℝ (N + 1) (fun t : ℝ => (u : ℂ) + Complex.I * t) := by
      have : ContDiff ℝ (N + 1) (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
      exact contDiff_const.add (contDiff_const.mul this)
    exact (h1.restrict_scalars ℝ).comp h2.contDiffOn (fun t ht => ht)
  have hsegS : Set.uIcc 0 v ⊆ S := fun t ht => hseg t ht
  have hMφ : ∀ t ∈ Set.uIcc 0 v, ‖realJet (N + 1) φ t‖ ≤ M := by
    intro t ht
    rw [hjφ (N + 1) t (hsegS ht), norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      show N + 1 + a = J + 1 by omega]
    exact hM t ht
  have hrem := norm_sub_realTaylorSum_le hSo N hcd hsegS hMφ
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 Set.left_mem_uIcc)
  -- the difference is `I^a` times the remainder
  have key : realJet a (fun w : ℝ => g ((u : ℂ) + Complex.I * w)) v -
      realJet a (realTaylor J ref u) v =
      Complex.I ^ a * (φ v - ∑ r ∈ Finset.range (N + 1),
        (v : ℂ) ^ r / (r.factorial : ℂ) * realJet r φ 0) := by
    have hv : v ∈ S := hsegS Set.right_mem_uIcc
    rw [realJet_comp_line hU hg (u : ℂ) Complex.I a v hv, realJet_realTaylor, hJa, mul_sub,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hjφ r 0 h0S, h3 (r + a), pow_add]
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    ring
  rw [key, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, hJa]
  refine hrem.trans ?_
  have hf : (1 : ℝ) ≤ ((N + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hp : 0 ≤ M * |v| ^ (N + 1) := mul_nonneg hM0 (pow_nonneg (abs_nonneg v) _)
  exact div_le_self hp hf

section Chart

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- Points of the strip of half width one half after `c₀` have closed balls of radius one half
inside the strip of half width one after `c₀ - 1`. -/
theorem closedBall_half_subset {c₀ : ℝ} {z₀ : ℂ} (hre : c₀ - 1 / 2 < z₀.re)
    (him : |z₀.im| < 1 / 2) {w : ℂ} (hw : w ∈ closedBall z₀ (1 / 2)) :
    c₀ - 1 < w.re ∧ |w.im| < 1 ∧ c₀ - 1 ≤ w.re ∧ |w.im| ≤ 1 := by
  have hd : ‖w - z₀‖ ≤ 1 / 2 := by rw [← dist_eq_norm]; exact hw
  have h1 : |w.re - z₀.re| ≤ 1 / 2 := by
    have := Complex.abs_re_le_norm (w - z₀); rw [Complex.sub_re] at this; linarith
  have h2 : |w.im - z₀.im| ≤ 1 / 2 := by
    have := Complex.abs_im_le_norm (w - z₀); rw [Complex.sub_im] at this; linarith
  have h3 := abs_le.1 h1
  have h4 : |w.im| ≤ |z₀.im| + 1 / 2 := by
    have := abs_sub_abs_le_abs_sub w.im z₀.im; linarith
  refine ⟨by linarith [h3.1], by linarith, by linarith [h3.1], by linarith⟩

/-- Chart backgrounds along ordinary functions whose values on the strip of half width one
after `c₀ - 1` lie in a fixed compact subset of the chart domain are controlled backgrounds
of order `J` on every open subset of the strip of half width one half after `c₀`, with a
constant depending only on the compact set and the order.
Source: `02-flags.tex:338–364,389–406`; `04-calculus.tex:141–173`. -/
theorem controlledBackground_of_compact (E : FlagChartExtension C) {K : Set (ComplexSpace n)}
    (hK : IsCompact K) (hKE : K ⊆ E.domain) (J : ℕ) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (f : ℂ → ComplexSpace n) (c₀ : ℝ) (ref : ℝ → ℂ) (l : Fin m)
      (D : Set ℂ), (∀ z, AnalyticAt ℂ f z) →
      (∀ z : ℂ, c₀ - 1 ≤ z.re → |z.im| ≤ 1 → f z ∈ K) → IsOpen D →
      D ⊆ {z | c₀ < z.re ∧ |z.im| < 1 / 2} → ContDiff ℝ (J + 1) ref →
      (∀ w : ℝ, c₀ < w → ref w = E.background (f w) l) →
      ∃ c : ControlledBackground J, c.domain = D ∧ c.value = (fun z => E.background (f z) l) ∧
        c.reference = ref ∧ c.constant ≤ Cst := by
  classical
  have hb : ∀ l : Fin m, ∃ M : ℝ, ∀ w ∈ K, ‖E.background w l‖ ≤ M := fun l =>
    hK.exists_bound_of_continuousOn ((E.background_analytic l).continuousOn.mono hKE)
  choose Mb hMb using hb
  set Mt : ℝ := ∑ l, |Mb l| with hMt
  have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hMtl : ∀ l, ∀ w ∈ K, ‖E.background w l‖ ≤ Mt := fun l w hw =>
    (hMb l w hw).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun l => |Mb l|) (fun l _ => abs_nonneg _) (Finset.mem_univ l)))
  set M₁ : ℝ := ((J + 1).factorial : ℝ) * Mt * 2 ^ (J + 1) with hM₁
  have hM₁0 : 0 ≤ M₁ := by positivity
  refine ⟨M₁ + 1, by linarith, ?_⟩
  intro f c₀ ref l D hf hfK hD hDs href hrefv
  set g : ℂ → ℂ := fun z => E.background (f z) l with hg
  set U : Set ℂ := {z | c₀ - 1 < z.re ∧ |z.im| < 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hga : ∀ z, f z ∈ E.domain → AnalyticAt ℂ g z := fun z hz =>
    ((E.background_analytic l) (f z) hz).comp (hf z)
  have hgU : DifferentiableOn ℂ g U := fun z hz =>
    (hga z (hKE (hfK z hz.1.le hz.2.le))).differentiableAt.differentiableWithinAt
  have hgUa : AnalyticOnNhd ℂ g U := fun z hz => hga z (hKE (hfK z hz.1.le hz.2.le))
  -- Cauchy estimates on the strip of half width one half
  have hcauchy : ∀ (N : ℕ) (z₀ : ℂ), c₀ - 1 / 2 < z₀.re → |z₀.im| < 1 / 2 →
      ‖iteratedDeriv N g z₀‖ ≤ (N.factorial : ℝ) * Mt * 2 ^ N := by
    intro N z₀ hre him
    have h := norm_iteratedDeriv_le_of_closedBall (g := g) (z₀ := z₀) (r := 1 / 2) (M := Mt)
      (by norm_num)
      (fun w hw => ((hgU w (let h := closedBall_half_subset hre him hw; ⟨h.1, h.2.1⟩)).differentiableAt
        (hUo.mem_nhds (let h := closedBall_half_subset hre him hw; ⟨h.1, h.2.1⟩))).differentiableWithinAt)
      (fun w hw => let h := closedBall_half_subset hre him hw; hMtl l _ (hfK w h.2.2.1 h.2.2.2)) N
    calc ‖iteratedDeriv N g z₀‖ ≤ N.factorial * Mt / (1 / 2) ^ N := h
      _ = (N.factorial : ℝ) * Mt * 2 ^ N := by
        rw [one_div, inv_pow, div_inv_eq_mul]
  have hM₁le : ∀ N, N ≤ J + 1 → (N.factorial : ℝ) * Mt * 2 ^ N ≤ M₁ := by
    intro N hN
    have h1 : (N.factorial : ℝ) ≤ ((J + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hN
    have h2 : (2 : ℝ) ^ N ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) hN
    have h3 : (N.factorial : ℝ) * Mt ≤ ((J + 1).factorial : ℝ) * Mt :=
      mul_le_mul_of_nonneg_right h1 hMt0
    calc (N.factorial : ℝ) * Mt * 2 ^ N ≤ ((J + 1).factorial : ℝ) * Mt * 2 ^ N :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ M₁ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hDU : D ⊆ U := fun z hz => by
    have := hDs hz
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hrefg : ∀ u : ℝ, c₀ < u → ref =ᶠ[𝓝 u] fun w => g w := fun u hu =>
    Filter.eventually_of_mem (Ioi_mem_nhds hu) fun w hw => hrefv w hw
  have hre_line : ∀ u t : ℝ, ((u : ℂ) + Complex.I * t).re = u := fun u t => by simp
  have him_line : ∀ u t : ℝ, ((u : ℂ) + Complex.I * t).im = t := fun u t => by simp
  refine ⟨{ domain := D
            domain_open := hD
            reference := ref
            value := g
            smooth := ((hgUa.contDiffOn hUo.uniqueDiffOn).restrict_scalars ℝ).mono hDU
            reference_smooth := href
            constant := M₁ + 1
            constant_positive := by linarith
            comparison := ?_
            real_jet_bound :=
              (chartReference_projectionJets J g ref c₀ D Mt M₁ hUo hgU hDs hrefg
                hcauchy hM₁le).1 }, rfl, rfl, rfl, le_rfl⟩
  · intro a ha u v huv
    have hD' : c₀ < u ∧ |v| < 1 / 2 := by
      have h := hDs huv
      simp only [Set.mem_setOf_eq] at h
      rwa [hre_line, him_line] at h
    have hseg : ∀ t ∈ Set.uIcc 0 v, (u : ℂ) + Complex.I * t ∈ U := by
      intro t ht
      have htv : |t| ≤ |v| := by
        rcases le_total 0 v with hv | hv
        · rw [Set.uIcc_of_le hv] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg hv]; exact ht.2
        · rw [Set.uIcc_of_ge hv] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos hv]; linarith [ht.1]
      refine ⟨by rw [hre_line]; linarith [hD'.1], by rw [him_line]; linarith [hD'.2]⟩
    have hM : ∀ t ∈ Set.uIcc 0 v,
        ‖iteratedDeriv (J + 1) g ((u : ℂ) + Complex.I * t)‖ ≤ M₁ := by
      intro t ht
      have h := hseg t ht
      have him : |((u : ℂ) + Complex.I * t).im| < 1 / 2 := by
        rw [him_line]
        have htv : |t| ≤ |v| := by
          rcases le_total 0 v with hv | hv
          · rw [Set.uIcc_of_le hv] at ht
            rw [abs_of_nonneg ht.1, abs_of_nonneg hv]; exact ht.2
          · rw [Set.uIcc_of_ge hv] at ht
            rw [abs_of_nonpos ht.2, abs_of_nonpos hv]; linarith [ht.1]
        linarith [hD'.2]
      exact (hcauchy (J + 1) _ (by rw [hre_line]; linarith [hD'.1]) him).trans
        (hM₁le (J + 1) le_rfl)
    have hcmp := holomorphic_taylor_comparison hUo hgU (hrefg u hD'.1) J hseg hM a ha
    calc _ ≤ M₁ * |v| ^ (J + 1 - a) := hcmp
      _ ≤ (M₁ + 1) * |v| ^ (J + 1 - a) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg v) _)
end Chart

end Hilbert16.OneRateLayers.PathSupply
