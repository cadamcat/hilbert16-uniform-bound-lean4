import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.CompactRange
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartReferenceProjectionJets
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
/-! # Finite chart-background controls on the actual interpolation strip -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Metric Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- A compact chart range on the unit strip supplies common Taylor controls
on its half strip, using analyticity only on that unit strip. The control
constant depends on the finite order and compact range, before choosing the
function, real reference, start, or subdomain.
Source: 02-flags.tex:352–364,389–406; 04-calculus.tex:765–786. -/
theorem controlledBackground_of_compact_strip (E : FlagChartExtension C) {K : Set (ComplexSpace n)}
    (hK : IsCompact K) (hKE : K ⊆ E.domain) (J : ℕ) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (f : ℂ → ComplexSpace n) (c₀ : ℝ) (ref : ℝ → ℂ) (l : Fin m)
      (D : Set ℂ), AnalyticOnNhd ℂ f (interpolationStrip 1) →
      Set.MapsTo f (interpolationStrip 1) K → IsOpen D →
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
  have hga : AnalyticOnNhd ℂ g (interpolationStrip 1) := fun z hz =>
    ((E.background_analytic l) (f z) (hKE (hfK hz))).comp (hf z hz)
  have hgU : DifferentiableOn ℂ g U := fun z hz =>
    (hga z hz.2).differentiableAt.differentiableWithinAt
  have hgUa : AnalyticOnNhd ℂ g U := fun z hz => hga z hz.2
  -- Cauchy estimates on the strip of half width one half
  have hcauchy : ∀ (N : ℕ) (z₀ : ℂ), c₀ - 1 / 2 < z₀.re → |z₀.im| < 1 / 2 →
      ‖iteratedDeriv N g z₀‖ ≤ (N.factorial : ℝ) * Mt * 2 ^ N := by
    intro N z₀ hre him
    have h := norm_iteratedDeriv_le_of_closedBall (g := g) (z₀ := z₀) (r := 1 / 2) (M := Mt)
      (by norm_num)
      (fun w hw => ((hgU w (let h := closedBall_half_subset hre him hw; ⟨h.1, h.2.1⟩)).differentiableAt
        (hUo.mem_nhds (let h := closedBall_half_subset hre him hw; ⟨h.1, h.2.1⟩))).differentiableWithinAt)
      (fun w hw => let h := closedBall_half_subset hre him hw; hMtl l _ (hfK h.2.1)) N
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

/-- A retained path's globally smooth reference is the actual real reference
for the strip background after its start. Every finite order has a common
bound depending only on the compact chart range; no uniform return time or
entire continuation of the ordinary function is required.
Source: 02-flags.tex:338–364,389–406; 04-calculus.tex:751–786. -/
theorem chartPath_controlledBackgrounds_of_compact_strip (E : FlagChartExtension C)
    {compactRange : Set (ComplexSpace n)} (compact : IsCompact compactRange)
    (inside : compactRange ⊆ E.domain) (J : ℕ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ (f : ℂ → ComplexSpace n) (path : FreePath F),
      AnalyticOnNhd ℂ f (interpolationStrip 1) →
      Set.MapsTo f (interpolationStrip 1) compactRange →
      (∀ u, path.start < u → ∀ l, (path.referenceBackground u l : ℂ) = E.background (f u) l) →
      ∀ l, ∃ background : ControlledBackground J,
        background.domain = {z : ℂ | path.start < z.re ∧ |z.im| < 1 / 2} ∧
        background.value = (fun z => E.background (f z) l) ∧
        (∀ u, background.reference u = (path.referenceBackground u l : ℂ)) ∧
        background.constant ≤ bound := by
  obtain ⟨bound, positive, controls⟩ := controlledBackground_of_compact_strip E compact inside J
  refine ⟨bound, positive, ?_⟩
  intro f path hf hrange hreal l
  have hsmooth : ContDiff ℝ (J + 1) (fun u => (path.referenceBackground u l : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_pi.mp path.referenceBackground_smooth l).of_le (by exact_mod_cast le_top))
  have hopen : IsOpen {z : ℂ | path.start < z.re ∧ |z.im| < 1 / 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  obtain ⟨background, hdomain, hvalue, href, hbound⟩ := controls f path.start
    (fun u => (path.referenceBackground u l : ℂ)) l _ hf hrange hopen
    (fun _ h => h) hsmooth (fun u hu => hreal u hu l)
  exact ⟨background, hdomain, hvalue, fun u => congrFun href u, hbound⟩

end Hilbert16.InversePackets.DatumEstimates
