import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ExponentialMonomial.MonomialPacket
import Hilbert16.FrameMaps.OrdinaryFunctionDomainPreparation
import Hilbert16.FrameMaps.Pending.DisplayedMapScaleAssembly
import Hilbert16.FrameMaps.Pending.ScaledOrdinaryFunction
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Jets of bounded-clock calls on the atomic frame

Source: 11-counting.tex:854–862; 10-terminal.tex:64–80,846–946; 04-calculus.tex:95–158,623–652.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.RawPacketCovers

namespace BoundedCallExtension

open Set Filter Metric
open scoped Topology BigOperators NNReal ENNReal

/-! ## Complex extensions of real analytic functions

A real analytic function on an open set of `Fin d → ℝ` extends to a holomorphic function on an
open neighbourhood of the complexified set, agreeing with it at every real point of that
neighbourhood. The local extension is the complexified Taylor series at a point; the local
extensions are glued pointwise, two of them agreeing on the overlap of their complex balls.
Source: 04-calculus.tex:95–158. -/

namespace LocalSeries

variable {d j : ℕ}

private def monomial (σ : Fin j → Fin d) :
    ContinuousMultilinearMap ℂ (fun _ : Fin j => Fin d → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ j ℂ).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (σ i))

private lemma monomial_apply (σ : Fin j → Fin d) (x : Fin j → Fin d → ℂ) :
    monomial σ x = ∏ i, x i (σ i) := by
  simp [monomial, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]

private lemma monomial_norm_le (σ : Fin j → Fin d) : ‖monomial σ‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro x
  rw [monomial_apply, one_mul]
  exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => norm_le_pi_norm (x i) (σ i)))

private def coefficient (p : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin d → ℝ) ℝ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin j => Fin d → ℂ) ℂ :=
  ∑ σ : Fin j → Fin d, (p (fun i => Pi.single (σ i) 1)) • monomial σ

private lemma coefficient_norm_le (p : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin d → ℝ) ℝ) :
    ‖coefficient p‖ ≤ (d : ℝ)^j * ‖p‖ := by
  classical
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin j → Fin d, ‖p‖ := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_smul]
      exact (mul_le_mul (p.unit_le_opNorm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (by
        intro i
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by
          intro k
          by_cases h : k = σ i <;> simp [h]))))
        (monomial_norm_le σ) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp

private lemma coordinate_expansion
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin d → ℝ) ℝ)
    (x : Fin j → Fin d → ℝ) :
    p x = ∑ σ : Fin j → Fin d,
      p (fun i => Pi.single (σ i) 1) * ∏ i, x i (σ i) := by
  classical
  have hx : x = fun i => ∑ k : Fin d, x i k • Pi.single k 1 := by
    funext i l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, p.map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [p.map_smul_univ]
  simp only [smul_eq_mul, mul_comm]

private lemma coefficient_real
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin d → ℝ) ℝ)
    (x : Fin j → Fin d → ℝ) :
    coefficient p (fun i k => (x i k : ℂ)) = (p x : ℂ) := by
  classical
  rw [coordinate_expansion]
  simp only [coefficient, sum_apply, smul_apply, monomial_apply, Complex.real_smul,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]

private def series (p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ) :
    FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ := fun j => coefficient (p j)

private lemma radius_lower_bound (p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ)
    {r : ℝ≥0} (hr : (r : ℝ≥0∞) < p.radius) :
    (r / (d + 1 : ℝ≥0) : ℝ≥0) ≤ (series p).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  apply (p.summable_norm_mul_pow hr).of_nonneg_of_le
  · intro j
    positivity
  · intro j
    have hd : (0 : ℝ) < d + 1 := by positivity
    have hd' : (d : ℝ) / (d + 1) ≤ 1 := (div_le_one hd).mpr (by linarith)
    calc
      _ ≤ ((d : ℝ)^j * ‖p j‖) * ((r : ℝ) / (d + 1))^j := by
        exact mul_le_mul_of_nonneg_right (coefficient_norm_le (p j)) (by positivity)
      _ = ‖p j‖ * (r : ℝ)^j * ((d : ℝ) / (d + 1))^j := by
        rw [div_pow, div_pow]
        ring
      _ ≤ ‖p j‖ * (r : ℝ)^j * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hd') (by positivity)
      _ = _ := by rw [mul_one]

private lemma radius_pos (p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ)
    (hp : 0 < p.radius) : 0 < (series p).radius := by
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  apply lt_of_lt_of_le _ (radius_lower_bound p hr)
  exact ENNReal.coe_pos.mpr (div_pos (ENNReal.coe_pos.mp hr0) (by positivity))

private lemma norm_real_vector (x : Fin d → ℝ) :
    ‖fun i => (x i : ℂ)‖ = ‖x‖ := by
  simp only [Pi.norm_def, Complex.nnnorm_real]

private lemma series_real {f : (Fin d → ℝ) → ℝ}
    {p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ} {R : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 R) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < R) {x : Fin d → ℝ}
    (hx : ‖x‖ < (r : ℝ) / (d + 1)) :
    (series p).sum (fun i => (x i : ℂ)) = (f x : ℂ) := by
  have hp : 0 < (series p).radius := radius_pos p hf.radius_pos
  have hxq : (fun i => (x i : ℂ)) ∈ Metric.eball 0 (series p).radius := by
    apply Metric.eball_subset_eball (radius_lower_bound p (hr.trans_le hf.r_le))
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, norm_real_vector]
    simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using hx
  have hxp : x ∈ Metric.eball 0 R := by
    apply Metric.eball_subset_eball hr.le
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    exact hx.trans_le (div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg d)))
  have H := Complex.ofRealCLM.hasSum (hf.hasSum hxp)
  have Hq := ((series p).hasFPowerSeriesOnBall hp).hasSum hxq
  simp only [zero_add] at H Hq
  simp only [series, coefficient_real] at Hq
  exact Hq.unique H

private theorem scalar {f : (Fin d → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ g : (Fin d → ℂ) → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ x in 𝓝 (0 : Fin d → ℝ), g (fun i => (x i : ℂ)) = (f x : ℂ) := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  refine ⟨(series p).sum,
    ((series p).hasFPowerSeriesOnBall (radius_pos p hp.radius_pos)).analyticAt, ?_⟩
  have he : 0 < (r : ℝ) / (d + 1) :=
    div_pos (ENNReal.coe_pos.mp hr0) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℝ) he] with x hx
  exact series_real hp hr (by simpa only [Metric.mem_ball, dist_zero_right] using hx)

private theorem scalarAt {f : (Fin d → ℝ) → ℝ} (a : Fin d → ℝ)
    (hf : AnalyticAt ℝ f a) :
    ∃ g : (Fin d → ℂ) → ℂ, AnalyticAt ℂ g (fun i => (a i : ℂ)) ∧
      ∀ᶠ x in 𝓝 a, g (fun i => (x i : ℂ)) = (f x : ℂ) := by
  let shifted : (Fin d → ℝ) → ℝ := fun y => f (a + y)
  have hshifted : AnalyticAt ℝ shifted 0 := by
    change AnalyticAt ℝ (f ∘ fun y => a + y) 0
    apply hf.comp_of_eq (analyticAt_const.add analyticAt_id) ?_
    funext i
    simp
  obtain ⟨g₀, hg₀, heq₀⟩ := scalar hshifted
  refine ⟨fun z => g₀ (z - fun i => (a i : ℂ)), ?_, ?_⟩
  · exact hg₀.comp_of_eq (analyticAt_id.sub analyticAt_const) (by ext i <;> simp)
  · have hsub : Tendsto (fun x : Fin d → ℝ => x - a) (𝓝 a) (𝓝 0) := by
      have hcont : Continuous (fun x : Fin d → ℝ => x - a) :=
        continuous_id.sub continuous_const
      simpa using hcont.tendsto' a 0 (by ext i <;> simp)
    filter_upwards [hsub.eventually heq₀] with x hx
    change g₀ (fun i => (x i : ℂ) - (a i : ℂ)) = (f x : ℂ)
    simpa [shifted, Complex.ofReal_sub, add_sub_cancel_left] using hx

private theorem scalarLocal {f : (Fin d → ℝ) → ℝ} (a : Fin d → ℝ)
    (hf : AnalyticAt ℝ f a) :
    ∃ (r : ℝ) (g : (Fin d → ℂ) → ℂ), 0 < r ∧
      AnalyticOnNhd ℂ g (ball (fun i => (a i : ℂ)) r) ∧
      ∀ x ∈ ball a r, g (fun i => (x i : ℂ)) = (f x : ℂ) := by
  obtain ⟨g, hg, heq⟩ := scalarAt a hf
  obtain ⟨p, R, hp⟩ := hg
  obtain ⟨ρ, hρ, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  obtain ⟨δ, hδ, hδeq⟩ := Metric.mem_nhds_iff.mp heq
  let r : ℝ := min (ρ : ℝ) δ
  have hr : 0 < r := lt_min (ENNReal.coe_pos.mp hρ) hδ
  have hball : ball (fun i => (a i : ℂ)) r ⊆
      Metric.eball (fun i => (a i : ℂ)) (ρ : ℝ≥0∞) := by
    rw [Metric.eball_coe]
    exact Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨r, g, hr, ?_, ?_⟩
  · intro z hz
    exact hp.analyticOnNhd z
      (Metric.eball_subset_eball hρR.le (hball hz))
  · intro x hx
    apply hδeq
    exact Metric.ball_subset_ball (min_le_right _ _) hx

end LocalSeries

private def realIntoComplex {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun i => (x i : ℂ)

private lemma norm_realIntoComplex {n : ℕ} (x : Fin n → ℝ) :
    ‖realIntoComplex x‖ = ‖x‖ := LocalSeries.norm_real_vector x

private lemma norm_realIntoComplex_sub {n : ℕ} (x y : Fin n → ℝ) :
    ‖realIntoComplex x - realIntoComplex y‖ = ‖x - y‖ := by
  have h : realIntoComplex x - realIntoComplex y = realIntoComplex (x - y) := by
    funext i
    simp [realIntoComplex, Complex.ofReal_sub]
  rw [h, norm_realIntoComplex]

private lemma pi_norm_lt_iff_fin {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (x : Fin n → E) {r : ℝ} (hr : 0 < r) :
    ‖x‖ < r ↔ ∀ i, ‖x i‖ < r := by
  by_cases hne : Nonempty (Fin n)
  · letI : Nonempty (Fin n) := hne
    exact pi_norm_lt_iff hr
  · letI : IsEmpty (Fin n) := ⟨fun i => hne ⟨i⟩⟩
    constructor
    · intro _ i
      exact isEmptyElim i
    · intro _
      have hx : x = 0 := by
        funext i
        exact isEmptyElim i
      rw [hx]
      simpa using hr

private lemma realPartCoord_dist_le (z : ℂ) (x : ℝ) :
    ‖(z.re : ℂ) - (x : ℂ)‖ ≤ ‖z - (x : ℂ)‖ := by
  calc
    ‖(z.re : ℂ) - (x : ℂ)‖ = |z.re - x| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ = |(z - (x : ℂ)).re| := by simp
    _ ≤ ‖z - (x : ℂ)‖ := Complex.abs_re_le_norm _

private lemma analytic_eq_of_real_eq {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
    (c : Fin n → ℝ) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hf : AnalyticOnNhd ℂ f (ball (fun i => (c i : ℂ)) R))
    (hg : AnalyticOnNhd ℂ g (ball (fun i => (c i : ℂ)) R))
    (hreal : ∀ x : Fin n → ℝ, (∀ i, ‖(x i : ℂ) - (c i : ℂ)‖ < r) →
      f (fun i => (x i : ℂ)) = g (fun i => (x i : ℂ))) :
    ∀ z : Fin n → ℂ, (∀ i, ‖z i - (c i : ℂ)‖ < r) → f z = g z := by
  classical
  let center : Fin n → ℂ := fun i => (c i : ℂ)
  have hRpos : 0 < R := lt_of_lt_of_le hr hR
  have hInd : ∀ s : Finset (Fin n), ∀ z : Fin n → ℂ,
      (∀ i ∈ s, ‖z i - center i‖ < r) →
      (∀ i ∉ s, ∃ t : ℝ, z i = (t : ℂ) ∧ ‖(t : ℂ) - center i‖ < r) → f z = g z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro z hzC hzR
        let x : Fin n → ℝ := fun i => Classical.choose (hzR i (by simp))
        have hxspec (i : Fin n) : z i = (x i : ℂ) ∧ ‖(x i : ℂ) - center i‖ < r :=
          Classical.choose_spec (hzR i (by simp))
        have hz : z = fun i => (x i : ℂ) := by
          funext i
          exact (hxspec i).1
        rw [hz]
        apply hreal x
        intro i
        exact (hxspec i).2
    | @insert i s hi ih =>
        intro z hzC hzR
        let z₀ : Fin n → ℂ := Function.update z i (center i)
        have hz₀C : ∀ j ∈ s, ‖z₀ j - center j‖ < r := by
          intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simpa [z₀, Function.update_of_ne hji] using hzC j (Finset.mem_insert_of_mem hj)
        have hz₀R : ∀ j ∉ s, ∃ t : ℝ, z₀ j = (t : ℂ) ∧ ‖(t : ℂ) - center j‖ < r := by
          intro j hj
          by_cases hji : j = i
          · subst j
            refine ⟨c i, ?_, ?_⟩
            · simp [z₀, center]
            · simpa [center] using hr
          · obtain ⟨t, hzt, htnorm⟩ := hzR j (by simp [hji, hj])
            refine ⟨t, ?_, htnorm⟩
            simpa [z₀, Function.update_of_ne hji] using hzt
        have hz₀eq : f z₀ = g z₀ := ih z₀ hz₀C hz₀R
        let line : ℂ → Fin n → ℂ := fun w => Function.update z₀ i w
        have hlineAt (w : ℂ) : AnalyticAt ℂ (line ·) w := by
          apply analyticAt_pi_iff.mpr
          intro j
          by_cases hji : j = i
          · subst j
            change AnalyticAt ℂ (fun x : ℂ => Function.update z₀ i x i) w
            rw [show (fun x : ℂ => Function.update z₀ i x i) = (id : ℂ → ℂ) from by
              funext x
              exact Function.update_self i x z₀]
            exact analyticAt_id
          · simpa [line, Function.update_of_ne hji] using
              (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => z₀ j) w)
        letI : Nonempty (Fin n) := ⟨i⟩
        have hmaps : MapsTo line (ball (center i) r) (ball center R) := by
          intro w hw
          rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
          apply (pi_norm_lt_iff hRpos).2
          intro j
          by_cases hji : j = i
          · subst j
            simpa [line, center] using hw.trans_le hR
          · have hcoord : ‖z₀ j - center j‖ < r := by
              by_cases hjs : j ∈ s
              · exact hz₀C j hjs
              · obtain ⟨t, hzt, htnorm⟩ := hz₀R j hjs
                simpa [hzt] using htnorm
            simpa [line, Function.update_of_ne hji] using hcoord.trans_le hR
        have hfline : AnalyticOnNhd ℂ (f ∘ line) (ball (center i) r) :=
          hf.comp (fun w _ => hlineAt w) hmaps
        have hgline : AnalyticOnNhd ℂ (g ∘ line) (ball (center i) r) :=
          hg.comp (fun w _ => hlineAt w) hmaps
        have hrealLine (t : ℝ) (ht : ‖(t : ℂ) - center i‖ < r) :
            f (line (t : ℂ)) = g (line (t : ℂ)) := by
          have hyC : ∀ j ∈ s, ‖(Function.update z₀ i (t : ℂ)) j - center j‖ < r := by
            intro j hj
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            simpa [Function.update_of_ne hji, z₀, Function.update_of_ne hji] using
              hzC j (Finset.mem_insert_of_mem hj)
          have hyR : ∀ j ∉ s,
              ∃ u : ℝ, (Function.update z₀ i (t : ℂ)) j = (u : ℂ) ∧
                ‖(u : ℂ) - center j‖ < r := by
            intro j hj
            by_cases hji : j = i
            · subst j
              exact ⟨t, by simp, ht⟩
            · obtain ⟨u, hzu, hunorm⟩ := hz₀R j hj
              refine ⟨u, ?_, hunorm⟩
              simpa [Function.update_of_ne hji] using hzu
          simpa [line] using ih (Function.update z₀ i (t : ℂ)) hyC hyR
        have hfrequent : ∃ᶠ w in 𝓝[≠] (center i), (f ∘ line) w = (g ∘ line) w := by
          rw [Filter.frequently_iff]
          intro U hU
          obtain ⟨ε, hε, hUsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
          let δ : ℝ := min r ε / 2
          have hδ : 0 < δ := by dsimp [δ]; positivity
          have hδr : δ < r := by dsimp [δ]; have := min_le_left r ε; linarith
          have hδε : δ < ε := by dsimp [δ]; have := min_le_right r ε; linarith
          let t : ℝ := c i + δ
          have htEq : (t : ℂ) - center i = (δ : ℂ) := by simp [t, center]
          have htNorm : ‖(t : ℂ) - center i‖ = δ := by
            rw [htEq, Complex.norm_real, Real.norm_of_nonneg hδ.le]
          have htne : (t : ℂ) ≠ center i := by
            intro he
            have he' : (t : ℂ) = (c i : ℂ) := by simpa [center] using he
            have : c i + δ = c i := Complex.ofReal_injective he'
            linarith
          have htball : (t : ℂ) ∈ ball (center i) ε := by
            rw [Metric.mem_ball, dist_eq_norm, htNorm]
            exact hδε
          refine ⟨(t : ℂ), hUsub ⟨htball, htne⟩, ?_⟩
          simpa only [Function.comp_apply] using hrealLine t (by rw [htNorm]; exact hδr)
        have hlineEq : EqOn (f ∘ line) (g ∘ line) (ball (center i) r) :=
          AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hfline hgline
            (convex_ball (center i) r).isPreconnected (Metric.mem_ball_self hr) hfrequent
        have hzi : z i ∈ ball (center i) r := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact hzC i (Finset.mem_insert_self i s)
        have hzline : z = line (z i) := by
          funext j
          by_cases hji : j = i <;> simp [line, z₀, hji]
        rw [hzline]
        exact hlineEq hzi
  intro z hz
  apply hInd Finset.univ z
  · intro i hi
    exact hz i
  · intro i hi
    exact (hi (Finset.mem_univ i)).elim

private lemma local_extensions_agree {n : ℕ} {U : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} {ra rb : ℝ} {F G : (Fin n → ℂ) → ℂ}
    (hra : 0 < ra) (hrb : 0 < rb)
    (hF : AnalyticOnNhd ℂ F (ball (realIntoComplex a) ra))
    (hG : AnalyticOnNhd ℂ G (ball (realIntoComplex b) rb))
    (hrealF : ∀ x ∈ ball a ra, F (realIntoComplex x) = (U x : ℂ))
    (hrealG : ∀ x ∈ ball b rb, G (realIntoComplex x) = (U x : ℂ))
    (hinter : (ball (realIntoComplex a) ra ∩ ball (realIntoComplex b) rb).Nonempty) :
    EqOn F G (ball (realIntoComplex a) ra ∩ ball (realIntoComplex b) rb) := by
  classical
  let D : Set (Fin n → ℂ) :=
    ball (realIntoComplex a) ra ∩ ball (realIntoComplex b) rb
  let A : Set (Fin n → ℝ) := ball a ra ∩ ball b rb
  obtain ⟨z, hzA, hzB⟩ := hinter
  let c : Fin n → ℝ := fun i => (z i).re
  let cC : Fin n → ℂ := realIntoComplex c
  have hcoordA (i : Fin n) : ‖cC i - realIntoComplex a i‖ < ra := by
    calc
      ‖cC i - realIntoComplex a i‖ ≤ ‖z i - realIntoComplex a i‖ :=
        realPartCoord_dist_le (z i) (a i)
      _ ≤ ‖z - realIntoComplex a‖ := norm_le_pi_norm (z - realIntoComplex a) i
      _ < ra := by simpa [D, Metric.mem_ball, dist_eq_norm] using hzA
  have hcoordB (i : Fin n) : ‖cC i - realIntoComplex b i‖ < rb := by
    calc
      ‖cC i - realIntoComplex b i‖ ≤ ‖z i - realIntoComplex b i‖ :=
        realPartCoord_dist_le (z i) (b i)
      _ ≤ ‖z - realIntoComplex b‖ := norm_le_pi_norm (z - realIntoComplex b) i
      _ < rb := by simpa [D, Metric.mem_ball, dist_eq_norm] using hzB
  have hcA : cC ∈ ball (realIntoComplex a) ra := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (pi_norm_lt_iff_fin _ hra).2 (by
      intro i
      simpa [Pi.sub_apply] using hcoordA i)
  have hcB : cC ∈ ball (realIntoComplex b) rb := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (pi_norm_lt_iff_fin _ hrb).2 (by
      intro i
      simpa [Pi.sub_apply] using hcoordB i)
  have hc : cC ∈ D := ⟨hcA, hcB⟩
  have hcAnorm : ‖realIntoComplex c - realIntoComplex a‖ < ra := by
    simpa only [Metric.mem_ball, dist_eq_norm, cC] using hcA
  have hcBnorm : ‖realIntoComplex c - realIntoComplex b‖ < rb := by
    simpa only [Metric.mem_ball, dist_eq_norm, cC] using hcB
  have hcRealA : c ∈ ball a ra := by
    rw [Metric.mem_ball, dist_eq_norm, ← norm_realIntoComplex_sub]
    exact hcAnorm
  have hcRealB : c ∈ ball b rb := by
    rw [Metric.mem_ball, dist_eq_norm, ← norm_realIntoComplex_sub]
    exact hcBnorm
  have hAopen : IsOpen A := isOpen_ball.inter isOpen_ball
  have hDopen : IsOpen D := isOpen_ball.inter isOpen_ball
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (hAopen.mem_nhds ⟨hcRealA, hcRealB⟩)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (hDopen.mem_nhds hc)
  let R : ℝ := ε / 2
  let r : ℝ := min δ R
  have hR : 0 < R := by dsimp [R]; linarith
  have hr : 0 < r := lt_min hδ hR
  have hrR : r ≤ R := min_le_right _ _
  have hrδ : r ≤ δ := min_le_left _ _
  have hF' : AnalyticOnNhd ℂ F (ball cC R) := by
    intro w hw
    apply hF w
    exact (hεsub (Metric.ball_subset_ball (by dsimp [R]; linarith) hw)).1
  have hG' : AnalyticOnNhd ℂ G (ball cC R) := by
    intro w hw
    apply hG w
    exact (hεsub (Metric.ball_subset_ball (by dsimp [R]; linarith) hw)).2
  have hreal : ∀ x : Fin n → ℝ,
      (∀ i, ‖(x i : ℂ) - (c i : ℂ)‖ < r) →
        F (realIntoComplex x) = G (realIntoComplex x) := by
    intro x hx
    have hxnorm : ‖realIntoComplex x - cC‖ < r :=
      (pi_norm_lt_iff_fin _ hr).2 (by
        intro i
        simpa [realIntoComplex, cC, Pi.sub_apply] using hx i)
    have hxreal : x ∈ ball c δ := by
      rw [Metric.mem_ball, dist_eq_norm, ← norm_realIntoComplex_sub]
      simpa [cC] using hxnorm.trans_le hrδ
    have hxA : x ∈ A := hδsub hxreal
    rw [hrealF x hxA.1, hrealG x hxA.2]
  have hlocal : ∀ w : Fin n → ℂ,
      (∀ i, ‖w i - cC i‖ < r) → F w = G w :=
    analytic_eq_of_real_eq c hr hrR hF' hG' hreal
  have heq : F =ᶠ[𝓝 cC] G := by
    filter_upwards [Metric.ball_mem_nhds cC hr] with w hw
    have hwcoords : ∀ i, ‖w i - cC i‖ < r := by
      have hn : ‖w - cC‖ < r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      simpa [Pi.sub_apply] using (pi_norm_lt_iff_fin _ hr).mp hn
    exact hlocal w hwcoords
  have hF_D : AnalyticOnNhd ℂ F D := fun w hw => hF w hw.1
  have hG_D : AnalyticOnNhd ℂ G D := fun w hw => hG w hw.2
  have hDpre : IsPreconnected D :=
    (convex_ball (realIntoComplex a) ra).inter
      (convex_ball (realIntoComplex b) rb) |>.isPreconnected
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    hF_D hG_D hDpre hc heq

/-- A real-analytic function on an open set of real vectors extends to a holomorphic function on an
open complex neighbourhood of the complexified set, agreeing with it at every real point of that
neighbourhood; the real points of the neighbourhood lie in the set. Local extensions at the centres
are glued pointwise: two of them agree on the overlap of their complex balls, so no compactness is
used. Source: 04-calculus.tex:95–158 (analytic functions and their complex extensions). -/
private theorem realAnalytic_complexExtension_open {d : ℕ} {D : Set (Fin d → ℝ)} (hD : IsOpen D)
    {f : (Fin d → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f D) :
    ∃ (W : Set (Fin d → ℂ)) (V : (Fin d → ℂ) → ℂ), IsOpen W ∧
      (∀ x ∈ D, (fun i => (x i : ℂ)) ∈ W) ∧ AnalyticOnNhd ℂ V W ∧
      ∀ x : Fin d → ℝ, (fun i => (x i : ℂ)) ∈ W → x ∈ D ∧ V (fun i => (x i : ℂ)) = (f x : ℂ) := by
  classical
  -- a local extension at each centre, on a ball shrunk into `D`
  have hlocal : ∀ a : D, ∃ (r : ℝ) (g : (Fin d → ℂ) → ℂ), 0 < r ∧
      AnalyticOnNhd ℂ g (Metric.ball (fun i => (a.1 i : ℂ)) r) ∧
      Metric.ball a.1 r ⊆ D ∧
      ∀ x ∈ Metric.ball a.1 r, g (fun i => (x i : ℂ)) = (f x : ℂ) := by
    intro a
    obtain ⟨r₀, g, hr₀, hg, hreal⟩ :=
      LocalSeries.scalarLocal a.1 (hf a.1 a.2)
    obtain ⟨δ, hδ, hδD⟩ := Metric.isOpen_iff.mp hD a.1 a.2
    refine ⟨min r₀ δ, g, lt_min hr₀ hδ, ?_, ?_, ?_⟩
    · intro z hz
      exact hg z (Metric.ball_subset_ball (min_le_left _ _) hz)
    · intro x hx
      exact hδD (Metric.ball_subset_ball (min_le_right _ _) hx)
    · intro x hx
      exact hreal x (Metric.ball_subset_ball (min_le_left _ _) hx)
  choose r g hr hg hsub hagree using hlocal
  -- the glued domain: half-radius balls around the centres
  let W : Set (Fin d → ℂ) := ⋃ a : D, Metric.ball (fun i => (a.1 i : ℂ)) (r a / 2)
  have hWopen : IsOpen W := isOpen_iUnion fun a => Metric.isOpen_ball
  have hmemW : ∀ z ∈ W, ∃ a : D, z ∈ Metric.ball (fun i => (a.1 i : ℂ)) (r a / 2) :=
    fun z hz => Set.mem_iUnion.mp hz
  have hWD : ∀ x ∈ D, (fun i => (x i : ℂ)) ∈ W := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩
  -- two local extensions agree where their balls meet
  have hpair : ∀ a b : D, ∀ z : Fin d → ℂ,
      z ∈ Metric.ball (fun i => (a.1 i : ℂ)) (r a / 2) →
      z ∈ Metric.ball (fun i => (b.1 i : ℂ)) (r b / 2) → g a z = g b z := by
    intro a b z hza' hzb'
    have hza : z ∈ Metric.ball (fun i => (a.1 i : ℂ)) (r a) :=
      Metric.ball_subset_ball (by linarith [hr a]) hza'
    have hzb : z ∈ Metric.ball (fun i => (b.1 i : ℂ)) (r b) :=
      Metric.ball_subset_ball (by linarith [hr b]) hzb'
    exact (local_extensions_agree (U := f) (hr a) (hr b) (hg a) (hg b)
      (hagree a) (hagree b) ⟨z, hza, hzb⟩) ⟨hza, hzb⟩
  let V : (Fin d → ℂ) → ℂ := fun z =>
    if h : ∃ a : D, z ∈ Metric.ball (fun i => (a.1 i : ℂ)) (r a / 2) then
      g (Classical.choose h) z else 0
  have hVeq : ∀ a : D, ∀ z ∈ Metric.ball (fun i => (a.1 i : ℂ)) (r a / 2), V z = g a z := by
    intro a z hz
    show (if h : ∃ a : D, z ∈ Metric.ball (fun i => (a.1 i : ℂ)) (r a / 2) then
      g (Classical.choose h) z else 0) = g a z
    have hex : ∃ b : D, z ∈ Metric.ball (fun i => (b.1 i : ℂ)) (r b / 2) := ⟨a, hz⟩
    rw [dif_pos hex]
    exact hpair _ _ z (Classical.choose_spec hex) hz
  refine ⟨W, V, hWopen, hWD, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha⟩ := hmemW z hz
    have hVg : V =ᶠ[nhds z] g a :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha) (fun w hw => hVeq a w hw)
    exact (hg a z (Metric.ball_subset_ball (by linarith [hr a]) ha)).congr hVg.symm
  · intro x hx
    obtain ⟨a, ha⟩ := hmemW _ hx
    have hxa : x ∈ Metric.ball a.1 (r a) := by
      have h1 : ‖(fun i => (x i : ℂ)) - (fun i => (a.1 i : ℂ))‖ < r a / 2 := by
        rw [Metric.mem_ball, dist_eq_norm] at ha
        exact ha
      have h2 := norm_realIntoComplex_sub x a.1
      have h3 : ‖x - a.1‖ < r a / 2 := by
        rw [← h2]
        exact h1
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hr a]
    refine ⟨hsub a hxa, ?_⟩
    rw [hVeq a _ ha]
    exact hagree a x hxa

/-- A jet of an analytic function of the ordinary coordinates is analytic there. -/
private theorem analytic_independentJet {N : ℕ} (word : List (Fin N))
    (f : Space N → ℝ) {x : Space N} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (independentJet word f) x := by
  induction word with
  | nil => simpa [independentJet] using hf
  | cons j rest ih =>
      change AnalyticAt ℝ
        (fun y => fderiv ℝ (independentJet rest f) y (Pi.single j 1)) x
      have hd : AnalyticAt ℝ (fun y => fderiv ℝ (independentJet rest f) y) x := ih.fderiv
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).analyticAt _).comp hd

/-- Functions that agree near a point have independent jets that agree there: the jet is an iterated
partial derivative, and the derivative of a function that agrees near `x` agrees near `x`. -/
private lemma independentJet_eventuallyEq {N : ℕ} {x : Space N} (word : List (Fin N)) :
    ∀ {f g : Space N → ℝ}, f =ᶠ[𝓝 x] g →
      independentJet word f =ᶠ[𝓝 x] independentJet word g := by
  induction word with
  | nil =>
      intro f g h
      exact h
  | cons j rest ih =>
      intro f g h
      have hd : fderiv ℝ (independentJet rest f) =ᶠ[𝓝 x] fderiv ℝ (independentJet rest g) :=
        (ih h).fderiv
      filter_upwards [hd] with y hy
      show fderiv ℝ (independentJet rest f) y (Pi.single j 1) =
        fderiv ℝ (independentJet rest g) y (Pi.single j 1)
      rw [hy]

end BoundedCallExtension

/- Proof outline. The call's analytic extension is analytic on the open room that contains the arguments
of every ordinary point of the context, and it equals the kernel transfer on the part of the room inside
the kernel domain. Let `D` be the ordinary points of the chart domain whose arguments lie in the room, and
let `g t := independentJet word extension (arguments t)`, analytic on `D`. A holomorphic extension `Gc` of
`g` exists on an open set `U ⊇ D` (`realAnalytic_complexExtension_open`). The complexified ordinary part of
every real point of the context lies in `U`, so `FrameMaps.exists_scaledOrdinaryFunction` gives a field on
the context's frame, with value `g` of the ordinary part, and a full map. At a point of the chart's selected
set, the regularity of the atomic presentation puts the arguments in the kernel domain. The extension and
the kernel transfer agree on the open set `room ∩ kernel.domain` around them, so their independent jets
agree there, and the identity of the call's arguments gives the value.
Source: 11-counting.tex:854–862,670–702; 10-terminal.tex:64–80,846–946; 04-calculus.tex:95–158,623–652. -/
/-- **Bounded-clock calls.** A jet of a call with the ordinary analytic input alternative is an
ordinary analytic packet of the context (its normalized formula is a packet constant in the free
inputs) with a full map from the context carrying the factor-transport sidecar (the ordinary-analytic
map kind).
Source: 11-counting.tex:854–862; 10-terminal.tex:64–80,846–946; 04-calculus.tex:95–158,623–652. -/
theorem boundedCallAtom_map_with_source {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicMapContext H) (i : Fin A.count) (j : Fin T.callCount)
    (word : List (Fin (T.call j).argumentCount)) (hi : A.atom i = .primitive j word)
    (hj : (H.input j).IsOrdinary) :
    ∃ Y : AtomicMapAtom X (.primitive j word),
      ∃ arguments : Space H.ordinaryCount → Space (T.call j).argumentCount,
        AnalyticOnNhd ℝ arguments H.coordinates.ordinaryDomain ∧
        (∀ x ∈ H.coordinates.domain,
          (T.call j).arguments (H.map x) =
            arguments (fun l => x (Fin.castAdd H.freeCount l))) ∧
        ∃ room : Set (Space (T.call j).argumentCount), IsOpen room ∧
          (∀ t ∈ H.coordinates.ordinaryDomain, arguments t ∈ room) ∧
          ∃ extension : Space (T.call j).argumentCount → ℝ,
            AnalyticOnNhd ℝ extension room ∧
            Set.EqOn extension (T.call j).primitive.kernel.transfer
              (room ∩ (T.call j).primitive.kernel.domain) ∧
            ∃ (D : Set (Space H.ordinaryCount)) (g : Space H.ordinaryCount → ℝ),
              D = H.coordinates.ordinaryDomain ∩ arguments ⁻¹' room ∧
              g = (fun t => independentJet word extension (arguments t)) ∧
              IsOpen D ∧ AnalyticOnNhd ℝ g D ∧
              ∃ (U : Set (ComplexSpace H.ordinaryCount))
                (Gc : ComplexSpace H.ordinaryCount → ℂ), IsOpen U ∧
                (∀ t ∈ D, (fun l => (t l : ℂ)) ∈ U) ∧
                AnalyticOnNhd ℂ Gc U ∧
                (∀ t : Space H.ordinaryCount, (fun l => (t l : ℂ)) ∈ U →
                  t ∈ D ∧ Gc (fun l => (t l : ℂ)) = (g t : ℂ)) ∧
                (∀ x ∈ X.field.core.realDomain,
                  (fun l => (x (Fin.castAdd H.freeCount l) : ℂ)) ∈ U) ∧
                ∃ hf₀ : AnalyticAt ℝ g H.point,
                  OrdinaryFunctionSourceConstruction X.field U Gc g hf₀ Y.field := by
  classical
  cases hin : H.input j with
  | primitive input identity =>
      rw [hin] at hj
      simp only [Hilbert16.Blueprint.TerminalCallFlagInput.IsOrdinary] at hj
  | ordinary arguments analytic identity room room_open argsInRoom extension extension_analytic
      extension_identity =>
    -- the ordinary points of the chart whose arguments lie in the room of the extension
    let D : Set (Space H.ordinaryCount) :=
      H.coordinates.ordinaryDomain ∩ arguments ⁻¹' room
    have hDopen : IsOpen D :=
      analytic.continuousOn.isOpen_inter_preimage H.coordinates.ordinary_open room_open
    -- the call's analytic extension, as a function of the ordinary coordinates
    let g : Space H.ordinaryCount → ℝ :=
      fun t => independentJet word extension (arguments t)
    have hganalytic : AnalyticOnNhd ℝ g D := by
      intro t ht
      exact AnalyticAt.comp (g := independentJet word extension) (f := arguments) (x := t)
        (BoundedCallExtension.analytic_independentJet word _
          (extension_analytic (arguments t) ht.2))
        (analytic t ht.1)
    -- a holomorphic extension of `g` on an open set containing the ordinary points of `D`
    obtain ⟨U, Gc, hUopen, hDU, hGanalytic, hGreal⟩ :=
      BoundedCallExtension.realAnalytic_complexExtension_open hDopen hganalytic
    have hGdiff : DifferentiableOn ℂ Gc U := hGanalytic.differentiableOn
    have hreal : ∀ t : Space H.ordinaryCount, (fun l => (t l : ℂ)) ∈ U →
        Gc (fun l => (t l : ℂ)) = (g t : ℂ) := fun t ht => (hGreal t ht).2
    -- the complexified ordinary part of every real point of the context lies in `U`
    have hroom : ∀ x ∈ X.field.core.realDomain,
        (fun l => (x (Fin.castAdd H.freeCount l) : ℂ)) ∈ U := by
      intro x hx
      have hxr := X.room x hx
      exact hDU (fun l => x (Fin.castAdd H.freeCount l))
        ⟨H.roomOrdinary_subset hxr.1, argsInRoom _ (H.roomOrdinary_subset hxr.1)⟩
    -- the frame of the context is kept, with the holomorphic value `g` on the context
    obtain ⟨Q, hQflag, hQatlas, hQbg, hQlog, hQlift, hQfree, hQdom, hQval, M, hM, hQcutoff, hf₀, hsource⟩ :=
      Hilbert16.FrameMaps.exists_scaledOrdinaryFunction_with_source X.field H.coordinates X.flag U hUopen Gc
        hGdiff g hreal hroom
    refine ⟨{ field := Q
              flag := hQflag
              cutoff_values := hQcutoff
              backgroundAtlas := hQatlas
              background := hQbg
              logarithm := hQlog
              lift := hQlift
              free_domain := hQfree
              input_room := fun x hx => by rw [hQdom]; exact hx
              value := ?_
              map := ⟨M, hM⟩ }, arguments, analytic, identity, room, room_open,
      argsInRoom, extension, extension_analytic, extension_identity, D, g, rfl, rfl,
      hDopen, hganalytic, U, Gc, hUopen, hDU, hGanalytic, hGreal, hroom, hf₀, hsource⟩
    intro x hx hsel
    have hxr := X.room x hx
    have hxd : x ∈ H.coordinates.domain :=
      ⟨H.roomOrdinary_subset hxr.1, H.roomFree_subset hxr.2⟩
    -- at a selected point the call's arguments lie in the kernel domain
    have hreg := A.regular i (H.map x) (H.target_room x hxr.1 hxr.2 hsel)
    rw [hi] at hreg
    -- the arguments of the ordinary part of `x` lie in the open set `room ∩ kernel.domain`
    have hp : arguments (fun l => x (Fin.castAdd H.freeCount l)) ∈
        room ∩ (T.call j).primitive.kernel.domain := by
      refine ⟨argsInRoom _ (H.roomOrdinary_subset hxr.1), ?_⟩
      rw [← identity x hxd]
      exact hreg
    -- there the extension agrees with the kernel transfer, so their independent jets agree
    have hnhds : extension =ᶠ[𝓝 (arguments (fun l => x (Fin.castAdd H.freeCount l)))]
        (T.call j).primitive.kernel.transfer :=
      Filter.eventually_of_mem
        ((room_open.inter (T.call j).primitive.kernel.domain_open).mem_nhds hp)
        (fun y hy => extension_identity hy)
    have h1 := hQval x (by rw [hQdom]; exact hx)
    rw [h1]
    show independentJet word extension (arguments (fun l => x (Fin.castAdd H.freeCount l))) =
      independentJet word (T.call j).primitive.kernel.transfer ((T.call j).arguments (H.map x))
    rw [identity x hxd]
    exact (BoundedCallExtension.independentJet_eventuallyEq word hnhds).eq_of_nhds

/-- Bounded-call jets retain the actual ordinary evaluation map and its
preparation domain certificate together with all normalized-extension,
argument, value and ordinary-source witnesses.
Source: 11-counting.tex:838–871; 10-terminal.tex:64–80,846–946;
03-separation.tex:91–112; 04-calculus.tex:95–158,623–652. -/
theorem boundedCallAtom_map_with_domainPullbacks {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicMapContext H) (i : Fin A.count) (j : Fin T.callCount)
    (word : List (Fin (T.call j).argumentCount)) (hi : A.atom i = .primitive j word)
    (hj : (H.input j).IsOrdinary) :
    ∃ Y : AtomicMapAtom X (.primitive j word),
      ∃ M : PreparedPacketEvaluationMap X.field.core Y.field.core,
        PreparedScaleLossTransport M ∧
        Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core M.prepare ∧
      ∃ arguments : Space H.ordinaryCount → Space (T.call j).argumentCount,
        AnalyticOnNhd ℝ arguments H.coordinates.ordinaryDomain ∧
        (∀ x ∈ H.coordinates.domain,
          (T.call j).arguments (H.map x) =
            arguments (fun l => x (Fin.castAdd H.freeCount l))) ∧
        ∃ room : Set (Space (T.call j).argumentCount), IsOpen room ∧
          (∀ t ∈ H.coordinates.ordinaryDomain, arguments t ∈ room) ∧
          ∃ extension : Space (T.call j).argumentCount → ℝ,
            AnalyticOnNhd ℝ extension room ∧
            Set.EqOn extension (T.call j).primitive.kernel.transfer
              (room ∩ (T.call j).primitive.kernel.domain) ∧
            ∃ (D : Set (Space H.ordinaryCount)) (g : Space H.ordinaryCount → ℝ),
              D = H.coordinates.ordinaryDomain ∩ arguments ⁻¹' room ∧
              g = (fun t => independentJet word extension (arguments t)) ∧
              IsOpen D ∧ AnalyticOnNhd ℝ g D ∧
              ∃ (U : Set (ComplexSpace H.ordinaryCount))
                (Gc : ComplexSpace H.ordinaryCount → ℂ), IsOpen U ∧
                (∀ t ∈ D, (fun l => (t l : ℂ)) ∈ U) ∧
                AnalyticOnNhd ℂ Gc U ∧
                (∀ t : Space H.ordinaryCount, (fun l => (t l : ℂ)) ∈ U →
                  t ∈ D ∧ Gc (fun l => (t l : ℂ)) = (g t : ℂ)) ∧
                (∀ x ∈ X.field.core.realDomain,
                  (fun l => (x (Fin.castAdd H.freeCount l) : ℂ)) ∈ U) ∧
                ∃ hf₀ : AnalyticAt ℝ g H.point,
                  OrdinaryFunctionSourceConstruction X.field U Gc g hf₀ Y.field := by
  classical
  cases hin : H.input j with
  | primitive input identity =>
      rw [hin] at hj
      simp only [Hilbert16.Blueprint.TerminalCallFlagInput.IsOrdinary] at hj
  | ordinary arguments analytic identity room room_open argsInRoom extension extension_analytic
      extension_identity =>
    -- the ordinary points of the chart whose arguments lie in the room of the extension
    let D : Set (Space H.ordinaryCount) :=
      H.coordinates.ordinaryDomain ∩ arguments ⁻¹' room
    have hDopen : IsOpen D :=
      analytic.continuousOn.isOpen_inter_preimage H.coordinates.ordinary_open room_open
    -- the call's analytic extension, as a function of the ordinary coordinates
    let g : Space H.ordinaryCount → ℝ :=
      fun t => independentJet word extension (arguments t)
    have hganalytic : AnalyticOnNhd ℝ g D := by
      intro t ht
      exact AnalyticAt.comp (g := independentJet word extension) (f := arguments) (x := t)
        (BoundedCallExtension.analytic_independentJet word _
          (extension_analytic (arguments t) ht.2))
        (analytic t ht.1)
    -- a holomorphic extension of `g` on an open set containing the ordinary points of `D`
    obtain ⟨U, Gc, hUopen, hDU, hGanalytic, hGreal⟩ :=
      BoundedCallExtension.realAnalytic_complexExtension_open hDopen hganalytic
    have hGdiff : DifferentiableOn ℂ Gc U := hGanalytic.differentiableOn
    have hreal : ∀ t : Space H.ordinaryCount, (fun l => (t l : ℂ)) ∈ U →
        Gc (fun l => (t l : ℂ)) = (g t : ℂ) := fun t ht => (hGreal t ht).2
    -- the complexified ordinary part of every real point of the context lies in `U`
    have hroom : ∀ x ∈ X.field.core.realDomain,
        (fun l => (x (Fin.castAdd H.freeCount l) : ℂ)) ∈ U := by
      intro x hx
      have hxr := X.room x hx
      exact hDU (fun l => x (Fin.castAdd H.freeCount l))
        ⟨H.roomOrdinary_subset hxr.1, argsInRoom _ (H.roomOrdinary_subset hxr.1)⟩
    -- the frame of the context is kept, with the holomorphic value `g` on the context
    obtain ⟨Q, hQflag, hQatlas, hQbg, hQlog, hQlift, hQfree, hQdom, hQval, M, hM, hMdomains, hQcutoff, hf₀, hsource⟩ :=
      Hilbert16.FrameMaps.exists_scaledOrdinaryFunction_with_domainPullbacks X.field H.coordinates X.flag U hUopen Gc
        hGdiff g hreal hroom
    refine ⟨{ field := Q
              flag := hQflag
              cutoff_values := hQcutoff
              backgroundAtlas := hQatlas
              background := hQbg
              logarithm := hQlog
              lift := hQlift
              free_domain := hQfree
              input_room := fun x hx => by rw [hQdom]; exact hx
              value := ?_
              map := ⟨M, hM⟩ }, M, hM, hMdomains, arguments, analytic, identity, room, room_open,
      argsInRoom, extension, extension_analytic, extension_identity, D, g, rfl, rfl,
      hDopen, hganalytic, U, Gc, hUopen, hDU, hGanalytic, hGreal, hroom, hf₀, hsource⟩
    intro x hx hsel
    have hxr := X.room x hx
    have hxd : x ∈ H.coordinates.domain :=
      ⟨H.roomOrdinary_subset hxr.1, H.roomFree_subset hxr.2⟩
    -- at a selected point the call's arguments lie in the kernel domain
    have hreg := A.regular i (H.map x) (H.target_room x hxr.1 hxr.2 hsel)
    rw [hi] at hreg
    -- the arguments of the ordinary part of `x` lie in the open set `room ∩ kernel.domain`
    have hp : arguments (fun l => x (Fin.castAdd H.freeCount l)) ∈
        room ∩ (T.call j).primitive.kernel.domain := by
      refine ⟨argsInRoom _ (H.roomOrdinary_subset hxr.1), ?_⟩
      rw [← identity x hxd]
      exact hreg
    -- there the extension agrees with the kernel transfer, so their independent jets agree
    have hnhds : extension =ᶠ[𝓝 (arguments (fun l => x (Fin.castAdd H.freeCount l)))]
        (T.call j).primitive.kernel.transfer :=
      Filter.eventually_of_mem
        ((room_open.inter (T.call j).primitive.kernel.domain_open).mem_nhds hp)
        (fun y hy => extension_identity hy)
    have h1 := hQval x (by rw [hQdom]; exact hx)
    rw [h1]
    show independentJet word extension (arguments (fun l => x (Fin.castAdd H.freeCount l))) =
      independentJet word (T.call j).primitive.kernel.transfer ((T.call j).arguments (H.map x))
    rw [identity x hxd]
    exact (BoundedCallExtension.independentJet_eventuallyEq word hnhds).eq_of_nhds


/-- A bounded-clock call with ordinary analytic inputs has a full map from the context.
Source: 11-counting.tex:854–862; 10-terminal.tex:64–80,846–946; 04-calculus.tex:95–158,623–652. -/
theorem boundedCallAtom_map {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicMapContext H) (i : Fin A.count) (j : Fin T.callCount)
    (word : List (Fin (T.call j).argumentCount)) (hi : A.atom i = .primitive j word)
    (hj : (H.input j).IsOrdinary) :
    Nonempty (AtomicMapAtom X (.primitive j word)) := by
  obtain ⟨Y, _⟩ := boundedCallAtom_map_with_source H X i j word hi hj
  exact ⟨Y⟩

/-- The full-map construction on a primitive chart-frame context.
Source: 11-counting.tex:838–871; 04-calculus.tex:95–158,623–652. -/
theorem boundedCallAtom_frame {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicFrameContext H) (i : Fin A.count) (j : Fin T.callCount)
    (word : List (Fin (T.call j).argumentCount)) (hi : A.atom i = .primitive j word)
    (hj : (H.input j).IsOrdinary) :
    Nonempty (AtomicFrameAtom X (.primitive j word)) := by
  obtain ⟨Y⟩ := boundedCallAtom_map H X.toMapContext i j word hi hj
  exact ⟨Y.toFrameAtom⟩

end Hilbert16.RawPackets
