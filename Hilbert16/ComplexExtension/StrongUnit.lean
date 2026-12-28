import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Holomorphic extensions of real analytic units

The local power series of a real analytic function can be evaluated on the
complexification of its variables on a smaller neighborhood.
-/
-- Contains passages from `OAI/Analysis/SymmetricDomains/Vector.lean` and `VectorLift.lean` (openai/math, Apache-2.0), changed.
noncomputable section

open Set Filter Metric
open scoped Topology BigOperators NNReal ENNReal

namespace Hilbert16.ComplexExtension

namespace LocalSeries

variable {d j : ℕ}

def monomial (σ : Fin j → Fin d) :
    ContinuousMultilinearMap ℂ (fun _ : Fin j => Fin d → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ j ℂ).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (σ i))

lemma monomial_apply (σ : Fin j → Fin d) (x : Fin j → Fin d → ℂ) :
    monomial σ x = ∏ i, x i (σ i) := by
  simp [monomial, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]

lemma monomial_norm_le (σ : Fin j → Fin d) : ‖monomial σ‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro x
  rw [monomial_apply, one_mul]
  exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => norm_le_pi_norm (x i) (σ i)))

def coefficient (p : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin d → ℝ) ℝ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin j => Fin d → ℂ) ℂ :=
  ∑ σ : Fin j → Fin d, (p (fun i => Pi.single (σ i) 1)) • monomial σ

lemma coefficient_norm_le (p : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin d → ℝ) ℝ) :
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

lemma coordinate_expansion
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

lemma coefficient_real
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin d → ℝ) ℝ)
    (x : Fin j → Fin d → ℝ) :
    coefficient p (fun i k => (x i k : ℂ)) = (p x : ℂ) := by
  classical
  rw [coordinate_expansion]
  simp only [coefficient, sum_apply, smul_apply, monomial_apply, Complex.real_smul,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]

def series (p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ) :
    FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ := fun j => coefficient (p j)

lemma radius_lower_bound (p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ)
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

lemma radius_pos (p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ)
    (hp : 0 < p.radius) : 0 < (series p).radius := by
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  apply lt_of_lt_of_le _ (radius_lower_bound p hr)
  exact ENNReal.coe_pos.mpr (div_pos (ENNReal.coe_pos.mp hr0) (by positivity))

lemma norm_real_vector (x : Fin d → ℝ) :
    ‖fun i => (x i : ℂ)‖ = ‖x‖ := by
  simp only [Pi.norm_def, Complex.nnnorm_real]

lemma series_real {f : (Fin d → ℝ) → ℝ}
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

theorem scalar {f : (Fin d → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) :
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

theorem scalarAt {f : (Fin d → ℝ) → ℝ} (a : Fin d → ℝ)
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

theorem scalarLocal {f : (Fin d → ℝ) → ℝ} (a : Fin d → ℝ)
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

def realIntoComplex {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun i => (x i : ℂ)

lemma norm_realIntoComplex {n : ℕ} (x : Fin n → ℝ) :
    ‖realIntoComplex x‖ = ‖x‖ := LocalSeries.norm_real_vector x

lemma norm_realIntoComplex_sub {n : ℕ} (x y : Fin n → ℝ) :
    ‖realIntoComplex x - realIntoComplex y‖ = ‖x - y‖ := by
  have h : realIntoComplex x - realIntoComplex y = realIntoComplex (x - y) := by
    funext i
    simp [realIntoComplex, Complex.ofReal_sub]
  rw [h, norm_realIntoComplex]

lemma pi_norm_lt_iff_fin {n : ℕ} {E : Type*} [NormedAddCommGroup E]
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

lemma realPartCoord_dist_le (z : ℂ) (x : ℝ) :
    ‖(z.re : ℂ) - (x : ℂ)‖ ≤ ‖z - (x : ℂ)‖ := by
  calc
    ‖(z.re : ℂ) - (x : ℂ)‖ = |z.re - x| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ = |(z - (x : ℂ)).re| := by simp
    _ ≤ ‖z - (x : ℂ)‖ := Complex.abs_re_le_norm _

lemma isCompact_argumentCube (n : ℕ) :
    IsCompact (Hilbert16.Preparation.argumentCube n) := by
  have hbox : Hilbert16.Preparation.argumentCube n =
      Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp [Hilbert16.Preparation.argumentCube, abs_le, Pi.le_def, forall_and]
  rw [hbox]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

lemma analytic_eq_of_real_eq {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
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

lemma local_extensions_agree {n : ℕ} {U : (Fin n → ℝ) → ℝ}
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

end Hilbert16.ComplexExtension

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Preparation Hilbert16.ComplexExtension

/-- A positive real analytic unit on a compact argument cube extends to a
holomorphic nonvanishing function on a complex neighborhood of that cube. -/
theorem strong_unit_complex_extension_proof :
    Preparation.StrongUnitComplexExtension := by
  classical
  intro n U hU hpos
  let K : Type := {a : Preparation.Space n // a ∈ Preparation.argumentCube n}
  have hlocal (a : K) :
      ∃ (r : ℝ) (g : (Fin n → ℂ) → ℂ), 0 < r ∧
        AnalyticOnNhd ℂ g (ball (realIntoComplex a.1) r) ∧
        ∀ x ∈ ball a.1 r, g (realIntoComplex x) = (U x : ℂ) :=
    LocalSeries.scalarLocal a.1 (hU a.1 a.2)
  choose r F hr hF hreal using hlocal
  have hcover : Preparation.argumentCube n ⊆
      ⋃ a : K, ball a.1 (r a / 2) := by
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨⟨x, hx⟩, ?_⟩
    have hrx : 0 < r (⟨x, hx⟩ : K) := hr ⟨x, hx⟩
    exact Metric.mem_ball_self (by positivity)
  obtain ⟨s, hs⟩ := (isCompact_argumentCube n).elim_finite_subcover
    (fun a : K => ball a.1 (r a / 2)) (fun _ => isOpen_ball) hcover
  let J : Type := {a : K // a ∈ s}
  let W₀ : Set (Fin n → ℂ) :=
    ⋃ j : J, ball (realIntoComplex j.1.1) (r j.1 / 2)
  have hW₀open : IsOpen W₀ := by
    apply isOpen_iUnion
    intro j
    exact isOpen_ball
  have hCubeW₀ : ∀ x ∈ Preparation.argumentCube n, realIntoComplex x ∈ W₀ := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hxa' : x ∈ ball a.1 (r a / 2) := hxa
    have hcx : realIntoComplex x ∈ ball (realIntoComplex a.1) (r a / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hrealnorm : ‖x - a.1‖ < r a / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxa'
      rw [norm_realIntoComplex_sub]
      exact hrealnorm
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hcx⟩
  have hcompat (j k : J) :
      EqOn (F j.1) (F k.1)
        (ball (realIntoComplex j.1.1) (r j.1 / 2) ∩
          ball (realIntoComplex k.1.1) (r k.1 / 2)) := by
    intro z hz
    have hzA : z ∈ ball (realIntoComplex j.1.1) (r j.1) :=
      Metric.ball_subset_ball (by linarith [hr j.1]) hz.1
    have hzB : z ∈ ball (realIntoComplex k.1.1) (r k.1) :=
      Metric.ball_subset_ball (by linarith [hr k.1]) hz.2
    exact (local_extensions_agree (hr j.1) (hr k.1) (hF j.1) (hF k.1)
      (hreal j.1) (hreal k.1) ⟨z, ⟨hzA, hzB⟩⟩) ⟨hzA, hzB⟩
  let V : (Fin n → ℂ) → ℂ := fun z =>
    if hz : z ∈ W₀ then
      F (Classical.choose (Set.mem_iUnion.mp hz)).1 z
    else 0
  have hVeq (z : Fin n → ℂ) (j : J) (hz : z ∈ W₀)
      (hj : z ∈ ball (realIntoComplex j.1.1) (r j.1 / 2)) :
      V z = F j.1 z := by
    simp only [V, dif_pos hz]
    exact hcompat (Classical.choose (Set.mem_iUnion.mp hz)) j
      ⟨Classical.choose_spec (Set.mem_iUnion.mp hz), hj⟩
  have hVanalytic : AnalyticOnNhd ℂ V W₀ := by
    intro z hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    have hjbig : z ∈ ball (realIntoComplex j.1.1) (r j.1) :=
      Metric.ball_subset_ball (by linarith [hr j.1]) hj
    have heventually : V =ᶠ[𝓝 z] F j.1 := by
      filter_upwards [(isOpen_ball.mem_nhds hj)] with w hw
      exact hVeq w j (Set.mem_iUnion.mpr ⟨j, hw⟩) hw
    exact (hF j.1 z hjbig).congr heventually.symm
  have hVreal (x : Fin n → ℝ) (hx : x ∈ Preparation.argumentCube n) :
      V (realIntoComplex x) = (U x : ℂ) := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hCubeW₀ x hx)
    have hxhalf : x ∈ ball j.1.1 (r j.1 / 2) := by
      have hjnorm : ‖realIntoComplex x - realIntoComplex j.1.1‖ < r j.1 / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hj
      rw [Metric.mem_ball, dist_eq_norm, ← norm_realIntoComplex_sub]
      exact hjnorm
    have hxfull : x ∈ ball j.1.1 (r j.1) :=
      Metric.ball_subset_ball (by linarith [hr j.1]) hxhalf
    rw [hVeq (realIntoComplex x) j (hCubeW₀ x hx) hj, hreal j.1 x hxfull]
  let W : Set (Fin n → ℂ) := W₀ ∩ {z | V z ≠ 0}
  have hWopen : IsOpen W := by
    change IsOpen (W₀ ∩ {z | V z ≠ 0})
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hcont : ContinuousAt V z := (hVanalytic z hz.1).continuousAt
    have hnonzero : {w : ℂ | w ≠ 0} ∈ 𝓝 (V z) := isOpen_ne.mem_nhds hz.2
    have hpre : V ⁻¹' {w : ℂ | w ≠ 0} ∈ 𝓝 z := hcont.preimage_mem_nhds hnonzero
    have hW₀nhds : W₀ ∈ 𝓝 z := hW₀open.mem_nhds hz.1
    filter_upwards [hW₀nhds, hpre] with w hwW₀ hwV
    exact ⟨hwW₀, by simpa using hwV⟩
  have hCubeW : ∀ x ∈ Preparation.argumentCube n, realIntoComplex x ∈ W := by
    intro x hx
    change realIntoComplex x ∈ W₀ ∩ {z | V z ≠ 0}
    refine ⟨hCubeW₀ x hx, ?_⟩
    change V (realIntoComplex x) ≠ 0
    rw [hVreal x hx]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos x hx))
  refine ⟨W, V, hWopen, hCubeW, ?_, ?_, ?_⟩
  · intro z hz
    exact hVanalytic z hz.1
  · intro z hz
    exact hz.2
  · exact hVreal

#print axioms Hilbert16.Blueprint.Packages.strong_unit_complex_extension_proof

end Hilbert16.Blueprint.Packages
