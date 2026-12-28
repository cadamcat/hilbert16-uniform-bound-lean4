import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoeff
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.SmallTaylorCauchy
import Hilbert16.OneRateLayers.Pending.SmallTaylorExpansion
import Hilbert16.Retest.FormalArray
/-!
# The flag evaluation of a normally convergent series, coefficient by coefficient
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/-- The monomial `∏ i, X i ^ α i` of a multi-index `α`. -/
private def fteMono {d : ℕ} (X : ComplexSpace d) (α : Fin d → ℕ) : ℂ :=
  ∏ i, X i ^ α i

private def fteCons {n : ℕ} (z : ℂ) (X : ComplexSpace n) : ComplexSpace (n + 1) :=
  Fin.cons (α := fun _ : Fin (n + 1) => ℂ) z X

private lemma fte_mono_cons {n : ℕ} (z : ℂ) (X : ComplexSpace n)
    (k : ℕ) (β : Fin n → ℕ) :
    fteMono (fteCons z X) (Fin.cons k β) = z ^ k * fteMono X β := by
  simp [fteMono, fteCons, Fin.prod_univ_succ]

private lemma fte_norm_cons_lt {n : ℕ} (z : ℂ) (X : ComplexSpace n) {ρ : ℝ}
    (hz : ‖z‖ < ρ) (hX : ‖X‖ < ρ) : ‖fteCons z X‖ < ρ := by
  apply lt_of_le_of_lt ?_ (max_lt_iff.mpr ⟨hz, hX⟩)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  cases i using Fin.cases with
  | zero => simpa [fteCons] using (le_max_left ‖z‖ ‖X‖)
  | succ j =>
      simpa [fteCons] using (le_trans (norm_le_pi_norm X j) (le_max_right ‖z‖ ‖X‖))

private lemma fte_scalar_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ}
    (hc : ∀ z : ℂ, ‖z‖ < ρ → HasSum (fun k => c k * z ^ k) 0) : c = 0 := by
  let r : NNReal := ⟨ρ / 2, by linarith [hρ]⟩
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrpos : 0 < r := by
    change 0 < ρ / 2
    linarith [hρ]
  have hrlt : (r : ℝ) < ρ := by
    change ρ / 2 < ρ
    linarith
  have hnormr : ‖(r : ℂ)‖ = (r : ℝ) := by
    simp [Complex.norm_real, Real.norm_of_nonneg r.property]
  have hseriesAtR : HasSum (fun k => c k * (r : ℂ) ^ k) 0 :=
    hc (r : ℂ) (by rw [hnormr]; exact hrlt)
  have hsumNorm : Summable (fun k => ‖c k‖ * (r : ℝ) ^ k) := by
    have hs := summable_norm_iff.mpr hseriesAtR.summable
    convert hs using 1
    ext k
    simp [norm_mul, norm_pow, hnormr]
  have hradius : ENNReal.ofNNReal r ≤ p.radius :=
    p.le_radius_of_summable (by
      simpa [p, FormalMultilinearSeries.ofScalars_norm] using hsumNorm)
  have hp : HasFPowerSeriesAt (fun _ : ℂ => 0) p 0 := by
    refine ⟨ENNReal.ofNNReal r, ?_⟩
    refine ⟨hradius, ENNReal.coe_pos.mpr hrpos, ?_⟩
    intro z hz
    have hzR : ENNReal.ofNNReal ‖z‖₊ < ENNReal.ofNNReal r := by
      simpa only [mem_eball_zero_iff, enorm_eq_nnnorm] using hz
    have hzreal : ‖z‖ < (r : ℝ) := by exact_mod_cast hzR
    have hzρ : ‖z‖ < ρ := hzreal.trans hrlt
    have hsum := hc z hzρ
    convert hsum using 1
    ext k
    simp [p, FormalMultilinearSeries.ofScalars_apply_eq]
    ring
  have hpzero := HasFPowerSeriesAt.eq_zero hp
  funext k
  have hk := congrFun hpzero k
  exact (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c) k).1 hk

set_option maxHeartbeats 1000000 in
/-- A multi-index power series that sums to zero on a ball about the origin has zero coefficients. -/
private theorem fte_multiIndex_eq_zero {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {d : (Fin m → ℕ) → ℂ}
    (hd : ∀ X : ComplexSpace m, ‖X‖ < ρ → HasSum (fun α => d α * fteMono X α) 0) :
    d = 0 := by
  classical
  induction m generalizing ρ with
  | zero =>
      funext α
      have hnorm0 : ‖(0 : ComplexSpace 0)‖ = 0 := by
        simp [Pi.norm_def']
      have h0 : ‖(0 : ComplexSpace 0)‖ < ρ := by rw [hnorm0]; exact hρ
      have hzero := (hd (0 : ComplexSpace 0) h0).tsum_eq
      rw [tsum_eq_single α (by
        intro β hβα
        exact False.elim (hβα (Subsingleton.elim β α)))] at hzero
      simpa [fteMono] using hzero
  | succ n ih =>
      let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
      let g : ComplexSpace n → ℕ → ℂ := fun X k =>
        ∑' β, d (Fin.cons k β) * fteMono X β
      let z₀ : ℂ := (ρ / 2 : ℝ)
      have hz₀ : ‖z₀‖ < ρ := by
        change ‖((ρ / 2 : ℝ) : ℂ)‖ < ρ
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hρ])]
        linarith
      have hsliceSummable : ∀ X : ComplexSpace n, ‖X‖ < ρ → ∀ k : ℕ,
          Summable (fun β => d (Fin.cons k β) * fteMono X β) := by
        intro X hX k
        have hfull := hd (fteCons z₀ X) (fte_norm_cons_lt z₀ X hz₀ hX)
        let f : (Fin (n + 1) → ℕ) → ℂ := fun α =>
          d α * fteMono (fteCons z₀ X) α
        have hf : Summable f := hfull.summable
        have hpair : Summable (fun p : ℕ × (Fin n → ℕ) => f (e p)) :=
          hf.comp_injective e.injective
        have hinj : Function.Injective (fun β : Fin n → ℕ => (k, β)) := by
          intro β γ h
          exact congrArg Prod.snd h
        have hfiber := hpair.comp_injective hinj
        have hfiber' : Summable (fun β : Fin n → ℕ =>
            (d (Fin.cons k β) * fteMono X β) * z₀ ^ k) := by
          convert hfiber using 1
          ext β
          dsimp [f, e, Fin.consEquiv]
          rw [fte_mono_cons]
          ring
        have hz₀pow : z₀ ^ k ≠ 0 := pow_ne_zero _ (by
          dsimp [z₀]
          exact Complex.ofReal_ne_zero.mpr (by linarith [hρ]))
        simpa [mul_assoc, hz₀pow] using hfiber'.mul_right ((z₀ ^ k)⁻¹)
      have hgzero : ∀ X : ComplexSpace n, ‖X‖ < ρ → ∀ k, g X k = 0 := by
        intro X hX
        have hfun : (fun k : ℕ => g X k) = 0 := by
          apply fte_scalar_eq_zero hρ
          intro z hz
          let f : (Fin (n + 1) → ℕ) → ℂ := fun α =>
            d α * fteMono (fteCons z X) α
          have hfull : HasSum f 0 := hd (fteCons z X) (fte_norm_cons_lt z X hz hX)
          have hpair : HasSum (fun p : ℕ × (Fin n → ℕ) => f (e p)) 0 :=
            e.hasSum_iff.mpr hfull
          have hpair' : HasSum (fun p : ℕ × (Fin n → ℕ) =>
              (d (Fin.cons p.1 p.2) * fteMono X p.2) * z ^ p.1) 0 := by
            convert hpair using 1
            ext p
            dsimp [f, e, Fin.consEquiv]
            rw [fte_mono_cons]
            ring
          have hsum : HasSum (fun k : ℕ => g X k * z ^ k) 0 := by
            refine hpair'.prod_fiberwise ?_
            intro k
            simpa [g, mul_assoc] using (hsliceSummable X hX k).hasSum.mul_right (z ^ k)
          exact hsum
        intro k
        exact congrFun hfun k
      have htail : ∀ k : ℕ, (fun β : Fin n → ℕ => d (Fin.cons k β)) = 0 := by
        intro k
        apply ih hρ
        intro X hX
        have hsum := (hsliceSummable X hX k).hasSum
        simpa [g, hgzero X hX k] using hsum
      funext α
      have hα : Fin.cons (α 0) (Fin.tail α) = α := Fin.cons_self_tail α
      rw [← hα]
      exact congrFun (htail (α 0)) (Fin.tail α)

/-- Summability of a product of geometric series over all multi-indices. -/
private theorem fte_summable_prod_pow : ∀ (p : ℕ) (x : Fin p → ℝ), (∀ t, 0 ≤ x t) →
    (∀ t, x t < 1) → Summable (fun α : Fin p → ℕ => ∏ t, x t ^ α t)
  | 0, _, _, _ => Summable.of_finite
  | p + 1, x, hx0, hx1 => by
    have ih := fte_summable_prod_pow p (fun t => x t.succ) (fun t => hx0 _) (fun t => hx1 _)
    have hg : Summable (fun a : ℕ => ‖x 0 ^ a‖) := by
      simp only [norm_pow, Real.norm_of_nonneg (hx0 0)]
      exact summable_geometric_of_lt_one (hx0 0) (hx1 0)
    have hn : Summable (fun β : Fin p → ℕ => ‖∏ t, x t.succ ^ β t‖) := by
      refine ih.congr fun β => ?_
      exact (Real.norm_of_nonneg (Finset.prod_nonneg fun t _ => pow_nonneg (hx0 _) _)).symm
    have h2 := summable_mul_of_summable_norm hg hn
    rw [← (Fin.consEquiv (fun _ : Fin (p + 1) => ℕ)).summable_iff]
    refine h2.congr fun ab => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- A uniform limit of analytic functions on an open set of `ℂⁿ` is analytic. -/
private theorem fte_analyticOnNhd_of_tendsto {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : ℕ → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U) (hfg : TendstoUniformlyOn f g atTop U) :
    AnalyticOnNhd ℂ g U := by
  intro x hx
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let R : ℝ := r / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hmap : MapsTo (fun y : Fin n → ℂ => x + y) (Metric.closedBall 0 R) U := by
    intro y hy
    apply hrs
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [add_sub_cancel_left] using
      (lt_of_le_of_lt (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
        (by dsimp [R]; linarith : R < r))
  let affine : (Fin n → ℂ) → (Fin n → ℂ) :=
    (fun _ : Fin n → ℂ => x) + (id : (Fin n → ℂ) → (Fin n → ℂ))
  have haffine (y : Fin n → ℂ) : affine y = x + y := by
    simp [affine]
  have hmapAffine : MapsTo affine (Metric.closedBall 0 R) U := by
    intro y hy
    rw [haffine]
    exact hmap hy
  have hgU : ContinuousOn g U :=
    hfg.continuousOn (Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun k => (hf k).continuousOn))
  have htranslate_cont : ContinuousOn affine (Metric.closedBall 0 R) :=
    ((continuous_const.add continuous_id).continuousOn)
  have hgcont : ContinuousOn (g ∘ affine) (Metric.closedBall 0 R) :=
    hgU.comp htranslate_cont hmapAffine
  have hdiff (k : ℕ) := (hf k).differentiableOn.comp
    ((differentiable_const x).add differentiable_id).differentiableOn hmapAffine
  let Bk : ℕ → C((Fin n →
      Hilbert16.AdditivePrimitives.PolydiscCauchy.RadiusCircle R), ℂ) := fun k =>
    Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary hR.le
      (f k ∘ affine) (hdiff k).continuousOn
  let B : C((Fin n →
      Hilbert16.AdditivePrimitives.PolydiscCauchy.RadiusCircle R), ℂ) :=
    Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary hR.le
      (g ∘ affine) hgcont
  have hB : Tendsto Bk atTop (nhds B) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hfg _ (Metric.dist_mem_uniformity hε)] with k hk
    have hnorm : ‖Bk k - B‖ < ε := by
      apply ContinuousMap.norm_lt_iff (Bk k - B) hε |>.2
      intro ζ
      have hzU : affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ) ∈ U :=
        hmapAffine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal_mem_closedBall hR.le ζ)
      have hz := hk (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) hzU
      change dist (g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)))
        (f k (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))) < ε at hz
      have hz' :
          ‖f k (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) -
            g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))‖ < ε := by
        simpa only [dist_comm, dist_eq_norm] using hz
      change ‖f k (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) -
        g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))‖ < ε
      exact hz'
    rw [dist_eq_norm]
    exact hnorm
  have hrep (k : ℕ) (y : Fin n → ℂ) (hy : y ∈ Metric.ball 0 R) :
      Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le (Bk k) y =
        f k (affine y) := by
    simpa only [Bk, affine, Function.comp_apply] using
      (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform_eq hR (hdiff k) hy)
  have hcauchy (y : Fin n → ℂ) :
      Tendsto (fun k =>
        Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le (Bk k) y)
        atTop (nhds (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y)) := by
    let K := ∏ j, Hilbert16.AdditivePrimitives.PolydiscCauchy.torusResolvent
      (R := R) j y
    have hmul : Tendsto (fun k => Bk k * K) atTop (nhds (B * K)) := hB.mul_const K
    have hclm :=
      (Hilbert16.AdditivePrimitives.PolydiscCauchy.iteratedCauchyFunctional R hR.le n).continuous
        |>.tendsto (B * K)
    have h := hclm.comp hmul
    simpa only [Function.comp_def,
      Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform, K] using h
  have hmap_ball : ∀ y ∈ Metric.ball 0 R, x + y ∈ U := by
    intro y hy
    exact hmap (Metric.ball_subset_closedBall hy)
  have hEq : ∀ y ∈ Metric.ball 0 R,
      g (x + y) = Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y := by
    intro y hy
    have htoG : Tendsto (fun k => f k (x + y)) atTop (nhds (g (x + y))) :=
      hfg.tendsto_at (hmap_ball y hy)
    have htoC := hcauchy y
    have htoF : Tendsto (fun k => f k (x + y)) atTop
        (nhds (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y)) :=
      Filter.Tendsto.congr' (Filter.Eventually.of_forall fun k => by
        simpa [affine] using hrep k y hy) htoC
    exact tendsto_nhds_unique htoG htoF
  have hanalytic : AnalyticAt ℂ (fun y : Fin n → ℂ => g (x + y)) 0 := by
    apply (Hilbert16.AdditivePrimitives.PolydiscCauchy.analyticAt_cauchyTransform hR B
      (Metric.mem_ball_self hR)).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with y hy
    exact (hEq y hy).symm
  have hanalytic' : AnalyticAt ℂ (fun y : Fin n → ℂ => g (x + y)) (x - x) := by
    simpa only [sub_self] using hanalytic
  have hcomp := hanalytic'.comp (f := fun y : Fin n → ℂ => y - x)
    (analyticAt_id.sub analyticAt_const)
  simpa only [Function.comp_def, add_sub_cancel] using hcomp

/-- A series of holomorphic functions on an open subset of a finite-dimensional complex space with a summable uniform
bound has a holomorphic sum. -/
private theorem fte_analyticOnNhd_tsum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Countable ι] {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) {u : ι → ℝ} (hu : Summable u)
    (hb : ∀ i, ∀ x ∈ U, ‖f i x‖ ≤ u i) : AnalyticOnNhd ℂ (fun x => ∑' i, f i x) U := by
  classical
  by_cases hne : Nonempty ι
  · letI : Nonempty ι := hne
    let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    letI : Encodable ι := Encodable.ofCountable ι
    let s : ℕ → Finset ι := fun N =>
      (Finset.range N).image (fun n =>
        (Encodable.decode n).getD (Classical.choice ‹Nonempty ι›))
    have hs : Tendsto s atTop atTop := by
      apply tendsto_atTop.2
      intro t
      obtain ⟨N, hN⟩ := (t.image Encodable.encode).exists_nat_subset_range
      apply Filter.eventually_atTop.2
      refine ⟨N, ?_⟩
      intro N' hNN'
      intro i hi
      rw [Finset.mem_image]
      refine ⟨Encodable.encode i, Finset.mem_range.mpr ?_, ?_⟩
      · exact Nat.lt_of_lt_of_le
          (Finset.mem_range.mp (hN (Finset.mem_image.mpr ⟨i, hi, rfl⟩))) hNN'
      · simp
    have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
    have hf' : ∀ i, AnalyticOnNhd ℂ (fun y => f i (e.symm y)) (e.symm ⁻¹' U) := by
      intro i
      exact (hf i).compContinuousLinearMap
        (u := (e.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E))
    have hpartial : ∀ N : ℕ,
        AnalyticOnNhd ℂ (fun y => ∑ i ∈ s N, f i (e.symm y)) (e.symm ⁻¹' U) := by
      intro N
      exact Finset.analyticOnNhd_fun_sum (s N) (fun i _ => hf' i)
    have hnet : TendstoUniformlyOn
        (fun t : Finset ι => fun y => ∑ i ∈ t, f i (e.symm y))
        (fun y => ∑' i, f i (e.symm y)) atTop (e.symm ⁻¹' U) := by
      apply tendstoUniformlyOn_tsum hu
      intro i y hy
      exact hb i (e.symm y) hy
    have hconv : TendstoUniformlyOn
        (fun N y => ∑ i ∈ s N, f i (e.symm y))
        (fun y => ∑' i, f i (e.symm y)) atTop (e.symm ⁻¹' U) := by
      simpa only [Function.comp_apply] using hnet.seq_tendstoUniformlyOn s hs
    have hG : AnalyticOnNhd ℂ (fun y => ∑' i, f i (e.symm y)) (e.symm ⁻¹' U) :=
      Hilbert16.OneRateLayers.fte_analyticOnNhd_of_tendsto hU' hpartial hconv
    intro x hx
    have hxe : e x ∈ e.symm ⁻¹' U := by simpa using hx
    have h := (hG (e x) hxe).compContinuousLinearMap
      (u := (e : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ))) (x := x)
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using h
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hne
    letI : IsEmpty ι := hEmpty
    have hsum : (fun x : E => ∑' i : ι, f i x) = fun _ => (0 : ℂ) := by
      funext x
      simp
    rw [hsum]
    exact analyticOnNhd_const

private theorem fte_germ_zero : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

private theorem fte_germ_congr {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[nhds b] g₂) :
    ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ g₁ b
  · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
    rw [dif_pos h₁, dif_pos h₂]
    exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
  · have h₂ : ¬AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dif_neg h₁, dif_neg h₂]

private theorem fte_smallTaylor_analyticAt {p n : ℕ}
    (g : (Fin p → ℂ) × ComplexSpace n → ℂ) {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hg : AnalyticOnNhd ℂ g U) (β : Fin p → ℕ) {y : (Fin p → ℂ) × ComplexSpace n}
    (hy : y ∈ U) :
    AnalyticAt ℂ (fun z => smallTaylorCoeff g z β) y := by
  have hD : AnalyticAt ℂ (iteratedFDeriv ℂ (multiIndexList β).length g) y :=
    hg.iteratedFDeriv (multiIndexList β).length y hy
  let v : Fin (multiIndexList β).length → (Fin p → ℂ) × ComplexSpace n :=
    fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))
  let L : ContinuousMultilinearMap ℂ
      (fun _ : Fin (multiIndexList β).length => (Fin p → ℂ) × ComplexSpace n) ℂ →L[ℂ] ℂ :=
    ContinuousMultilinearMap.apply ℂ _ ℂ v
  have hmul : AnalyticAt ℂ (fun z => L (iteratedFDeriv ℂ (multiIndexList β).length g z) *
      (∏ t, ((β t).factorial : ℂ))⁻¹) y :=
    ((L.analyticAt (iteratedFDeriv ℂ (multiIndexList β).length g y)).comp hD).mul
      (analyticAt_const (v := (∏ t, ((β t).factorial : ℂ))⁻¹) (x := y))
  have hfun : (fun z => smallTaylorCoeff g z β) = fun z =>
      L (iteratedFDeriv ℂ (multiIndexList β).length g z) * (∏ t, ((β t).factorial : ℂ))⁻¹ := by
    funext z
    rw [smallTaylorCoeff, div_eq_mul_inv]
    rfl
  rw [hfun]
  exact hmul

private theorem fte_germ_add {n : ℕ} {b : Space n} {g₁ g₂ : Space n → ℂ}
    (h₁ : AnalyticAt ℝ g₁ b) (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t + g₂ t) = ordinaryGermAt b g₁ + ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t + g₂ t) b := h₁.add h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

private theorem fte_germ_sum {n : ℕ} {b : Space n} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (G : ι → Space n → ℂ) (hG : ∀ i ∈ s, AnalyticAt ℝ (G i) b) :
    ordinaryGermAt b (fun t => ∑ i ∈ s, G i t) = ∑ i ∈ s, ordinaryGermAt b (G i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fte_germ_zero
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, AnalyticAt ℝ (G i) b := fun i hi => hG i (Finset.mem_insert_of_mem hi)
    have hsum : AnalyticAt ℝ (fun t => ∑ i ∈ s, G i t) b := by
      apply Finset.analyticAt_fun_sum
      exact hs
    have hfun : (fun t => ∑ i ∈ insert a s, G i t) = fun t => G a t + ∑ i ∈ s, G i t := by
      funext t
      rw [Finset.sum_insert ha]
    rw [hfun, fte_germ_add (hG a (Finset.mem_insert_self a s)) hsum, ih hs,
      Finset.sum_insert ha]

private theorem fte_eq_zero_on_ball {d : ℕ} {f : Space d → ℂ} {c : Space d} {r : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Metric.ball c r, AnalyticAt ℝ f t) (h0 : f =ᶠ[nhds c] (0 : Space d → ℂ))
    {t : Space d} (ht : t ∈ Metric.ball c r) : f t = 0 := by
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  have hA : AnalyticOnNhd ℝ f (Metric.ball c r) := fun s hs => hf s hs
  have hEq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball c r).isPreconnected hc h0
  exact hEq ht

private theorem fte_complexify_continuous {d : ℕ} : Continuous (complexify : Space d → ComplexSpace d) := by
  apply continuous_pi
  intro j
  exact Complex.continuous_ofReal.comp (continuous_apply j)

private theorem fte_eventually_zero_of_germ {g : Space n → ℂ} (hg : AnalyticAt ℝ g b)
    (h : ordinaryGermAt b g = 0) : g =ᶠ[nhds b] (fun _ => (0 : ℂ)) := by
  have h1 : ordinaryGermAt b g = ComplexOrdinaryGerm.ofFun g hg := by
    unfold ordinaryGermAt
    rw [dif_pos hg]
  have h2 : ordinaryGermAt b (fun _ => (0 : ℂ)) =
      ComplexOrdinaryGerm.ofFun (fun _ => (0 : ℂ)) analyticAt_const := by
    unfold ordinaryGermAt
    rw [dif_pos analyticAt_const]
  have h3 : ComplexOrdinaryGerm.ofFun g hg =
      ComplexOrdinaryGerm.ofFun (fun _ => (0 : ℂ)) analyticAt_const := by
    rw [← h1, h, ← h2, fte_germ_zero]
  exact (ComplexOrdinaryGerm.ofFun_eq_iff hg analyticAt_const).mp h3

private theorem fte_complexify_analyticAt (t : Space n) :
    AnalyticAt ℝ (complexify : Space n → ComplexSpace n) t := by
  rw [analyticAt_pi_iff]
  intro j
  exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℝ)) j)

private theorem fte_point_analyticAt {p : ℕ} (t : Space n) :
    AnalyticAt ℝ (fun t' : Space n => ((0 : Fin p → ℂ), complexify t')) t :=
  analyticAt_const.prod (fte_complexify_analyticAt t)

/-- Taylor coefficients in the small arguments commute with a normally convergent sum: if `f` is analytic on the
closed polydisc of radius `r` about `c` (in the small arguments, with the ordinary part of `c`) and equals the sum of
terms `g i` there, each analytic and bounded by a summable family, then the Taylor coefficient of `f` at `c` is the
sum of the Taylor coefficients of the terms. -/
private theorem fte_smallTaylor_eq_tsum {p d : ℕ} {ι : Type*} [Countable ι]
    {c : (Fin p → ℂ) × ComplexSpace d} {r : ℝ} (hr : 0 < r)
    {g : ι → (Fin p → ℂ) × ComplexSpace d → ℂ} {W : ι → ℝ} (hW : Summable W) (hW0 : ∀ i, 0 ≤ W i)
    (hg : ∀ (i : ι) (y : (Fin p → ℂ) × ComplexSpace d), y.2 = c.2 → (∀ t, ‖y.1 t - c.1 t‖ ≤ r) →
      AnalyticAt ℂ (g i) y ∧ ‖g i y‖ ≤ W i)
    {f : (Fin p → ℂ) × ComplexSpace d → ℂ}
    (hf : ∀ y : (Fin p → ℂ) × ComplexSpace d, y.2 = c.2 → (∀ t, ‖y.1 t - c.1 t‖ ≤ r) →
      AnalyticAt ℂ f y ∧ f y = ∑' i, g i y)
    (β : Fin p → ℕ) :
    smallTaylorCoeff f c β = ∑' i, smallTaylorCoeff (g i) c β := by
  have hcoef : ∀ (i : ι) (γ : Fin p → ℕ),
      ‖smallTaylorCoeff (g i) c γ‖ ≤ W i / r ^ (∑ t, γ t) := fun i γ =>
    smallTaylorCoeff_norm_le_polydisc hr (fun y h1 h2 => hg i y h1 h2) γ
  have key : ∀ X : Fin p → ℂ, (∀ t, ‖X t‖ < r) →
      HasSum (fun γ : Fin p → ℕ => (∑' i, smallTaylorCoeff (g i) c γ) * ∏ t, X t ^ γ t)
        (∑' i, g i (c.1 + X, c.2)) := by
    intro X hXt
    have hbound : ∀ (γ : Fin p → ℕ) (i : ι),
        ‖smallTaylorCoeff (g i) c γ * ∏ t, X t ^ γ t‖ ≤ W i * ∏ t, (‖X t‖ / r) ^ γ t := by
      intro γ i
      have h2 : ‖∏ t, X t ^ γ t‖ = ∏ t, ‖X t‖ ^ γ t := by
        simp [norm_prod, norm_pow]
      have h3 : ∏ t, (‖X t‖ / r) ^ γ t = (∏ t, ‖X t‖ ^ γ t) / r ^ (∑ t, γ t) := by
        simp only [div_pow]
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
      have hpos : 0 ≤ ∏ t, ‖X t‖ ^ γ t :=
        Finset.prod_nonneg fun t _ => pow_nonneg (norm_nonneg _) _
      rw [norm_mul, h2, h3]
      calc ‖smallTaylorCoeff (g i) c γ‖ * ∏ t, ‖X t‖ ^ γ t
          ≤ (W i / r ^ (∑ t, γ t)) * ∏ t, ‖X t‖ ^ γ t :=
            mul_le_mul_of_nonneg_right (hcoef i γ) hpos
        _ = W i * ((∏ t, ‖X t‖ ^ γ t) / r ^ (∑ t, γ t)) := by ring
    have hgeo : Summable (fun γ : Fin p → ℕ => ∏ t, (‖X t‖ / r) ^ γ t) :=
      fte_summable_prod_pow p _ (fun t => div_nonneg (norm_nonneg _) hr.le)
        (fun t => (div_lt_one hr).2 (hXt t))
    have hprod : Summable (fun x : (Fin p → ℕ) × ι => (∏ t, (‖X t‖ / r) ^ x.1 t) * W x.2) :=
      summable_mul_of_summable_norm (f := fun γ : Fin p → ℕ => ∏ t, (‖X t‖ / r) ^ γ t) (g := W)
        (hgeo.congr fun γ => (Real.norm_of_nonneg (Finset.prod_nonneg fun t _ =>
          pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _)).symm)
        (hW.congr fun i => (Real.norm_of_nonneg (hW0 i)).symm)
    have hF : Summable (Function.uncurry
        (fun (γ : Fin p → ℕ) (i : ι) => smallTaylorCoeff (g i) c γ * ∏ t, X t ^ γ t)) :=
      Summable.of_norm_bounded hprod (fun x => (hbound x.1 x.2).trans_eq (mul_comm _ _))
    have h1 : ∀ γ : Fin p → ℕ,
        Summable (fun i : ι => smallTaylorCoeff (g i) c γ * ∏ t, X t ^ γ t) := fun γ =>
      Summable.of_norm_bounded (hW.mul_right (∏ t, (‖X t‖ / r) ^ γ t)) (fun i => hbound γ i)
    have h2 : ∀ i : ι,
        Summable (fun γ : Fin p → ℕ => smallTaylorCoeff (g i) c γ * ∏ t, X t ^ γ t) := fun i =>
      Summable.of_norm_bounded (hgeo.mul_left (W i)) (fun γ => hbound γ i)
    have hL : ∀ i : ι, ∑' γ, smallTaylorCoeff (g i) c γ * ∏ t, X t ^ γ t = g i (c.1 + X, c.2) :=
      fun i => (hasSum_smallTaylorCoeff_polydisc hr (fun y k1 k2 => (hg i y k1 k2).1) hXt).tsum_eq
    have hswap : ∑' i, ∑' γ, smallTaylorCoeff (g i) c γ * ∏ t, X t ^ γ t =
        ∑' γ, ∑' i, smallTaylorCoeff (g i) c γ * ∏ t, X t ^ γ t :=
      Summable.tsum_comm' hF h1 h2
    have hval : ∑' γ, ∑' i, smallTaylorCoeff (g i) c γ * ∏ t, X t ^ γ t =
        ∑' i, g i (c.1 + X, c.2) := by
      rw [← hswap]
      exact tsum_congr hL
    have hfun : (fun γ : Fin p → ℕ => (∑' i, smallTaylorCoeff (g i) c γ) * ∏ t, X t ^ γ t) =
        fun γ => ∑' i, smallTaylorCoeff (g i) c γ * ∏ t, X t ^ γ t := by
      funext γ
      rw [tsum_mul_right]
    rw [hfun, ← hval]
    exact hF.prod.hasSum
  have hd : ∀ X : Fin p → ℂ, (∀ t, ‖X t‖ < r) →
      HasSum (fun γ : Fin p → ℕ => (smallTaylorCoeff f c γ - ∑' i, smallTaylorCoeff (g i) c γ) *
        ∏ t, X t ^ γ t) 0 := by
    intro X hX
    have hA := key X hX
    have hXc : ∀ t, ‖(c.1 + X) t - c.1 t‖ ≤ r := fun t => by simpa using (hX t).le
    have hfX : f (c.1 + X, c.2) = ∑' i, g i (c.1 + X, c.2) := (hf (c.1 + X, c.2) rfl hXc).2
    have hB := hasSum_smallTaylorCoeff_polydisc hr (fun y k1 k2 => (hf y k1 k2).1) hX
    rw [hfX] at hB
    have hsub := hB.sub hA
    rw [sub_self] at hsub
    convert hsub using 1
    funext γ
    ring
  have hzero := fte_multiIndex_eq_zero (m := p) hr
    (d := fun γ : Fin p → ℕ => smallTaylorCoeff f c γ - ∑' i, smallTaylorCoeff (g i) c γ)
    (fun X hX => hd X (fun t => lt_of_le_of_lt (norm_le_pi_norm X t) hX))
  have hβ := congrFun hzero β
  simpa [sub_eq_zero] using hβ

/-- The flag coefficient function at a finite set of matching exponents: the finite sum of the Taylor
coefficients of `g` times the ordinary factors. -/
private def fteSum
    (P : FlagPresentation E) (Bm : Finset (Fin P.count → ℕ))
    (g : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (t : Space n) : ℂ :=
  ∑ β ∈ Bm, smallTaylorCoeff g (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s

/-- The coefficient function `fteSum` is real-analytic at a point of the product neighbourhood. -/
private theorem fte_sum_analyticAt
    (P : FlagPresentation E) (Bm : Finset (Fin P.count → ℕ))
    {g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    {U : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hg : AnalyticOnNhd ℂ g U)
    (hdom : ∀ t : Space n, ((0 : Fin P.count → ℂ), complexify t) ∈ U → complexify t ∈ P.ordinaryDomain)
    (t : Space n) (ht : ((0 : Fin P.count → ℂ), complexify t) ∈ U) :
    AnalyticAt ℝ (fteSum P Bm g) t := by
  unfold fteSum
  apply Finset.analyticAt_fun_sum
  intro β _
  have hX : AnalyticAt ℝ (fun z : (Fin P.count → ℂ) × ComplexSpace n => smallTaylorCoeff g z β)
      ((0 : Fin P.count → ℂ), complexify t) :=
    (fte_smallTaylor_analyticAt g hg β ht).restrictScalars (𝕜 := ℝ)
  have hsm : AnalyticAt ℝ (fun t' : Space n => smallTaylorCoeff g (0, complexify t') β) t :=
    hX.comp (f := fun t' : Space n => ((0 : Fin P.count → ℂ), complexify t')) (x := t)
      (fte_point_analyticAt t)
  have hprod : AnalyticAt ℝ (fun t' : Space n => ∏ s, P.factor s (complexify t') ^ β s) t := by
    apply Finset.analyticAt_fun_prod
    intro s _
    exact (((P.factor_analytic s (complexify t) (hdom t ht)).restrictScalars (𝕜 := ℝ)).comp
      (fte_complexify_analyticAt t)).pow _
  exact hsm.mul hprod

/-- **Coefficients of the flag evaluation of a normally convergent series.** If `f` is the sum of a family of functions
holomorphic and uniformly summable on a product of a ball of small arguments with an open set of ordinary inputs about
the base point, then at every exponent the coefficient of the flag evaluation of `f` is the sum of the coefficients of
the terms outside of which all these coefficients vanish. Source: `07-regular.tex:478–509`. -/
theorem flagEvaluation_tsum_coeff (P : FlagPresentation E) {ι : Type*} [Countable ι]
    (G : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ) (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    {ρ : ℝ} {V : Set (ComplexSpace n)} (hρ : 0 < ρ) (hV : IsOpen V) (hbV : complexify b ∈ V)
    (hVdom : V ⊆ P.ordinaryDomain) {u : ι → ℝ} (hu : Summable u)
    (hG : ∀ i, AnalyticOnNhd ℂ (G i) (Metric.ball 0 ρ ×ˢ V))
    (hGu : ∀ i y, y ∈ Metric.ball 0 ρ ×ˢ V → ‖G i y‖ ≤ u i)
    (hf : ∀ y ∈ Metric.ball 0 ρ ×ˢ V, f y = ∑' i, G i y) (ν : Space m) (T : Finset ι)
    (hT : ∀ i ∉ T, (P.flagEvaluation (G i)).coeff (exponentOfCoordinates m ν) = 0) :
    (P.flagEvaluation f).coeff (exponentOfCoordinates m ν) =
      ∑ i ∈ T, (P.flagEvaluation (G i)).coeff (exponentOfCoordinates m ν) := by
  classical
  have hb : complexify b ∈ P.ordinaryDomain := hVdom hbV
  have hUo : IsOpen (Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V) := Metric.isOpen_ball.prod hV
  have hTS : AnalyticOnNhd ℂ (fun y => ∑' i, G i y) (Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V) :=
    fte_analyticOnNhd_tsum hUo hG hu hGu
  have hfU : AnalyticOnNhd ℂ f (Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V) := by
    intro y hy
    exact (hTS y hy).congr (Filter.eventually_of_mem (hUo.mem_nhds hy) fun z hz => (hf z hz).symm)
  have hSA_f : P.SmallAnalytic f := ⟨ρ, V, hρ, hV, hbV, hfU⟩
  have hSA_G : ∀ i, P.SmallAnalytic (G i) := fun i => ⟨ρ, V, hρ, hV, hbV, hG i⟩
  have hu0 : ∀ i, 0 ≤ u i := fun i =>
    le_trans (norm_nonneg _) (hGu i (0, complexify b) ⟨by simp [hρ], hbV⟩)
  -- points of the closed polydisc of radius `ρ / 2` over a point of `V` lie in the product neighbourhood
  have hmemU : ∀ (t : Space n) (y : (Fin P.count → ℂ) × ComplexSpace n), complexify t ∈ V →
      y.2 = complexify t → (∀ s, ‖y.1 s‖ ≤ ρ / 2) →
      y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V := by
    intro t y ht hy2 hy1
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have hn : ‖y.1‖ ≤ ρ / 2 := (pi_norm_le_iff_of_nonneg (by linarith)).mpr hy1
      linarith
    · rw [hy2]
      exact ht
  have hGpart : ∀ (t : Space n), complexify t ∈ V → ∀ (i : ι) (y : (Fin P.count → ℂ) × ComplexSpace n),
      y.2 = complexify t → (∀ s, ‖y.1 s‖ ≤ ρ / 2) → AnalyticAt ℂ (G i) y ∧ ‖G i y‖ ≤ u i :=
    fun t ht i y hy2 hy1 => ⟨hG i y (hmemU t y ht hy2 hy1), hGu i y (hmemU t y ht hy2 hy1)⟩
  -- the Taylor coefficients of `f` are the sums of those of the terms
  have hcoefT : ∀ (t : Space n), complexify t ∈ V → ∀ β : Fin P.count → ℕ,
      smallTaylorCoeff f (0, complexify t) β = ∑' i, smallTaylorCoeff (G i) (0, complexify t) β := by
    intro t ht β
    refine fte_smallTaylor_eq_tsum (c := ((0 : Fin P.count → ℂ), complexify t)) (r := ρ / 2)
      (half_pos hρ) hu hu0 (g := G) ?_ (f := f) ?_ β
    · intro i y hy2 hy1
      exact hGpart t ht i y hy2 (fun s => by simpa using hy1 s)
    · intro y hy2 hy1
      have hyU := hmemU t y ht hy2 (fun s => by simpa using hy1 s)
      exact ⟨hfU y hyU, hf y hyU⟩
  have hsumβ : ∀ (t : Space n), complexify t ∈ V → ∀ β : Fin P.count → ℕ,
      Summable (fun i => smallTaylorCoeff (G i) (0, complexify t) β *
        ∏ s, P.factor s (complexify t) ^ β s) := by
    intro t ht β
    refine Summable.of_norm_bounded
      ((hu.div_const ((ρ / 2) ^ (∑ s, β s))).mul_right ‖∏ s, P.factor s (complexify t) ^ β s‖)
      (fun i => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (smallTaylorCoeff_norm_le_polydisc (half_pos hρ)
        (fun y k1 k2 => hGpart t ht i y k1 (fun s => by simpa using k2 s)) β)
      (norm_nonneg _)
  -- the flag sums of `f` and of the terms, as finite sums over the matching exponents
  obtain ⟨Bm, hBmmem⟩ : ∃ Bm : Finset (Fin P.count → ℕ), ∀ β, β ∈ Bm ↔ P.Matches m le_rfl ν β :=
    ⟨(P.matches_finite m le_rfl ν).toFinset, fun β => (P.matches_finite m le_rfl ν).mem_toFinset⟩
  have hfs : ∀ (g : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (t : Space n),
      (∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
        smallTaylorCoeff g (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0) =
        fteSum P Bm g t := by
    intro g t
    unfold fteSum
    rw [finsum_eq_sum_of_support_subset _ (s := Bm) ?_]
    · exact Finset.sum_congr rfl fun β hβ => if_pos ((hBmmem β).mp hβ)
    · intro β hβ
      rw [Function.mem_support] at hβ
      rw [Finset.mem_coe, hBmmem]
      by_contra hM
      exact hβ (if_neg hM)
  have hcoeff : ∀ g : (Fin P.count → ℂ) × ComplexSpace n → ℂ, P.SmallAnalytic g →
      (P.flagEvaluation g).coeff (exponentOfCoordinates m ν) =
        ordinaryGermAt b (fteSum P Bm g) := by
    intro g hg
    rw [FlagPresentation.flagEvaluation_coeff P hg hb ν]
    congr 1
    funext t
    exact hfs g t
  -- the flag sum of `f` is the sum of the flag sums of the terms on the points of `V`
  have hsumT : ∀ t : Space n, complexify t ∈ V → fteSum P Bm f t = ∑' i, fteSum P Bm (G i) t := by
    intro t ht
    have h1 : ∀ β ∈ Bm, smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s =
        ∑' i, smallTaylorCoeff (G i) (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s :=
      fun β _ => by rw [hcoefT t ht β, tsum_mul_right]
    unfold fteSum
    rw [Finset.sum_congr rfl h1]
    exact (Summable.tsum_finsetSum fun β _ => hsumβ t ht β).symm
  -- the identity theorem on a ball about `b` for the terms with exponent outside `T`
  obtain ⟨R, hR, hballV⟩ := Metric.isOpen_iff.mp (hV.preimage fte_complexify_continuous) b hbV
  have hmemB : ∀ t ∈ Metric.ball b R, complexify t ∈ V := fun t ht => hballV ht
  have hpt : ∀ t : Space n, complexify t ∈ V →
      ((0 : Fin P.count → ℂ), complexify t) ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V :=
    fun t ht => ⟨Metric.mem_ball_self hρ, ht⟩
  have hanal : ∀ i, ∀ t ∈ Metric.ball b R, AnalyticAt ℝ (fteSum P Bm (G i)) t := fun i t ht =>
    fte_sum_analyticAt P Bm (hG i) (fun t' ht' => hVdom ht'.2) t (hpt t (hmemB t ht))
  have hzeroG : ∀ i ∉ T, ∀ t ∈ Metric.ball b R, fteSum P Bm (G i) t = 0 := by
    intro i hi
    have hgerm : ordinaryGermAt b (fteSum P Bm (G i)) = 0 := by
      rw [← hcoeff (G i) (hSA_G i)]
      exact hT i hi
    have hev := fte_eventually_zero_of_germ (hanal i b (Metric.mem_ball_self hR)) hgerm
    intro t ht
    exact fte_eq_zero_on_ball hR (fun t' ht' => hanal i t' ht') hev ht
  have hmain : ∀ t ∈ Metric.ball b R, fteSum P Bm f t = ∑ i ∈ T, fteSum P Bm (G i) t := by
    intro t ht
    rw [hsumT t (hmemB t ht)]
    exact tsum_eq_sum fun i hi => hzeroG i hi t ht
  have hgermEq : ordinaryGermAt b (fteSum P Bm f) =
      ordinaryGermAt b (fun t => ∑ i ∈ T, fteSum P Bm (G i) t) :=
    fte_germ_congr (Filter.eventually_of_mem (Metric.ball_mem_nhds b hR) hmain)
  have hsplit : ordinaryGermAt b (fun t => ∑ i ∈ T, fteSum P Bm (G i) t) =
      ∑ i ∈ T, ordinaryGermAt b (fteSum P Bm (G i)) :=
    fte_germ_sum T (fun i => fteSum P Bm (G i)) (fun i _ => hanal i b (Metric.mem_ball_self hR))
  rw [hcoeff f hSA_f, hgermEq, hsplit]
  exact Finset.sum_congr rfl fun i _ => (hcoeff (G i) (hSA_G i)).symm


end Hilbert16.OneRateLayers
