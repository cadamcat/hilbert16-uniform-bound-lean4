import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # One chart extension inside finitely many -/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- A complex-linear form on complex coordinates is the sum of its values on the coordinate basis. -/
private theorem chart_clm_eq_sum_single {N : ℕ} (L : ComplexSpace N →L[ℂ] ℂ) (w : ComplexSpace N) :
    L w = ∑ j, w j * L (Pi.single j 1) := by
  have hw : w = ∑ j, w j • (Pi.single j (1 : ℂ)) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_smul, smul_eq_mul]

/-- A holomorphic function vanishing on a real neighbourhood has zero complex derivative at the
real point. Along the real line through that point in a coordinate direction the function is
identically zero, and the complex derivative in that direction is the derivative along the line. -/
private theorem chart_fderiv_zero_of_real_zero {N : ℕ} {F : ComplexSpace N → ℂ} {x : Space N}
    {s : Set (ComplexSpace N)} (hs : IsOpen s) (hF : AnalyticOnNhd ℂ F s)
    (hx : (fun i => (x i : ℂ)) ∈ s)
    (hzero : ∀ᶠ y in 𝓝 x, F (fun i => (y i : ℂ)) = 0) :
    fderiv ℂ F (fun i => (x i : ℂ)) = 0 := by
  ext w
  rw [chart_clm_eq_sum_single]
  refine Finset.sum_eq_zero ?_
  intro j _
  have hdiff : DifferentiableAt ℂ F (fun i => (x i : ℂ)) :=
    (hF.differentiableOn _ hx).differentiableAt (hs.mem_nhds hx)
  have hderivc : HasDerivAt
      (fun t : ℝ => (fun i => (x i : ℂ)) + t • (Pi.single j (1 : ℂ) : ComplexSpace N))
      (Pi.single j (1 : ℂ) : ComplexSpace N) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℂ) : ComplexSpace N)).const_add
      (fun i => (x i : ℂ))
    simpa using h
  have hFc : HasDerivAt
      (F ∘ fun t : ℝ => (fun i => (x i : ℂ)) + t • (Pi.single j (1 : ℂ) : ComplexSpace N))
      ((fderiv ℂ F (fun i => (x i : ℂ))).restrictScalars ℝ (Pi.single j (1 : ℂ))) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hdiff.hasFDerivAt.restrictScalars ℝ) hderivc
      (by simp)
  have hT : Filter.Tendsto (fun t : ℝ => x + t • (Pi.single j (1 : ℝ) : Space N)) (𝓝 0) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ => x + t • (Pi.single j (1 : ℝ) : Space N)) := by
      fun_prop
    simpa using hcont.tendsto 0
  have hev : (F ∘ fun t : ℝ => (fun i => (x i : ℂ)) + t • (Pi.single j (1 : ℂ) : ComplexSpace N))
      =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [hT.eventually hzero] with t ht
    have hcy : (fun i => (x i : ℂ)) + t • (Pi.single j (1 : ℂ) : ComplexSpace N) =
        fun i => (((x + t • (Pi.single j (1 : ℝ) : Space N)) i : ℝ) : ℂ) := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp [Complex.real_smul]
      · simp [hij]
    show F ((fun i => (x i : ℂ)) + t • (Pi.single j (1 : ℂ) : ComplexSpace N)) = 0
    rw [hcy]
    exact ht
  have hF0 : HasDerivAt
      (F ∘ fun t : ℝ => (fun i => (x i : ℂ)) + t • (Pi.single j (1 : ℂ) : ComplexSpace N)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev
  have hd : fderiv ℂ F (fun i => (x i : ℂ)) (Pi.single j (1 : ℂ)) = 0 := by
    have hL := hFc.unique hF0
    simpa using hL
  rw [hd, mul_zero]

/-- Every diagonal of the iterated complex derivative vanishes on the same real neighbourhood. -/
private theorem chart_iteratedFDeriv_diag_real_zero {N : ℕ} {F : ComplexSpace N → ℂ}
    {x : Space N} {s : Set (ComplexSpace N)} (hs : IsOpen s) (hF : AnalyticOnNhd ℂ F s)
    (hx : (fun i => (x i : ℂ)) ∈ s)
    (hzero : ∀ᶠ y in 𝓝 x, F (fun i => (y i : ℂ)) = 0) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ v : ComplexSpace N,
      iteratedFDeriv ℂ n F (fun i => (y i : ℂ)) (fun _ => v) = 0 := by
  induction n with
  | zero =>
    filter_upwards [hzero] with y hy v
    simp [iteratedFDeriv_zero_apply, hy]
  | succ n ihn =>
    have hmem : ∀ᶠ y in 𝓝 x, (fun i => (y i : ℂ)) ∈ s := by
      have hcont : Continuous (fun y : Space N => fun i => (y i : ℂ)) :=
        continuous_pi fun i => Complex.ofRealCLM.continuous.comp (continuous_apply i)
      exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hx)
    have hder : AnalyticOnNhd ℂ (iteratedFDeriv ℂ n F) s :=
      hF.iteratedFDeriv_of_isOpen hs n
    filter_upwards [hmem, ihn.eventually_nhds] with y hy hynbhd
    intro v
    let H : ComplexSpace N → ℂ := fun z => iteratedFDeriv ℂ n F z (fun _ => v)
    have hH : AnalyticOnNhd ℂ H s := by
      let ev := ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => ComplexSpace N) ℂ
        (fun _ => v)
      have hev : AnalyticOnNhd ℂ (ev ∘ iteratedFDeriv ℂ n F) s := ev.comp_analyticOnNhd hder
      have hfun : H = ev ∘ iteratedFDeriv ℂ n F := by
        ext z
        simp [H, ev, ContinuousMultilinearMap.apply_apply]
      rw [hfun]
      exact hev
    have hHzero : ∀ᶠ z in 𝓝 y, H (fun i => (z i : ℂ)) = 0 :=
      hynbhd.mono fun z hz => by simpa [H] using hz v
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ n F) (fun i => (y i : ℂ)) :=
      (hder.differentiableOn _ hy).differentiableAt (hs.mem_nhds hy)
    have hstep := DifferentiableAt.iteratedFDeriv_succ_apply_left'
      (f := F) (m := fun _ : Fin (n + 1) => v) hdiff
    have htail : Fin.tail (fun _ : Fin (n + 1) => v) = fun _ : Fin n => v := by
      ext i
      rfl
    have hfun : (fun z => iteratedFDeriv ℂ n F z (Fin.tail (fun _ : Fin (n + 1) => v))) = H := by
      ext z
      rw [htail]
    rw [hstep, hfun]
    have hfderiv := chart_fderiv_zero_of_real_zero (F := H) hs hH hy hHzero
    rw [hfderiv]
    simp

/-- A holomorphic function vanishing on a real neighbourhood vanishes on a complex neighbourhood
of the real point: every Taylor diagonal is zero, so the Taylor series sums to zero. -/
private theorem chart_eventually_zero_of_real_zero {N : ℕ} {F : ComplexSpace N → ℂ}
    {x : Space N} {s : Set (ComplexSpace N)} (hs : IsOpen s) (hF : AnalyticOnNhd ℂ F s)
    (hx : (fun i => (x i : ℂ)) ∈ s)
    (hzero : ∀ᶠ y in 𝓝 x, F (fun i => (y i : ℂ)) = 0) :
    ∀ᶠ z in 𝓝 (fun i => (x i : ℂ)), F z = 0 := by
  obtain ⟨p, hpAt⟩ := hF (fun i => (x i : ℂ)) hx
  obtain ⟨r, hp⟩ := hpAt
  filter_upwards [Metric.eball_mem_nhds (fun i => (x i : ℂ)) hp.r_pos] with z hz
  have hy : z - (fun i => (x i : ℂ)) ∈ Metric.eball (0 : ComplexSpace N) r := by
    simpa [edist_eq_enorm_sub] using hz
  have hsum := hp.hasSum_iteratedFDeriv hy
  have hdiag : ∀ n : ℕ, iteratedFDeriv ℂ n F (fun i => (x i : ℂ))
      (fun _ => z - fun i => (x i : ℂ)) = 0 :=
    fun n => (chart_iteratedFDeriv_diag_real_zero hs hF hx hzero n).self_of_nhds _
  have hsum0 : HasSum (fun n : ℕ => (Nat.factorial n : ℂ)⁻¹ •
      iteratedFDeriv ℂ n F (fun i => (x i : ℂ))
        (fun _ => z - fun i => (x i : ℂ))) 0 := by
    have hfun : (fun n : ℕ => (Nat.factorial n : ℂ)⁻¹ •
        iteratedFDeriv ℂ n F (fun i => (x i : ℂ))
          (fun _ => z - fun i => (x i : ℂ))) = fun _ => (0 : ℂ) := by
      ext n
      simp [hdiag n]
    rw [hfun]
    exact hasSum_zero
  simpa using hsum.unique hsum0

/-- Two holomorphic functions agreeing on a real neighbourhood agree on a complex neighbourhood
of the real point. -/
private theorem chart_eventually_eq_of_real_eq {N : ℕ} {f g : ComplexSpace N → ℂ}
    {x : Space N} {s : Set (ComplexSpace N)} (hs : IsOpen s)
    (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s)
    (hx : (fun i => (x i : ℂ)) ∈ s)
    (hagree : ∀ᶠ y in 𝓝 x, f (fun i => (y i : ℂ)) = g (fun i => (y i : ℂ))) :
    ∀ᶠ z in 𝓝 (fun i => (x i : ℂ)), f z = g z := by
  have hzero : ∀ᶠ y in 𝓝 x, (f - g) (fun i => (y i : ℂ)) = 0 := by
    filter_upwards [hagree] with y hy
    simp [hy]
  have hsub := chart_eventually_zero_of_real_zero hs (hf.sub hg) hx hzero
  filter_upwards [hsub] with z hz
  simpa [sub_eq_zero] using hz

/-- Complexification does not increase distances (sup norms). -/
private theorem chart_complexify_dist_le {n : ℕ} (s t : Space n) :
    dist (complexify s) (complexify t) ≤ dist s t := by
  refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
  calc dist (complexify s j) (complexify t j) = dist (s j) (t j) :=
        Complex.isometry_ofReal.dist_eq (s j) (t j)
    _ ≤ dist s t := dist_le_pi_dist s t j

/- Proof sketch. Fix `i₁ : ι`. Every `(E₀ i).domain` is open and contains `complexify b`
(`ball_domain` at `t = b`), so a complex ball `Metric.ball (complexify b) ρ`, `ρ > 0`, lies in the
finite intersection. On that ball every `(E₀ i).background · l` is analytic; it agrees with
`(E₀ i₁).background · l` on a complex neighborhood of `complexify b`, because both agree with
`C.background t l` at `complexify t` for `t` near `b` (`real_agreement`), by
`Hilbert16.EliminationNormalization.holomorphic_eventually_eq_of_real_eq`
(EliminationNormalization/CenterSection.lean:546, proved). The ball is convex, hence preconnected, so
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` gives agreement on the whole ball. Take
`domain := Metric.ball (complexify b) ρ`, `background := (E₀ i₁).background`, and a radius `r > 0`
at most every `(E₀ i).radius`, at most `ρ`, and with `Metric.closedBall b r ⊆ U` (`hU`, `hb`).
`ball_inside` from `(E₀ i₁).ball_inside`; `ball_domain` from `dist (complexify t) (complexify b) = dist t b`
(sup norms); `real_agreement` from `(E₀ i₁).real_agreement` on the smaller ball. Constants: none beyond
`ρ` and `r`. Source: 02-flags.tex:25–49 (neighborhoods shrink for each finite request);
04-calculus.tex:141–158 (complex Taylor realizations of the background). -/
/-- **One chart extension inside finitely many.** For finitely many holomorphic extensions of the
backgrounds of one real flag chart and an open neighborhood `U` of the chart point, one extension lies
inside each of them (smaller radius and domain, the same backgrounds on its domain) and has its closed
ordinary ball inside `U`.
Source: 02-flags.tex:25–49; 04-calculus.tex:141–158; 11-counting.tex:838–871. -/
theorem flagChartExtension_inside_finite {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {ι : Type} [Finite ι] [Nonempty ι]
    (E₀ : ι → OneRateLayers.FlagChartExtension C) {U : Set (Space n)} (hU : IsOpen U)
    (hb : b ∈ U) :
    ∃ E : OneRateLayers.FlagChartExtension C, (∀ i, E.Inside (E₀ i)) ∧
      Metric.closedBall b E.radius ⊆ U := by
  have hW0 : IsOpen (⋂ i, (E₀ i).domain) := isOpen_iInter_of_finite fun i => (E₀ i).domain_open
  have hcb : complexify b ∈ ⋂ i, (E₀ i).domain :=
    mem_iInter.2 fun i => (E₀ i).ball_domain b (Metric.mem_ball_self (E₀ i).radius_positive)
  obtain ⟨ρ, hρ, hballρ⟩ := Metric.isOpen_iff.1 hW0 (complexify b) hcb
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.1 hU b hb
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => (E₀ i).radius
  have hi₀' : ∀ i, (E₀ i₀).radius ≤ (E₀ i).radius := hi₀
  -- near `complexify b`, every background agrees with the background of `E₀ i₀`
  have hlocal : ∀ i l, ∀ᶠ z in 𝓝 (complexify b),
      (E₀ i).background z l = (E₀ i₀).background z l := by
    intro i l
    refine chart_eventually_eq_of_real_eq (s := Metric.ball (complexify b) ρ) Metric.isOpen_ball
      (((E₀ i).background_analytic l).mono fun z hz => mem_iInter.1 (hballρ hz) i)
      (((E₀ i₀).background_analytic l).mono fun z hz => mem_iInter.1 (hballρ hz) i₀)
      (Metric.mem_ball_self hρ) ?_
    filter_upwards [Metric.ball_mem_nhds b (E₀ i₀).radius_positive] with y hy
    have hy' : y ∈ Metric.ball b (E₀ i).radius := Metric.ball_subset_ball (hi₀' i) hy
    show (E₀ i).background (complexify y) l = (E₀ i₀).background (complexify y) l
    rw [(E₀ i).real_agreement y hy' l, (E₀ i₀).real_agreement y hy l]
  have hall : ∀ᶠ z in 𝓝 (complexify b), ∀ i, ∀ l,
      (E₀ i).background z l = (E₀ i₀).background z l :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun l => hlocal i l
  obtain ⟨σ, hσ, hσball⟩ := Metric.eventually_nhds_iff.1 hall
  obtain ⟨r, hr, hrR, hrs, hrε⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ (E₀ i₀).radius ∧ r ≤ min σ ρ ∧ r < ε :=
    ⟨min (E₀ i₀).radius (min (min σ ρ) (ε / 2)),
      lt_min (E₀ i₀).radius_positive (lt_min (lt_min hσ hρ) (half_pos hε)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)⟩
  refine ⟨{ radius := r
            radius_positive := hr
            ball_inside := fun t ht =>
              (E₀ i₀).ball_inside (Metric.closedBall_subset_closedBall hrR ht)
            domain := Metric.ball (complexify b) (min σ ρ)
            domain_open := Metric.isOpen_ball
            ball_domain := fun t ht => Metric.mem_ball.2
              ((chart_complexify_dist_le t b).trans_lt ((Metric.mem_ball.1 ht).trans_le hrs))
            background := (E₀ i₀).background
            background_analytic := fun l => ((E₀ i₀).background_analytic l).mono fun z hz =>
              mem_iInter.1 (hballρ (Metric.ball_subset_ball (min_le_right _ _) hz)) i₀
            real_agreement := fun t ht l =>
              (E₀ i₀).real_agreement t (Metric.ball_subset_ball hrR ht) l }, ?_, ?_⟩
  · intro i
    unfold OneRateLayers.FlagChartExtension.Inside
    refine ⟨hrR.trans (hi₀' i), fun z hz => ?_, fun w hw => ?_⟩
    · exact mem_iInter.1 (hballρ (Metric.ball_subset_ball (min_le_right _ _) hz)) i
    · have hw' := hσball (lt_of_lt_of_le (Metric.mem_ball.1 hw) (min_le_left _ _))
      exact funext fun l => (hw' i l).symm
  · exact (Metric.closedBall_subset_ball hrε).trans hballU

end Hilbert16.RawPackets
