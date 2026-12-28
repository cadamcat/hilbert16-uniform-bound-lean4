import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.MixedLayers.Pending.PolydiscTaylor
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.SmallTaylorCauchy
/-! # Taylor expansion in the small arguments on a slot polydisc -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {n : ℕ}

private def sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem sliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    sliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [sliceDirs]

private theorem sliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (sliceDirs (n := n) (i :: w)) = sliceDirs w := by
  funext r
  change sliceDirs (n := n) (i :: w) r.succ = sliceDirs (n := n) w r
  simp [sliceDirs]

private theorem profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (sliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[𝓝 X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (sliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    change fderiv ℂ (complexProfileJet rest (fun Z => v (Z, c))) X (Pi.single i 1) = _
    rw [hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (sliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (sliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := sliceDirs (n := n) (i :: rest))
    rw [sliceDirs_cons_zero, sliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

private theorem smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  unfold sliceDirs at h
  rw [← h]

private theorem smallTaylorCoeff_eq_slice_jet_at {p n : ℕ}
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {y : (Fin p → ℂ) × ComplexSpace n} (hv : AnalyticAt ℂ v y) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  obtain ⟨r, hr, han⟩ := Metric.eventually_nhds_iff.mp hv.eventually_analyticAt
  exact smallTaylorCoeff_eq_slice_jet Metric.isOpen_ball han (Metric.mem_ball_self hr) β

private theorem smallTaylorCoeff_norm_le_radii {p n : ℕ}
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {y0 : (Fin p → ℂ) × ComplexSpace n} (hy0 : AnalyticAt ℂ v y0)
    {r : Fin p → ℝ} (hr : ∀ t, 0 < r t)
    {U : Set (ComplexSpace p)} (hg : AnalyticOnNhd ℂ (fun X => v (X, y0.2)) U)
    {M : ℝ}
    (hUp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ r i) → Y ∈ U)
    (hMp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ r i) → ‖v (Y, y0.2)‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff v y0 β‖ ≤ M * ∏ t, (r t)⁻¹ ^ β t := by
  let g : ComplexSpace p → ℂ := fun X => v (X, y0.2)
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (c := y0.1) (r := r) hg hr hUp hMp β
  rw [smallTaylorCoeff_eq_slice_jet_at hy0 β]
  simpa [g, multiIndexList] using hjet

private theorem complexProfileJet_translate {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) = fun x => complexProfileJet word f (a + x) := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
    funext x
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, Hilbert16.AdditivePrimitives.coordDeriv]
    apply congrArg (fun L : ComplexSpace p →L[ℂ] ℂ => L (Pi.single i (1 : ℂ)))
    have h := congrArg (fun g : ComplexSpace p → ℂ => fderiv ℂ g x) ih
    rw [h, fderiv_comp_add_left]

/-- Summability of a product of geometric series over all multi-indices. -/
private theorem summable_prod_pow_of_lt_one : ∀ (p : ℕ) (x : Fin p → ℝ), (∀ t, 0 ≤ x t) →
    (∀ t, x t < 1) → Summable (fun α : Fin p → ℕ => ∏ t, x t ^ α t)
  | 0, _, _, _ => Summable.of_finite
  | p + 1, x, hx0, hx1 => by
    have ih := summable_prod_pow_of_lt_one p (fun t => x t.succ) (fun t => hx0 _) (fun t => hx1 _)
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

private theorem prod_zmul_pow {p : ℕ} (z : ℂ) (h : Fin p → ℂ) (b : Fin p → ℕ) :
    ∏ t, (z * h t) ^ b t = z ^ (∑ t, b t) * ∏ t, h t ^ b t := by
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Expansion along a line through the origin: a function whose coefficients are summable and
whose line restrictions have expansions for small arguments has the full-radius expansion. -/
private theorem hasSum_of_line {p : ℕ} (G : ComplexSpace p → ℂ) (a : (Fin p → ℕ) → ℂ)
    (h : ComplexSpace p) {r' : ℝ} (hr' : 1 < r')
    (hdiff : ∀ z : ℂ, ‖z‖ ≤ r' → DifferentiableAt ℂ (fun z : ℂ => G (z • h)) z)
    (hnorm : Summable (fun β : Fin p → ℕ => ‖a β * ∏ t, h t ^ β t‖))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsmall : ∀ z : ℂ, ‖z‖ < r₀ →
      HasSum (fun β : Fin p → ℕ => a β * ∏ t, (z • h) t ^ β t) (G (z • h))) :
    HasSum (fun β : Fin p → ℕ => a β * ∏ t, h t ^ β t) (G h) := by
  let F : (Fin p → ℕ) → ℂ := fun β => a β * ∏ t, h t ^ β t
  let g : (Fin p → ℕ) → ℕ := fun β => ∑ t, β t
  let Q : ℕ → ℂ := fun k => ∑' b : g ⁻¹' {k}, F b
  let φ : ℂ → ℂ := fun z => G (z • h)
  have hFs : Summable F := Summable.of_norm hnorm
  -- fibre sums of the expansion at `z • h` are `z ^ k * Q k`
  have hfib : ∀ (z : ℂ) (k : ℕ),
      ∑' b : g ⁻¹' {k}, a b.1 * ∏ t, (z • h) t ^ b.1 t = z ^ k * Q k := by
    intro z k
    show _ = z ^ k * ∑' b : g ⁻¹' {k}, F b
    rw [← tsum_mul_left]
    refine tsum_congr fun b => ?_
    have hb : ∑ t, b.1 t = k := b.2
    simp only [F, Pi.smul_apply, smul_eq_mul, prod_zmul_pow, hb]
    ring
  -- the fibre sums are bounded
  have hQb : ∀ k, ‖Q k‖ ≤ ∑' β, ‖F β‖ := by
    intro k
    have hs : Summable (fun b : g ⁻¹' {k} => ‖F b‖) := hnorm.subtype _
    calc ‖Q k‖ = ‖∑' b : g ⁻¹' {k}, F b‖ := rfl
      _ ≤ ∑' b : g ⁻¹' {k}, ‖F b‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' β, ‖F β‖ :=
        Summable.tsum_subtype_le (fun β => ‖F β‖) (g ⁻¹' {k}) (fun β => norm_nonneg _) hnorm
  -- the power series with coefficients `Q k`
  let P : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ Q
  let r₁ : NNReal := Real.toNNReal (min r₀ 1)
  have hr₁pos : 0 < r₁ := Real.toNNReal_pos.mpr (lt_min hr₀ one_pos)
  have hr₁r₀ : (r₁ : ℝ) ≤ r₀ := by
    rw [Real.coe_toNNReal _ (lt_min hr₀ one_pos).le]
    exact min_le_left _ _
  have hr₁one : r₁ ≤ 1 := Real.toNNReal_le_one.mpr (min_le_right _ _)
  have hPrad : (r₁ : ENNReal) ≤ P.radius := by
    have hb := FormalMultilinearSeries.le_radius_of_bound P (∑' β, ‖F β‖) (r := 1)
      (fun k => by
        rw [FormalMultilinearSeries.ofScalars_norm (E := ℂ)]
        simpa using hQb k)
    exact le_trans (ENNReal.coe_le_coe.mpr hr₁one) hb
  -- the expansion of `φ` along the line, with coefficients `Q k`, for small arguments
  have hPsum : ∀ y : ℂ, ‖y‖ < (r₁ : ℝ) → HasSum (fun k => P k (fun _ => y)) (φ (0 + y)) := by
    intro y hy
    have h2 := (hsmall y (lt_of_lt_of_le hy hr₁r₀)).tsum_fiberwise g
    have h3 : HasSum (fun k : ℕ => y ^ k * Q k) (G (y • h)) := by
      convert h2 using 1
      funext k
      exact (hfib y k).symm
    simp only [P, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, φ]
    convert h3 using 1
    funext k
    ring
  have hPser : HasFPowerSeriesOnBall φ P 0 (r₁ : ENNReal) :=
    ⟨hPrad, ENNReal.coe_pos.mpr hr₁pos, fun {y} hy => by
      rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
      exact hPsum y hy⟩
  -- the Cauchy expansion of `φ` on the larger disc of radius `r'`
  let R : NNReal := Real.toNNReal r'
  have hR : (R : ℝ) = r' := Real.coe_toNNReal _ (by linarith)
  have hRpos : 0 < R := Real.toNNReal_pos.mpr (by linarith)
  have hd : DifferentiableOn ℂ φ (Metric.closedBall 0 (R : ℝ)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, hR] at hz
    exact (hdiff z hz).differentiableWithinAt
  have hC := hd.hasFPowerSeriesOnBall hRpos
  have hPeq : cauchyPowerSeries φ 0 R = P :=
    hC.hasFPowerSeriesAt.eq_formalMultilinearSeries hPser.hasFPowerSeriesAt
  have hmem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, norm_one, hR]
    exact hr'
  have hsumR := hC.hasSum hmem
  rw [hPeq] at hsumR
  have hQsum : HasSum Q (G h) := by
    simp only [P, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow, mul_one] at hsumR
    simpa [φ] using hsumR
  have hFsum : HasSum F (∑' β, F β) := hFs.hasSum
  have hQsum' : HasSum Q (∑' β, F β) := hFsum.tsum_fiberwise g
  have hval : ∑' β, F β = G h := hQsum'.unique hQsum
  have := hFs.hasSum
  rw [hval] at this
  exact this

/-- Cauchy expansion at the origin of a function analytic on the closed polydisc of radius `ρ`:
the multi-index Taylor series converges to it for `‖X‖` small. -/
private theorem expansion_at_zero {p : ℕ} (G : ComplexSpace p → ℂ) {ρ M : ℝ} (hρ : 0 < ρ)
    (hG : ∀ X ∈ Metric.closedBall (0 : ComplexSpace p) ρ, AnalyticAt ℂ G X)
    (hM : ∀ X ∈ Metric.closedBall (0 : ComplexSpace p) ρ, ‖G X‖ ≤ M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ X : ComplexSpace p, ‖X‖ < r₀ →
      HasSum (fun α : Fin p → ℕ => complexProfileJet (multiIndexList α) G 0 /
        (∏ t, ((α t).factorial : ℂ)) * ∏ t, X t ^ α t) (G X) := by
  obtain ⟨c, hc, hT⟩ := Hilbert16.MixedLayers.exists_polydisc_taylor p
  refine ⟨c * ρ, mul_pos hc hρ, fun X hX => ?_⟩
  exact hT G {X | AnalyticAt ℂ G X} ρ M hρ (fun X hX' => hX')
    (fun X hX' => hG X hX') hM X hX

/- Proof outline. Fix `h` with `‖h‖ < ρ` and put `s = ‖h‖`. (1) The coefficients are bounded by the Cauchy estimate
on the polydisc of radius `(s + ρ)/2` (`smallTaylorCoeff_norm_le_radii`), so the family is absolutely summable.
(2) On a small disc of the line `z ↦ z • h`, the expansion of the function at the origin (`expansion_at_zero`)
regroups by total degree into one power series in `z`. (3) The line restriction is holomorphic on a disc of
radius `1 + (ρ - s)/ρ > 1`; its one-variable Taylor series is the same power series, by uniqueness of power-series
coefficients. Evaluating at `z = 1` and regrouping back gives the claim (`hasSum_of_line`). -/
/-- **Taylor expansion in the small arguments**: a function analytic on the closed polydisc of radius `ρ` about a point
in the small arguments (ordinary part fixed) is the sum of its small Taylor series at that point on the open polydisc.
Source: `07-regular.tex:478–509`. -/
theorem hasSum_smallTaylorCoeff_polydisc {p : ℕ} {f : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {c : (Fin p → ℂ) × ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = c.2 → (∀ t, ‖y.1 t - c.1 t‖ ≤ ρ) → AnalyticAt ℂ f y)
    {h : Fin p → ℂ} (hh : ∀ t, ‖h t‖ < ρ) :
    HasSum (fun β : Fin p → ℕ => smallTaylorCoeff f c β * ∏ t, h t ^ β t) (f (c.1 + h, c.2)) := by
  have hcA : AnalyticAt ℂ f c := hf c rfl (fun t => by simp [hρ.le])
  have hpair : ∀ X : ComplexSpace p, AnalyticAt ℂ (fun Z : ComplexSpace p => (Z, c.2)) X :=
    fun X => analyticAt_id.prod analyticAt_const
  have hshift : ∀ X : ComplexSpace p, AnalyticAt ℂ (fun Z : ComplexSpace p => (c.1 + Z, c.2)) X :=
    fun X => (analyticAt_const.add analyticAt_id).prod analyticAt_const
  have hball : ∀ Y : ComplexSpace p, Y ∈ Metric.closedBall c.1 ρ ↔ ∀ i, ‖Y i - c.1 i‖ ≤ ρ := by
    intro Y
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hρ.le]
    simp
  have hgA : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - c.1 i‖ ≤ ρ) →
      AnalyticAt ℂ (fun Z : ComplexSpace p => f (Z, c.2)) Y :=
    fun Y hY => AnalyticAt.comp (g := fun z : (Fin p → ℂ) × ComplexSpace n => f z)
      (f := fun Z : ComplexSpace p => (Z, c.2)) (x := Y) (hf (Y, c.2) rfl hY) (hpair Y)
  have hcont : ContinuousOn (fun Z : ComplexSpace p => f (Z, c.2)) (Metric.closedBall c.1 ρ) :=
    fun Y hY => (hgA Y ((hball Y).mp hY)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall c.1 ρ).exists_bound_of_continuousOn hcont
  -- the slice shifted to the origin
  have hGA : ∀ X : ComplexSpace p, ‖X‖ ≤ ρ → AnalyticAt ℂ (fun X => f (c.1 + X, c.2)) X := by
    intro X hX
    have hY : ∀ i, ‖(c.1 + X) i - c.1 i‖ ≤ ρ := fun i => by
      simp only [Pi.add_apply, add_sub_cancel_left]
      exact (norm_le_pi_norm X i).trans hX
    exact AnalyticAt.comp (g := fun z : (Fin p → ℂ) × ComplexSpace n => f z)
      (f := fun Z : ComplexSpace p => (c.1 + Z, c.2)) (x := X) (hf (c.1 + X, c.2) rfl hY)
      (hshift X)
  have hGA' : ∀ X ∈ Metric.closedBall (0 : ComplexSpace p) ρ,
      AnalyticAt ℂ (fun X => f (c.1 + X, c.2)) X :=
    fun X hX => hGA X (by simpa [Metric.mem_closedBall] using hX)
  have hGbound : ∀ X ∈ Metric.closedBall (0 : ComplexSpace p) ρ,
      ‖(fun X => f (c.1 + X, c.2)) X‖ ≤ M := by
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    have hY : c.1 + X ∈ Metric.closedBall c.1 ρ := by
      rw [hball]
      intro i
      simp only [Pi.add_apply, add_sub_cancel_left]
      exact (norm_le_pi_norm X i).trans hX
    exact hM _ hY
  obtain ⟨r₀, hr₀, hexp⟩ := expansion_at_zero (fun X => f (c.1 + X, c.2)) hρ hGA' hGbound
  -- the multi-index jets at the origin are the small Taylor coefficients
  have hcoef : ∀ α : Fin p → ℕ, complexProfileJet (multiIndexList α)
      (fun X => f (c.1 + X, c.2)) 0 / (∏ t, ((α t).factorial : ℂ)) = smallTaylorCoeff f c α := by
    intro α
    rw [smallTaylorCoeff_eq_slice_jet_at hcA α]
    congr 1
    have h1 := congrFun
      (complexProfileJet_translate (multiIndexList α) (fun X => f (X, c.2)) c.1) 0
    simp only [add_zero] at h1
    exact h1
  -- sharp bounds on the small Taylor coefficients
  have hh' : ‖h‖ < ρ := (pi_norm_lt_iff hρ).mpr hh
  obtain ⟨rad, hrad⟩ : ∃ rad : ℝ, rad = (‖h‖ + ρ) / 2 := ⟨_, rfl⟩
  have hrad_pos : 0 < rad := by rw [hrad]; linarith [norm_nonneg h]
  have hsrad : ‖h‖ < rad := by rw [hrad]; linarith
  have hradρ : rad ≤ ρ := by rw [hrad]; linarith
  have hsharp : ∀ β : Fin p → ℕ, ‖smallTaylorCoeff f c β‖ ≤ M * ∏ t, rad⁻¹ ^ β t := by
    intro β
    exact smallTaylorCoeff_norm_le_radii hcA (fun _ => hrad_pos)
      (U := {Y | AnalyticAt ℂ (fun X => f (X, c.2)) Y}) (fun Y hY => hY) (M := M)
      (fun Y hY => hgA Y (fun i => (hY i).trans hradρ))
      (fun Y hY => hM Y ((hball Y).mpr fun i => (hY i).trans hradρ)) β
  -- absolute summability of the Taylor series at `h`
  have hnorm : Summable (fun β : Fin p → ℕ => ‖smallTaylorCoeff f c β * ∏ t, h t ^ β t‖) := by
    have hgeo : Summable (fun β : Fin p → ℕ => ∏ t, (rad⁻¹ * ‖h t‖) ^ β t) := by
      refine summable_prod_pow_of_lt_one p (fun t => rad⁻¹ * ‖h t‖) (fun t => by positivity)
        (fun t => ?_)
      have hht : ‖h t‖ < rad := lt_of_le_of_lt (norm_le_pi_norm h t) hsrad
      calc rad⁻¹ * ‖h t‖ = ‖h t‖ / rad := by ring
        _ < 1 := (div_lt_one hrad_pos).mpr hht
    refine Summable.of_nonneg_of_le (fun β => norm_nonneg _) (fun β => ?_) (hgeo.mul_left M)
    calc ‖smallTaylorCoeff f c β * ∏ t, h t ^ β t‖
        = ‖smallTaylorCoeff f c β‖ * ∏ t, ‖h t‖ ^ β t := by
          rw [norm_mul, norm_prod]
          simp [norm_pow]
      _ ≤ (M * ∏ t, rad⁻¹ ^ β t) * ∏ t, ‖h t‖ ^ β t :=
          mul_le_mul_of_nonneg_right (hsharp β) (Finset.prod_nonneg fun t _ => by positivity)
      _ = M * ∏ t, (rad⁻¹ * ‖h t‖) ^ β t := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          ring
  -- the line through the origin in direction `h`
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = 1 + (ρ - ‖h‖) / ρ := ⟨_, rfl⟩
  have hr'1 : 1 < r' := by
    have : 0 < (ρ - ‖h‖) / ρ := div_pos (by linarith) hρ
    rw [hr']
    linarith
  have hr'h : r' * ‖h‖ ≤ ρ := by
    have hq : (ρ - ‖h‖) / ρ * ‖h‖ ≤ ρ - ‖h‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh'.le) (sub_nonneg.mpr hh'.le)]
    have hexp' : r' * ‖h‖ = ‖h‖ + (ρ - ‖h‖) / ρ * ‖h‖ := by
      rw [hr']
      ring
    linarith
  have hdiff : ∀ z : ℂ, ‖z‖ ≤ r' →
      DifferentiableAt ℂ (fun z : ℂ => (fun X => f (c.1 + X, c.2)) (z • h)) z := by
    intro z hz
    have hzh : ‖z • h‖ ≤ ρ := by
      rw [norm_smul]
      have h1 : ‖z‖ * ‖h‖ ≤ r' * ‖h‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg h)
      linarith
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z • h) z := differentiableAt_id.smul_const h
    have hG' : DifferentiableAt ℂ (fun X : ComplexSpace p => f (c.1 + X, c.2)) (z • h) :=
      (hGA (z • h) hzh).differentiableAt
    exact DifferentiableAt.comp (g := fun X : ComplexSpace p => f (c.1 + X, c.2))
      (f := fun z : ℂ => z • h) z hG' h1
  have hsmallA : ∀ z : ℂ, ‖z‖ < r₀ / (‖h‖ + 1) →
      HasSum (fun β : Fin p → ℕ => smallTaylorCoeff f c β * ∏ t, (z • h) t ^ β t)
        ((fun X => f (c.1 + X, c.2)) (z • h)) := by
    intro z hz
    have hlt : ‖z • h‖ < r₀ := by
      rw [norm_smul]
      have h1 : ‖z‖ * (‖h‖ + 1) < r₀ := by
        rwa [lt_div_iff₀ (by positivity)] at hz
      nlinarith [norm_nonneg z, norm_nonneg h]
    have hz' := hexp (z • h) hlt
    convert hz' using 1
    funext β
    rw [← hcoef β]
  exact hasSum_of_line (fun X => f (c.1 + X, c.2)) (fun β => smallTaylorCoeff f c β) h hr'1
    hdiff hnorm (div_pos hr₀ (by positivity)) hsmallA

end Hilbert16.OneRateLayers
