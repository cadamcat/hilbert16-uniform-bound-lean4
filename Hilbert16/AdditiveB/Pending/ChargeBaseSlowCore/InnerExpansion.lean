import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.SmallTaylorExpansion
/-! # Optimal inner expansion of the fringe coefficients of a slow expansion -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner chargeArguments chargeSeries
  chargeProfileSum)
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeExpansion

variable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}

/-- The derivative in the first variable of a function of a complex variable and a parameter, at a
point where the function is smooth, is the total derivative restricted to the slice. -/
private theorem term_slice_fst {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Γ : ℂ × P → ℂ} {O : Set (ℂ × P)} (hO : IsOpen O) {N : WithTop ℕ∞}
    (hΓ : ContDiffOn ℂ N Γ O) {x : ℂ} {p : P} (hxp : (x, p) ∈ O) {j : ℕ}
    (hj : (j : WithTop ℕ∞) ≤ N) :
    iteratedFDeriv ℂ j (fun y : ℂ => Γ (y, p)) x =
      (iteratedFDeriv ℂ j Γ (x, p)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℂ ℂ P) := by
  set a : ℂ × P := (0, p) with ha
  set f : ℂ × P → ℂ := fun z => Γ (z + a) with hf_def
  set S' : Set (ℂ × P) := (fun z => z + a) ⁻¹' O with hS'_def
  have hS' : IsOpen S' := hO.preimage (continuous_id.add continuous_const)
  have hf : ContDiffOn ℂ N f S' :=
    hΓ.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  set W : Set ℂ := (ContinuousLinearMap.inl ℂ ℂ P) ⁻¹' S' with hW_def
  have hW : IsOpen W := hS'.preimage (ContinuousLinearMap.inl ℂ ℂ P).continuous
  have hxW : x ∈ W := by
    show (x, (0 : P)) + a ∈ O
    simpa [a] using hxp
  have hslice : (fun y : ℂ => Γ (y, p)) = f ∘ (ContinuousLinearMap.inl ℂ ℂ P) := by
    funext y
    simp [f, a]
  rw [hslice, ← iteratedFDerivWithin_of_isOpen j hW hxW,
    (ContinuousLinearMap.inl ℂ ℂ P).iteratedFDerivWithin_comp_right hf hS'.uniqueDiffOn
      hW.uniqueDiffOn hxW hj,
    iteratedFDerivWithin_of_isOpen j hS' hxW, iteratedFDeriv_comp_add_right]
  simp [a]

/-- The `n`-th derivative in the first variable at zero is the joint `n`-th derivative in the direction
`(1, 0)`. -/
private theorem term_deriv_eq_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Γ : ℂ × P → ℂ} {O : Set (ℂ × P)} (hO : IsOpen O) {N : WithTop ℕ∞}
    (hΓ : ContDiffOn ℂ N Γ O) {p : P} (hp : ((0 : ℂ), p) ∈ O) {n : ℕ}
    (hn : (n : WithTop ℕ∞) ≤ N) :
    iteratedDeriv n (fun s : ℂ => Γ (s, p)) 0 =
      iteratedFDeriv ℂ n Γ (0, p) (fun _ => ((1 : ℂ), (0 : P))) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, term_slice_fst hO hΓ hp hn]
  simp

/-- The joint function of the `s`-composition defining the formal series of one term is analytic at `(0, p0)`
whenever the small argument of `p0` lies in the formal radius of the outer series and the bounded argument lies
in the room. Source: `06-additive.tex:1279–1365`. -/
private theorem term_joint_analyticAt (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ jq : ℕ)
    (p0 : (Fin 5 → ℂ) × ComplexSpace a) (hp1 : ‖p0.1‖ < T.outer.formalRadius)
    (hp2 : p0.2 ∈ room) :
    AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) =>
      ∑ k ∈ Finset.range (jq + 1), T.outer.outerFormal jQ k x.2.1 x.2.2
        (fun i => ∑ l ∈ Finset.range (jq + 1), (T.inner i).innerFormal l (x.2.1 0) x.2.2 * x.1 ^ l) *
          x.1 ^ k) (0, p0) := by
  have hz0 : ‖p0.1 0‖ < T.outer.formalRadius := lt_of_le_of_lt (norm_le_pi_norm p0.1 0) hp1
  have hproj : AnalyticAt ℂ (fun v : Fin 5 → ℂ => v 0) p0.1 :=
    (ContinuousLinearMap.proj 0 : (Fin 5 → ℂ) →L[ℂ] ℂ).analyticAt p0.1
  have hsnd : AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => x.2) (0, p0) :=
    analyticAt_snd
  have hp : AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => x.2.1) (0, p0) :=
    analyticAt_fst.comp hsnd
  have hpz : AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => x.2.1 0) (0, p0) :=
    AnalyticAt.comp (g := fun v : Fin 5 → ℂ => v 0)
      (f := fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => x.2.1) hproj hp
  have hw : AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => x.2.2) (0, p0) :=
    analyticAt_snd.comp hsnd
  have hfst : AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => x.1) (0, p0) :=
    analyticAt_fst
  have hinner : ∀ (i : Fin T.slots) (l : ℕ),
      AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) =>
        (T.inner i).innerFormal l (x.2.1 0) x.2.2) (0, p0) := by
    intro i l
    have hz : ‖p0.1 0‖ < (T.inner i).formalRadius := lt_of_lt_of_le hz0 (T.formalRadius_le i)
    have hmem : (p0.1 0, p0.2) ∈ Metric.ball (0 : ℂ) (T.inner i).formalRadius ×ˢ room :=
      Set.mk_mem_prod (by rw [Metric.mem_ball, dist_zero_right]; exact hz) hp2
    have hI : AnalyticAt ℂ (fun z : ℂ × ComplexSpace a => (T.inner i).innerFormal l z.1 z.2)
        (p0.1 0, p0.2) :=
      (T.inner i).innerFormal_analytic l (p0.1 0, p0.2) hmem
    exact AnalyticAt.comp (g := fun z : ℂ × ComplexSpace a => (T.inner i).innerFormal l z.1 z.2)
      (f := fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => (x.2.1 0, x.2.2)) hI (hpz.prod hw)
  have hu : AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) =>
      fun i => ∑ l ∈ Finset.range (jq + 1), (T.inner i).innerFormal l (x.2.1 0) x.2.2 * x.1 ^ l) (0, p0) := by
    refine analyticAt_pi_iff.2 (fun i => ?_)
    refine Finset.analyticAt_fun_sum _ fun l _ => ?_
    exact (hinner i l).mul (hfst.pow l)
  have hΨ : AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) =>
      (x.2.1, x.2.2, fun i => ∑ l ∈ Finset.range (jq + 1),
        (T.inner i).innerFormal l (x.2.1 0) x.2.2 * x.1 ^ l)) (0, p0) :=
    hp.prod (hw.prod hu)
  have hzero : ∀ i : Fin T.slots,
      ∑ l ∈ Finset.range (jq + 1), (T.inner i).innerFormal l (p0.1 0) p0.2 * (0 : ℂ) ^ l =
        (T.inner i).innerFormal 0 (p0.1 0) p0.2 := by
    intro i
    simp [Finset.sum_range_succ']
  have hball : (fun i => ∑ l ∈ Finset.range (jq + 1), (T.inner i).innerFormal l (p0.1 0) p0.2 *
      (0 : ℂ) ^ l) ∈ Metric.ball T.outer.center T.outer.radius := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff T.outer.radius_pos]
    intro i
    simp only [Pi.sub_apply, hzero]
    exact lt_of_le_of_lt (T.formal_mem i (p0.1 0) p0.2 hz0 hp2) (half_lt_self T.outer.radius_pos)
  have hmemU : (p0.1, (p0.2, fun i => ∑ l ∈ Finset.range (jq + 1),
      (T.inner i).innerFormal l (p0.1 0) p0.2 * (0 : ℂ) ^ l)) ∈
      Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius ×ˢ
        (room ×ˢ Metric.ball T.outer.center T.outer.radius) := by
    refine Set.mk_mem_prod ?_ (Set.mk_mem_prod hp2 hball)
    rw [Metric.mem_ball, dist_zero_right]
    exact hp1
  refine Finset.analyticAt_fun_sum _ fun k _ => ?_
  have hc : AnalyticAt ℂ (fun y : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace T.slots =>
      T.outer.outerFormal jQ k y.1 y.2.1 y.2.2) (p0.1, (p0.2, fun i => ∑ l ∈ Finset.range (jq + 1),
        (T.inner i).innerFormal l (p0.1 0) p0.2 * (0 : ℂ) ^ l)) :=
    T.outer.outerFormal_analytic jQ k _ hmemU
  exact (AnalyticAt.comp (f := fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) =>
      (x.2.1, x.2.2, fun i => ∑ l ∈ Finset.range (jq + 1),
        (T.inner i).innerFormal l (x.2.1 0) x.2.2 * x.1 ^ l)) hc hΨ).mul (hfst.pow k)

/-- The formal series of one term is analytic in the small and bounded arguments on the formal ball times the room.
Source: `06-additive.tex:1279–1365`. -/
private theorem term_series_analyticAt (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ jq : ℕ)
    (p0 : (Fin 5 → ℂ) × ComplexSpace a) (hp1 : ‖p0.1‖ < T.outer.formalRadius)
    (hp2 : p0.2 ∈ room) : AnalyticAt ℂ (T.formalSeries jQ jq) p0 := by
  set H : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) → ℂ := fun x =>
    ∑ k ∈ Finset.range (jq + 1), T.outer.outerFormal jQ k x.2.1 x.2.2
      (fun i => ∑ l ∈ Finset.range (jq + 1), (T.inner i).innerFormal l (x.2.1 0) x.2.2 * x.1 ^ l) *
        x.1 ^ k with hHdef
  have hH0 : AnalyticAt ℂ H (0, p0) := term_joint_analyticAt T jQ jq p0 hp1 hp2
  obtain ⟨O, hOan, hOopen, hx0⟩ := eventually_nhds_iff.1 hH0.eventually_analyticAt
  have hHO : AnalyticOnNhd ℂ H O := hOan
  have hCD : ContDiffOn ℂ (jq : WithTop ℕ∞) H O := hHO.contDiffOn hOopen.uniqueDiffOn
  have hV : IsOpen ((fun p : (Fin 5 → ℂ) × ComplexSpace a => ((0 : ℂ), p)) ⁻¹' O) :=
    hOopen.preimage (continuous_const.prodMk continuous_id)
  have hG : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      iteratedFDeriv ℂ jq H (0, p) (fun _ => ((1 : ℂ), (0 : (Fin 5 → ℂ) × ComplexSpace a)))) p0 := by
    have hI : AnalyticAt ℂ (iteratedFDeriv ℂ jq H) (0, p0) := hHO.iteratedFDeriv jq (0, p0) hx0
    have hpair : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => ((0 : ℂ), p)) p0 :=
      analyticAt_const.prod analyticAt_id
    have hev : AnalyticAt ℂ (fun g : ContinuousMultilinearMap ℂ
        (fun _ : Fin jq => ℂ × ((Fin 5 → ℂ) × ComplexSpace a)) ℂ =>
          g (fun _ => ((1 : ℂ), (0 : (Fin 5 → ℂ) × ComplexSpace a))))
        (iteratedFDeriv ℂ jq H (0, p0)) :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin jq => ℂ × ((Fin 5 → ℂ) × ComplexSpace a)) ℂ
        (fun _ : Fin jq => ((1 : ℂ), (0 : (Fin 5 → ℂ) × ComplexSpace a)))).analyticAt _
    exact AnalyticAt.comp
      (g := fun g : ContinuousMultilinearMap ℂ
        (fun _ : Fin jq => ℂ × ((Fin 5 → ℂ) × ComplexSpace a)) ℂ =>
          g (fun _ => ((1 : ℂ), (0 : (Fin 5 → ℂ) × ComplexSpace a))))
      (f := fun p : (Fin 5 → ℂ) × ComplexSpace a => iteratedFDeriv ℂ jq H (0, p))
      hev (AnalyticAt.comp (g := iteratedFDeriv ℂ jq H)
        (f := fun p : (Fin 5 → ℂ) × ComplexSpace a => ((0 : ℂ), p)) hI hpair)
  have hev : T.formalSeries jQ jq =ᶠ[nhds p0] fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      iteratedFDeriv ℂ jq H (0, p) (fun _ => ((1 : ℂ), (0 : (Fin 5 → ℂ) × ComplexSpace a))) /
        (jq.factorial : ℂ) := by
    filter_upwards [hV.mem_nhds
      (show p0 ∈ (fun p : (Fin 5 → ℂ) × ComplexSpace a => ((0 : ℂ), p)) ⁻¹' O from hx0)] with p hp
    have key := term_deriv_eq_joint (Γ := H) hOopen hCD hp (n := jq) le_rfl
    exact congrArg (fun z => z / (jq.factorial : ℂ)) key
  have hfin : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      iteratedFDeriv ℂ jq H (0, p) (fun _ => ((1 : ℂ), (0 : (Fin 5 → ℂ) × ComplexSpace a))) /
        (jq.factorial : ℂ)) p0 :=
    hG.div analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero jq))
  exact hfin.congr hev.symm

/-- The Taylor expansion in the small arguments of the formal series of one term at `(0, w)`, evaluated at
`(ζ, w)` with `ζ` in the small ball. -/
private theorem term_hasSum_formal (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ jq : ℕ)
    {ζ : Fin 5 → ℂ} (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r)) {w : ComplexSpace a}
    (hw : w ∈ room) :
    HasSum (fun κ : Fin 5 → ℕ => T.formalCoeff jQ jq κ w * ∏ i, ζ i ^ κ i)
      (T.formalSeries jQ jq (ζ, w)) := by
  have hFR := T.outer.formalRadius_gt
  set ρ : ℝ := (2 * r + T.outer.formalRadius) / 2 with hρdef
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have h2r : 2 * r < ρ := by rw [hρdef]; linarith
  have hρF : ρ < T.outer.formalRadius := by rw [hρdef]; linarith
  have hζn : ‖ζ‖ < 2 * r := mem_ball_zero_iff.mp hζ
  have hζt : ∀ t, ‖ζ t‖ < ρ := fun t =>
    lt_of_le_of_lt (norm_le_pi_norm ζ t) (lt_trans hζn h2r)
  have hf : ∀ y : (Fin 5 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - (0 : Fin 5 → ℂ) t‖ ≤ ρ) → AnalyticAt ℂ (T.formalSeries jQ jq) y := by
    intro y hy2 hy1
    have hnorm : ‖y.1‖ ≤ ρ := by
      refine (pi_norm_le_iff_of_nonneg hρ0.le).2 (fun t => ?_)
      simpa using hy1 t
    have hyF : ‖y.1‖ < T.outer.formalRadius := lt_of_le_of_lt hnorm hρF
    have hyw : y.2 ∈ room := hy2 ▸ hw
    exact term_series_analyticAt T jQ jq y hyF hyw
  have hH := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc (f := T.formalSeries jQ jq)
    (c := ((0 : Fin 5 → ℂ), w)) hρ0 hf hζt
  simp only [zero_add] at hH
  exact hH

/-- Geometric sums with ratio at most one half are at most two. -/
private theorem term_geom_le (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) (M : ℕ) :
    ∑ l ∈ Finset.range M, y ^ l ≤ 2 := by
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (sum_geometric_two_le M)
  exact pow_le_pow_left₀ hy0 hy1 l

/-- Factorials of indices up to `N` are at most the `N`-th power of `N`. -/
private theorem term_factorial_le (l N : ℕ) (h : l ≤ N) : (l.factorial : ℝ) ≤ (N : ℝ) ^ l := by
  have h1 : (l.factorial : ℝ) ≤ (l : ℝ) ^ l := by exact_mod_cast Nat.factorial_le_pow l
  have h2 : (l : ℝ) ^ l ≤ (N : ℝ) ^ l :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) l
  exact h1.trans h2

/-- Partial sums of a series whose coefficients satisfy `‖a l‖ ≤ g ^ (l+1) l!` differ from their value at zero by
at most `2 g² N ‖s‖`, as long as `‖s‖ g N ≤ 1/2`. -/
private theorem term_partial_sub_le (a : ℕ → ℂ) (g : ℝ) (hg : 1 ≤ g)
    (hb : ∀ l : ℕ, ‖a l‖ ≤ g ^ (l + 1) * (l.factorial : ℝ)) (N : ℕ) (hN : 1 ≤ N) (s : ℂ)
    (hs : ‖s‖ * (g * (N : ℝ)) ≤ 1 / 2) :
    ‖∑ l ∈ Finset.range N, a l * s ^ l - a 0‖ ≤ 2 * g ^ 2 * (N : ℝ) * ‖s‖ := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one, add_sub_cancel_right]
  have hy0 : 0 ≤ ‖s‖ * (g * ((M + 1 : ℕ) : ℝ)) := by positivity
  have hterm : ∀ l ∈ Finset.range M,
      ‖a (l + 1) * s ^ (l + 1)‖ ≤ g * (‖s‖ * (g * ((M + 1 : ℕ) : ℝ))) ^ (l + 1) := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [norm_mul, norm_pow]
    have hf := term_factorial_le (l + 1) (M + 1) (by omega)
    calc ‖a (l + 1)‖ * ‖s‖ ^ (l + 1)
        ≤ (g ^ (l + 1 + 1) * ((l + 1).factorial : ℝ)) * ‖s‖ ^ (l + 1) :=
          mul_le_mul_of_nonneg_right (hb (l + 1)) (pow_nonneg (norm_nonneg _) _)
      _ ≤ (g ^ (l + 1 + 1) * ((M + 1 : ℕ) : ℝ) ^ (l + 1)) * ‖s‖ ^ (l + 1) := by
          gcongr
      _ = g * (‖s‖ * (g * ((M + 1 : ℕ) : ℝ))) ^ (l + 1) := by ring
  calc ‖∑ l ∈ Finset.range M, a (l + 1) * s ^ (l + 1)‖
      ≤ ∑ l ∈ Finset.range M, ‖a (l + 1) * s ^ (l + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ Finset.range M, g * (‖s‖ * (g * ((M + 1 : ℕ) : ℝ))) ^ (l + 1) :=
        Finset.sum_le_sum hterm
    _ = g * (‖s‖ * (g * ((M + 1 : ℕ) : ℝ))) *
          ∑ l ∈ Finset.range M, (‖s‖ * (g * ((M + 1 : ℕ) : ℝ))) ^ l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ g * (‖s‖ * (g * ((M + 1 : ℕ) : ℝ))) * 2 :=
        mul_le_mul_of_nonneg_left (term_geom_le _ hy0 hs M) (by positivity)
    _ = 2 * g ^ 2 * ((M + 1 : ℕ) : ℝ) * ‖s‖ := by ring

/-- A function holomorphic on a ball of radius `ρ` bounded by `M` there is Lipschitz on the closed ball of radius
`3ρ/4`, with constant `8 M / ρ`: the Cauchy estimate on discs of radius `ρ / (8 ‖u - u'‖)` bounds the derivative
along the real segment, and the mean value inequality integrates it. -/
private theorem term_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (c : E) {ρ M : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ f (Metric.ball c ρ))
    (hM : ∀ x ∈ Metric.ball c ρ, ‖f x‖ ≤ M) {u u' : E}
    (hu : u ∈ Metric.closedBall c (3 * ρ / 4)) (hu' : u' ∈ Metric.closedBall c (3 * ρ / 4)) :
    ‖f u - f u'‖ ≤ 8 * M / ρ * ‖u - u'‖ := by
  by_cases hv : u - u' = 0
  · have huu : u = u' := sub_eq_zero.mp hv
    simp [huu]
  set v : E := u - u' with hv_def
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvne : ‖v‖ ≠ 0 := hvpos.ne'
  have hδpos : 0 < ρ / (8 * ‖v‖) := by positivity
  have hδv : ρ / (8 * ‖v‖) * ‖v‖ = ρ / 8 := by
    field_simp
  have hsv : ∀ s : ℝ, (s : ℂ) • v = s • v := fun s =>
    (RCLike.real_smul_eq_coe_smul (K := ℂ) s v).symm
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → u' + (s : ℂ) • v ∈ Metric.closedBall c (3 * ρ / 4) := by
    intro s hs0 hs1
    have hconv := (convex_closedBall c (3 * ρ / 4)).add_smul_sub_mem hu' hu
      (⟨hs0, hs1⟩ : s ∈ Set.Icc (0 : ℝ) 1)
    rw [hsv s]
    exact hconv
  have hline : ∀ t : ℂ, u' + t • v ∈ Metric.ball c ρ →
      DifferentiableAt ℂ (fun t : ℂ => f (u' + t • v)) t := by
    intro t ht
    have hlin : HasDerivAt (fun t : ℂ => u' + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add u'
    exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).comp t hlin.differentiableAt
  have hnear : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ t : ℂ, ‖t - s‖ ≤ ρ / (8 * ‖v‖) →
      u' + t • v ∈ Metric.ball c ρ := by
    intro s hs0 hs1 t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hs := hseg s hs0 hs1
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have key : u' + t • v - c = (u' + (s : ℂ) • v - c) + (t - s) • v := by
      rw [sub_smul]
      abel
    rw [key]
    calc ‖(u' + (s : ℂ) • v - c) + (t - s) • v‖
        ≤ ‖u' + (s : ℂ) • v - c‖ + ‖(t - s) • v‖ := norm_add_le _ _
      _ ≤ 3 * ρ / 4 + ρ / (8 * ‖v‖) * ‖v‖ := by
          rw [norm_smul]
          exact add_le_add hs (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      _ < ρ := by
          rw [hδv]
          linarith
  have hcauchy : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ‖deriv (fun t : ℂ => f (u' + t • v)) (s : ℂ)‖ ≤ M / (ρ / (8 * ‖v‖)) := by
    intro s hs0 hs1
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδpos
    · apply DifferentiableOn.diffContOnCl
      intro t ht
      apply DifferentiableAt.differentiableWithinAt
      apply hline
      apply hnear s hs0 hs1 t
      have ht' := Metric.closure_ball_subset_closedBall ht
      rw [Metric.mem_closedBall, dist_eq_norm] at ht'
      exact ht'
    · intro z hz
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      exact hM _ (hnear s hs0 hs1 z hz.le)
  have hreal : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      HasDerivAt (fun y : ℝ => f (u' + (y : ℂ) • v)) (deriv (fun t : ℂ => f (u' + t • v)) (s : ℂ)) s := by
    intro s hs0 hs1
    have hmem : u' + (s : ℂ) • v ∈ Metric.ball c ρ :=
      hnear s hs0 hs1 (s : ℂ) (by rw [sub_self, norm_zero]; exact hδpos.le)
    exact (hline (s : ℂ) hmem).hasDerivAt.comp_ofReal
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun y : ℝ => f (u' + (y : ℂ) • v)) (s := Set.Icc (0 : ℝ) 1)
    (C := M / (ρ / (8 * ‖v‖)))
    (fun x hx => (hreal x hx.1 hx.2).differentiableAt)
    (fun x hx => by
      rw [(hreal x hx.1 hx.2).deriv]
      exact hcauchy x hx.1 hx.2)
    (convex_Icc 0 1) (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have e1 : u' + ((1 : ℝ) : ℂ) • v = u := by simp [hv_def]
  have e0 : u' + ((0 : ℝ) : ℂ) • v = u' := by simp
  simp only [e1, e0, sub_zero, norm_one, mul_one] at hmv
  calc ‖f u - f u'‖ ≤ M / (ρ / (8 * ‖v‖)) := hmv
    _ = 8 * M / ρ * ‖v‖ := by field_simp

/-- Taylor tail of a holomorphic function on the disc of radius `2R` whose `m`-th Taylor coefficients at zero are
bounded by `C / R ^ m`: at a point `x` with `‖x‖ ≤ R / 2`, the remainder after `J` terms is at most
`2 C (‖x‖ / R) ^ J`. -/
private theorem term_taylor_tail (F : ℂ → ℂ) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) (2 * R)))
    (hD : ∀ m : ℕ, ‖iteratedDeriv m F 0‖ ≤ (m.factorial : ℝ) * C / R ^ m)
    (J : ℕ) (x : ℂ) (hx : ‖x‖ ≤ R / 2) :
    ‖F x - ∑ m ∈ Finset.range J, iteratedDeriv m F 0 / (m.factorial : ℂ) * x ^ m‖ ≤
      2 * C * (‖x‖ / R) ^ J := by
  set q : ℝ := ‖x‖ / R with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by
    rw [hqdef, div_le_iff₀ hR]
    linarith
  have hxb : x ∈ Metric.ball (0 : ℂ) (2 * R) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hS := Complex.hasSum_taylorSeries_on_ball hF hxb
  have hS' : HasSum (fun m : ℕ => iteratedDeriv m F 0 / (m.factorial : ℂ) * x ^ m) (F x) := by
    convert hS using 1
    funext m
    simp only [sub_zero, smul_eq_mul]
    ring
  have hT := (hasSum_nat_add_iff' J).mpr hS'
  have hgeo : HasSum (fun n : ℕ => C * q ^ J * q ^ n) (C * q ^ J * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left (C * q ^ J)
  have hbnd : ∀ n : ℕ, ‖iteratedDeriv (n + J) F 0 / ((n + J).factorial : ℂ) * x ^ (n + J)‖ ≤
      C * q ^ J * q ^ n := by
    intro n
    have hD' := hD (n + J)
    have hpos : (0 : ℝ) < ((n + J).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hfac : ‖((n + J).factorial : ℂ)‖ = ((n + J).factorial : ℝ) := by
      rw [Complex.norm_natCast]
    have hstep : ‖iteratedDeriv (n + J) F 0 / ((n + J).factorial : ℂ) * x ^ (n + J)‖ ≤
        ((n + J).factorial : ℝ) * C / R ^ (n + J) / ((n + J).factorial : ℝ) * ‖x‖ ^ (n + J) := by
      rw [norm_mul, norm_div, norm_pow, hfac]
      gcongr
    have heq : ((n + J).factorial : ℝ) * C / R ^ (n + J) / ((n + J).factorial : ℝ) * ‖x‖ ^ (n + J) =
        C * q ^ J * q ^ n := by
      rw [show C * q ^ J * q ^ n = C * q ^ (n + J) by ring, hqdef, div_pow]
      field_simp
    exact hstep.trans heq.le
  have hbound := hT.norm_le_of_bounded hgeo hbnd
  calc _ ≤ C * q ^ J * (1 - q)⁻¹ := hbound
    _ ≤ 2 * C * q ^ J := by
      have hinv : (1 - q)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      have hqJ : 0 ≤ C * q ^ J := mul_nonneg hC (pow_nonneg hq0 _)
      nlinarith

/-- Two functions holomorphic on a disc, whose difference is at most `K ‖s‖^(n+1)` near zero, have equal `n`-th
derivatives at zero. Cauchy's estimate on the circle of radius `R` gives `n! K R` for the `n`-th derivative of the
difference, and `R` tends to zero. -/
private theorem term_iteratedDeriv_eq_of_bound (F G : ℂ → ℂ) {δ K : ℝ} (hδ : 0 < δ)
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) δ)) (hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) δ))
    (n : ℕ) (hK : 0 ≤ K) (hb : ∀ s : ℂ, ‖s‖ < δ → ‖F s - G s‖ ≤ K * ‖s‖ ^ (n + 1)) :
    iteratedDeriv n F 0 = iteratedDeriv n G 0 := by
  have hFa : AnalyticOnNhd ℂ F (Metric.ball 0 δ) := hF.analyticOnNhd Metric.isOpen_ball
  have hGa : AnalyticOnNhd ℂ G (Metric.ball 0 δ) := hG.analyticOnNhd Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ := Metric.mem_ball_self hδ
  have hsub : iteratedDeriv n (fun s => F s - G s) 0 = iteratedDeriv n F 0 - iteratedDeriv n G 0 :=
    iteratedDeriv_sub (hFa 0 h0).contDiffAt (hGa 0 h0).contDiffAt
  have hD : DifferentiableOn ℂ (fun s => F s - G s) (Metric.ball (0 : ℂ) δ) := hF.sub hG
  have hkey : ∀ R : ℝ, 0 < R → R < δ → ‖iteratedDeriv n (fun s => F s - G s) 0‖ ≤
      (n.factorial : ℝ) * K * R := by
    intro R hR hRδ
    have hsub' : closure (Metric.ball (0 : ℂ) R) ⊆ Metric.ball (0 : ℂ) δ :=
      (Metric.closure_ball_subset_closedBall).trans (Metric.closedBall_subset_ball hRδ)
    have hdc : DiffContOnCl ℂ (fun s => F s - G s) (Metric.ball (0 : ℂ) R) :=
      (hD.mono hsub').diffContOnCl
    have hC : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖F z - G z‖ ≤ K * R ^ (n + 1) := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      rw [← hz]
      exact hb z (by rw [hz]; exact hRδ)
    have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdc hC
    refine hcau.trans ?_
    have hRn : (0 : ℝ) < R ^ n := pow_pos hR n
    rw [div_le_iff₀ hRn]
    have hpow : K * R ^ (n + 1) = K * R * R ^ n := by ring
    rw [hpow]
    have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hfac hK, mul_nonneg (mul_nonneg hfac hK) (le_of_lt hR), hRn]
  have hzero : iteratedDeriv n (fun s => F s - G s) 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖iteratedDeriv n (fun s => F s - G s) 0‖ := norm_pos_iff.mpr hne
    set A : ℝ := (n.factorial : ℝ) * K with hA
    have hA0 : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) hK
    set ε : ℝ := ‖iteratedDeriv n (fun s => F s - G s) 0‖ / (A + 1) with hε
    have hε0 : 0 < ε := by positivity
    set R : ℝ := min (δ / 2) ε with hR
    have hR0 : 0 < R := lt_min (by linarith) hε0
    have hRδ : R < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hRε : R ≤ ε := min_le_right _ _
    have h1 := hkey R hR0 hRδ
    have h2 : A * R ≤ A * ε := mul_le_mul_of_nonneg_left hRε hA0
    have h3 : A * ε < ‖iteratedDeriv n (fun s => F s - G s) 0‖ := by
      rw [hε, mul_div_assoc']
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have h4 : (n.factorial : ℝ) * K * R = A * R := by rw [hA]
    linarith
  rw [hsub] at hzero
  exact sub_eq_zero.mp hzero

/-- The radius constant `min ρ 1 / (16 g²)` of the truncation estimates. -/
private def termC0 (ρ g : ℝ) : ℝ := min ρ 1 / (16 * g ^ 2)

private theorem termC0_pos {ρ g : ℝ} (hρ : 0 < ρ) (hg : 1 ≤ g) : 0 < termC0 ρ g := by
  unfold termC0
  exact div_pos (lt_min hρ one_pos) (by nlinarith)

private theorem termC0_le {ρ g : ℝ} (hρ : 0 < ρ) (hg : 1 ≤ g) : termC0 ρ g ≤ 1 / 16 := by
  unfold termC0
  have hg2 : 1 ≤ g ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith [min_le_right ρ 1]

/-- Inside the disc of radius `2 c0 / N` the two truncation estimates hold. -/
private theorem termC0_small {ρ g : ℝ} (hρ : 0 < ρ) (hg : 1 ≤ g) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : ‖s‖ < 2 * termC0 ρ g / N) :
    ‖s‖ * (g * N) ≤ 1 / 2 ∧ 2 * g ^ 2 * N * ‖s‖ ≤ ρ / 4 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hc0 := termC0_pos hρ hg
  have hc1 := termC0_le hρ hg
  have hNs : ‖s‖ * N < 2 * termC0 ρ g := by
    rw [lt_div_iff₀ hNpos] at hs
    linarith
  have hcm : 16 * g ^ 2 * termC0 ρ g = min ρ 1 := by
    unfold termC0
    field_simp
  have hmin1 : min ρ 1 ≤ 1 := min_le_right _ _
  have hminρ : min ρ 1 ≤ ρ := min_le_left _ _
  have hg0 : 0 ≤ g := by linarith
  have hgg : g ≤ g ^ 2 := by nlinarith
  have hgc : g * termC0 ρ g ≤ 1 / 16 := by
    have h1 : g * termC0 ρ g ≤ g ^ 2 * termC0 ρ g :=
      mul_le_mul_of_nonneg_right hgg hc0.le
    nlinarith
  constructor
  · have h2 : g * (‖s‖ * N) ≤ g * (2 * termC0 ρ g) := mul_le_mul_of_nonneg_left hNs.le hg0
    have e : ‖s‖ * (g * N) = g * (‖s‖ * N) := by ring
    rw [e]
    nlinarith
  · have h2 : 2 * g ^ 2 * (‖s‖ * N) ≤ 2 * g ^ 2 * (2 * termC0 ρ g) :=
      mul_le_mul_of_nonneg_left hNs.le (by positivity)
    have e : 2 * g ^ 2 * N * ‖s‖ = 2 * g ^ 2 * (‖s‖ * N) := by ring
    rw [e]
    nlinarith

/-- The inner truncation of order `N` at the small parameter `s`, with the inner argument `z` and the bounded
argument `w` fixed. -/
private def truncVec (T : SlowChargeTerm d r θ₀ α₀ room upper) (N : ℕ) (z : ℂ) (w : ComplexSpace a)
    (s : ℂ) : ComplexSpace T.slots :=
  fun i => ∑ l ∈ Finset.range N, (T.inner i).innerFormal l z w * s ^ l

/-- The truncated outer composition of order `N` at the small arguments `ζ` and the bounded argument `w`. -/
private def truncFun (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ N : ℕ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s) * s ^ k

/-- The canonical formal series of a term is the `jq`-th Taylor coefficient of its truncated composition of order
`jq + 1`. -/
private theorem formalSeries_eq_truncFun (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ jq : ℕ)
    (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    T.formalSeries jQ jq (ζ, w) =
      iteratedDeriv jq (truncFun T jQ (jq + 1) ζ w) 0 / (jq.factorial : ℂ) := rfl

private theorem truncVec_zero (T : SlowChargeTerm d r θ₀ α₀ room upper) {N : ℕ} (hN : 1 ≤ N)
    (z : ℂ) (w : ComplexSpace a) :
    truncVec T N z w 0 = fun i => (T.inner i).innerFormal 0 z w := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  funext i
  simp [truncVec, Finset.sum_range_succ']

private theorem inner_formal_norm_le (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r) (g : ℝ)
    (hg : 1 ≤ g) (hgI : ∀ i, (T.inner i).gevrey ≤ g) {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 2 * r)
    {w : ComplexSpace a} (hw : w ∈ room) (i : Fin T.slots) (l : ℕ) :
    ‖(T.inner i).innerFormal l (ζ 0) w‖ ≤ g ^ (l + 1) * (l.factorial : ℝ) := by
  have hz : ‖ζ 0‖ < (T.inner i).formalRadius := by
    have h1 : ‖ζ 0‖ ≤ ‖ζ‖ := norm_le_pi_norm ζ 0
    have h2 := (T.inner i).formalRadius_gt
    linarith
  have hb := (T.inner i).innerFormal_bound l (ζ 0) w hz hw
  have hgv : (T.inner i).gevrey ^ (l + 1) ≤ g ^ (l + 1) :=
    pow_le_pow_left₀ (by linarith [(T.inner i).one_le_gevrey]) (hgI i) (l + 1)
  exact hb.trans (mul_le_mul_of_nonneg_right hgv (Nat.cast_nonneg _))

private theorem truncVec_sub_le (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r) (g : ℝ)
    (hg : 1 ≤ g) (hgI : ∀ i, (T.inner i).gevrey ≤ g) {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 2 * r)
    {w : ComplexSpace a} (hw : w ∈ room) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : ‖s‖ * (g * N) ≤ 1 / 2) (i : Fin T.slots) :
    ‖truncVec T N (ζ 0) w s i - truncVec T N (ζ 0) w 0 i‖ ≤ 2 * g ^ 2 * N * ‖s‖ := by
  have hb : ∀ l : ℕ, ‖(T.inner i).innerFormal l (ζ 0) w‖ ≤ g ^ (l + 1) * (l.factorial : ℝ) :=
    fun l => inner_formal_norm_le T hr g hg hgI hζ hw i l
  have key := term_partial_sub_le (fun l => (T.inner i).innerFormal l (ζ 0) w) g hg hb N hN s hs
  rw [truncVec_zero T hN (ζ 0) w]
  exact key

/-- The truncated inner vector stays in the ball of radius `3ρ/4` about the center of the outer series. -/
private theorem truncVec_mem (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r) (g : ℝ)
    (hg : 1 ≤ g) (hgI : ∀ i, (T.inner i).gevrey ≤ g) {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 2 * r)
    {w : ComplexSpace a} (hw : w ∈ room) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : ‖s‖ * (g * N) ≤ 1 / 2) (hs2 : 2 * g ^ 2 * N * ‖s‖ ≤ T.outer.radius / 4) :
    truncVec T N (ζ 0) w s ∈ Metric.closedBall T.outer.center (3 * T.outer.radius / 4) := by
  have hρ := T.outer.radius_pos
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hz : ‖ζ 0‖ < T.outer.formalRadius := by
    have h1 : ‖ζ 0‖ ≤ ‖ζ‖ := norm_le_pi_norm ζ 0
    have h2 := T.outer.formalRadius_gt
    linarith
  have h1 := truncVec_sub_le T hr g hg hgI hζ hw hN hs i
  have h2 : ‖truncVec T N (ζ 0) w 0 i - T.outer.center i‖ ≤ T.outer.radius / 2 := by
    simp only [truncVec_zero T hN (ζ 0) w]
    exact T.formal_mem i (ζ 0) w hz hw
  rw [Pi.sub_apply]
  calc ‖truncVec T N (ζ 0) w s i - T.outer.center i‖
      = ‖(truncVec T N (ζ 0) w s i - truncVec T N (ζ 0) w 0 i) +
          (truncVec T N (ζ 0) w 0 i - T.outer.center i)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖truncVec T N (ζ 0) w s i - truncVec T N (ζ 0) w 0 i‖ +
          ‖truncVec T N (ζ 0) w 0 i - T.outer.center i‖ := norm_add_le _ _
    _ ≤ T.outer.radius / 4 + T.outer.radius / 2 := by
        apply add_le_add (h1.trans hs2) h2
    _ = 3 * T.outer.radius / 4 := by ring

/-- Bound of the truncated composition: `‖F_N(s)‖ ≤ 2 g^{jQ+1} jQ!` inside the disc of radius `2 c0 / N`. -/
private theorem truncFun_norm_le (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r) (jQ : ℕ)
    (g : ℝ) (hg : 1 ≤ g) (hgO : T.outer.gevrey ≤ g) (hgI : ∀ i, (T.inner i).gevrey ≤ g)
    {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 2 * r) {w : ComplexSpace a} (hw : w ∈ room) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : ‖s‖ * (g * N) ≤ 1 / 2) (hs2 : 2 * g ^ 2 * N * ‖s‖ ≤ T.outer.radius / 4) :
    ‖truncFun T jQ N ζ w s‖ ≤ 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) := by
  have hρ := T.outer.radius_pos
  have hgev0 : 0 ≤ T.outer.gevrey := by linarith [T.outer.one_le_gevrey]
  have hζF : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius := by
    rw [mem_ball_zero_iff]
    have := T.outer.formalRadius_gt
    linarith
  have hterm : ∀ k ∈ Finset.range N,
      ‖T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s) * s ^ k‖ ≤
        (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (g * N * ‖s‖) ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [norm_mul, norm_pow]
    have hu : truncVec T N (ζ 0) w s ∈ Metric.ball T.outer.center T.outer.radius := by
      have hm := truncVec_mem T hr g hg hgI hζ hw hN hs hs2
      rw [Metric.mem_closedBall] at hm
      rw [Metric.mem_ball]
      linarith [hm]
    have hO := (T.outer.outerFormal_bound jQ k ζ w _ hζF hw hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hgev0 hgO _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    have hf : (k.factorial : ℝ) ≤ (N : ℝ) ^ k := term_factorial_le k N hk.le
    calc ‖T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s)‖ * ‖s‖ ^ k
        ≤ (g ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ)) * ‖s‖ ^ k :=
          mul_le_mul_of_nonneg_right hO (pow_nonneg (norm_nonneg _) _)
      _ = (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (g ^ k * (k.factorial : ℝ) * ‖s‖ ^ k) := by
          ring
      _ ≤ (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (g ^ k * (N : ℝ) ^ k * ‖s‖ ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (g * N * ‖s‖) ^ k := by ring
  have hsum := Finset.sum_le_sum hterm
  have hgeo := term_geom_le (g * N * ‖s‖) (by positivity) (by
    have : g * N * ‖s‖ = ‖s‖ * (g * N) := by ring
    linarith) N
  unfold truncFun
  calc ‖∑ k ∈ Finset.range N, T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s) * s ^ k‖
      ≤ ∑ k ∈ Finset.range N, ‖T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s) * s ^ k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (g * N * ‖s‖) ^ k := hsum
    _ = (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * ∑ k ∈ Finset.range N, (g * N * ‖s‖) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) := by ring

/-- The truncated composition is holomorphic on the disc where the truncation estimates hold. -/
private theorem truncFun_differentiableOn (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r) (jQ : ℕ)
    (g : ℝ) (hg : 1 ≤ g) (hgI : ∀ i, (T.inner i).gevrey ≤ g) {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 2 * r)
    {w : ComplexSpace a} (hw : w ∈ room) {N : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    (hδ : ∀ s : ℂ, ‖s‖ < δ → ‖s‖ * (g * N) ≤ 1 / 2 ∧ 2 * g ^ 2 * N * ‖s‖ ≤ T.outer.radius / 4) :
    DifferentiableOn ℂ (truncFun T jQ N ζ w) (Metric.ball 0 δ) := by
  have hρ := T.outer.radius_pos
  have hζF : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius := by
    rw [mem_ball_zero_iff]
    have := T.outer.formalRadius_gt
    linarith
  intro s hs
  have hs' := hδ s (mem_ball_zero_iff.mp hs)
  have hmem := truncVec_mem T hr g hg hgI hζ hw hN hs'.1 hs'.2
  have hu : truncVec T N (ζ 0) w s ∈ Metric.ball T.outer.center T.outer.radius := by
    rw [Metric.mem_closedBall] at hmem
    rw [Metric.mem_ball]
    linarith [hmem]
  have hV : AnalyticAt ℂ (fun s : ℂ => truncVec T N (ζ 0) w s) s := by
    refine analyticAt_pi_iff.2 (fun i => ?_)
    refine Finset.analyticAt_fun_sum _ fun l _ => ?_
    exact analyticAt_const.mul (analyticAt_id.pow l)
  have hO : ∀ k : ℕ, AnalyticAt ℂ (fun s : ℂ => T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s)) s := by
    intro k
    have hA := T.outer.outerFormal_analytic jQ k (ζ, w, truncVec T N (ζ 0) w s)
      (Set.mk_mem_prod hζF (Set.mk_mem_prod hw hu))
    exact hA.comp (f := fun s : ℂ => (ζ, w, truncVec T N (ζ 0) w s))
      (analyticAt_const.prod (analyticAt_const.prod hV))
  have hAn : AnalyticAt ℂ (truncFun T jQ N ζ w) s := by
    unfold truncFun
    exact Finset.analyticAt_fun_sum _ fun k _ => (hO k).mul (analyticAt_id.pow k)
  exact hAn.differentiableAt.differentiableWithinAt

/-- Cauchy coefficient bound of the truncated composition on the disc of radius `2R`. -/
private theorem truncFun_iteratedDeriv_le (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r) (jQ : ℕ)
    (g : ℝ) (hg : 1 ≤ g) (hgO : T.outer.gevrey ≤ g) (hgI : ∀ i, (T.inner i).gevrey ≤ g)
    {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 2 * r) {w : ComplexSpace a} (hw : w ∈ room) {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R)
    (hδ : ∀ s : ℂ, ‖s‖ < 2 * R → ‖s‖ * (g * N) ≤ 1 / 2 ∧ 2 * g ^ 2 * N * ‖s‖ ≤ T.outer.radius / 4)
    (m : ℕ) :
    ‖iteratedDeriv m (truncFun T jQ N ζ w) 0‖ ≤
      (m.factorial : ℝ) * (2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ))) / R ^ m := by
  have hF := truncFun_differentiableOn T hr jQ g hg hgI hζ hw hN (δ := 2 * R) hδ
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR
  · apply DifferentiableOn.diffContOnCl
    refine hF.mono ?_
    refine (Metric.closure_ball_subset_closedBall).trans (Metric.closedBall_subset_ball ?_)
    linarith
  · intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hz2 : ‖z‖ < 2 * R := by rw [hz]; linarith
    exact truncFun_norm_le T hr jQ g hg hgO hgI hζ hw hN (hδ z hz2).1 (hδ z hz2).2

/-- The formal outer series is Lipschitz in its inner argument on the ball of radius `3ρ/4`. -/
private theorem outerFormal_lipschitz (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ k : ℕ) (g : ℝ)
    (hg : 1 ≤ g) (hgO : T.outer.gevrey ≤ g) {ζ : Fin 5 → ℂ}
    (hζF : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius) {w : ComplexSpace a} (hw : w ∈ room)
    {u v : ComplexSpace T.slots} (hu : u ∈ Metric.closedBall T.outer.center (3 * T.outer.radius / 4))
    (hv : v ∈ Metric.closedBall T.outer.center (3 * T.outer.radius / 4)) :
    ‖T.outer.outerFormal jQ k ζ w u - T.outer.outerFormal jQ k ζ w v‖ ≤
      8 * ((g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (g ^ k * (k.factorial : ℝ))) / T.outer.radius *
        ‖u - v‖ := by
  have hρ := T.outer.radius_pos
  have hgev0 : 0 ≤ T.outer.gevrey := by linarith [T.outer.one_le_gevrey]
  have hdiff : DifferentiableOn ℂ (fun x : ComplexSpace T.slots => T.outer.outerFormal jQ k ζ w x)
      (Metric.ball T.outer.center T.outer.radius) := by
    intro x hx
    have hA := T.outer.outerFormal_analytic jQ k (ζ, w, x) (Set.mk_mem_prod hζF (Set.mk_mem_prod hw hx))
    exact (hA.comp (f := fun x : ComplexSpace T.slots => (ζ, w, x))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt.differentiableWithinAt
  have hbd : ∀ x ∈ Metric.ball T.outer.center T.outer.radius,
      ‖T.outer.outerFormal jQ k ζ w x‖ ≤
        (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (g ^ k * (k.factorial : ℝ)) := by
    intro x hx
    have h1 := T.outer.outerFormal_bound jQ k ζ w x hζF hw hx
    have h2 : T.outer.gevrey ^ (jQ + k + 1) ≤ g ^ (jQ + k + 1) :=
      pow_le_pow_left₀ hgev0 hgO _
    have h3 : T.outer.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) ≤
        g ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have h4 : g ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) =
        (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (g ^ k * (k.factorial : ℝ)) := by ring
    linarith
  exact term_lipschitz (fun x : ComplexSpace T.slots => T.outer.outerFormal jQ k ζ w x)
    T.outer.center hρ hdiff hbd hu hv

/-- The difference of two inner truncations of orders `N ≥ n+1` is at most `A ‖s‖^(n+1)`, with
`A = ∑_{l<N} g^(l+1) l!`, for `‖s‖ ≤ 1`. -/
private theorem truncVec_diff_le (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r) (g : ℝ)
    (hg : 1 ≤ g) (hgI : ∀ i, (T.inner i).gevrey ≤ g) {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 2 * r)
    {w : ComplexSpace a} (hw : w ∈ room) {N n : ℕ} (hn : n + 1 ≤ N) {s : ℂ} (hs : ‖s‖ ≤ 1)
    (i : Fin T.slots) :
    ‖truncVec T N (ζ 0) w s i - truncVec T (n + 1) (ζ 0) w s i‖ ≤
      (∑ l ∈ Finset.range N, g ^ (l + 1) * (l.factorial : ℝ)) * ‖s‖ ^ (n + 1) := by
  simp only [truncVec]
  rw [← Finset.sum_range_add_sum_Ico _ hn, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l ∈ Finset.Ico (n + 1) N, ‖(T.inner i).innerFormal l (ζ 0) w * s ^ l‖
      ≤ ∑ l ∈ Finset.Ico (n + 1) N, g ^ (l + 1) * (l.factorial : ℝ) * ‖s‖ ^ (n + 1) := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [Finset.mem_Ico] at hl
        rw [norm_mul, norm_pow]
        have hb := inner_formal_norm_le T hr g hg hgI hζ hw i l
        have hp : ‖s‖ ^ l ≤ ‖s‖ ^ (n + 1) := pow_le_pow_of_le_one (norm_nonneg _) hs hl.1
        exact mul_le_mul hb hp (pow_nonneg (norm_nonneg _) _)
          (by positivity)
    _ ≤ ∑ l ∈ Finset.range N, g ^ (l + 1) * (l.factorial : ℝ) * ‖s‖ ^ (n + 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => by positivity)
        intro l hl
        rw [Finset.mem_Ico] at hl
        rw [Finset.mem_range]
        omega
    _ = (∑ l ∈ Finset.range N, g ^ (l + 1) * (l.factorial : ℝ)) * ‖s‖ ^ (n + 1) := by
        rw [Finset.sum_mul]

/-- The difference of the truncated compositions of orders `N ≥ n+1` is at most `K' ‖s‖^(n+1)` on the disc where
both truncations are controlled. -/
private theorem truncFun_diff_le (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r) (jQ : ℕ)
    (g : ℝ) (hg : 1 ≤ g) (hgO : T.outer.gevrey ≤ g) (hgI : ∀ i, (T.inner i).gevrey ≤ g)
    {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 2 * r) {w : ComplexSpace a} (hw : w ∈ room) {N n : ℕ}
    (hn : n + 1 ≤ N) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ s : ℂ, ‖s‖ < 2 * termC0 T.outer.radius g / N →
      ‖truncFun T jQ N ζ w s - truncFun T jQ (n + 1) ζ w s‖ ≤ K' * ‖s‖ ^ (n + 1) := by
  have hN : 1 ≤ N := by omega
  have hρ := T.outer.radius_pos
  have hc0 := termC0_pos hρ hg
  have hc1 := termC0_le hρ hg
  set A : ℝ := ∑ l ∈ Finset.range N, g ^ (l + 1) * (l.factorial : ℝ) with hA
  set M : ℕ → ℝ := fun k => (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (g ^ k * (k.factorial : ℝ)) with hM
  have hg0 : 0 ≤ g := by linarith
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun l _ => mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _)
  have hM0 : ∀ k, 0 ≤ M k := fun k => by simp only [hM]; positivity
  refine ⟨∑ k ∈ Finset.range (n + 1), 8 * M k / T.outer.radius * A + ∑ k ∈ Finset.range N, M k, ?_, ?_⟩
  · have h1 : 0 ≤ ∑ k ∈ Finset.range (n + 1), 8 * M k / T.outer.radius * A :=
      Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (hM0 k)) hρ.le) hA0
    have h2 : 0 ≤ ∑ k ∈ Finset.range N, M k := Finset.sum_nonneg fun k _ => hM0 k
    linarith
  intro s hs
  have hsN1 : ‖s‖ < 1 := by
    have h1 : 2 * termC0 T.outer.radius g / N ≤ 2 * termC0 T.outer.radius g :=
      div_le_self (by positivity) (by exact_mod_cast hN)
    linarith [termC0_le hρ hg]
  have hs1 : ‖s‖ ≤ 1 := hsN1.le
  have hsN := termC0_small hρ hg hN hs
  have hsn1 : ‖s‖ < 2 * termC0 T.outer.radius g / ((n + 1 : ℕ) : ℝ) := by
    refine lt_of_lt_of_le hs (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    exact_mod_cast hn
  have hsn := termC0_small hρ hg (by omega : 1 ≤ n + 1) hsn1
  have hVN := truncVec_mem T hr g hg hgI hζ hw hN hsN.1 hsN.2
  have hVn := truncVec_mem T hr g hg hgI hζ hw (by omega : 1 ≤ n + 1) hsn.1 hsn.2
  have hζF : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius := by
    rw [mem_ball_zero_iff]
    have := T.outer.formalRadius_gt
    linarith
  -- the decomposition of the difference
  have hdec : truncFun T jQ N ζ w s - truncFun T jQ (n + 1) ζ w s =
      ∑ k ∈ Finset.range (n + 1), (T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s) -
          T.outer.outerFormal jQ k ζ w (truncVec T (n + 1) (ζ 0) w s)) * s ^ k +
        ∑ k ∈ Finset.Ico (n + 1) N, T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s) * s ^ k := by
    unfold truncFun
    rw [← Finset.sum_range_add_sum_Ico _ hn]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  -- first part: Lipschitz in the inner argument
  have hpart1 : ‖∑ k ∈ Finset.range (n + 1), (T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s) -
          T.outer.outerFormal jQ k ζ w (truncVec T (n + 1) (ζ 0) w s)) * s ^ k‖ ≤
      ∑ k ∈ Finset.range (n + 1), 8 * M k / T.outer.radius * A * ‖s‖ ^ (n + 1) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow]
    have hdiffV : ‖truncVec T N (ζ 0) w s - truncVec T (n + 1) (ζ 0) w s‖ ≤ A * ‖s‖ ^ (n + 1) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      simp only [Pi.sub_apply]
      exact truncVec_diff_le T hr g hg hgI hζ hw hn hs1 i
    have hL := outerFormal_lipschitz T jQ k g hg hgO hζF hw hVN hVn
    have hLs : ‖T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s) -
        T.outer.outerFormal jQ k ζ w (truncVec T (n + 1) (ζ 0) w s)‖ ≤
        8 * M k / T.outer.radius * (A * ‖s‖ ^ (n + 1)) := by
      calc _ ≤ 8 * M k / T.outer.radius * ‖truncVec T N (ζ 0) w s - truncVec T (n + 1) (ζ 0) w s‖ := hL
        _ ≤ 8 * M k / T.outer.radius * (A * ‖s‖ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hdiffV (div_nonneg (mul_nonneg (by norm_num) (hM0 k)) hρ.le)
    have hpk : ‖s‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hs1
    have hLnn : 0 ≤ ‖T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s) -
        T.outer.outerFormal jQ k ζ w (truncVec T (n + 1) (ζ 0) w s)‖ := norm_nonneg _
    calc _ ≤ 8 * M k / T.outer.radius * (A * ‖s‖ ^ (n + 1)) * ‖s‖ ^ k :=
          mul_le_mul_of_nonneg_right hLs (pow_nonneg (norm_nonneg _) _)
      _ ≤ 8 * M k / T.outer.radius * (A * ‖s‖ ^ (n + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hpk (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (hM0 k)) hρ.le)
            (mul_nonneg hA0 (pow_nonneg (norm_nonneg _) _)))
      _ = 8 * M k / T.outer.radius * A * ‖s‖ ^ (n + 1) := by ring
  -- second part: the terms of order at least `n + 1`
  have hpart2 : ‖∑ k ∈ Finset.Ico (n + 1) N, T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s) *
      s ^ k‖ ≤ (∑ k ∈ Finset.range N, M k) * ‖s‖ ^ (n + 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.Ico (n + 1) N, ‖T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s) *
          s ^ k‖
        ≤ ∑ k ∈ Finset.Ico (n + 1) N, M k * ‖s‖ ^ (n + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          rw [norm_mul, norm_pow]
          have hu : truncVec T N (ζ 0) w s ∈ Metric.ball T.outer.center T.outer.radius := by
            rw [Metric.mem_closedBall] at hVN
            rw [Metric.mem_ball]
            linarith [hVN]
          have hO := T.outer.outerFormal_bound jQ k ζ w _ hζF hw hu
          have hgev0 : 0 ≤ T.outer.gevrey := by linarith [T.outer.one_le_gevrey]
          have hO2 : ‖T.outer.outerFormal jQ k ζ w (truncVec T N (ζ 0) w s)‖ ≤ M k := by
            refine hO.trans ?_
            have h2 : T.outer.gevrey ^ (jQ + k + 1) ≤ g ^ (jQ + k + 1) :=
              pow_le_pow_left₀ hgev0 hgO _
            have h4 : g ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) = M k := by
              rw [hM]; ring
            calc T.outer.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ)
                ≤ g ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
                    (Nat.cast_nonneg _)
              _ = M k := h4
          have hpk : ‖s‖ ^ k ≤ ‖s‖ ^ (n + 1) := pow_le_pow_of_le_one (norm_nonneg _) hs1 hk.1
          exact mul_le_mul hO2 hpk (pow_nonneg (norm_nonneg _) _) (hM0 k)
      _ = (∑ k ∈ Finset.Ico (n + 1) N, M k) * ‖s‖ ^ (n + 1) := by rw [Finset.sum_mul]
      _ ≤ (∑ k ∈ Finset.range N, M k) * ‖s‖ ^ (n + 1) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
            (fun k _ _ => hM0 k)
  calc _ ≤ (∑ k ∈ Finset.range (n + 1), 8 * M k / T.outer.radius * A * ‖s‖ ^ (n + 1)) +
        (∑ k ∈ Finset.range N, M k) * ‖s‖ ^ (n + 1) := add_le_add hpart1 hpart2
    _ = (∑ k ∈ Finset.range (n + 1), 8 * M k / T.outer.radius * A +
          ∑ k ∈ Finset.range N, M k) * ‖s‖ ^ (n + 1) := by
        simp only [add_mul, Finset.sum_mul]

/-- The `J`-th truncation of the composition has the same Taylor coefficients of order `m < J` as the truncation of
order `m + 1`. -/
private theorem truncFun_iteratedDeriv_eq (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r) (jQ : ℕ)
    (g : ℝ) (hg : 1 ≤ g) (hgO : T.outer.gevrey ≤ g) (hgI : ∀ i, (T.inner i).gevrey ≤ g)
    {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 2 * r) {w : ComplexSpace a} (hw : w ∈ room) {N n : ℕ}
    (hn : n + 1 ≤ N) :
    iteratedDeriv n (truncFun T jQ N ζ w) 0 = iteratedDeriv n (truncFun T jQ (n + 1) ζ w) 0 := by
  have hN : 1 ≤ N := by omega
  have hρ := T.outer.radius_pos
  have hc0 := termC0_pos hρ hg
  obtain ⟨K', hK', hb⟩ := truncFun_diff_le T hr jQ g hg hgO hgI hζ hw hn
  have hδ : 0 < 2 * termC0 T.outer.radius g / N :=
    div_pos (by linarith) (by exact_mod_cast hN)
  have hF := truncFun_differentiableOn T hr jQ g hg hgI hζ hw hN
    (δ := 2 * termC0 T.outer.radius g / N) (fun s hs => termC0_small hρ hg hN hs)
  have hsn : ∀ s : ℂ, ‖s‖ < 2 * termC0 T.outer.radius g / N →
      ‖s‖ < 2 * termC0 T.outer.radius g / ((n + 1 : ℕ) : ℝ) := fun s hs =>
    lt_of_lt_of_le hs (div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast hn))
  have hG := truncFun_differentiableOn T hr jQ g hg hgI hζ hw (show 1 ≤ n + 1 by omega)
    (δ := 2 * termC0 T.outer.radius g / N) (fun s hs => termC0_small hρ hg (by omega) (hsn s hs))
  exact term_iteratedDeriv_eq_of_bound _ _ hδ hF hG n hK' (fun s hs => hb s hs)

/-- `(1/2)^J ≤ exp(-J/2)`. -/
private theorem term_half_pow_le (J : ℕ) : (1 / 2 : ℝ) ^ J ≤ Real.exp (-((J : ℝ) / 2)) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (-((J : ℝ) / 2)) = (Real.exp (-(1 / 2))) ^ J := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h2]
  exact pow_le_pow_left₀ (by norm_num) h1 J

/-- A common positive lower bound for finitely many positive numbers. -/
private theorem exists_lower_bound {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    ∃ p0 : ℝ, 0 < p0 ∧ ∀ i, p0 ≤ p i := by
  set S : ℝ := ∑ i, 1 / p i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (hp i)).le
  refine ⟨1 / (1 + S), by positivity, fun i => ?_⟩
  have h1 : 1 / p i ≤ S :=
    Finset.single_le_sum (f := fun j => 1 / p j) (fun j _ => (one_div_pos.mpr (hp j)).le)
      (Finset.mem_univ i)
  have h2 : p i * (1 / p i) = 1 := by field_simp [(hp i).ne']
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (hp i).le, h2, hp i]

/-- The Taylor sums of the truncated composition of order `J` are the formal series of one term. -/
private theorem term_sum_taylor_eq (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r) (jQ : ℕ)
    (g : ℝ) (hg : 1 ≤ g) (hgO : T.outer.gevrey ≤ g) (hgI : ∀ i, (T.inner i).gevrey ≤ g)
    {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 2 * r) {w : ComplexSpace a} (hw : w ∈ room) (J : ℕ) (x : ℂ) :
    ∑ m ∈ Finset.range J, iteratedDeriv m (truncFun T jQ J ζ w) 0 / (m.factorial : ℂ) * x ^ m =
      ∑ jq ∈ Finset.range J, T.formalSeries jQ jq (ζ, w) * x ^ jq := by
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [formalSeries_eq_truncFun T jQ m ζ w,
    truncFun_iteratedDeriv_eq T hr jQ g hg hgO hgI hζ hw (by omega : m + 1 ≤ J)]

/-- The Taylor remainder of the truncated composition of order `J` at `x` with `‖x‖ J ≤ c0 / 2`. -/
private theorem term_truncation_error (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r) (jQ : ℕ)
    (g : ℝ) (hg : 1 ≤ g) (hgO : T.outer.gevrey ≤ g) (hgI : ∀ i, (T.inner i).gevrey ≤ g)
    {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 2 * r) {w : ComplexSpace a} (hw : w ∈ room) {J : ℕ} (hJ : 1 ≤ J)
    (x : ℂ) (hx : ‖x‖ * (2 * (J : ℝ)) ≤ termC0 T.outer.radius g) :
    ‖truncFun T jQ J ζ w x -
        ∑ m ∈ Finset.range J, iteratedDeriv m (truncFun T jQ J ζ w) 0 / (m.factorial : ℂ) * x ^ m‖ ≤
      4 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (1 / 2) ^ J := by
  have hρ := T.outer.radius_pos
  have hc0 := termC0_pos hρ hg
  have hg0 : 0 ≤ g := by linarith
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  set R : ℝ := termC0 T.outer.radius g / J with hRdef
  have hR : 0 < R := div_pos hc0 hJpos
  have h2R : ∀ s : ℂ, ‖s‖ < 2 * R → ‖s‖ * (g * J) ≤ 1 / 2 ∧
      2 * g ^ 2 * J * ‖s‖ ≤ T.outer.radius / 4 := by
    intro s hs
    refine termC0_small hρ hg hJ ?_
    have e : 2 * termC0 T.outer.radius g / J = 2 * R := by rw [hRdef]; ring
    rw [e]
    exact hs
  have hF := truncFun_differentiableOn T hr jQ g hg hgI hζ hw hJ (δ := 2 * R) h2R
  have hD := truncFun_iteratedDeriv_le T hr jQ g hg hgO hgI hζ hw hJ hR h2R
  have hxR : ‖x‖ ≤ R / 2 := by
    rw [hRdef, le_div_iff₀ (show (0 : ℝ) < 2 by norm_num), le_div_iff₀ hJpos]
    linarith [hx]
  have hbound := term_taylor_tail (truncFun T jQ J ζ w) hR
    (by
      have : (0 : ℝ) ≤ 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) := by
        exact mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _))
      exact this)
    hF hD J x hxR
  have hq : ‖x‖ / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR]
    linarith [hxR]
  have hpow : (‖x‖ / R) ^ J ≤ (1 / 2) ^ J :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR.le) hq J
  calc _ ≤ 2 * (2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ))) * (‖x‖ / R) ^ J := hbound
    _ ≤ 2 * (2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ))) * (1 / 2) ^ J :=
        mul_le_mul_of_nonneg_left hpow (by
          exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hg0 _)
            (Nat.cast_nonneg _))))
    _ = 4 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (1 / 2) ^ J := by ring

/-- The formal coefficients of one term grow at most like `((m + 1) / c0) ^ m`. -/
private theorem term_formalSeries_bound (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r) (jQ : ℕ)
    (g : ℝ) (hg : 1 ≤ g) (hgO : T.outer.gevrey ≤ g) (hgI : ∀ i, (T.inner i).gevrey ≤ g)
    {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 2 * r) {w : ComplexSpace a} (hw : w ∈ room) (m : ℕ) :
    ‖T.formalSeries jQ m (ζ, w)‖ ≤
      2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (((m : ℝ) + 1) / termC0 T.outer.radius g) ^ m := by
  have hρ := T.outer.radius_pos
  have hc0 := termC0_pos hρ hg
  have hg0 : 0 ≤ g := by linarith
  have hN : (1 : ℕ) ≤ m + 1 := by omega
  have hNpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set R : ℝ := termC0 T.outer.radius g / ((m + 1 : ℕ) : ℝ) with hRdef
  have hR : 0 < R := div_pos hc0 hNpos
  have h2R : ∀ s : ℂ, ‖s‖ < 2 * R → ‖s‖ * (g * ((m + 1 : ℕ) : ℝ)) ≤ 1 / 2 ∧
      2 * g ^ 2 * ((m + 1 : ℕ) : ℝ) * ‖s‖ ≤ T.outer.radius / 4 := by
    intro s hs
    refine termC0_small hρ hg hN ?_
    have e : 2 * termC0 T.outer.radius g / ((m + 1 : ℕ) : ℝ) = 2 * R := by rw [hRdef]; ring
    rw [e]
    exact hs
  have hD := truncFun_iteratedDeriv_le T hr jQ g hg hgO hgI hζ hw hN hR h2R m
  rw [formalSeries_eq_truncFun, norm_div, Complex.norm_natCast]
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hRm : R ^ m = (termC0 T.outer.radius g) ^ m / ((m : ℝ) + 1) ^ m := by
    rw [hRdef, div_pow]
    push_cast
    ring
  calc ‖iteratedDeriv m (truncFun T jQ (m + 1) ζ w) 0‖ / (m.factorial : ℝ)
      ≤ ((m.factorial : ℝ) * (2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ))) / R ^ m) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right hD hfac.le
    _ = 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) / R ^ m := by
        field_simp
    _ = 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (((m : ℝ) + 1) / termC0 T.outer.radius g) ^ m := by
        rw [div_eq_mul_inv, ← inv_pow]
        congr 2
        rw [hRdef]
        push_cast
        field_simp

set_option maxHeartbeats 1000000 in
/-- Per term: the fringe coefficient is its optimal `q⁻¹` expansion with the formal series, up to
`e^{-decay ‖q‖}`. Large `‖q‖`: the inner kernels are close to their truncations, so the outer expansion and the Taylor
remainder of the truncated composition apply. Bounded `‖q‖`: every term is bounded directly. -/
private theorem term_fringe_innerFormal (T : SlowChargeTerm d r θ₀ α₀ room upper) (hr : 0 < r)
    (hθ₀ : 1 ≤ θ₀) :
    ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
        w ∈ room → ‖ζ 0‖ ^ d * R < 128 * ‖q‖ →
          ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖T.fringeCoeff jQ R q ζ w -
              ∑ jq ∈ Finset.range J, T.formalSeries jQ jq (ζ, w) * q⁻¹ ^ jq‖ ≤
            constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by
  have hρ : 0 < T.outer.radius := T.outer.radius_pos
  have hgevI : ∀ i, 1 ≤ (T.inner i).gevrey := fun i => (T.inner i).one_le_gevrey
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = 1 + T.outer.gevrey + ∑ i, (T.inner i).gevrey := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ i, (T.inner i).gevrey :=
    Finset.sum_nonneg fun i _ => by linarith [hgevI i]
  have hgO : T.outer.gevrey ≤ g := by rw [hgdef]; linarith
  have hgI : ∀ i, (T.inner i).gevrey ≤ g := fun i => by
    have h1 : (T.inner i).gevrey ≤ ∑ j, (T.inner j).gevrey :=
      Finset.single_le_sum (f := fun j => (T.inner j).gevrey)
        (fun j _ => by linarith [hgevI j]) (Finset.mem_univ i)
    rw [hgdef]
    linarith [T.outer.one_le_gevrey]
  have hg : 1 ≤ g := by rw [hgdef]; linarith [T.outer.one_le_gevrey]
  have hg0 : 0 ≤ g := by linarith
  have hgpos : 0 < g := by linarith
  have hc0 : 0 < termC0 T.outer.radius g := termC0_pos hρ hg
  obtain ⟨pO, hpO, hOf⟩ := T.outer.outer_formal
  choose pI hpI hIf using fun i => (T.inner i).inner_formal
  obtain ⟨pI0, hpI0, hpI0le⟩ := exists_lower_bound pI hpI
  refine ⟨g, min (min pO pI0) (termC0 T.outer.radius g / 2), hgpos,
    lt_min (lt_min hpO hpI0) (half_pos hc0), ?_⟩
  intro proportion hp hple
  have hpO' : proportion ≤ pO := le_trans hple (le_trans (min_le_left _ _) (min_le_left _ _))
  have hpI' : ∀ i, proportion ≤ pI i := fun i =>
    le_trans hple (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (hpI0le i)))
  have hp2 : proportion ≤ termC0 T.outer.radius g / 2 := le_trans hple (min_le_right _ _)
  obtain ⟨dO, cO, hdO, hcO, hO⟩ := hOf proportion hp hpO'
  choose dI cI hdI hcI hI using fun i => hIf i proportion hp (hpI' i)
  obtain ⟨dI0, hdI0, hdI0le⟩ := exists_lower_bound dI hdI
  obtain ⟨Cin, hCin⟩ : ∃ C : ℝ, C = ∑ i, cI i := ⟨_, rfl⟩
  have hCin0 : 0 ≤ Cin := by rw [hCin]; exact Finset.sum_nonneg fun i _ => (hcI i).le
  have hcI_le : ∀ i, cI i ≤ Cin := fun i => by
    rw [hCin]
    exact Finset.single_le_sum (f := cI) (fun j _ => (hcI j).le) (Finset.mem_univ i)
  obtain ⟨Q1, hQ1⟩ : ∃ Q : ℝ, Q = 4 * Cin / (T.outer.radius * dI0) := ⟨_, rfl⟩
  have hQ1nn : 0 ≤ Q1 := by
    rw [hQ1]
    exact div_nonneg (by linarith) (mul_pos hρ hdI0).le
  obtain ⟨decay, hdecay⟩ : ∃ e : ℝ, e = min (min dI0 dO) (proportion / 4) := ⟨_, rfl⟩
  have hdec0 : 0 < decay := by
    rw [hdecay]
    exact lt_min (lt_min hdI0 hdO) (by linarith)
  have hdecI : decay ≤ dI0 := by
    rw [hdecay]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hdecO : decay ≤ dO := by
    rw [hdecay]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hdecP : decay ≤ proportion / 4 := by
    rw [hdecay]
    exact min_le_right _ _
  obtain ⟨N0, hN0⟩ : ∃ N : ℕ, N = ⌈proportion * Q1⌉₊ := ⟨_, rfl⟩
  have hN0ge : proportion * Q1 ≤ (N0 : ℝ) := by
    rw [hN0]
    exact Nat.le_ceil _
  obtain ⟨Lam, hLam⟩ : ∃ L : ℝ, L = max 1 (((N0 : ℝ) + 1) / termC0 T.outer.radius g) :=
    ⟨_, rfl⟩
  have hLam1 : 1 ≤ Lam := by rw [hLam]; exact le_max_left _ _
  have hLamN : ((N0 : ℝ) + 1) / termC0 T.outer.radius g ≤ Lam := by
    rw [hLam]; exact le_max_right _ _
  obtain ⟨Zs, hZs⟩ : ∃ Z : ℝ, Z = 1 + 2 * (N0 : ℝ) * Lam ^ N0 := ⟨_, rfl⟩
  have hZs0 : 0 ≤ Zs := by
    rw [hZs]
    have : 0 ≤ Lam ^ N0 := pow_nonneg (by linarith) _
    have : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg _
    positivity
  obtain ⟨constant, hconst⟩ : ∃ C : ℝ,
      C = (8 * Cin / T.outer.radius + cO + 4) + Zs * Real.exp (decay * Q1) := ⟨_, rfl⟩
  have hconst_pos : 0 < constant := by
    rw [hconst]
    have hA : 0 ≤ 8 * Cin / T.outer.radius := div_nonneg (by linarith) hρ.le
    have hB : 0 ≤ Zs * Real.exp (decay * Q1) := mul_nonneg hZs0 (Real.exp_pos _).le
    linarith
  refine ⟨decay, constant, hdec0, hconst_pos, ?_⟩
  intro jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2
  have hζn : ‖ζ‖ < 2 * r := mem_ball_zero_iff.mp hζ
  have hζ0 : ‖ζ 0‖ < 2 * r := lt_of_le_of_lt (norm_le_pi_norm ζ 0) hζn
  have hq1 : 1 ≤ ‖q‖ := le_trans (by linarith [hq.1, hθ₀]) (Complex.re_le_norm q)
  have hNpos : 0 < ‖q‖ := by linarith
  have hJpos : (0 : ℝ) < J := by
    have := mul_pos hp hNpos
    linarith
  have hJ1' : 1 ≤ J := Nat.cast_pos.mp hJpos
  have hx : ‖q⁻¹‖ = ‖q‖⁻¹ := norm_inv q
  have hKc0 : 0 ≤ g ^ (jQ + 1) * (jQ.factorial : ℝ) :=
    mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _)
  have hgpow : T.outer.gevrey ^ (jQ + 1) ≤ g ^ (jQ + 1) :=
    pow_le_pow_left₀ (by linarith [T.outer.one_le_gevrey]) hgO _
  have hE : 0 ≤ Real.exp (-(decay * ‖q‖)) := (Real.exp_pos _).le
  -- the inner vector and its truncation
  set v : ComplexSpace T.slots := fun i => (T.inner i).inner R q (ζ 0) w with hv
  set u : ComplexSpace T.slots := truncVec T J (ζ 0) w q⁻¹ with hu
  have hfc : T.fringeCoeff jQ R q ζ w = T.outer.outer jQ q ζ w v := rfl
  have hTF : truncFun T jQ J ζ w q⁻¹ =
      ∑ k ∈ Finset.range J, T.outer.outerFormal jQ k ζ w u * q⁻¹ ^ k := rfl
  have hvmem : v ∈ Metric.closedBall T.outer.center (T.outer.radius / 2) := by
    rw [hv, Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    simp only [Pi.sub_apply]
    exact T.inner_mem i R q (ζ 0) w hq hqR hζ0 hw hcap
  have hvu : ‖v - u‖ ≤ Cin * Real.exp (-(dI0 * ‖q‖)) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hCin0 (Real.exp_pos _).le)).2 fun i => ?_
    simp only [Pi.sub_apply]
    have hi := hI i R q (ζ 0) w hq hqR hζ0 hw hcap J hJ1 hJ2
    have hexp : Real.exp (-(dI i * ‖q‖)) ≤ Real.exp (-(dI0 * ‖q‖)) :=
      Real.exp_le_exp.mpr (by nlinarith [hdI0le i, norm_nonneg q])
    have hv_i : v i = (T.inner i).inner R q (ζ 0) w := rfl
    rw [hv_i]
    exact hi.trans (mul_le_mul (hcI_le i) hexp (Real.exp_pos _).le hCin0)
  have hsum := term_sum_taylor_eq T hr jQ g hg hgO hgI hζn hw J q⁻¹
  have hxq : ‖q⁻¹‖ * (2 * (J : ℝ)) ≤ termC0 T.outer.radius g := by
    rw [hx, inv_mul_le_iff₀ hNpos]
    linarith [mul_le_mul_of_nonneg_right hp2 hNpos.le, hJ2]
  have hTE := term_truncation_error T hr jQ g hg hgO hgI hζn hw hJ1' q⁻¹ hxq
  have hsplit : T.outer.outer jQ q ζ w v -
      ∑ m ∈ Finset.range J, iteratedDeriv m (truncFun T jQ J ζ w) 0 / (m.factorial : ℂ) * q⁻¹ ^ m =
      (T.outer.outer jQ q ζ w v - T.outer.outer jQ q ζ w u) +
        (T.outer.outer jQ q ζ w u - ∑ k ∈ Finset.range J, T.outer.outerFormal jQ k ζ w u * q⁻¹ ^ k) +
        (truncFun T jQ J ζ w q⁻¹ -
          ∑ m ∈ Finset.range J, iteratedDeriv m (truncFun T jQ J ζ w) 0 / (m.factorial : ℂ) * q⁻¹ ^ m) := by
    rw [hTF]
    ring
  rw [hfc, ← hsum, hsplit]
  have hv_ball : v ∈ Metric.ball T.outer.center T.outer.radius :=
    Metric.closedBall_subset_ball (by linarith) hvmem
  rcases le_total (Cin * Real.exp (-(dI0 * ‖q‖))) (T.outer.radius / 4) with hL | hS
  · -- large `‖q‖`: the truncated inner vector stays in the ball of radius `3ρ/4`
    have hvball : v ∈ Metric.closedBall T.outer.center (3 * T.outer.radius / 4) :=
      Metric.closedBall_subset_closedBall (by linarith) hvmem
    have huball : u ∈ Metric.closedBall T.outer.center (3 * T.outer.radius / 4) := by
      have h1 : dist u T.outer.center ≤ dist u v + dist v T.outer.center := dist_triangle _ _ _
      rw [Metric.mem_closedBall] at hvmem ⊢
      have h2 : dist u v ≤ T.outer.radius / 4 := by
        rw [dist_eq_norm, norm_sub_rev]
        exact hvu.trans hL
      linarith
    have hu_ball : u ∈ Metric.ball T.outer.center T.outer.radius :=
      Metric.closedBall_subset_ball (by linarith) huball
    have hv_ball : v ∈ Metric.ball T.outer.center T.outer.radius :=
      Metric.closedBall_subset_ball (by linarith) hvball
    -- (1) Lipschitz bound of the outer series in its inner argument
    have hlip : ‖T.outer.outer jQ q ζ w v - T.outer.outer jQ q ζ w u‖ ≤
        8 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius * ‖v - u‖ := by
      have hdiff : DifferentiableOn ℂ (fun x : ComplexSpace T.slots => T.outer.outer jQ q ζ w x)
          (Metric.ball T.outer.center T.outer.radius) := by
        intro x hx
        have hA := T.outer.outer_analytic jQ (q, ζ, w, x) ⟨hq, hζ, hw, hx⟩
        exact (hA.comp (f := fun x : ComplexSpace T.slots => (q, ζ, w, x))
          (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))).differentiableAt.differentiableWithinAt
      have hbd : ∀ x ∈ Metric.ball T.outer.center T.outer.radius,
          ‖T.outer.outer jQ q ζ w x‖ ≤ g ^ (jQ + 1) * (jQ.factorial : ℝ) := by
        intro x hx
        have h1 := T.outer.outer_bound jQ q ζ w x hq hζ hw hx
        exact h1.trans (mul_le_mul_of_nonneg_right hgpow (Nat.cast_nonneg _))
      exact term_lipschitz (fun x : ComplexSpace T.slots => T.outer.outer jQ q ζ w x) T.outer.center
        hρ hdiff hbd hvball huball
    -- (2) the outer formal expansion at the truncated inner vector
    have hfar := hO jQ q ζ w u hq hζ hw hu_ball J hJ1 hJ2
    -- (3) Taylor remainder of the truncated composition
    have hTE' : ‖truncFun T jQ J ζ w q⁻¹ -
        ∑ m ∈ Finset.range J, iteratedDeriv m (truncFun T jQ J ζ w) 0 / (m.factorial : ℂ) * q⁻¹ ^ m‖ ≤
        4 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (1 / 2) ^ J := hTE
    -- (4) the exponential factors
    have hhalf : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(decay * ‖q‖)) := by
      refine (term_half_pow_le J).trans (Real.exp_le_exp.mpr ?_)
      nlinarith [mul_le_mul_of_nonneg_right hdecP (norm_nonneg q)]
    have hexpI : Real.exp (-(dI0 * ‖q‖)) ≤ Real.exp (-(decay * ‖q‖)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hdecI (norm_nonneg q)])
    have hexpO : Real.exp (-(dO * ‖q‖)) ≤ Real.exp (-(decay * ‖q‖)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hdecO (norm_nonneg q)])
    -- the three estimates
    have hA : ‖T.outer.outer jQ q ζ w v - T.outer.outer jQ q ζ w u‖ ≤
        8 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius * (Cin * Real.exp (-(decay * ‖q‖))) :=
      hlip.trans (mul_le_mul_of_nonneg_left ((hvu.trans (mul_le_mul_of_nonneg_left hexpI hCin0)))
        (div_nonneg (mul_nonneg (by norm_num) hKc0) hρ.le))
    have hB : ‖T.outer.outer jQ q ζ w u - ∑ k ∈ Finset.range J,
        T.outer.outerFormal jQ k ζ w u * q⁻¹ ^ k‖ ≤
        cO * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Real.exp (-(decay * ‖q‖)) := by
      refine hfar.trans ?_
      have h1 : cO * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) ≤
          cO * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) := by
        calc cO * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)
            = cO * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) := by ring
          _ ≤ cO * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgpow (Nat.cast_nonneg _)) hcO.le
      exact mul_le_mul h1 hexpO (Real.exp_pos _).le (mul_nonneg hcO.le hKc0)
    have hC : ‖truncFun T jQ J ζ w q⁻¹ -
        ∑ m ∈ Finset.range J, iteratedDeriv m (truncFun T jQ J ζ w) 0 / (m.factorial : ℂ) * q⁻¹ ^ m‖ ≤
        4 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Real.exp (-(decay * ‖q‖)) :=
      hTE'.trans (mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by norm_num) hKc0))
    have htri := norm_add₃_le (a := T.outer.outer jQ q ζ w v - T.outer.outer jQ q ζ w u)
      (b := T.outer.outer jQ q ζ w u - ∑ k ∈ Finset.range J, T.outer.outerFormal jQ k ζ w u * q⁻¹ ^ k)
      (c := truncFun T jQ J ζ w q⁻¹ -
        ∑ m ∈ Finset.range J, iteratedDeriv m (truncFun T jQ J ζ w) 0 / (m.factorial : ℂ) * q⁻¹ ^ m)
    refine htri.trans ?_
    have hfinal : 8 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius * (Cin * Real.exp (-(decay * ‖q‖))) +
        cO * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Real.exp (-(decay * ‖q‖)) +
        4 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Real.exp (-(decay * ‖q‖)) =
        (8 * Cin / T.outer.radius + cO + 4) * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) *
          Real.exp (-(decay * ‖q‖)) := by
      ring
    have hcoef : (8 * Cin / T.outer.radius + cO + 4) ≤ constant := by
      rw [hconst]
      have : 0 ≤ Zs * Real.exp (decay * Q1) := mul_nonneg hZs0 (Real.exp_pos _).le
      linarith
    have hmono : (8 * Cin / T.outer.radius + cO + 4) * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) *
        Real.exp (-(decay * ‖q‖)) ≤ constant * g ^ (jQ + 1) * (jQ.factorial : ℝ) *
        Real.exp (-(decay * ‖q‖)) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hKc0) hE
      linarith [this, show constant * g ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) =
        constant * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Real.exp (-(decay * ‖q‖)) by ring]
    linarith [hA, hB, hC, hfinal, hmono]
  · -- bounded `‖q‖`: every term is bounded directly
    have hq_le : ‖q‖ ≤ Q1 := by
      have hy : 0 ≤ dI0 * ‖q‖ := mul_nonneg hdI0.le (norm_nonneg q)
      have hexp1 : Real.exp (-(dI0 * ‖q‖)) * Real.exp (dI0 * ‖q‖) = 1 := by
        rw [← Real.exp_add]
        simp
      have h1 : T.outer.radius / 4 * Real.exp (dI0 * ‖q‖) ≤ Cin := by
        have h3 := mul_le_mul_of_nonneg_right hS (Real.exp_pos (dI0 * ‖q‖)).le
        have h4 : Cin * Real.exp (-(dI0 * ‖q‖)) * Real.exp (dI0 * ‖q‖) = Cin := by
          calc Cin * Real.exp (-(dI0 * ‖q‖)) * Real.exp (dI0 * ‖q‖)
              = Cin * (Real.exp (-(dI0 * ‖q‖)) * Real.exp (dI0 * ‖q‖)) := by ring
            _ = Cin := by rw [hexp1, mul_one]
        linarith [h3, h4]
      have h2 : dI0 * ‖q‖ ≤ Real.exp (dI0 * ‖q‖) := by
        linarith [Real.add_one_le_exp (dI0 * ‖q‖)]
      rw [hQ1, le_div_iff₀ (mul_pos hρ hdI0)]
      nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
    have hJN0 : J ≤ N0 := by
      have h1 : (J : ℝ) ≤ proportion * Q1 := by
        have := mul_le_mul_of_nonneg_left hq_le hp.le
        linarith
      exact_mod_cast h1.trans hN0ge
    -- the outer value at the inner vector
    have hv_bound : ‖T.outer.outer jQ q ζ w v‖ ≤ g ^ (jQ + 1) * (jQ.factorial : ℝ) :=
      (T.outer.outer_bound jQ q ζ w v hq hζ hw hv_ball).trans
        (mul_le_mul_of_nonneg_right hgpow (Nat.cast_nonneg _))
    -- the formal terms of order below `J`
    have hX0 : 0 ≤ 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Lam ^ N0 :=
      mul_nonneg (mul_nonneg (by norm_num) hKc0) (pow_nonneg (by linarith) _)
    have hterm : ∀ jq ∈ Finset.range J,
        ‖T.formalSeries jQ jq (ζ, w) * q⁻¹ ^ jq‖ ≤
          2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Lam ^ N0 := by
      intro jq hjq
      have hjqN : jq ≤ N0 := by
        have := Finset.mem_range.mp hjq
        omega
      have hb1 := term_formalSeries_bound T hr jQ g hg hgO hgI hζn hw jq
      have hjqR : (jq : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hjqN
      have hratio : ((jq : ℝ) + 1) / termC0 T.outer.radius g ≤ Lam :=
        (div_le_div_of_nonneg_right (by linarith) hc0.le).trans hLamN
      have hr0 : 0 ≤ ((jq : ℝ) + 1) / termC0 T.outer.radius g :=
        div_nonneg (by positivity) hc0.le
      have hpow : (((jq : ℝ) + 1) / termC0 T.outer.radius g) ^ jq ≤ Lam ^ N0 :=
        (pow_le_pow_left₀ hr0 hratio jq).trans (pow_le_pow_right₀ hLam1 hjqN)
      have hqinv : ‖q⁻¹‖ ^ jq ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (by rw [hx]; exact inv_le_one_of_one_le₀ hq1)
      rw [norm_mul, norm_pow]
      calc ‖T.formalSeries jQ jq (ζ, w)‖ * ‖q⁻¹‖ ^ jq
          ≤ (2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (((jq : ℝ) + 1) / termC0 T.outer.radius g) ^ jq) * 1 :=
            mul_le_mul hb1 hqinv (pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (mul_nonneg (by norm_num) hKc0) (pow_nonneg hr0 _))
        _ = 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (((jq : ℝ) + 1) / termC0 T.outer.radius g) ^ jq := by
            ring
        _ ≤ 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Lam ^ N0 :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hKc0)
    have hsumF : ‖∑ jq ∈ Finset.range J, T.formalSeries jQ jq (ζ, w) * q⁻¹ ^ jq‖ ≤
        (N0 : ℝ) * (2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Lam ^ N0) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJN0) hX0
    rw [← hsplit, hsum]
    refine (norm_sub_le _ _).trans ?_
    have hfinal_b : ‖T.outer.outer jQ q ζ w v‖ +
        ‖∑ jq ∈ Finset.range J, T.formalSeries jQ jq (ζ, w) * q⁻¹ ^ jq‖ ≤
        (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Zs := by
      have e1 : (g ^ (jQ + 1) * (jQ.factorial : ℝ)) +
          (N0 : ℝ) * (2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Lam ^ N0) =
          (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Zs := by
        rw [hZs]
        ring
      linarith [hv_bound, hsumF, e1]
    have hE1 : 1 ≤ Real.exp (decay * Q1) * Real.exp (-(decay * ‖q‖)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have := mul_le_mul_of_nonneg_left hq_le hdec0.le
      linarith
    have hZKc : 0 ≤ (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Zs := mul_nonneg hKc0 hZs0
    have hconstZ : Zs * Real.exp (decay * Q1) ≤ constant := by
      rw [hconst]
      have hA0 : 0 ≤ 8 * Cin / T.outer.radius + cO + 4 := by
        have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hCin0) hρ.le
        linarith
      have : 0 ≤ Zs * Real.exp (decay * Q1) := mul_nonneg hZs0 (Real.exp_pos _).le
      linarith
    calc ‖T.outer.outer jQ q ζ w v‖ +
          ‖∑ jq ∈ Finset.range J, T.formalSeries jQ jq (ζ, w) * q⁻¹ ^ jq‖
        ≤ (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Zs := hfinal_b
      _ ≤ (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Zs * (Real.exp (decay * Q1) * Real.exp (-(decay * ‖q‖))) :=
          le_mul_of_one_le_right hZKc hE1
      _ = (Zs * Real.exp (decay * Q1)) * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Real.exp (-(decay * ‖q‖)) := by
          ring
      _ ≤ constant * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * Real.exp (-(decay * ‖q‖)) := by
          apply mul_le_mul_of_nonneg_right _ hE
          exact mul_le_mul_of_nonneg_right hconstZ hKc0
      _ = constant * g ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by ring

/-- The fringe coefficients of an expansion are their optimal `q⁻¹` expansions with the canonical formal
coefficients, up to `e^{-decay ‖q‖}`.
Proof sketch (Gevrey composition with truncation). Per term, `ζ ∈ ball 0 (2 r)`, `u = args R q (ζ 0) w`:
(0) `chargeSeries (formalCoeff jQ jq · w) ζ = formalSeries jQ jq (ζ, w)` (`OneRateLayers.hasSum_smallTaylorCoeff_polydisc`
at `c = (0, w)`, `ρ ∈ (2 r, 4 r]`, analyticity from `formal_analytic`'s first step). (1) `inner_i = H_i^J + E_i` with
`H_i^J := ∑_{l<J} innerFormal_i l (ζ 0) w q⁻¹^l`, `‖E_i‖ ≤ C e^{-c‖q‖}` (`inner_formal`); Lipschitz in `u` on the half polydisc
(as in `exists_fringe_anchor`), and `H^J` stays in the `3/4` polydisc for `‖q‖` large (Gevrey bound of the tail, `J ≤ p ‖q‖`);
the bounded range of `‖q‖` is absorbed into the constant (`e^{-decay ‖q‖}` bounded below there, everything bounded).
(2) `outer jQ q ζ w (H^J) = ∑_{k<J} outerFormal jQ k ζ w (H^J) q⁻¹^k + O(C g^{jQ+1} jQ! e^{-c‖q‖})` (`outer_formal`).
(3) `F_J(s) := ∑_{k<J} outerFormal jQ k ζ w (∑_{l<J} innerFormal_i l s^l) s^k` is analytic on `|s| ≤ σ_J := ρ/(8 g² J)` with
`|F_J| ≤ 2 g^{jQ+1} jQ!`; its Taylor coefficients of order `m < J` are `formalSeries jQ m` (truncation orders `≥ m + 1` do not
change them); at `s = q⁻¹`, `|s| / σ_J ≤ 8 g² J / (ρ ‖q‖) ≤ 8 g² p / ρ ≤ 1/2` once `p ≤ ρ / (16 g²)`, so
`|F_J(q⁻¹) - ∑_{m<J} formalSeries jQ m q⁻¹^m| ≤ 4 g^{jQ+1} jQ! 2^{-J}` (Cauchy), and `J ≥ p ‖q‖ / 2`.
`proportion₀ := min` of the given proportions and `ρ / (16 g²)`; sum over the terms of `π`.
Source: `06-additive.tex:773–779,1162–1196,1279–1365`. -/
theorem exists_fringe_innerFormal (hr : 0 < r) (hθ₀ : 1 ≤ θ₀)
    (E : SlowChargeExpansion d r θ₀ α₀ room upper) (π : ℤ × ℤ × ℕ × ℕ) :
    ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
        w ∈ room → ‖ζ 0‖ ^ d * R < 128 * ‖q‖ →
          ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖E.fringe π jQ R q ζ w -
              ∑ jq ∈ Finset.range J,
                chargeSeries (fun κ => E.formal π jQ jq κ w) ζ * q⁻¹ ^ jq‖ ≤
            constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by
  choose Gt pt hGt hpt hT using fun t : Fin E.count => term_fringe_innerFormal (E.term t) hr hθ₀
  obtain ⟨p0, hp0, hp0le⟩ := exists_lower_bound pt hpt
  obtain ⟨Gtot, hGtot⟩ : ∃ G : ℝ, G = 1 + ∑ t, Gt t := ⟨_, rfl⟩
  have hGsum0 : 0 ≤ ∑ t, Gt t := Finset.sum_nonneg fun t _ => (hGt t).le
  have hGtot_pos : 0 < Gtot := by rw [hGtot]; linarith
  have hGt_le : ∀ t, Gt t ≤ Gtot := fun t => by
    have h1 : Gt t ≤ ∑ s, Gt s :=
      Finset.single_le_sum (f := Gt) (fun s _ => (hGt s).le) (Finset.mem_univ t)
    rw [hGtot]
    linarith
  refine ⟨Gtot, p0, hGtot_pos, hp0, ?_⟩
  intro proportion hp hple
  have hpt' : ∀ t, proportion ≤ pt t := fun t => hple.trans (hp0le t)
  choose dt ct hdt hct hTt using fun t => hT t proportion hp (hpt' t)
  obtain ⟨d0, hd0, hd0le⟩ := exists_lower_bound dt hdt
  obtain ⟨Ctot, hCtot⟩ : ∃ C : ℝ, C = 1 + ∑ t, ct t := ⟨_, rfl⟩
  have hCsum0 : 0 ≤ ∑ t, ct t := Finset.sum_nonneg fun t _ => (hct t).le
  have hCtot_pos : 0 < Ctot := by rw [hCtot]; linarith
  refine ⟨d0, Ctot, hd0, hCtot_pos, ?_⟩
  intro jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2
  have hζn : ‖ζ‖ < 2 * r := mem_ball_zero_iff.mp hζ
  -- the charge series of the expansion is the sum of the charge series of its terms
  have hcs : ∀ jq : ℕ, chargeSeries (fun κ => E.formal π jQ jq κ w) ζ =
      ∑ t ∈ E.termsOf π, (E.term t).formalSeries jQ jq (ζ, w) := by
    intro jq
    have hS := hasSum_sum (s := E.termsOf π)
      (fun t _ => term_hasSum_formal hr (E.term t) jQ jq hζ hw)
    have hfun : (fun κ : Fin 5 → ℕ => E.formal π jQ jq κ w * Hilbert16.AdditiveA.chargeMonomial ζ κ) =
        fun κ => ∑ t ∈ E.termsOf π, (E.term t).formalCoeff jQ jq κ w * ∏ i, ζ i ^ κ i := by
      funext κ
      simp only [SlowChargeExpansion.formal, Hilbert16.AdditiveA.chargeMonomial, Finset.sum_mul]
    show ∑' κ, E.formal π jQ jq κ w * Hilbert16.AdditiveA.chargeMonomial ζ κ = _
    rw [hfun, hS.tsum_eq]
  have hsumcs : ∑ jq ∈ Finset.range J, chargeSeries (fun κ => E.formal π jQ jq κ w) ζ * q⁻¹ ^ jq =
      ∑ jq ∈ Finset.range J, ∑ t ∈ E.termsOf π, (E.term t).formalSeries jQ jq (ζ, w) * q⁻¹ ^ jq := by
    refine Finset.sum_congr rfl fun jq _ => ?_
    rw [hcs jq, Finset.sum_mul]
  have hfr : E.fringe π jQ R q ζ w = ∑ t ∈ E.termsOf π, (E.term t).fringeCoeff jQ R q ζ w := rfl
  rw [hsumcs, hfr, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hE0 : 0 ≤ Real.exp (-(d0 * ‖q‖)) := (Real.exp_pos _).le
  have hX0 : 0 ≤ Gtot ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d0 * ‖q‖)) :=
    mul_nonneg (mul_nonneg (pow_nonneg hGtot_pos.le _) (Nat.cast_nonneg _)) hE0
  have hbt : ∀ t ∈ E.termsOf π,
      ‖(E.term t).fringeCoeff jQ R q ζ w -
          ∑ jq ∈ Finset.range J, (E.term t).formalSeries jQ jq (ζ, w) * q⁻¹ ^ jq‖ ≤
        ct t * (Gtot ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d0 * ‖q‖))) := by
    intro t _
    refine (hTt t jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2).trans ?_
    have hG : Gt t ^ (jQ + 1) ≤ Gtot ^ (jQ + 1) := pow_le_pow_left₀ (hGt t).le (hGt_le t) _
    have he : Real.exp (-(dt t * ‖q‖)) ≤ Real.exp (-(d0 * ‖q‖)) :=
      Real.exp_le_exp.mpr (by nlinarith [hd0le t, norm_nonneg q])
    have hct0 : 0 ≤ ct t := (hct t).le
    calc ct t * Gt t ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dt t * ‖q‖))
        ≤ ct t * Gtot ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d0 * ‖q‖)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hct0)
            (Nat.cast_nonneg _)) he (Real.exp_pos _).le
          exact mul_nonneg (mul_nonneg hct0 (pow_nonneg hGtot_pos.le _)) (Nat.cast_nonneg _)
      _ = ct t * (Gtot ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d0 * ‖q‖))) := by ring
  calc ∑ t ∈ E.termsOf π, ‖(E.term t).fringeCoeff jQ R q ζ w -
          ∑ jq ∈ Finset.range J, (E.term t).formalSeries jQ jq (ζ, w) * q⁻¹ ^ jq‖
      ≤ ∑ t ∈ E.termsOf π, ct t * (Gtot ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d0 * ‖q‖))) :=
        Finset.sum_le_sum hbt
    _ ≤ ∑ t : Fin E.count, ct t * (Gtot ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d0 * ‖q‖))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun t _ _ => mul_nonneg (hct t).le hX0)
    _ = (∑ t, ct t) * (Gtot ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d0 * ‖q‖))) := by
        rw [Finset.sum_mul]
    _ ≤ Ctot * (Gtot ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d0 * ‖q‖))) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        rw [hCtot]
        linarith
    _ = Ctot * Gtot ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d0 * ‖q‖)) := by ring

end SlowChargeExpansion

end Hilbert16.AdditiveB
