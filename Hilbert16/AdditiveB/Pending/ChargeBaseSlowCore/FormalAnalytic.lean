import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Analyticity of the formal coefficients of a slow expansion -/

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
private theorem formalAnalytic_slice_fst {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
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
private theorem formalAnalytic_deriv_eq_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Γ : ℂ × P → ℂ} {O : Set (ℂ × P)} (hO : IsOpen O) {N : WithTop ℕ∞}
    (hΓ : ContDiffOn ℂ N Γ O) {p : P} (hp : ((0 : ℂ), p) ∈ O) {n : ℕ}
    (hn : (n : WithTop ℕ∞) ≤ N) :
    iteratedDeriv n (fun s : ℂ => Γ (s, p)) 0 =
      iteratedFDeriv ℂ n Γ (0, p) (fun _ => ((1 : ℂ), (0 : P))) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, formalAnalytic_slice_fst hO hΓ hp hn]
  simp

/-- Taylor coefficients in the small arguments at the points with zero small arguments of a function
analytic on a set are analytic in the ordinary point, as long as the zero small point stays in that set. -/
private theorem formalAnalytic_coeff_analyticOn {p : ℕ}
    (f : (Fin p → ℂ) × ComplexSpace a → ℂ)
    {U : Set ((Fin p → ℂ) × ComplexSpace a)} (hf : AnalyticOnNhd ℂ f U) (β : Fin p → ℕ) :
    AnalyticOnNhd ℂ (fun w : ComplexSpace a => smallTaylorCoeff f (0, w) β)
      {w | ((0 : Fin p → ℂ), w) ∈ U} := by
  intro w hw
  have hI : AnalyticAt ℂ (iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length f)
      ((0 : Fin p → ℂ), w) :=
    hf.iteratedFDeriv (Hilbert16.OneRateLayers.multiIndexList β).length ((0 : Fin p → ℂ), w) hw
  have hφ : AnalyticAt ℂ (fun w' : ComplexSpace a => ((0 : Fin p → ℂ), w')) w :=
    analyticAt_const.prod analyticAt_id
  have hcomp : AnalyticAt ℂ (fun w' : ComplexSpace a =>
      iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length f ((0 : Fin p → ℂ), w')) w :=
    hI.comp hφ
  set v : Fin (Hilbert16.OneRateLayers.multiIndexList β).length → (Fin p → ℂ) × ComplexSpace a :=
    fun i => ((Pi.single ((Hilbert16.OneRateLayers.multiIndexList β).get i) 1 : Fin p → ℂ),
      (0 : ComplexSpace a))
  have hev : AnalyticAt ℂ (fun g : ContinuousMultilinearMap ℂ
      (fun _ : Fin (Hilbert16.OneRateLayers.multiIndexList β).length => (Fin p → ℂ) × ComplexSpace a) ℂ
        => g v)
      (iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length f ((0 : Fin p → ℂ), w)) :=
    (ContinuousMultilinearMap.apply ℂ _ ℂ v).analyticAt _
  have h2 : AnalyticAt ℂ (fun w' : ComplexSpace a =>
      iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length f ((0 : Fin p → ℂ), w') v) w :=
    AnalyticAt.comp (f := fun w' : ComplexSpace a =>
      iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length f ((0 : Fin p → ℂ), w')) hev hcomp
  have hne : (∏ t, ((β t).factorial : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro t _
    exact_mod_cast Nat.factorial_ne_zero _
  unfold smallTaylorCoeff
  exact h2.div analyticAt_const hne

/-- The joint function of the `s`-composition defining the formal series is analytic at `(0, p0)` whenever
the small argument of `p0` lies in the formal radius of the outer series and the bounded argument lies in
the room. Source: `06-additive.tex:1279–1365`. -/
private theorem formalAnalytic_joint_analyticAt (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ jq : ℕ)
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

/-- The formal series of one term is analytic in the small and bounded arguments on the formal ball times the
room. Source: `06-additive.tex:1279–1365`. -/
private theorem formalAnalytic_series_analyticAt (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ jq : ℕ)
    (p0 : (Fin 5 → ℂ) × ComplexSpace a) (hp1 : ‖p0.1‖ < T.outer.formalRadius)
    (hp2 : p0.2 ∈ room) : AnalyticAt ℂ (T.formalSeries jQ jq) p0 := by
  set H : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) → ℂ := fun x =>
    ∑ k ∈ Finset.range (jq + 1), T.outer.outerFormal jQ k x.2.1 x.2.2
      (fun i => ∑ l ∈ Finset.range (jq + 1), (T.inner i).innerFormal l (x.2.1 0) x.2.2 * x.1 ^ l) *
        x.1 ^ k with hHdef
  have hH0 : AnalyticAt ℂ H (0, p0) := formalAnalytic_joint_analyticAt T jQ jq p0 hp1 hp2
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
    have key := formalAnalytic_deriv_eq_joint (Γ := H) hOopen hCD hp (n := jq) le_rfl
    exact congrArg (fun z => z / (jq.factorial : ℂ)) key
  have hfin : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      iteratedFDeriv ℂ jq H (0, p) (fun _ => ((1 : ℂ), (0 : (Fin 5 → ℂ) × ComplexSpace a))) /
        (jq.factorial : ℂ)) p0 :=
    hG.div analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero jq))
  exact hfin.congr hev.symm

/-- The formal coefficient of one term is analytic in the bounded arguments on the room.
Source: `06-additive.tex:1279–1365`. -/
private theorem formalAnalytic_term_analyticOn (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper)
    (jQ jq : ℕ) (κ : Fin 5 → ℕ) : AnalyticOnNhd ℂ (T.formalCoeff jQ jq κ) room := by
  have hR : 0 < T.outer.formalRadius := by linarith [T.outer.formalRadius_gt]
  have hf : AnalyticOnNhd ℂ (T.formalSeries jQ jq)
      (Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius ×ˢ room) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Set.mem_prod.mp hp
    have hnorm : ‖p.1‖ < T.outer.formalRadius := by
      rwa [Metric.mem_ball, dist_zero_right] at hp1
    exact formalAnalytic_series_analyticAt T jQ jq p hnorm hp2
  have hslice := formalAnalytic_coeff_analyticOn (T.formalSeries jQ jq) hf κ
  intro w hw
  have hmem : w ∈ {w : ComplexSpace a | ((0 : Fin 5 → ℂ), w) ∈
      Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius ×ˢ room} :=
    Set.mk_mem_prod (Metric.mem_ball_self hR) hw
  exact hslice w hmem

/-- The canonical formal coefficients of an expansion are analytic in the bounded arguments.
Proof sketch: per term, the function `(s, ζ, w) ↦ ∑_{k ≤ jq} outerFormal jQ k ζ w (∑_{l ≤ jq} innerFormal_i l (ζ 0) w s^l) s^k`
is analytic on a neighbourhood of `{0} ×ˢ ball 0 formalRadius ×ˢ room`: at `s = 0` the inner argument is
`innerFormal_i 0 (ζ 0) w`, within `radius / 2` of the center (`formal_mem`; `formalRadius_le` and `‖ζ 0‖ ≤ ‖ζ‖`), so by
continuity it stays in `ball center radius` for small `s`; analyticity by `outerFormal_analytic`, `innerFormal_analytic`
and composition. Hence `formalSeries jQ jq` (an iterated `s`-derivative at `0` divided by `jq!`) is analytic on
`ball 0 formalRadius ×ˢ room` (`AnalyticAt.iteratedFDeriv` of the joint function, restricted to the `s` direction; or
the Cauchy integral in `s` over a small circle, which is analytic in the parameters), and `formalCoeff` (an iterated
derivative at `(0, w)` in fixed directions, `0 ∈ ball 0 formalRadius` since `0 < 4 r < formalRadius`) is analytic in
`w` on `room`, as in `AdditiveA.SlowChargeFactors.formalCoeff_analytic` (proved, `AdditiveA/Pending/ChargeBaseSlowCore/
FormalAnalytic.lean`). Finite sums. Source: `06-additive.tex:296–300,1279–1365`. -/
theorem formal_analytic (hr : 0 < r) (E : SlowChargeExpansion d r θ₀ α₀ room upper)
    (π : ℤ × ℤ × ℕ × ℕ) (jQ jq : ℕ) (κ : Fin 5 → ℕ) : AnalyticOnNhd ℂ (E.formal π jQ jq κ) room := by
  intro w hw
  show AnalyticAt ℂ (fun w' => ∑ t ∈ E.termsOf π, (E.term t).formalCoeff jQ jq κ w') w
  exact Finset.analyticAt_fun_sum _ fun t _ => formalAnalytic_term_analyticOn hr (E.term t) jQ jq κ w hw

end SlowChargeExpansion

end Hilbert16.AdditiveB
