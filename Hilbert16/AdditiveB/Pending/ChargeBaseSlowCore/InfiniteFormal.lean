import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.SeriesUniqueness
import Hilbert16.OneRateLayers.Pending.SliceTaylor
import Hilbert16.OneRateLayers.Pending.SmallTaylorCauchy
import Hilbert16.OneRateLayers.Pending.SmallTaylorExpansion
/-! # Optimal inner expansion of the infinite-anchor coefficients of a slow expansion -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner chargeArguments chargeSeries
  chargeProfileSum)
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeExpansion

variable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}

/-- Re-expansion of a mixed Taylor coefficient: the `ζ'`-Taylor series of the `v`-Taylor coefficients of a
function of five small arguments is the joint Taylor coefficient of order `(α, κ')`. This is the coefficient
identity behind the re-expansion of a `q⁻¹`-truncated series in the small arguments: absolute convergence on
the polydisc of radius `ρ` (the series of every fibre is dominated by a geometric one) and uniqueness of the
power-series coefficients. -/
private theorem chargeSeries_smallTaylorCoeff_mixed {w : ComplexSpace a} {f : (Fin 5 → ℂ) × ComplexSpace a → ℂ}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ y : (Fin 5 → ℂ) × ComplexSpace a, y.2 = w → (∀ t, ‖y.1 t‖ ≤ ρ) → AnalyticAt ℂ f y)
    (α : Fin 2 → ℕ) {ζ' : Fin 3 → ℂ} (hζ : ∀ i, ‖ζ' i‖ < ρ) :
    chargeSeries (fun κ' : Fin 3 → ℕ =>
        smallTaylorCoeff f (0, w) ![α 0, α 1, κ' 0, κ' 1, κ' 2]) ζ' =
      smallTaylorCoeff (fun p : (Fin 2 → ℂ) × ComplexSpace a =>
        f (![p.1 0, p.1 1, ζ' 0, ζ' 1, ζ' 2], p.2)) (0, w) α := by
  -- index split: the first two exponents (for the small arguments `v`) and the last three (for `ζ'`)
  let e : (Fin 5 → ℕ) ≃ (Fin 2 → ℕ) × (Fin 3 → ℕ) :=
    { toFun := fun β => (![β 0, β 1], ![β 2, β 3, β 4])
      invFun := fun p => ![p.1 0, p.1 1, p.2 0, p.2 1, p.2 2]
      left_inv := fun β => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun p => by
        obtain ⟨p1, p2⟩ := p
        refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl }
  -- analyticity of the restricted function in the first two small arguments
  have hG : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - (0 : Fin 2 → ℂ) t‖ ≤ ρ) →
      AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ComplexSpace a =>
        f (![p.1 0, p.1 1, ζ' 0, ζ' 1, ζ' 2], p.2)) y := by
    intro y hy2 hy1
    have hy1' : ∀ t, ‖y.1 t‖ ≤ ρ := fun t => by simpa using hy1 t
    have hcoord : ∀ i : Fin 5, AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ComplexSpace a =>
        (![p.1 0, p.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) i) y := by
      intro i
      fin_cases i
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt y.1
          |>.comp analyticAt_fst)
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt y.1
          |>.comp analyticAt_fst)
      · exact analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_const
    have hvec : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ComplexSpace a =>
        (![p.1 0, p.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ)) y := analyticAt_pi_iff.2 hcoord
    have hφ : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ComplexSpace a =>
        ((![p.1 0, p.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ), p.2)) y :=
      hvec.prod analyticAt_snd
    have hmem : ∀ t : Fin 5, ‖(![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) t‖ ≤ ρ := by
      intro t
      fin_cases t <;> simp [hy1' 0, hy1' 1, (hζ 0).le, (hζ 1).le, (hζ 2).le]
    exact (hf _ (by simp [hy2]) hmem).comp hφ
  -- the five-variable expansion regrouped by the exponents of the first two slots
  have hreg : ∀ X : Fin 2 → ℂ, (∀ t, ‖X t‖ < ρ) →
      HasSum (fun α' : Fin 2 → ℕ =>
        chargeSeries (fun κ' : Fin 3 → ℕ =>
          smallTaylorCoeff f (0, w) ![α' 0, α' 1, κ' 0, κ' 1, κ' 2]) ζ' * fastMonomial X α')
        (f (![X 0, X 1, ζ' 0, ζ' 1, ζ' 2], w)) := by
    intro X hX
    have hh : ∀ t : Fin 5, ‖(![X 0, X 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) t‖ < ρ := by
      intro t
      fin_cases t <;> simp [hX 0, hX 1, hζ 0, hζ 1, hζ 2]
    have hH := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc (f := f) (c := (0, w))
      (h := ![X 0, X 1, ζ' 0, ζ' 1, ζ' 2]) hρ
      (fun y hy2 hy1 => hf y hy2 (fun t => by simpa using hy1 t)) hh
    simp only [zero_add] at hH
    have hT := e.symm.hasSum_iff.mpr hH
    refine hT.prod_fiberwise (fun α' => ?_)
    have hsum := hT.summable.prod_factor α'
    have hval : ∑' κ' : Fin 3 → ℕ, (smallTaylorCoeff f (0, w) (e.symm (α', κ')) *
        ∏ t, (![X 0, X 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) t ^ (e.symm (α', κ')) t) =
        chargeSeries (fun κ' : Fin 3 → ℕ =>
          smallTaylorCoeff f (0, w) ![α' 0, α' 1, κ' 0, κ' 1, κ' 2]) ζ' * fastMonomial X α' := by
      rw [chargeSeries, ← tsum_mul_right]
      refine tsum_congr fun κ' => ?_
      simp [e, Hilbert16.AdditiveA.chargeMonomial, fastMonomial, Fin.prod_univ_five,
        Fin.prod_univ_three, Fin.prod_univ_two]
      ring
    rw [← hval]
    exact hsum.hasSum
  -- the same restricted function has its own expansion; the difference of the two coefficient
  -- families sums to zero on a ball, so it vanishes by uniqueness of multi-index series
  have hGexp : ∀ X : Fin 2 → ℂ, (∀ t, ‖X t‖ < ρ) →
      HasSum (fun α' : Fin 2 → ℕ => smallTaylorCoeff (fun p : (Fin 2 → ℂ) × ComplexSpace a =>
          f (![p.1 0, p.1 1, ζ' 0, ζ' 1, ζ' 2], p.2)) (0, w) α' * fastMonomial X α')
        (f (![X 0, X 1, ζ' 0, ζ' 1, ζ' 2], w)) := by
    intro X hX
    have H := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc
      (f := fun p : (Fin 2 → ℂ) × ComplexSpace a => f (![p.1 0, p.1 1, ζ' 0, ζ' 1, ζ' 2], p.2))
      (c := (0, w)) (h := X) hρ (fun y hy2 hy1 => hG y hy2 hy1) hX
    simpa [fastMonomial] using H
  have hzero : ∀ X : Fin 2 → ℂ, (∀ t, ‖X t‖ < ρ) →
      HasSum (fun α' : Fin 2 → ℕ => (smallTaylorCoeff (fun p : (Fin 2 → ℂ) × ComplexSpace a =>
          f (![p.1 0, p.1 1, ζ' 0, ζ' 1, ζ' 2], p.2)) (0, w) α' -
        chargeSeries (fun κ' : Fin 3 → ℕ =>
          smallTaylorCoeff f (0, w) ![α' 0, α' 1, κ' 0, κ' 1, κ' 2]) ζ') * fastMonomial X α')
        0 := by
    intro X hX
    have h := (hGexp X hX).sub (hreg X hX)
    rw [sub_self] at h
    convert h using 1
    funext α'
    ring
  have hd := Hilbert16.OneRateLayers.multiIndexSeries_eq_zero (m := 2) hρ
    (d := fun α' : Fin 2 → ℕ => smallTaylorCoeff (fun p : (Fin 2 → ℂ) × ComplexSpace a =>
          f (![p.1 0, p.1 1, ζ' 0, ζ' 1, ζ' 2], p.2)) (0, w) α' -
        chargeSeries (fun κ' : Fin 3 → ℕ =>
          smallTaylorCoeff f (0, w) ![α' 0, α' 1, κ' 0, κ' 1, κ' 2]) ζ')
    (fun X hX => hzero X (fun t => lt_of_le_of_lt (norm_le_pi_norm X t) hX))
  have hα := congrFun hd α
  simp only [Pi.zero_apply] at hα
  exact (sub_eq_zero.mp hα).symm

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

/-- A common positive lower bound for a finite family of positive reals. -/
private theorem slowCore_exists_pos_le {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- The `ζ'`-series of a finite sum of coefficient families is the sum of the `ζ'`-series, when each family is
summable against the monomials. -/
private theorem slowCore_chargeSeries_sum {ι : Type*} (s : Finset ι) (g : ι → (Fin 3 → ℕ) → ℂ)
    (ζ : Fin 3 → ℂ)
    (hg : ∀ i ∈ s, Summable (fun κ' => g i κ' * Hilbert16.AdditiveA.chargeMonomial ζ κ')) :
    chargeSeries (fun κ' => ∑ i ∈ s, g i κ') ζ = ∑ i ∈ s, chargeSeries (g i) ζ := by
  unfold chargeSeries
  simp_rw [Finset.sum_mul]
  exact Summable.tsum_finsetSum hg

/-- Multiplication of the `i`-th small argument by a constant. -/
private def slotScale {a p : ℕ} (i : Fin p) (t : ℂ) (y : (Fin p → ℂ) × ComplexSpace a) :
    (Fin p → ℂ) × ComplexSpace a :=
  (fun j => if j = i then t * y.1 j else y.1 j, y.2)

private theorem slotScale_analyticAt {a p : ℕ} (i : Fin p) (t : ℂ)
    (y : (Fin p → ℂ) × ComplexSpace a) : AnalyticAt ℂ (slotScale i t) y := by
  have hcoord : ∀ j : Fin p, AnalyticAt ℂ
      (fun z : (Fin p → ℂ) × ComplexSpace a => if j = i then t * z.1 j else z.1 j) y := by
    intro j
    have hz : AnalyticAt ℂ (fun z : (Fin p → ℂ) × ComplexSpace a => z.1 j) y :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) j).analyticAt y.1).comp
        analyticAt_fst
    by_cases hj : j = i
    · have e : (fun z : (Fin p → ℂ) × ComplexSpace a => if j = i then t * z.1 j else z.1 j) =
          fun z => t * z.1 j := by
        funext z
        simp [hj]
      rw [e]
      exact analyticAt_const.mul hz
    · have e : (fun z : (Fin p → ℂ) × ComplexSpace a => if j = i then t * z.1 j else z.1 j) =
          fun z => z.1 j := by
        funext z
        simp [hj]
      rw [e]
      exact hz
  exact (analyticAt_pi_iff.2 hcoord).prod analyticAt_snd

private theorem prod_pow_slotScale {p : ℕ} (i : Fin p) (t : ℂ) (X : Fin p → ℂ) (γ : Fin p → ℕ) :
    ∏ j, (if j = i then t * X j else X j) ^ γ j = t ^ (γ i) * ∏ j, X j ^ γ j := by
  have h1 : ∀ j, (if j = i then t * X j else X j) ^ γ j =
      (if j = i then t ^ γ j else 1) * X j ^ γ j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp [mul_pow]
    · simp [hj]
  rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib]
  congr 1
  simp [Finset.prod_ite_eq']

/-- **Vanishing of the low Taylor coefficients of a flat function.** If `f` is analytic and bounded by
`K ‖y.1 i‖ ^ N` on the polydisc of radius `R` about the ordinary point `w`, then its Taylor coefficient of
order `β` vanishes whenever `β i < N`. Proof: scaling the `i`-th small argument by `t ∈ (0, 1]` multiplies the
coefficient of order `β` by `t ^ (β i)` (uniqueness of multi-index power series); the Cauchy bound for the scaled
function gives `t ^ (β i) |c| R^{|β|} ≤ K (t R) ^ N`, and `t → 0` forces `c = 0`. -/
private theorem smallTaylorCoeff_eq_zero_of_norm_le_pow {a p : ℕ}
    {f : (Fin p → ℂ) × ComplexSpace a → ℂ} {w : ComplexSpace a} {R K : ℝ} (hR : 0 < R) (hK0 : 0 ≤ K)
    (i : Fin p) {N : ℕ}
    (hf : ∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ R) → AnalyticAt ℂ f y)
    (hK : ∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ R) →
      ‖f y‖ ≤ K * ‖y.1 i‖ ^ N)
    {β : Fin p → ℕ} (hβ : β i < N) :
    smallTaylorCoeff f (0, w) β = 0 := by
  classical
  have hmaps : ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ y : (Fin p → ℂ) × ComplexSpace a,
      (∀ j, ‖y.1 j‖ ≤ R) → ∀ j, ‖(slotScale i (t : ℂ) y).1 j‖ ≤ R := by
    intro t ht0 ht1 y hy j
    show ‖(if j = i then (t : ℂ) * y.1 j else y.1 j)‖ ≤ R
    split_ifs with hji
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      nlinarith [hy j, norm_nonneg (y.1 j)]
    · exact hy j
  have hFan : ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w →
      (∀ j, ‖y.1 j‖ ≤ R) → AnalyticAt ℂ (fun z => f (slotScale i (t : ℂ) z)) y :=
    fun t ht0 ht1 y hy hj =>
      (hf (slotScale i (t : ℂ) y) (by simpa [slotScale] using hy) (hmaps t ht0 ht1 y hj)).comp
        (slotScale_analyticAt i (t : ℂ) y)
  have hbound : ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w →
      (∀ j, ‖y.1 j‖ ≤ R) → ‖f (slotScale i (t : ℂ) y)‖ ≤ K * (t * R) ^ N := by
    intro t ht0 ht1 y hy hj
    have h1 := hK (slotScale i (t : ℂ) y) (by simpa [slotScale] using hy) (hmaps t ht0 ht1 y hj)
    have h2 : ‖(slotScale i (t : ℂ) y).1 i‖ ≤ t * R := by
      show ‖(if i = i then (t : ℂ) * y.1 i else y.1 i)‖ ≤ t * R
      simp only [ite_true, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact mul_le_mul_of_nonneg_left (hj i) ht0.le
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 N) hK0)
  have hexp : ∀ (F : (Fin p → ℂ) × ComplexSpace a → ℂ),
      (∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ R) → AnalyticAt ℂ F y) →
      ∀ X : Fin p → ℂ, (∀ j, ‖X j‖ < R) →
        HasSum (fun γ : Fin p → ℕ => smallTaylorCoeff F (0, w) γ * ∏ j, X j ^ γ j) (F (X, w)) := by
    intro F hF X hX
    have h := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc (f := F) (c := (0, w))
      (ρ := R) hR (fun y hy hj => hF y (by simpa using hy) (fun j => by simpa using hj j)) (h := X) hX
    simpa using h
  have hcoef : ∀ (t : ℝ), 0 < t → t ≤ 1 →
      smallTaylorCoeff (fun z => f (slotScale i (t : ℂ) z)) (0, w) β =
        (t : ℂ) ^ (β i) * smallTaylorCoeff f (0, w) β := by
    intro t ht0 ht1
    have hd : (fun γ : Fin p → ℕ => smallTaylorCoeff (fun z => f (slotScale i (t : ℂ) z)) (0, w) γ -
        smallTaylorCoeff f (0, w) γ * (t : ℂ) ^ (γ i)) = 0 := by
      apply Hilbert16.OneRateLayers.multiIndexSeries_eq_zero (m := p) hR
      intro X hX
      have hXj : ∀ j, ‖X j‖ < R := (pi_norm_lt_iff hR).1 hX
      have h1 := hexp (fun z => f (slotScale i (t : ℂ) z)) (hFan t ht0 ht1) X hXj
      have hX' : ∀ j, ‖(if j = i then (t : ℂ) * X j else X j)‖ < R := by
        intro j
        split_ifs with hji
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          nlinarith [hXj j, norm_nonneg (X j)]
        · exact hXj j
      have h2 := hexp f hf (fun j => if j = i then (t : ℂ) * X j else X j) hX'
      have h2' : HasSum (fun γ : Fin p → ℕ =>
          (smallTaylorCoeff f (0, w) γ * (t : ℂ) ^ (γ i)) * ∏ j, X j ^ γ j)
          (f (slotScale i (t : ℂ) (X, w))) := by
        convert h2 using 1
        · funext γ
          simp only [prod_pow_slotScale]
          ring
        · rfl
      have h4 : HasSum (fun γ : Fin p → ℕ =>
          smallTaylorCoeff (fun z => f (slotScale i (t : ℂ) z)) (0, w) γ * ∏ j, X j ^ γ j -
            smallTaylorCoeff f (0, w) γ * (t : ℂ) ^ (γ i) * ∏ j, X j ^ γ j)
          (f (slotScale i (t : ℂ) (X, w)) - f (slotScale i (t : ℂ) (X, w))) := h1.sub h2'
      rw [sub_self] at h4
      convert h4 using 1
      funext γ
      simp only [fastMonomial]
      ring
    have hc := congrFun hd β
    simp only [Pi.zero_apply] at hc
    rw [sub_eq_zero] at hc
    rw [hc, mul_comm]
  have hcauchy : ∀ (t : ℝ), 0 < t → t ≤ 1 →
      t ^ (β i) * ‖smallTaylorCoeff f (0, w) β‖ * R ^ (∑ j, β j) ≤ K * (t * R) ^ N := by
    intro t ht0 ht1
    have hC := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc (c := (0, w)) (ρ := R) (M := K * (t * R) ^ N) hR
      (fun y hy hj => ⟨hFan t ht0 ht1 y (by simpa using hy) (fun j => by simpa using hj j),
        hbound t ht0 ht1 y (by simpa using hy) (fun j => by simpa using hj j)⟩) β
    rw [hcoef t ht0 ht1, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le] at hC
    rw [le_div_iff₀ (pow_pos hR _)] at hC
    exact hC
  obtain ⟨k, hk⟩ : ∃ k, N = β i + k := ⟨N - β i, by omega⟩
  have hk1 : k ≠ 0 := by omega
  set B := ‖smallTaylorCoeff f (0, w) β‖ * R ^ (∑ j, β j) with hB
  have hineq : ∀ t : ℝ, 0 < t → t ≤ 1 → B ≤ K * R ^ N * t ^ k := by
    intro t ht0 ht1
    have h := hcauchy t ht0 ht1
    have hpos : 0 < t ^ (β i) := pow_pos ht0 _
    have h2 : t ^ (β i) * B ≤ t ^ (β i) * (K * R ^ N * t ^ k) := by
      calc t ^ (β i) * B = t ^ (β i) * ‖smallTaylorCoeff f (0, w) β‖ * R ^ (∑ j, β j) := by
            rw [hB]; ring
        _ ≤ K * (t * R) ^ N := h
        _ = t ^ (β i) * (K * R ^ N * t ^ k) := by rw [hk]; ring
    exact le_of_mul_le_mul_left h2 hpos
  have hlim : Filter.Tendsto (fun t : ℝ => K * R ^ N * t ^ k) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ => K * R ^ N * t ^ k) (nhds 0)
        (nhds (K * R ^ N * 0 ^ k)) :=
      (continuous_const.mul (continuous_id.pow k)).tendsto 0
    rw [zero_pow hk1, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hB0 : B ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact hineq t ht.1 ht.2.le
  have hBz : B = 0 := le_antisymm hB0 (by positivity)
  rcases mul_eq_zero.1 hBz with h | h
  · exact norm_eq_zero.1 h
  · exact absurd h (pow_pos hR _).ne'

/-- The expansion of an analytic function of the small arguments at the origin with ordinary part `w`, at a point
of the polydisc of radius `R`. -/
private theorem slowCore_hasSum_expansion {a p : ℕ} {F : (Fin p → ℂ) × ComplexSpace a → ℂ}
    {w : ComplexSpace a} {R : ℝ} (hR : 0 < R)
    (hF : ∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ R) → AnalyticAt ℂ F y)
    (X : Fin p → ℂ) (hX : ∀ j, ‖X j‖ < R) :
    HasSum (fun γ : Fin p → ℕ => smallTaylorCoeff F (0, w) γ * ∏ j, X j ^ γ j) (F (X, w)) := by
  have h := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc (f := F) (c := (0, w))
    (ρ := R) hR (fun y hy hj => hF y (by simpa using hy) (fun j => by simpa using hj j)) (h := X) hX
  simpa using h

/-- **Taylor coefficients commute with finite sums**: for functions analytic on the polydisc of radius `R` about
`(0, w)`, the coefficient of order `β` of the sum is the sum of the coefficients. Proof: the expansions add
(`hasSum_sum`), and uniqueness of multi-index power series (`multiIndexSeries_eq_zero`) identifies the coefficients. -/
private theorem smallTaylorCoeff_finset_sum {a p : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → (Fin p → ℂ) × ComplexSpace a → ℂ) {w : ComplexSpace a} {R : ℝ} (hR : 0 < R)
    (hg : ∀ i ∈ s, ∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ R) → AnalyticAt ℂ (g i) y)
    (β : Fin p → ℕ) :
    smallTaylorCoeff (fun y => ∑ i ∈ s, g i y) (0, w) β = ∑ i ∈ s, smallTaylorCoeff (g i) (0, w) β := by
  have hS : ∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ R) →
      AnalyticAt ℂ (fun y => ∑ i ∈ s, g i y) y := fun y hy hj =>
    Finset.analyticAt_fun_sum _ (fun i hi => hg i hi y hy hj)
  have hd : (fun γ : Fin p → ℕ => smallTaylorCoeff (fun y => ∑ i ∈ s, g i y) (0, w) γ -
      ∑ i ∈ s, smallTaylorCoeff (g i) (0, w) γ) = 0 := by
    apply Hilbert16.OneRateLayers.multiIndexSeries_eq_zero (m := p) hR
    intro X hX
    have hXj : ∀ j, ‖X j‖ < R := (pi_norm_lt_iff hR).1 hX
    have h1 := slowCore_hasSum_expansion hR hS X hXj
    have h2 : HasSum (fun γ : Fin p → ℕ =>
        ∑ i ∈ s, smallTaylorCoeff (g i) (0, w) γ * ∏ j, X j ^ γ j) (∑ i ∈ s, g i (X, w)) :=
      hasSum_sum (fun i hi => slowCore_hasSum_expansion hR (hg i hi) X hXj)
    have h4 : HasSum (fun γ : Fin p → ℕ =>
        smallTaylorCoeff (fun y => ∑ i ∈ s, g i y) (0, w) γ * ∏ j, X j ^ γ j -
          ∑ i ∈ s, smallTaylorCoeff (g i) (0, w) γ * ∏ j, X j ^ γ j)
        ((∑ i ∈ s, g i (X, w)) - ∑ i ∈ s, g i (X, w)) := h1.sub h2
    rw [sub_self] at h4
    convert h4 using 1
    funext γ
    rw [← Finset.sum_mul]
    simp only [fastMonomial]
    ring
  have hc := congrFun hd β
  simp only [Pi.zero_apply] at hc
  rw [sub_eq_zero] at hc
  exact hc

/-- A function holomorphic on a ball is Lipschitz on the closed ball of radius `r0`, with constant `4 M / ρ`, where
`M` bounds it on the ball. The difference is estimated along the complex line through the two points: the
Cauchy estimate on discs of radius `(ρ - r0) / (2 ‖u - u'‖)` bounds the derivative along the real segment, and the
mean value inequality integrates it. -/
private theorem slowCore_lipschitz_on_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (c : E) {ρ M r0 : ℝ} (hρ : 0 < ρ) (hrρ : r0 < ρ) (hd : DifferentiableOn ℂ f (Metric.ball c ρ))
    (hM : ∀ x ∈ Metric.ball c ρ, ‖f x‖ ≤ M) {u u' : E}
    (hu : u ∈ Metric.closedBall c r0) (hu' : u' ∈ Metric.closedBall c r0) :
    ‖f u - f u'‖ ≤ 2 * M / (ρ - r0) * ‖u - u'‖ := by
  by_cases hv : u - u' = 0
  · have huu : u = u' := sub_eq_zero.mp hv
    simp [huu]
  set v : E := u - u' with hv_def
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hρne : ρ ≠ 0 := hρ.ne'
  have hvne : ‖v‖ ≠ 0 := hvpos.ne'
  have hδpos : 0 < (ρ - r0) / 2 / ‖v‖ := div_pos (by linarith) hvpos
  have hδv : (ρ - r0) / 2 / ‖v‖ * ‖v‖ = (ρ - r0) / 2 := by
    field_simp
  have hsv : ∀ s : ℝ, (s : ℂ) • v = s • v := fun s =>
    (RCLike.real_smul_eq_coe_smul (K := ℂ) s v).symm
  -- the real segment from `u'` to `u` stays in the closed ball of radius `r0`
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → u' + (s : ℂ) • v ∈ Metric.closedBall c r0 := by
    intro s hs0 hs1
    have hconv := (convex_closedBall c r0).add_smul_sub_mem hu' hu
      (⟨hs0, hs1⟩ : s ∈ Set.Icc (0 : ℝ) 1)
    rw [hsv s]
    exact hconv
  -- holomorphy of the restriction to the complex line
  have hline : ∀ t : ℂ, u' + t • v ∈ Metric.ball c ρ →
      DifferentiableAt ℂ (fun t : ℂ => f (u' + t • v)) t := by
    intro t ht
    have hlin : HasDerivAt (fun t : ℂ => u' + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add u'
    exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).comp t hlin.differentiableAt
  -- points of the disc of radius `ρ / (4 ‖v‖)` around a segment point stay in the ball
  have hnear : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ t : ℂ, ‖t - s‖ ≤ (ρ - r0) / 2 / ‖v‖ →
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
      _ ≤ r0 + (ρ - r0) / 2 / ‖v‖ * ‖v‖ := by
          rw [norm_smul]
          exact add_le_add hs (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      _ < ρ := by
          rw [hδv]
          linarith
  -- Cauchy estimate for the derivative along the line at segment points
  have hcauchy : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ‖deriv (fun t : ℂ => f (u' + t • v)) (s : ℂ)‖ ≤ M / ((ρ - r0) / 2 / ‖v‖) := by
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
  -- the restriction to the real segment is differentiable
  have hreal : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      HasDerivAt (fun y : ℝ => f (u' + (y : ℂ) • v)) (deriv (fun t : ℂ => f (u' + t • v)) (s : ℂ)) s := by
    intro s hs0 hs1
    have hmem : u' + (s : ℂ) • v ∈ Metric.ball c ρ :=
      hnear s hs0 hs1 (s : ℂ) (by rw [sub_self, norm_zero]; exact hδpos.le)
    exact (hline (s : ℂ) hmem).hasDerivAt.comp_ofReal
  -- mean value inequality on `[0, 1]`
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun y : ℝ => f (u' + (y : ℂ) • v)) (s := Set.Icc (0 : ℝ) 1)
    (C := M / ((ρ - r0) / 2 / ‖v‖))
    (fun x hx => (hreal x hx.1 hx.2).differentiableAt)
    (fun x hx => by
      rw [(hreal x hx.1 hx.2).deriv]
      exact hcauchy x hx.1 hx.2)
    (convex_Icc 0 1) (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have e1 : u' + ((1 : ℝ) : ℂ) • v = u := by simp [hv_def]
  have e0 : u' + ((0 : ℝ) : ℂ) • v = u' := by simp
  simp only [e1, e0, sub_zero, norm_one, mul_one] at hmv
  have hρr : ρ - r0 ≠ 0 := (sub_pos.mpr hrρ).ne'
  calc ‖f u - f u'‖ ≤ M / ((ρ - r0) / 2 / ‖v‖) := hmv
    _ = 2 * M / (ρ - r0) * ‖v‖ := by field_simp

/-- The one-variable Taylor tail of a function analytic and bounded by `M` on a disc: for `‖h‖ ≤ r / 2` the
remainder of the Taylor polynomial of degree `J` is at most `2 M (‖h‖ / r) ^ J`. Obtained from the Taylor bounds of
`slice_taylor_bounds` with the trivial parameter space `ComplexSpace 0`. -/
private theorem slowCore_one_variable_tail {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) (hM : ∀ h ∈ Metric.ball (0 : ℂ) r, ‖f h‖ ≤ M) (J : ℕ)
    {h : ℂ} (hh : ‖h‖ ≤ r / 2) :
    ‖f h - ∑ j ∈ Finset.range J, iteratedDeriv j f 0 / (j.factorial : ℂ) * h ^ j‖ ≤
      2 * M * (‖h‖ / r) ^ J := by
  have key := (Hilbert16.OneRateLayers.slice_taylor_bounds (n := 0) (ρ := 1) hr
    (g := fun Z : ComplexSpace 0 × ℂ => f Z.2)
    (fun Z hZ => (hf Z.2 hZ.2).comp analyticAt_snd)
    (fun Z hZ => hM Z.2 hZ.2)).2.2 J (0 : ComplexSpace 0) (Metric.mem_ball_self one_pos) h hh
  simpa using key

/-- The Taylor coefficients of order `j ≤ m` of a one-variable function analytic on a disc vanish when the
function is `O(‖h‖ ^ (m + 1))` near `0`. Proof: the Cauchy bound on the circle of radius `t` gives
`‖c_j‖ t^j ≤ j! K t^(m+1)`; writing `m + 1 = j + k` with `k ≥ 1` and letting `t → 0` gives `c_j = 0`. -/
private theorem slowCore_iteratedDeriv_eq_zero {r K : ℝ} (hr : 0 < r) (hK0 : 0 ≤ K) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) (m : ℕ)
    (hK : ∀ h ∈ Metric.ball (0 : ℂ) r, ‖f h‖ ≤ K * ‖h‖ ^ (m + 1)) {j : ℕ} (hj : j ≤ m) :
    iteratedDeriv j f 0 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, m + 1 = j + k := ⟨m + 1 - j, by omega⟩
  have hk1 : k ≠ 0 := by omega
  have hbound : ∀ t : ℝ, 0 < t → t < r → ‖iteratedDeriv j f 0‖ ≤ j.factorial * K * t ^ k := by
    intro t ht0 htr
    have hball : ∀ h ∈ Metric.ball (0 : ℂ) t, ‖f h‖ ≤ K * t ^ (m + 1) := by
      intro h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hh' : h ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      exact (hK h hh').trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh.le _) hK0)
    have hanal : AnalyticOnNhd ℂ (fun Z : ComplexSpace 0 × ℂ => f Z.2)
        (Metric.ball 0 1 ×ˢ Metric.ball 0 t) :=
      fun Z hZ => (hf Z.2 (Metric.ball_subset_ball htr.le hZ.2)).comp analyticAt_snd
    have hC : ‖iteratedDeriv j f 0 / (j.factorial : ℂ)‖ ≤ K * t ^ (m + 1) / t ^ j :=
      (Hilbert16.OneRateLayers.slice_taylor_bounds (n := 0) (ρ := 1) ht0
        (g := fun Z : ComplexSpace 0 × ℂ => f Z.2) hanal (fun Z hZ => hball Z.2 hZ.2)).2.1 j
        (0 : ComplexSpace 0) (Metric.mem_ball_self one_pos)
    have hnorm : ‖iteratedDeriv j f 0 / (j.factorial : ℂ)‖ = ‖iteratedDeriv j f 0‖ / (j.factorial : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
    rw [hnorm] at hC
    have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
    have h2 := (div_le_iff₀ hfac).1 hC
    have h3 : ‖iteratedDeriv j f 0‖ * t ^ j ≤ j.factorial * (K * t ^ (m + 1)) := by
      calc ‖iteratedDeriv j f 0‖ * t ^ j ≤ (K * t ^ (m + 1) / t ^ j * j.factorial) * t ^ j :=
            mul_le_mul_of_nonneg_right h2 (pow_pos ht0 j).le
        _ = j.factorial * (K * t ^ (m + 1)) := by
            field_simp
    rw [hk, pow_add] at h3
    have hpos : 0 < t ^ j := pow_pos ht0 j
    have h4 : ‖iteratedDeriv j f 0‖ * t ^ j ≤ (j.factorial * K * t ^ k) * t ^ j := by
      calc ‖iteratedDeriv j f 0‖ * t ^ j ≤ j.factorial * (K * (t ^ j * t ^ k)) := h3
        _ = (j.factorial * K * t ^ k) * t ^ j := by ring
    exact le_of_mul_le_mul_right h4 hpos
  have hlim : Filter.Tendsto (fun t : ℝ => (j.factorial : ℝ) * K * t ^ k) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ => (j.factorial : ℝ) * K * t ^ k) (nhds 0)
        (nhds ((j.factorial : ℝ) * K * 0 ^ k)) :=
      (continuous_const.mul (continuous_id.pow k)).tendsto 0
    rw [zero_pow hk1, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hnorm0 : ‖iteratedDeriv j f 0‖ ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr one_pos)] with t ht
    exact hbound t ht.1 (lt_of_lt_of_le ht.2 (min_le_left _ _))
  exact norm_le_zero_iff.mp hnorm0

/-- The `n`-th derivative at a point is additive for functions that are `C^n` there. -/
private theorem slowCore_iteratedDeriv_sub {f g : ℂ → ℂ} {x : ℂ} {n : ℕ} (hf : ContDiffAt ℂ n f x)
    (hg : ContDiffAt ℂ n g x) :
    iteratedDeriv n (fun y => f y - g y) x = iteratedDeriv n f x - iteratedDeriv n g x := by
  have h := iteratedFDeriv_sub_apply (𝕜 := ℂ) (i := n) hf hg
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [show (fun y => f y - g y) = f - g from rfl, h]
  simp

/-- **Locality of Taylor coefficients**: two one-variable functions analytic on a disc and differing by
`O(‖h‖ ^ (m + 1))` near `0` have equal derivatives of order `j ≤ m` at `0`. -/
private theorem slowCore_iteratedDeriv_eq_of_norm_sub_le {r K : ℝ} (hr : 0 < r) (hK0 : 0 ≤ K)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 r))
    (m : ℕ) (hK : ∀ h ∈ Metric.ball (0 : ℂ) r, ‖f h - g h‖ ≤ K * ‖h‖ ^ (m + 1)) {j : ℕ} (hj : j ≤ m) :
    iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hdiff : AnalyticOnNhd ℂ (fun y => f y - g y) (Metric.ball 0 r) :=
    fun y hy => (hf y hy).sub (hg y hy)
  have h0 := slowCore_iteratedDeriv_eq_zero hr hK0 hdiff m
    (fun h hh => by simpa using hK h hh) hj
  rw [slowCore_iteratedDeriv_sub (n := j) (hf 0 hz).contDiffAt (hg 0 hz).contDiffAt] at h0
  exact sub_eq_zero.mp h0

/-- Taylor coefficients are additive: the coefficient of a difference of analytic functions is the difference of
the coefficients (uniqueness of multi-index power series, as in `smallTaylorCoeff_finset_sum`). -/
private theorem smallTaylorCoeff_sub_analytic {a p : ℕ} {f g : (Fin p → ℂ) × ComplexSpace a → ℂ}
    {w : ComplexSpace a} {R : ℝ} (hR : 0 < R)
    (hf : ∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ R) → AnalyticAt ℂ f y)
    (hg : ∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ R) → AnalyticAt ℂ g y)
    (β : Fin p → ℕ) :
    smallTaylorCoeff (fun y => f y - g y) (0, w) β =
      smallTaylorCoeff f (0, w) β - smallTaylorCoeff g (0, w) β := by
  have hfg : ∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ R) →
      AnalyticAt ℂ (fun y => f y - g y) y := fun y hy hj => (hf y hy hj).sub (hg y hy hj)
  have hd : (fun γ : Fin p → ℕ => smallTaylorCoeff (fun y => f y - g y) (0, w) γ -
      (smallTaylorCoeff f (0, w) γ - smallTaylorCoeff g (0, w) γ)) = 0 := by
    apply Hilbert16.OneRateLayers.multiIndexSeries_eq_zero (m := p) hR
    intro X hX
    have hXj : ∀ j, ‖X j‖ < R := (pi_norm_lt_iff hR).1 hX
    have h1 := slowCore_hasSum_expansion hR hfg X hXj
    have h2 := (slowCore_hasSum_expansion hR hf X hXj).sub (slowCore_hasSum_expansion hR hg X hXj)
    have h4 : HasSum (fun γ : Fin p → ℕ =>
        smallTaylorCoeff (fun y => f y - g y) (0, w) γ * ∏ j, X j ^ γ j -
          (smallTaylorCoeff f (0, w) γ * ∏ j, X j ^ γ j - smallTaylorCoeff g (0, w) γ * ∏ j, X j ^ γ j))
        ((f (X, w) - g (X, w)) - (f (X, w) - g (X, w))) := h1.sub h2
    rw [sub_self] at h4
    convert h4 using 1
    funext γ
    simp only [fastMonomial]
    ring
  have hc := congrFun hd β
  simp only [Pi.zero_apply] at hc
  rw [sub_eq_zero] at hc
  exact hc

/-- **Comparison of coefficients.** Four functions of the small arguments, each analytic on the polydisc of radius `ρ`
about `(0, w)`, with consecutive differences bounded by `E1`, `E2` on the polydisc and `‖Ψt - H‖ ≤ K ‖v 0‖ ^ N` (`α 0 < N`).
Then the Taylor coefficients of `Ψ` and `Φ` of order `α` differ by at most `(E1 + E2 + E4) / ρ ^ |α|`. -/
private theorem slowCore_coef_compare {a : ℕ} {w : ComplexSpace a} {ρ : ℝ} (hρ : 0 < ρ) (α : Fin 2 → ℕ)
    {N : ℕ} (hα : α 0 < N) {Ψ Ψf Ψt H Φ : (Fin 2 → ℂ) × ComplexSpace a → ℂ} {E1 E2 K E4 : ℝ}
    (hK0 : 0 ≤ K)
    (hΨ : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) → AnalyticAt ℂ Ψ y)
    (hΨf : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) → AnalyticAt ℂ Ψf y)
    (hΨt : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) → AnalyticAt ℂ Ψt y)
    (hH : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) → AnalyticAt ℂ H y)
    (hΦ : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) → AnalyticAt ℂ Φ y)
    (h1 : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) → ‖Ψ y - Ψf y‖ ≤ E1)
    (h2 : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) → ‖Ψf y - Ψt y‖ ≤ E2)
    (h3 : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      ‖Ψt y - H y‖ ≤ K * ‖y.1 0‖ ^ N)
    (h4 : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) → ‖H y - Φ y‖ ≤ E4) :
    ‖smallTaylorCoeff Ψ (0, w) α - smallTaylorCoeff Φ (0, w) α‖ ≤ (E1 + E2 + E4) / ρ ^ (∑ j, α j) := by
  -- telescoping decomposition of the difference of the coefficients
  have htel : smallTaylorCoeff Ψ (0, w) α - smallTaylorCoeff Φ (0, w) α =
      smallTaylorCoeff (fun y => Ψ y - Ψf y) (0, w) α + smallTaylorCoeff (fun y => Ψf y - Ψt y) (0, w) α +
        smallTaylorCoeff (fun y => Ψt y - H y) (0, w) α + smallTaylorCoeff (fun y => H y - Φ y) (0, w) α := by
    rw [smallTaylorCoeff_sub_analytic hρ hΨ hΨf α, smallTaylorCoeff_sub_analytic hρ hΨf hΨt α,
      smallTaylorCoeff_sub_analytic hρ hΨt hH α, smallTaylorCoeff_sub_analytic hρ hH hΦ α]
    ring
  -- the jet term: vanishing by the flatness lemma
  have hz : smallTaylorCoeff (fun y => Ψt y - H y) (0, w) α = 0 :=
    smallTaylorCoeff_eq_zero_of_norm_le_pow hρ hK0 (0 : Fin 2) (fun y hy hj => (hΨt y hy hj).sub (hH y hy hj))
      (fun y hy hj => h3 y hy hj) hα
  -- Cauchy bounds for the other three
  have hC1 := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc (c := (0, w)) (ρ := ρ) (M := E1) hρ
    (fun y hy hj => ⟨(hΨ y (by simpa using hy) (fun j => by simpa using hj j)).sub
        (hΨf y (by simpa using hy) (fun j => by simpa using hj j)),
      h1 y (by simpa using hy) (fun j => by simpa using hj j)⟩) α
  have hC2 := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc (c := (0, w)) (ρ := ρ) (M := E2) hρ
    (fun y hy hj => ⟨(hΨf y (by simpa using hy) (fun j => by simpa using hj j)).sub
        (hΨt y (by simpa using hy) (fun j => by simpa using hj j)),
      h2 y (by simpa using hy) (fun j => by simpa using hj j)⟩) α
  have hC4 := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc (c := (0, w)) (ρ := ρ) (M := E4) hρ
    (fun y hy hj => ⟨(hH y (by simpa using hy) (fun j => by simpa using hj j)).sub
        (hΦ y (by simpa using hy) (fun j => by simpa using hj j)),
      h4 y (by simpa using hy) (fun j => by simpa using hj j)⟩) α
  rw [htel, hz, add_zero]
  calc ‖smallTaylorCoeff (fun y => Ψ y - Ψf y) (0, w) α + smallTaylorCoeff (fun y => Ψf y - Ψt y) (0, w) α +
        smallTaylorCoeff (fun y => H y - Φ y) (0, w) α‖
      ≤ ‖smallTaylorCoeff (fun y => Ψ y - Ψf y) (0, w) α + smallTaylorCoeff (fun y => Ψf y - Ψt y) (0, w) α‖ +
          ‖smallTaylorCoeff (fun y => H y - Φ y) (0, w) α‖ := norm_add_le _ _
    _ ≤ (‖smallTaylorCoeff (fun y => Ψ y - Ψf y) (0, w) α‖ + ‖smallTaylorCoeff (fun y => Ψf y - Ψt y) (0, w) α‖) +
          ‖smallTaylorCoeff (fun y => H y - Φ y) (0, w) α‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ E1 / ρ ^ (∑ j, α j) + E2 / ρ ^ (∑ j, α j) + E4 / ρ ^ (∑ j, α j) :=
        add_le_add (add_le_add hC1 hC2) hC4
    _ = (E1 + E2 + E4) / ρ ^ (∑ j, α j) := by ring

/-- The zero-th slot of the outer series: the small arguments `v` with the bounded arguments `ζ'`. -/
private def slowCoreZeta (ζ' : Fin 3 → ℂ) (v : Fin 2 → ℂ) : Fin 5 → ℂ :=
  ![v 0, v 1, ζ' 0, ζ' 1, ζ' 2]

/-- The inner kernels at the infinite anchor: the profile polynomial of degree `< N` in the small argument `z`. -/
private def slowCoreUN (T : SlowChargeTerm d r θ₀ α₀ room upper) (q : ℂ) (N : ℕ) (w : ComplexSpace a) (z : ℂ) :
    ComplexSpace T.slots :=
  fun i => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * z ^ l

/-- The inner kernels of the formal fringe at `σ`, truncated at order `J`, at the small argument `z`. -/
private def slowCoreUJ (T : SlowChargeTerm d r θ₀ α₀ room upper) (J : ℕ) (σ : ℂ) (w : ComplexSpace a) (z : ℂ) :
    ComplexSpace T.slots :=
  fun i => ∑ l ∈ Finset.range J, (T.inner i).innerFormal l z w * σ ^ l

/-- The Taylor-jet approximation of the inner kernels: the jets of order `< N` in `z` of the formal inner kernels,
summed over the `σ`-powers `s ^ m` with `m < J`. -/
private def slowCoreUt (T : SlowChargeTerm d r θ₀ α₀ room upper) (J N : ℕ) (s : ℂ) (w : ComplexSpace a) (z : ℂ) :
    ComplexSpace T.slots :=
  fun i => ∑ m ∈ Finset.range J, s ^ m * ∑ l ∈ Finset.range N,
    (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 / (l.factorial : ℂ)) * z ^ l

/-- Analyticity of one outer formal coefficient composed with analytic arguments at a point where the arguments
lie in the domain of `outerFormal_analytic`. -/
private theorem slowCore_outerFormal_analyticAt {a m : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (O : SlowChargeOuterSlots m r θ₀ α₀ room upper) (jQ k : ℕ) {y : X}
    {ζf : X → Fin 5 → ℂ} {wf : X → ComplexSpace a} {uf : X → ComplexSpace m}
    (hζ : AnalyticAt ℂ ζf y) (hw : AnalyticAt ℂ wf y) (hu : AnalyticAt ℂ uf y)
    (hz : ζf y ∈ Metric.ball (0 : Fin 5 → ℂ) O.formalRadius) (hwy : wf y ∈ room)
    (huy : uf y ∈ Metric.ball O.center O.radius) :
    AnalyticAt ℂ (fun x => O.outerFormal jQ k (ζf x) (wf x) (uf x)) y := by
  have hA := O.outerFormal_analytic jQ k (ζf y, (wf y, uf y))
    (Set.mk_mem_prod hz (Set.mk_mem_prod hwy huy))
  exact AnalyticAt.comp (f := fun x => (ζf x, (wf x, uf x)))
    (g := fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace m => O.outerFormal jQ k p.1 p.2.1 p.2.2)
    hA (hζ.prod (hw.prod hu))

/-- Analyticity of the infinite-anchor outer coefficient composed with analytic arguments. -/
private theorem slowCore_outer_analyticAt {a m : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (O : SlowChargeOuterSlots m r θ₀ α₀ room upper) (jQ : ℕ) {q : ℂ} {y : X}
    {ζf : X → Fin 5 → ℂ} {wf : X → ComplexSpace a} {uf : X → ComplexSpace m}
    (hζ : AnalyticAt ℂ ζf y) (hw : AnalyticAt ℂ wf y) (hu : AnalyticAt ℂ uf y)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hz : ζf y ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r))
    (hwy : wf y ∈ room) (huy : uf y ∈ Metric.ball O.center O.radius) :
    AnalyticAt ℂ (fun x => O.outer jQ q (ζf x) (wf x) (uf x)) y := by
  have hA := O.outer_analytic jQ (q, (ζf y, (wf y, uf y)))
    (Set.mk_mem_prod hq (Set.mk_mem_prod hz (Set.mk_mem_prod hwy huy)))
  exact AnalyticAt.comp (f := fun x => (q, (ζf x, (wf x, uf x))))
    (g := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace m => O.outer jQ p.1 p.2.1 p.2.2.1 p.2.2.2)
    hA (analyticAt_const.prod (hζ.prod (hw.prod hu)))

/-- Taylor coefficients commute with a constant factor. -/
private theorem smallTaylorCoeff_const_mul {a p : ℕ} {f : (Fin p → ℂ) × ComplexSpace a → ℂ} {w : ComplexSpace a}
    {R : ℝ} (hR : 0 < R) (c : ℂ)
    (hf : ∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ R) → AnalyticAt ℂ f y)
    (β : Fin p → ℕ) :
    smallTaylorCoeff (fun y => c * f y) (0, w) β = c * smallTaylorCoeff f (0, w) β := by
  have hcf : ∀ y : (Fin p → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ R) →
      AnalyticAt ℂ (fun y => c * f y) y := fun y hy hj => analyticAt_const.mul (hf y hy hj)
  have hd : (fun γ : Fin p → ℕ => smallTaylorCoeff (fun y => c * f y) (0, w) γ -
      c * smallTaylorCoeff f (0, w) γ) = 0 := by
    apply Hilbert16.OneRateLayers.multiIndexSeries_eq_zero (m := p) hR
    intro X hX
    have hXj : ∀ j, ‖X j‖ < R := (pi_norm_lt_iff hR).1 hX
    have h1 := slowCore_hasSum_expansion hR hcf X hXj
    have h2 := (slowCore_hasSum_expansion hR hf X hXj).mul_left c
    have h4 : HasSum (fun γ : Fin p → ℕ =>
        smallTaylorCoeff (fun y => c * f y) (0, w) γ * ∏ j, X j ^ γ j -
          c * (smallTaylorCoeff f (0, w) γ * ∏ j, X j ^ γ j))
        (c * f (X, w) - c * f (X, w)) := h1.sub h2
    rw [sub_self] at h4
    convert h4 using 1
    funext γ
    simp only [fastMonomial]
    ring
  have hc := congrFun hd β
  simp only [Pi.zero_apply] at hc
  exact sub_eq_zero.mp hc

/-- **Analyticity of the jets in the ordinary variable.** If `Γ` is analytic near `(0, w0)`, the `l`-th derivative
at `0` of `z ↦ Γ (z, w)` is analytic in `w` near `w0`. Proof: on an open neighbourhood of `(0, w0)` the derivative
in `z` is the joint derivative `iteratedFDeriv` in the direction `(1, 0)` (`formalAnalytic_deriv_eq_joint`), which is
analytic by composition with the evaluation at that direction. -/
private theorem slowCore_jet_analyticAt {a : ℕ} {Γ : ℂ × ComplexSpace a → ℂ} {w0 : ComplexSpace a}
    (hΓ : AnalyticAt ℂ Γ ((0 : ℂ), w0)) (l : ℕ) :
    AnalyticAt ℂ (fun w : ComplexSpace a => iteratedDeriv l (fun z => Γ (z, w)) 0) w0 := by
  obtain ⟨O, hOan, hOopen, hx0⟩ := eventually_nhds_iff.1 hΓ.eventually_analyticAt
  have hOA : AnalyticOnNhd ℂ Γ O := hOan
  have hCD : ContDiffOn ℂ (l : WithTop ℕ∞) Γ O := hOA.contDiffOn hOopen.uniqueDiffOn
  have hV : IsOpen ((fun w : ComplexSpace a => ((0 : ℂ), w)) ⁻¹' O) :=
    hOopen.preimage (continuous_const.prodMk continuous_id)
  have hI : AnalyticAt ℂ (iteratedFDeriv ℂ l Γ) ((0 : ℂ), w0) := hOA.iteratedFDeriv l _ hx0
  have hpair : AnalyticAt ℂ (fun w : ComplexSpace a => ((0 : ℂ), w)) w0 := analyticAt_const.prod analyticAt_id
  have hev : AnalyticAt ℂ (fun g : ContinuousMultilinearMap ℂ (fun _ : Fin l => ℂ × ComplexSpace a) ℂ =>
      g (fun _ => ((1 : ℂ), (0 : ComplexSpace a)))) (iteratedFDeriv ℂ l Γ ((0 : ℂ), w0)) :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin l => ℂ × ComplexSpace a) ℂ
      (fun _ => ((1 : ℂ), (0 : ComplexSpace a)))).analyticAt _
  have hfin : AnalyticAt ℂ (fun w : ComplexSpace a =>
      iteratedFDeriv ℂ l Γ ((0 : ℂ), w) (fun _ => ((1 : ℂ), (0 : ComplexSpace a)))) w0 :=
    AnalyticAt.comp (g := fun g : ContinuousMultilinearMap ℂ (fun _ : Fin l => ℂ × ComplexSpace a) ℂ =>
        g (fun _ => ((1 : ℂ), (0 : ComplexSpace a))))
      (f := fun w : ComplexSpace a => iteratedFDeriv ℂ l Γ ((0 : ℂ), w)) hev
      (AnalyticAt.comp (g := iteratedFDeriv ℂ l Γ) (f := fun w : ComplexSpace a => ((0 : ℂ), w)) hI hpair)
  have hev2 : (fun w : ComplexSpace a => iteratedDeriv l (fun z => Γ (z, w)) 0) =ᶠ[nhds w0]
      (fun w : ComplexSpace a =>
        iteratedFDeriv ℂ l Γ ((0 : ℂ), w) (fun _ => ((1 : ℂ), (0 : ComplexSpace a)))) := by
    filter_upwards [hV.mem_nhds (show w0 ∈ (fun w : ComplexSpace a => ((0 : ℂ), w)) ⁻¹' O from hx0)] with w hw
    exact formalAnalytic_deriv_eq_joint hOopen hCD hw (n := l) le_rfl
  exact hfin.congr hev2.symm

/-- The zero-th slot map of the small arguments is analytic. -/
private theorem slowCoreZeta_analyticAt {a : ℕ} (ζ' : Fin 3 → ℂ) (y : (Fin 2 → ℂ) × ComplexSpace a) :
    AnalyticAt ℂ (fun x : (Fin 2 → ℂ) × ComplexSpace a => slowCoreZeta ζ' x.1) y := by
  refine analyticAt_pi_iff.2 (fun j => ?_)
  fin_cases j
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt y.1).comp analyticAt_fst
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt y.1).comp analyticAt_fst
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const

/-- The infinite-anchor profile polynomial is analytic in the small argument and the ordinary argument. -/
private theorem slowCoreUN_analyticAt (T : SlowChargeTerm d r θ₀ α₀ room upper) (q : ℂ) (N : ℕ)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) {y : (Fin 2 → ℂ) × ComplexSpace a} (hy : y.2 ∈ room) :
    AnalyticAt ℂ (fun x : (Fin 2 → ℂ) × ComplexSpace a => slowCoreUN T q N x.2 (x.1 0)) y := by
  refine analyticAt_pi_iff.2 (fun i => ?_)
  refine Finset.analyticAt_fun_sum _ (fun l _ => ?_)
  have hw : AnalyticAt ℂ (fun x : (Fin 2 → ℂ) × ComplexSpace a => (T.inner i).innerInfinite l q x.2) y := by
    have hA := (T.inner i).innerInfinite_analytic l (q, y.2) (Set.mk_mem_prod hq hy)
    exact AnalyticAt.comp (f := fun x : (Fin 2 → ℂ) × ComplexSpace a => (q, x.2))
      (g := fun p : ℂ × ComplexSpace a => (T.inner i).innerInfinite l p.1 p.2) hA
      (analyticAt_const.prod analyticAt_snd)
  have hz : AnalyticAt ℂ (fun x : (Fin 2 → ℂ) × ComplexSpace a => (x.1 0) ^ l) y :=
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt y.1).comp analyticAt_fst).pow l
  exact hw.mul hz

/-- The formal inner kernels at the truncation `J` are analytic at points with small argument in the formal disc and
ordinary argument in the room. -/
private theorem slowCoreUJ_analyticAt (T : SlowChargeTerm d r θ₀ α₀ room upper) (J : ℕ) (σ : ℂ)
    {y : (Fin 2 → ℂ) × ComplexSpace a} (hy : y.2 ∈ room) (hz : y.1 0 ∈ Metric.ball (0 : ℂ) (T.outer.formalRadius)) :
    AnalyticAt ℂ (fun x : (Fin 2 → ℂ) × ComplexSpace a => slowCoreUJ T J σ x.2 (x.1 0)) y := by
  refine analyticAt_pi_iff.2 (fun i => ?_)
  refine Finset.analyticAt_fun_sum _ (fun l _ => ?_)
  have hzi : y.1 0 ∈ Metric.ball (0 : ℂ) ((T.inner i).formalRadius) :=
    Metric.ball_subset_ball (T.formalRadius_le i) hz
  have hA := (T.inner i).innerFormal_analytic l (y.1 0, y.2) (Set.mk_mem_prod hzi hy)
  have hA' : AnalyticAt ℂ (fun x : (Fin 2 → ℂ) × ComplexSpace a => (T.inner i).innerFormal l (x.1 0) x.2) y :=
    AnalyticAt.comp (f := fun x : (Fin 2 → ℂ) × ComplexSpace a => (x.1 0, x.2))
      (g := fun p : ℂ × ComplexSpace a => (T.inner i).innerFormal l p.1 p.2) hA
      ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt y.1).comp analyticAt_fst).prod
        analyticAt_snd)
  exact hA'.mul analyticAt_const

/-- The jet approximation of the inner kernels is analytic in the small argument and the ordinary argument (the jets
are analytic in the ordinary argument by `slowCore_jet_analyticAt`). -/
private theorem slowCoreUt_analyticAt (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (J N : ℕ) (s : ℂ)
    {y : (Fin 2 → ℂ) × ComplexSpace a} (hy : y.2 ∈ room) :
    AnalyticAt ℂ (fun x : (Fin 2 → ℂ) × ComplexSpace a => slowCoreUt T J N s x.2 (x.1 0)) y := by
  refine analyticAt_pi_iff.2 (fun i => ?_)
  refine Finset.analyticAt_fun_sum _ (fun m _ => ?_)
  refine analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_sum _ (fun l _ => ?_)
  have h0 : ((0 : ℂ), y.2) ∈ Metric.ball (0 : ℂ) (T.inner i).formalRadius ×ˢ room :=
    Set.mk_mem_prod (Metric.mem_ball_self (by linarith [(T.inner i).formalRadius_gt])) hy
  have hΓ : AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => (T.inner i).innerFormal m p.1 p.2) ((0 : ℂ), y.2) :=
    (T.inner i).innerFormal_analytic m _ h0
  have hJ : AnalyticAt ℂ (fun w : ComplexSpace a =>
      iteratedDeriv l (fun z => (T.inner i).innerFormal m z w) 0 / (l.factorial : ℂ)) y.2 :=
    (slowCore_jet_analyticAt hΓ l).div analyticAt_const (by exact_mod_cast Nat.factorial_ne_zero l)
  have hJy : AnalyticAt ℂ (fun x : (Fin 2 → ℂ) × ComplexSpace a =>
      iteratedDeriv l (fun z => (T.inner i).innerFormal m z x.2) 0 / (l.factorial : ℂ)) y :=
    hJ.comp analyticAt_snd
  have hz : AnalyticAt ℂ (fun x : (Fin 2 → ℂ) × ComplexSpace a => (x.1 0) ^ l) y :=
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt y.1).comp analyticAt_fst).pow l
  exact hJy.mul hz

/-- The outer series of the infinite anchor with the infinite profile polynomial (the infinite-anchor side). -/
private def slowCorePsi (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (N : ℕ)
    (x : (Fin 2 → ℂ) × ComplexSpace a) : ℂ :=
  T.outer.outer jQ q (slowCoreZeta ζ' x.1) x.2 (slowCoreUN T q N x.2 (x.1 0))

/-- The partial sum of the outer formal series at the infinite profile polynomial, truncated at order `J`. -/
private def slowCorePsf (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ J : ℕ) (q s : ℂ) (ζ' : Fin 3 → ℂ) (N : ℕ)
    (x : (Fin 2 → ℂ) × ComplexSpace a) : ℂ :=
  ∑ k ∈ Finset.range J, T.outer.outerFormal jQ k (slowCoreZeta ζ' x.1) x.2 (slowCoreUN T q N x.2 (x.1 0)) * s ^ k

/-- The partial sum of the outer formal series at the jet approximation of the inner kernels. -/
private def slowCorePsft (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ J N : ℕ) (s : ℂ) (ζ' : Fin 3 → ℂ)
    (x : (Fin 2 → ℂ) × ComplexSpace a) : ℂ :=
  ∑ k ∈ Finset.range J, T.outer.outerFormal jQ k (slowCoreZeta ζ' x.1) x.2 (slowCoreUt T J N s x.2 (x.1 0)) * s ^ k

/-- The partial sum of the outer formal series at the formal inner kernels `U_J(v, s)`. -/
private def slowCoreH (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ J : ℕ) (s : ℂ) (ζ' : Fin 3 → ℂ)
    (x : (Fin 2 → ℂ) × ComplexSpace a) : ℂ :=
  ∑ k ∈ Finset.range J, T.outer.outerFormal jQ k (slowCoreZeta ζ' x.1) x.2 (slowCoreUJ T J s x.2 (x.1 0)) * s ^ k

/-- The sum of the formal coefficient series of the small arguments, weighted by `s ^ m`. -/
private def slowCorePhi (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ J : ℕ) (s : ℂ) (ζ' : Fin 3 → ℂ)
    (x : (Fin 2 → ℂ) × ComplexSpace a) : ℂ :=
  ∑ m ∈ Finset.range J, s ^ m * T.formalSeries jQ m (slowCoreZeta ζ' x.1, x.2)

private theorem slowCorePsi_analyticAt (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ)
    (N : ℕ) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) {y : (Fin 2 → ℂ) × ComplexSpace a}
    (hz : slowCoreZeta ζ' y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r)) (hy : y.2 ∈ room)
    (hu : slowCoreUN T q N y.2 (y.1 0) ∈ Metric.ball T.outer.center T.outer.radius) :
    AnalyticAt ℂ (slowCorePsi T jQ q ζ' N) y :=
  slowCore_outer_analyticAt T.outer jQ (slowCoreZeta_analyticAt ζ' y) analyticAt_snd
    (slowCoreUN_analyticAt T q N hq hy) hq hz hy hu

private theorem slowCorePsf_analyticAt (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ J N : ℕ) (q s : ℂ)
    (ζ' : Fin 3 → ℂ) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) {y : (Fin 2 → ℂ) × ComplexSpace a}
    (hz : slowCoreZeta ζ' y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius) (hy : y.2 ∈ room)
    (hu : slowCoreUN T q N y.2 (y.1 0) ∈ Metric.ball T.outer.center T.outer.radius) :
    AnalyticAt ℂ (slowCorePsf T jQ J q s ζ' N) y := by
  unfold slowCorePsf
  refine Finset.analyticAt_fun_sum _ (fun k _ => ?_)
  exact (slowCore_outerFormal_analyticAt T.outer jQ k (slowCoreZeta_analyticAt ζ' y) analyticAt_snd
    (slowCoreUN_analyticAt T q N hq hy) hz hy hu).mul analyticAt_const

private theorem slowCorePsft_analyticAt (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ J N : ℕ)
    (s : ℂ) (ζ' : Fin 3 → ℂ) {y : (Fin 2 → ℂ) × ComplexSpace a}
    (hz : slowCoreZeta ζ' y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius) (hy : y.2 ∈ room)
    (hu : slowCoreUt T J N s y.2 (y.1 0) ∈ Metric.ball T.outer.center T.outer.radius) :
    AnalyticAt ℂ (slowCorePsft T jQ J N s ζ') y := by
  unfold slowCorePsft
  refine Finset.analyticAt_fun_sum _ (fun k _ => ?_)
  exact (slowCore_outerFormal_analyticAt T.outer jQ k (slowCoreZeta_analyticAt ζ' y) analyticAt_snd
    (slowCoreUt_analyticAt hr T J N s hy) hz hy hu).mul analyticAt_const

private theorem slowCoreH_analyticAt (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ J : ℕ) (s : ℂ)
    (ζ' : Fin 3 → ℂ) {y : (Fin 2 → ℂ) × ComplexSpace a}
    (hz : slowCoreZeta ζ' y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius) (hy : y.2 ∈ room)
    (hz0 : y.1 0 ∈ Metric.ball (0 : ℂ) T.outer.formalRadius)
    (hu : slowCoreUJ T J s y.2 (y.1 0) ∈ Metric.ball T.outer.center T.outer.radius) :
    AnalyticAt ℂ (slowCoreH T jQ J s ζ') y := by
  unfold slowCoreH
  refine Finset.analyticAt_fun_sum _ (fun k _ => ?_)
  exact (slowCore_outerFormal_analyticAt T.outer jQ k (slowCoreZeta_analyticAt ζ' y) analyticAt_snd
    (slowCoreUJ_analyticAt T J s hy hz0) hz hy hu).mul analyticAt_const

/-- A geometric bound for the `J`-sums of the Gevrey factors: `∑_{k<J} G^k k! x^k ≤ 2` when `G J x ≤ 1/2`. -/
private theorem slowCore_factorial_geom (G x : ℝ) (J : ℕ) (hG : 0 ≤ G) (hx : 0 ≤ x)
    (hGx : G * ((J : ℝ) * x) ≤ 1 / 2) :
    ∑ k ∈ Finset.range J, G ^ k * (k.factorial : ℝ) * x ^ k ≤ 2 := by
  calc ∑ k ∈ Finset.range J, G ^ k * (k.factorial : ℝ) * x ^ k
      ≤ ∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ k := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hkJ : k ≤ J := (Finset.mem_range.mp hk).le
        have hfac : (k.factorial : ℝ) ≤ (J : ℝ) ^ k := by
          have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
          have h2 : (k : ℝ) ^ k ≤ (J : ℝ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hkJ) k
          exact h1.trans h2
        have hGk : 0 ≤ G ^ k := pow_nonneg hG k
        calc G ^ k * (k.factorial : ℝ) * x ^ k ≤ G ^ k * (J : ℝ) ^ k * x ^ k := by
              gcongr
          _ = (G * ((J : ℝ) * x)) ^ k := by rw [← mul_pow, ← mul_pow]; ring
          _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (mul_nonneg hG (mul_nonneg (Nat.cast_nonneg _) hx)) hGx k
    _ ≤ 2 := sum_geometric_two_le _

/-- The jet error of the infinite-anchor polynomial against the jet approximation: each slot is bounded by the
sum of the coefficient errors weighted by the powers of the small argument. -/
private theorem slowCore_jet_error (T : SlowChargeTerm d r θ₀ α₀ room upper) (J N : ℕ) (q s : ℂ)
    (w : ComplexSpace a) (z : ℂ) (ε : Fin T.slots → ℕ → ℝ)
    (hjet : ∀ i, ∀ l ∈ Finset.range N,
      ‖(T.inner i).innerInfinite l q w - ∑ m ∈ Finset.range J,
        s ^ m * (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 / (l.factorial : ℂ))‖ ≤ ε i l)
    (i : Fin T.slots) :
    ‖slowCoreUN T q N w z i - slowCoreUt T J N s w z i‖ ≤ ∑ l ∈ Finset.range N, ‖z‖ ^ l * ε i l := by
  have hswap : ∑ m ∈ Finset.range J, s ^ m * ∑ l ∈ Finset.range N,
      (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 / (l.factorial : ℂ)) * z ^ l =
      ∑ l ∈ Finset.range N, z ^ l * ∑ m ∈ Finset.range J,
        s ^ m * (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 / (l.factorial : ℂ)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun m _ => by ring))
  have hdiff : slowCoreUN T q N w z i - slowCoreUt T J N s w z i =
      ∑ l ∈ Finset.range N, z ^ l * ((T.inner i).innerInfinite l q w - ∑ m ∈ Finset.range J,
        s ^ m * (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 / (l.factorial : ℂ))) := by
    simp only [slowCoreUN, slowCoreUt]
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  rw [hdiff]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hjet i l hl) (pow_nonneg (norm_nonneg _) l)

/-- The `k`-th outer formal coefficient is Lipschitz in the inner argument on the closed ball of radius `3R/4`, with
constant `8 M / R`, `M = gevrey^(j+k+1) j! k!` (`outerFormal_bound`, `slowCore_lipschitz_on_ball`). -/
private theorem slowCore_outerFormal_lipschitz {m : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (O : SlowChargeOuterSlots m r θ₀ α₀ room upper) (j k : ℕ) {ζ : Fin 5 → ℂ} {w : ComplexSpace a}
    (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) O.formalRadius) (hw : w ∈ room) {x y : ComplexSpace m}
    (hx : x ∈ Metric.closedBall O.center (3 / 4 * O.radius))
    (hy : y ∈ Metric.closedBall O.center (3 / 4 * O.radius)) :
    ‖O.outerFormal j k ζ w x - O.outerFormal j k ζ w y‖ ≤
      8 * (O.gevrey ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ)) / O.radius * ‖x - y‖ := by
  have hρ : 0 < O.radius := O.radius_pos
  have hd : DifferentiableOn ℂ (fun u : ComplexSpace m => O.outerFormal j k ζ w u)
      (Metric.ball O.center O.radius) := by
    intro u hu
    have hA := O.outerFormal_analytic j k (ζ, (w, u))
      (Set.mk_mem_prod hζ (Set.mk_mem_prod hw hu))
    have hA' : AnalyticAt ℂ (fun u : ComplexSpace m => O.outerFormal j k ζ w u) u :=
      AnalyticAt.comp (f := fun u : ComplexSpace m => (ζ, (w, u)))
        (g := fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace m => O.outerFormal j k p.1 p.2.1 p.2.2) hA
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    exact hA'.differentiableAt.differentiableWithinAt
  have hM : ∀ u ∈ Metric.ball O.center O.radius,
      ‖O.outerFormal j k ζ w u‖ ≤ O.gevrey ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ) :=
    fun u hu => O.outerFormal_bound j k ζ w u hζ hw hu
  have hL := slowCore_lipschitz_on_ball (f := fun u : ComplexSpace m => O.outerFormal j k ζ w u)
    (c := O.center) (ρ := O.radius) (r0 := 3 / 4 * O.radius) hρ (by linarith) hd hM hx hy
  have hconst : 2 * (O.gevrey ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ)) / (O.radius - 3 / 4 * O.radius)
      = 8 * (O.gevrey ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ)) / O.radius := by
    field_simp
    ring
  rw [← hconst]
  exact hL

/-- **Lipschitz bound of the outer partial sums**: for the truncation `J` with `gevrey · J ‖s‖ ≤ 1/2`, the partial sum
`∑_{k<J} outerFormal_k(·) s^k` is `16 g^{j+1} j! / R`-Lipschitz on the closed ball of radius `3R/4`. -/
private theorem slowCore_outer_sum_lipschitz {m : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (O : SlowChargeOuterSlots m r θ₀ α₀ room upper) (jQ J : ℕ) (s : ℂ) {ζ : Fin 5 → ℂ}
    {w : ComplexSpace a} (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) O.formalRadius) (hw : w ∈ room)
    (hsJ : O.gevrey * ((J : ℝ) * ‖s‖) ≤ 1 / 2) {x y : ComplexSpace m}
    (hx : x ∈ Metric.closedBall O.center (3 / 4 * O.radius))
    (hy : y ∈ Metric.closedBall O.center (3 / 4 * O.radius)) :
    ‖∑ k ∈ Finset.range J, O.outerFormal jQ k ζ w x * s ^ k -
        ∑ k ∈ Finset.range J, O.outerFormal jQ k ζ w y * s ^ k‖ ≤
      16 * O.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / O.radius * ‖x - y‖ := by
  have hg : 1 ≤ O.gevrey := O.one_le_gevrey
  have hR : 0 < O.radius := O.radius_pos
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range J,
      ‖O.outerFormal jQ k ζ w x * s ^ k - O.outerFormal jQ k ζ w y * s ^ k‖ ≤
        (8 * O.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / O.radius * ‖x - y‖) *
          (O.gevrey ^ k * (k.factorial : ℝ) * ‖s‖ ^ k) := by
    intro k _
    have hL := slowCore_outerFormal_lipschitz O jQ k hζ hw hx hy
    rw [← sub_mul, norm_mul, norm_pow]
    have hsum : 8 * (O.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ)) / O.radius * ‖x - y‖ *
        ‖s‖ ^ k = (8 * O.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / O.radius * ‖x - y‖) *
          (O.gevrey ^ k * (k.factorial : ℝ) * ‖s‖ ^ k) := by
      rw [show jQ + k + 1 = (jQ + 1) + k by ring, pow_add]
      ring
    calc ‖O.outerFormal jQ k ζ w x - O.outerFormal jQ k ζ w y‖ * ‖s‖ ^ k
        ≤ (8 * (O.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ)) / O.radius * ‖x - y‖) *
            ‖s‖ ^ k := mul_le_mul_of_nonneg_right hL (pow_nonneg (norm_nonneg _) k)
      _ = _ := hsum
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range J, ‖O.outerFormal jQ k ζ w x * s ^ k - O.outerFormal jQ k ζ w y * s ^ k‖
      ≤ ∑ k ∈ Finset.range J, (8 * O.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / O.radius * ‖x - y‖) *
          (O.gevrey ^ k * (k.factorial : ℝ) * ‖s‖ ^ k) := Finset.sum_le_sum hterm
    _ = (8 * O.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / O.radius * ‖x - y‖) *
          ∑ k ∈ Finset.range J, O.gevrey ^ k * (k.factorial : ℝ) * ‖s‖ ^ k := by
        rw [Finset.mul_sum]
    _ ≤ (8 * O.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / O.radius * ‖x - y‖) * 2 := by
        refine mul_le_mul_of_nonneg_left (slowCore_factorial_geom O.gevrey ‖s‖ J (by linarith) (norm_nonneg _) hsJ)
          ?_
        have : (0 : ℝ) ≤ O.gevrey ^ (jQ + 1) := pow_nonneg (by linarith) _
        positivity
    _ = 16 * O.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / O.radius * ‖x - y‖ := by ring

/-- The formal inner kernels at the truncation `J ≥ 1` differ from their order-zero term by at most `2 G² J ‖s‖`, when
`G J ‖s‖ ≤ 1/2` and `G` bounds the inner Gevrey constants. -/
private theorem slowCore_UJ_sub_zero (T : SlowChargeTerm d r θ₀ α₀ room upper) (G : ℝ)
    (hGi : ∀ i, (T.inner i).gevrey ≤ G) (hG0 : 0 ≤ G) (J : ℕ) (hJ : 1 ≤ J) (s : ℂ) {z : ℂ}
    {w : ComplexSpace a} (hz : ‖z‖ < T.outer.formalRadius) (hw : w ∈ room) (i : Fin T.slots)
    (hs : G * ((J : ℝ) * ‖s‖) ≤ 1 / 2) :
    ‖slowCoreUJ T J s w z i - (T.inner i).innerFormal 0 z w‖ ≤ 2 * G ^ 2 * ((J : ℝ) * ‖s‖) := by
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  have hdiff : slowCoreUJ T (J' + 1) s w z i - (T.inner i).innerFormal 0 z w =
      ∑ l ∈ Finset.range J', (T.inner i).innerFormal (l + 1) z w * s ^ (l + 1) := by
    simp only [slowCoreUJ]
    rw [Finset.sum_range_succ']
    simp
  have hzi : ‖z‖ < (T.inner i).formalRadius := lt_of_lt_of_le hz (T.formalRadius_le i)
  have hgnn : ∀ l : ℕ, (0 : ℝ) ≤ (T.inner i).gevrey := fun _ => by linarith [(T.inner i).one_le_gevrey]
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  set x : ℝ := G * (((J' + 1 : ℕ) : ℝ) * ‖s‖) with hxdef
  have hx0 : 0 ≤ x := mul_nonneg hG0 (by positivity)
  have hxle : x ≤ 1 / 2 := hs
  have hterm : ∀ l ∈ Finset.range J', ‖(T.inner i).innerFormal (l + 1) z w * s ^ (l + 1)‖ ≤ G * x ^ (l + 1) := by
    intro l hl
    have hlJ : l + 1 ≤ J' + 1 := by
      have := Finset.mem_range.mp hl
      omega
    have hb := (T.inner i).innerFormal_bound (l + 1) z w hzi hw
    have hgi : (T.inner i).gevrey ^ (l + 1 + 1) ≤ G ^ (l + 1 + 1) :=
      pow_le_pow_left₀ (hgnn 0) (hGi i) _
    have hfac : ((l + 1).factorial : ℝ) ≤ (((J' + 1 : ℕ) : ℝ)) ^ (l + 1) := by
      have h1 : ((l + 1).factorial : ℝ) ≤ ((l + 1 : ℕ) : ℝ) ^ (l + 1) := by
        exact_mod_cast Nat.factorial_le_pow (l + 1)
      exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hlJ) _)
    rw [norm_mul, norm_pow]
    have hsn : 0 ≤ ‖s‖ := norm_nonneg s
    calc ‖(T.inner i).innerFormal (l + 1) z w‖ * ‖s‖ ^ (l + 1)
        ≤ (G ^ (l + 1 + 1) * ((l + 1).factorial : ℝ)) * ‖s‖ ^ (l + 1) := by
          refine mul_le_mul_of_nonneg_right (hb.trans ?_) (pow_nonneg hsn _)
          exact mul_le_mul_of_nonneg_right hgi (Nat.cast_nonneg _)
      _ ≤ (G ^ (l + 1 + 1) * (((J' + 1 : ℕ) : ℝ)) ^ (l + 1)) * ‖s‖ ^ (l + 1) := by
          gcongr
      _ = G * x ^ (l + 1) := by
          rw [hxdef]
          ring
  have hpow : ∀ l : ℕ, x ^ (l + 1) ≤ x * (1 / 2) ^ l := fun l => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxle l) hx0
  calc ∑ l ∈ Finset.range J', ‖(T.inner i).innerFormal (l + 1) z w * s ^ (l + 1)‖
      ≤ ∑ l ∈ Finset.range J', G * x ^ (l + 1) := Finset.sum_le_sum hterm
    _ ≤ ∑ l ∈ Finset.range J', G * x * (1 / 2 : ℝ) ^ l := by
        refine Finset.sum_le_sum (fun l _ => ?_)
        calc G * x ^ (l + 1) ≤ G * (x * (1 / 2) ^ l) := mul_le_mul_of_nonneg_left (hpow l) hG0
          _ = G * x * (1 / 2 : ℝ) ^ l := by ring
    _ = G * x * ∑ l ∈ Finset.range J', (1 / 2 : ℝ) ^ l := by rw [Finset.mul_sum]
    _ ≤ G * x * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (mul_nonneg hG0 hx0)
    _ = 2 * G ^ 2 * (((J' + 1 : ℕ) : ℝ) * ‖s‖) := by
        rw [hxdef]
        ring

/-- The jet approximation `Ũ` and the formal kernels `U_J` differ by `4 G (‖z‖ / R_f) ^ N` per slot, for
`‖z‖ ≤ R_f / 2` (`R_f` the outer formal radius): the Taylor remainder of order `N` of each `innerFormal_m` in the
small argument (`slowCore_one_variable_tail`), summed with the weights `s ^ m` (geometric, since `G J ‖s‖ ≤ 1/2`). -/
private theorem slowCore_Ut_error (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (G : ℝ)
    (hGi : ∀ i, (T.inner i).gevrey ≤ G) (hG0 : 0 ≤ G) (J N : ℕ) (s : ℂ) {z : ℂ} {w : ComplexSpace a}
    (hz : ‖z‖ ≤ T.outer.formalRadius / 2) (hw : w ∈ room) (hs : G * ((J : ℝ) * ‖s‖) ≤ 1 / 2) (i : Fin T.slots) :
    ‖slowCoreUt T J N s w z i - slowCoreUJ T J s w z i‖ ≤
      4 * G * (‖z‖ / T.outer.formalRadius) ^ N := by
  have hRf : 0 < T.outer.formalRadius := by linarith [T.outer.formalRadius_gt]
  have hdiff : slowCoreUt T J N s w z i - slowCoreUJ T J s w z i =
      ∑ m ∈ Finset.range J, s ^ m * ((∑ l ∈ Finset.range N,
        (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 / (l.factorial : ℂ)) * z ^ l) -
          (T.inner i).innerFormal m z w) := by
    simp only [slowCoreUt, slowCoreUJ]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  have hzi : ‖z‖ < (T.inner i).formalRadius := lt_of_le_of_lt hz (by linarith [T.outer.formalRadius_gt, (T.formalRadius_le i)])
  have hterm : ∀ m ∈ Finset.range J, ‖s ^ m * ((∑ l ∈ Finset.range N,
        (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 / (l.factorial : ℂ)) * z ^ l) -
          (T.inner i).innerFormal m z w)‖ ≤
      2 * G * (‖z‖ / T.outer.formalRadius) ^ N * (G ^ m * (m.factorial : ℝ) * ‖s‖ ^ m) := by
    intro m _
    have hanal : AnalyticOnNhd ℂ (fun x : ℂ => (T.inner i).innerFormal m x w) (Metric.ball 0 T.outer.formalRadius) := by
      intro x hx
      have hx' : x ∈ Metric.ball (0 : ℂ) (T.inner i).formalRadius :=
        Metric.ball_subset_ball (T.formalRadius_le i) hx
      have hA := (T.inner i).innerFormal_analytic m (x, w) (Set.mk_mem_prod hx' hw)
      exact AnalyticAt.comp (f := fun x : ℂ => (x, w))
        (g := fun p : ℂ × ComplexSpace a => (T.inner i).innerFormal m p.1 p.2) hA
        (analyticAt_id.prod analyticAt_const)
    have hbd : ∀ x ∈ Metric.ball (0 : ℂ) T.outer.formalRadius,
        ‖(fun x : ℂ => (T.inner i).innerFormal m x w) x‖ ≤ G ^ (m + 1) * (m.factorial : ℝ) := by
      intro x hx
      have hx' : ‖x‖ < (T.inner i).formalRadius := by
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact lt_of_lt_of_le hx (T.formalRadius_le i)
      have hb := (T.inner i).innerFormal_bound m x w hx' hw
      have hgle : (T.inner i).gevrey ^ (m + 1) ≤ G ^ (m + 1) :=
        pow_le_pow_left₀ (by linarith [(T.inner i).one_le_gevrey]) (hGi i) _
      exact (hb.trans (mul_le_mul_of_nonneg_right hgle (Nat.cast_nonneg _)))
    have hz2 : ‖z‖ ≤ T.outer.formalRadius / 2 := hz
    have htail := slowCore_one_variable_tail (r := T.outer.formalRadius) hRf hanal hbd N (h := z) hz2
    rw [norm_mul, norm_pow]
    have hdiff' : (∑ l ∈ Finset.range N,
        (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 / (l.factorial : ℂ)) * z ^ l) -
          (T.inner i).innerFormal m z w =
        -((fun x : ℂ => (T.inner i).innerFormal m x w) z -
          ∑ j ∈ Finset.range N, iteratedDeriv j (fun x : ℂ => (T.inner i).innerFormal m x w) 0 /
            (j.factorial : ℂ) * z ^ j) := by
      rw [neg_sub]
    rw [hdiff', norm_neg]
    have hpow : 0 ≤ ‖s‖ ^ m := pow_nonneg (norm_nonneg _) m
    calc ‖s‖ ^ m * ‖(fun x : ℂ => (T.inner i).innerFormal m x w) z -
          ∑ j ∈ Finset.range N, iteratedDeriv j (fun x : ℂ => (T.inner i).innerFormal m x w) 0 /
            (j.factorial : ℂ) * z ^ j‖
        ≤ ‖s‖ ^ m * (2 * (G ^ (m + 1) * (m.factorial : ℝ)) * (‖z‖ / T.outer.formalRadius) ^ N) :=
          mul_le_mul_of_nonneg_left (htail.trans (le_of_eq (by ring))) hpow
      _ = 2 * G * (‖z‖ / T.outer.formalRadius) ^ N * (G ^ m * (m.factorial : ℝ) * ‖s‖ ^ m) := by ring
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ Finset.range J, ‖s ^ m * ((∑ l ∈ Finset.range N,
        (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 / (l.factorial : ℂ)) * z ^ l) -
          (T.inner i).innerFormal m z w)‖
      ≤ ∑ m ∈ Finset.range J, 2 * G * (‖z‖ / T.outer.formalRadius) ^ N * (G ^ m * (m.factorial : ℝ) * ‖s‖ ^ m) :=
        Finset.sum_le_sum hterm
    _ = 2 * G * (‖z‖ / T.outer.formalRadius) ^ N * ∑ m ∈ Finset.range J, G ^ m * (m.factorial : ℝ) * ‖s‖ ^ m := by
        rw [Finset.mul_sum]
    _ ≤ 2 * G * (‖z‖ / T.outer.formalRadius) ^ N * 2 :=
        mul_le_mul_of_nonneg_left (slowCore_factorial_geom G ‖s‖ J hG0 (norm_nonneg _) hs) (by
          have : 0 ≤ ‖z‖ / T.outer.formalRadius := div_nonneg (norm_nonneg _) hRf.le
          positivity)
    _ = 4 * G * (‖z‖ / T.outer.formalRadius) ^ N := by ring

/-- The formal inner kernels at the truncation `J ≥ 1` lie in the closed ball of radius `3R/4` about the centre, under
`2 G² J ‖s‖ ≤ R/8` and `G J ‖s‖ ≤ 1/2` (`formal_mem` and `slowCore_UJ_sub_zero`). -/
private theorem slowCore_UJ_mem (T : SlowChargeTerm d r θ₀ α₀ room upper) (G : ℝ)
    (hGi : ∀ i, (T.inner i).gevrey ≤ G) (hG0 : 0 ≤ G) (J : ℕ) (hJ : 1 ≤ J) (s : ℂ) {z : ℂ}
    {w : ComplexSpace a} (hz : ‖z‖ < T.outer.formalRadius) (hw : w ∈ room)
    (hs : G * ((J : ℝ) * ‖s‖) ≤ 1 / 2) (hs2 : 2 * G ^ 2 * ((J : ℝ) * ‖s‖) ≤ T.outer.radius / 8) :
    slowCoreUJ T J s w z ∈ Metric.closedBall T.outer.center (3 / 4 * T.outer.radius) := by
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by linarith [T.outer.radius_pos])]
  intro i
  have h1 := T.formal_mem i z w hz hw
  have h2 := slowCore_UJ_sub_zero T G hGi hG0 J hJ s hz hw i hs
  have key : slowCoreUJ T J s w z i - T.outer.center i =
      (slowCoreUJ T J s w z i - (T.inner i).innerFormal 0 z w) +
        ((T.inner i).innerFormal 0 z w - T.outer.center i) := by ring
  rw [Pi.sub_apply, key]
  refine (norm_add_le _ _).trans ?_
  linarith [T.outer.radius_pos]

/-- The jet approximation of the inner kernels lies in the closed ball of radius `3R/4` about the centre, under the
conditions of `slowCore_UJ_mem` and `4 G (‖z‖ / R_f) ^ N ≤ R/8`. -/
private theorem slowCore_Ut_mem (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (G : ℝ)
    (hGi : ∀ i, (T.inner i).gevrey ≤ G) (hG0 : 0 ≤ G) (J N : ℕ) (hJ : 1 ≤ J) (s : ℂ) {z : ℂ}
    {w : ComplexSpace a} (hz : ‖z‖ ≤ T.outer.formalRadius / 2) (hw : w ∈ room)
    (hs : G * ((J : ℝ) * ‖s‖) ≤ 1 / 2) (hs2 : 2 * G ^ 2 * ((J : ℝ) * ‖s‖) ≤ T.outer.radius / 8)
    (hzs : 4 * G * (‖z‖ / T.outer.formalRadius) ^ N ≤ T.outer.radius / 8) :
    slowCoreUt T J N s w z ∈ Metric.closedBall T.outer.center (3 / 4 * T.outer.radius) := by
  have hz' : ‖z‖ < T.outer.formalRadius := lt_of_le_of_lt hz (by linarith [T.outer.formalRadius_gt])
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by linarith [T.outer.radius_pos])]
  intro i
  have h1 := T.formal_mem i z w hz' hw
  have h2 := slowCore_UJ_sub_zero T G hGi hG0 J hJ s hz' hw i hs
  have h3 := slowCore_Ut_error hr T G hGi hG0 J N s hz hw hs i
  have key : slowCoreUt T J N s w z i - T.outer.center i =
      (slowCoreUt T J N s w z i - slowCoreUJ T J s w z i) +
        ((slowCoreUJ T J s w z i - (T.inner i).innerFormal 0 z w) +
          ((T.inner i).innerFormal 0 z w - T.outer.center i)) := by ring
  rw [Pi.sub_apply, key]
  refine (norm_add_le _ _).trans ?_
  have hBC := norm_add_le (slowCoreUJ T J s w z i - (T.inner i).innerFormal 0 z w)
    ((T.inner i).innerFormal 0 z w - T.outer.center i)
  have h3' : ‖slowCoreUt T J N s w z i - slowCoreUJ T J s w z i‖ ≤ T.outer.radius / 8 :=
    h3.trans hzs
  linarith

/-- The infinite-anchor profile polynomial lies in the closed ball of radius `3R/4` about the centre for small
argument: its constant term is within `R/2` (`infinite_mem`), the higher terms are within `R/4` (the bounds `Cb`). -/
private theorem slowCore_UN_mem (T : SlowChargeTerm d r θ₀ α₀ room upper) (q : ℂ) (N' : ℕ)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) {w : ComplexSpace a} (hw : w ∈ room) {z : ℂ}
    (Cb : Fin T.slots → ℕ → ℝ) (hCb : ∀ i l, ‖(T.inner i).innerInfinite l q w‖ ≤ Cb i l)
    (hsm : ∀ i, ∑ l ∈ Finset.range N', Cb i (l + 1) * ‖z‖ ^ (l + 1) ≤ T.outer.radius / 4) :
    slowCoreUN T q (N' + 1) w z ∈ Metric.closedBall T.outer.center (3 / 4 * T.outer.radius) := by
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by linarith [T.outer.radius_pos])]
  intro i
  have hinf := T.infinite_mem i q w hq hw
  have hsplit : slowCoreUN T q (N' + 1) w z i = ∑ l ∈ Finset.range N', (T.inner i).innerInfinite (l + 1) q w * z ^ (l + 1)
      + (T.inner i).innerInfinite 0 q w := by
    simp only [slowCoreUN]
    rw [Finset.sum_range_succ']
    simp
  have hnorm : ‖∑ l ∈ Finset.range N', (T.inner i).innerInfinite (l + 1) q w * z ^ (l + 1)‖ ≤ T.outer.radius / 4 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun l _ => ?_)).trans (hsm i))
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hCb i (l + 1)) (pow_nonneg (norm_nonneg _) _)
  rw [Pi.sub_apply, hsplit]
  have key : ∑ l ∈ Finset.range N', (T.inner i).innerInfinite (l + 1) q w * z ^ (l + 1) +
      (T.inner i).innerInfinite 0 q w - T.outer.center i =
      (∑ l ∈ Finset.range N', (T.inner i).innerInfinite (l + 1) q w * z ^ (l + 1)) +
        ((T.inner i).innerInfinite 0 q w - T.outer.center i) := by ring
  rw [key]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The formal inner kernels at truncation `J` and `m + 1` differ by `O(‖σ‖^(m+1))`: the difference is the tail
`∑_{l ∈ [m+1, J)} innerFormal_l σ^l`, bounded by the Gevrey factors `G^(l+1) l!` and `S ^ (l - (m+1))` for `‖σ‖ ≤ S`. -/
private theorem slowCore_UJ_diff (T : SlowChargeTerm d r θ₀ α₀ room upper) (G : ℝ)
    (hGi : ∀ i, (T.inner i).gevrey ≤ G) (hG0 : 0 ≤ G) (J m : ℕ) (hmJ : m + 1 ≤ J) (σ : ℂ) {z : ℂ} {S : ℝ}
    {w : ComplexSpace a} (hz : ‖z‖ < T.outer.formalRadius) (hw : w ∈ room) (hS : ‖σ‖ ≤ S)
    (i : Fin T.slots) :
    ‖slowCoreUJ T J σ w z i - slowCoreUJ T (m + 1) σ w z i‖ ≤
      (∑ l ∈ Finset.Ico (m + 1) J, G ^ (l + 1) * (l.factorial : ℝ) * S ^ (l - (m + 1))) * ‖σ‖ ^ (m + 1) := by
  have hzi : ‖z‖ < (T.inner i).formalRadius := lt_of_lt_of_le hz (T.formalRadius_le i)
  have hsplit : slowCoreUJ T J σ w z i - slowCoreUJ T (m + 1) σ w z i =
      ∑ l ∈ Finset.Ico (m + 1) J, (T.inner i).innerFormal l z w * σ ^ l := by
    simp only [slowCoreUJ]
    rw [← Finset.sum_range_add_sum_Ico _ hmJ]
    ring
  rw [hsplit, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
  have hlm : m + 1 ≤ l := (Finset.mem_Ico.mp hl).1
  have hb := (T.inner i).innerFormal_bound l z w hzi hw
  have hgle : (T.inner i).gevrey ^ (l + 1) ≤ G ^ (l + 1) :=
    pow_le_pow_left₀ (by linarith [(T.inner i).one_le_gevrey]) (hGi i) _
  have hpow : ‖σ‖ ^ l ≤ S ^ (l - (m + 1)) * ‖σ‖ ^ (m + 1) := by
    have hsplitpow : ‖σ‖ ^ l = ‖σ‖ ^ (l - (m + 1)) * ‖σ‖ ^ (m + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplitpow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hS _) (pow_nonneg (norm_nonneg _) _)
  rw [norm_mul, norm_pow]
  calc ‖(T.inner i).innerFormal l z w‖ * ‖σ‖ ^ l
      ≤ G ^ (l + 1) * (l.factorial : ℝ) * (S ^ (l - (m + 1)) * ‖σ‖ ^ (m + 1)) := by
        refine mul_le_mul (hb.trans (mul_le_mul_of_nonneg_right hgle (Nat.cast_nonneg _))) hpow
          (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = G ^ (l + 1) * (l.factorial : ℝ) * S ^ (l - (m + 1)) * ‖σ‖ ^ (m + 1) := by ring

/-- The formal inner kernels are polynomials in the formal variable `σ`, hence analytic in `σ`. -/
private theorem slowCoreUJ_sig_analyticAt (T : SlowChargeTerm d r θ₀ α₀ room upper) (J : ℕ) (w : ComplexSpace a)
    (z : ℂ) (σ0 : ℂ) :
    AnalyticAt ℂ (fun σ : ℂ => slowCoreUJ T J σ w z) σ0 := by
  refine analyticAt_pi_iff.2 (fun i => ?_)
  refine Finset.analyticAt_fun_sum _ (fun l _ => ?_)
  exact analyticAt_const.mul (analyticAt_id.pow l)

/-- The formal outer partial sum at the formal inner kernels is analytic in the formal variable on the set where the
kernels stay in the ball of the outer series. -/
private theorem slowCoreHsig_analyticAt (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ J : ℕ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) (z : ℂ) {σ0 : ℂ} (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius)
    (hw : w ∈ room) (hu : slowCoreUJ T J σ0 w z ∈ Metric.ball T.outer.center T.outer.radius) :
    AnalyticAt ℂ (fun σ : ℂ => ∑ k ∈ Finset.range J,
      T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z) * σ ^ k) σ0 := by
  refine Finset.analyticAt_fun_sum _ (fun k _ => ?_)
  refine (slowCore_outerFormal_analyticAt T.outer jQ k (ζf := fun _ : ℂ => ζ) (wf := fun _ : ℂ => w)
    (uf := fun σ : ℂ => slowCoreUJ T J σ w z) analyticAt_const analyticAt_const
    (slowCoreUJ_sig_analyticAt T J w z σ0) hζ hw hu).mul (analyticAt_id.pow k)

/-- **Locality bound**: the formal partial sums at truncations `J` and `m + 1` differ by `K ‖σ‖^(m+1)` on the disc of
radius `S`, when the Gevrey and radius conditions of `slowCore_UJ_mem` hold at `J` and `m + 1`. The constant `K` is
explicit: the Lipschitz part for `k ≤ m` (with `slowCore_UJ_diff`) and the tail part for `k ∈ [m+1, J)`. -/
private theorem slowCore_Hsig_diff_bound (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ J m : ℕ)
    (hmJ : m + 1 ≤ J) (G : ℝ) (hGi : ∀ i, (T.inner i).gevrey ≤ G) (hG0 : 0 ≤ G) {ζ : Fin 5 → ℂ}
    (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius) {w : ComplexSpace a} (hw : w ∈ room) {z : ℂ}
    (hz : ‖z‖ < T.outer.formalRadius) {S : ℝ} (hS0 : 0 ≤ S)
    (hGJS : G * ((J : ℝ) * S) ≤ 1 / 2) (hG2 : 2 * G ^ 2 * ((J : ℝ) * S) ≤ T.outer.radius / 8) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℂ, ‖σ‖ ≤ S →
      ‖(∑ k ∈ Finset.range J, T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z) * σ ^ k) -
          ∑ k ∈ Finset.range (m + 1), T.outer.outerFormal jQ k ζ w (slowCoreUJ T (m + 1) σ w z) * σ ^ k‖ ≤
        K * ‖σ‖ ^ (m + 1) := by
  have hR0 : 0 < T.outer.radius := T.outer.radius_pos
  have hJ1 : 1 ≤ J := by omega
  set R := T.outer.radius with hRdef
  set g := T.outer.gevrey with hgdef
  have hg0 : 0 ≤ g := by linarith [T.outer.one_le_gevrey]
  set Q1 : ℝ := ∑ l ∈ Finset.Ico (m + 1) J, G ^ (l + 1) * (l.factorial : ℝ) * S ^ (l - (m + 1)) with hQ1
  have hQ1nn : 0 ≤ Q1 := Finset.sum_nonneg (fun l _ => by
    have : 0 ≤ G ^ (l + 1) * (l.factorial : ℝ) := mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)
    exact mul_nonneg this (pow_nonneg hS0 _))
  set M : ℕ → ℕ → ℝ := fun k k' => g ^ (k + k' + 1) * (k.factorial : ℝ) * (k'.factorial : ℝ) with hMdef
  have hM0 : ∀ k k', 0 ≤ M k k' := fun k k' => mul_nonneg (mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  refine ⟨∑ k ∈ Finset.range (m + 1), (8 * M jQ k / R) * Q1 * S ^ k +
      ∑ k ∈ Finset.Ico (m + 1) J, M jQ k * S ^ (k - (m + 1)), ?_, ?_⟩
  · refine add_nonneg (Finset.sum_nonneg (fun k _ => ?_)) (Finset.sum_nonneg (fun k _ => ?_))
    · exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (hM0 _ _)) hR0.le) hQ1nn)
        (pow_nonneg hS0 _)
    · exact mul_nonneg (hM0 _ _) (pow_nonneg hS0 _)
  intro σ hσ
  have hmJr : ((m + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hmJ
  have hs1 : G * ((J : ℝ) * ‖σ‖) ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg _)) hG0) hGJS
  have hs2 : 2 * G ^ 2 * ((J : ℝ) * ‖σ‖) ≤ T.outer.radius / 8 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg _))
      (by positivity)) hG2
  have hs1' : G * (((m + 1 : ℕ) : ℝ) * ‖σ‖) ≤ 1 / 2 := by
    have h1 : ((m + 1 : ℕ) : ℝ) * ‖σ‖ ≤ (J : ℝ) * S :=
      mul_le_mul hmJr hσ (norm_nonneg _) (Nat.cast_nonneg _)
    exact le_trans (mul_le_mul_of_nonneg_left h1 hG0) hGJS
  have hs2' : 2 * G ^ 2 * (((m + 1 : ℕ) : ℝ) * ‖σ‖) ≤ T.outer.radius / 8 := by
    have h1 : ((m + 1 : ℕ) : ℝ) * ‖σ‖ ≤ (J : ℝ) * S :=
      mul_le_mul hmJr hσ (norm_nonneg _) (Nat.cast_nonneg _ |>.trans hmJr)
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) hG2
  have hUJ := slowCore_UJ_mem T G hGi hG0 J hJ1 σ hz hw hs1 hs2
  have hUM := slowCore_UJ_mem T G hGi hG0 (m + 1) (by omega) σ hz hw hs1' hs2'
  have hball : Metric.closedBall T.outer.center (3 / 4 * R) ⊆ Metric.ball T.outer.center R :=
    Metric.closedBall_subset_ball (by linarith)
  have hUJb := hball hUJ
  have hUMb := hball hUM
  have hdec : (∑ k ∈ Finset.range J, T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z) * σ ^ k) -
      (∑ k ∈ Finset.range (m + 1), T.outer.outerFormal jQ k ζ w (slowCoreUJ T (m + 1) σ w z) * σ ^ k) =
      (∑ k ∈ Finset.range (m + 1), (T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z) -
          T.outer.outerFormal jQ k ζ w (slowCoreUJ T (m + 1) σ w z)) * σ ^ k) +
        ∑ k ∈ Finset.Ico (m + 1) J, T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z) * σ ^ k := by
    rw [← Finset.sum_range_add_sum_Ico (fun k => T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z) * σ ^ k) hmJ]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  have hU : ‖slowCoreUJ T J σ w z - slowCoreUJ T (m + 1) σ w z‖ ≤
      (∑ l ∈ Finset.Ico (m + 1) J, G ^ (l + 1) * (l.factorial : ℝ) * S ^ (l - (m + 1))) * ‖σ‖ ^ (m + 1) := by
    refine (pi_norm_le_iff_of_nonneg ?_).2 (fun i => ?_)
    · exact mul_nonneg (Finset.sum_nonneg (fun l _ => mul_nonneg (mul_nonneg (pow_nonneg hG0 _)
        (Nat.cast_nonneg _)) (pow_nonneg hS0 _))) (pow_nonneg (norm_nonneg _) _)
    · rw [Pi.sub_apply]
      exact slowCore_UJ_diff T G hGi hG0 J m hmJ σ hz hw hσ i
  have hP : ‖∑ k ∈ Finset.range (m + 1), (T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z) -
          T.outer.outerFormal jQ k ζ w (slowCoreUJ T (m + 1) σ w z)) * σ ^ k‖ ≤
      (∑ k ∈ Finset.range (m + 1), (8 * M jQ k / R) * Q1 * S ^ k) * ‖σ‖ ^ (m + 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have hL := slowCore_outerFormal_lipschitz T.outer jQ k hζ hw hUJ hUM
    have hLU : ‖T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z) -
          T.outer.outerFormal jQ k ζ w (slowCoreUJ T (m + 1) σ w z)‖ ≤
        (8 * M jQ k / R) * (Q1 * ‖σ‖ ^ (m + 1)) := by
      refine hL.trans (mul_le_mul_of_nonneg_left hU ?_)
      exact div_nonneg (mul_nonneg (by norm_num) (hM0 _ _)) hR0.le
    have hpowS : ‖σ‖ ^ k ≤ S ^ k := pow_le_pow_left₀ (norm_nonneg _) hσ k
    rw [norm_mul, norm_pow]
    calc ‖T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z) -
          T.outer.outerFormal jQ k ζ w (slowCoreUJ T (m + 1) σ w z)‖ * ‖σ‖ ^ k
        ≤ ((8 * M jQ k / R) * (Q1 * ‖σ‖ ^ (m + 1))) * S ^ k :=
          mul_le_mul hLU hpowS (pow_nonneg (norm_nonneg _) _) (by
            exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (hM0 _ _)) hR0.le)
              (mul_nonneg hQ1nn (pow_nonneg (norm_nonneg _) _)))
      _ = (8 * M jQ k / R) * Q1 * S ^ k * ‖σ‖ ^ (m + 1) := by ring
  have hQ : ‖∑ k ∈ Finset.Ico (m + 1) J, T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z) * σ ^ k‖ ≤
      (∑ k ∈ Finset.Ico (m + 1) J, M jQ k * S ^ (k - (m + 1))) * ‖σ‖ ^ (m + 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk' : m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hA : ‖T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z)‖ ≤ M jQ k :=
      T.outer.outerFormal_bound jQ k ζ w _ hζ hw hUJb
    have hpow : ‖σ‖ ^ k ≤ S ^ (k - (m + 1)) * ‖σ‖ ^ (m + 1) := by
      have hsplitpow : ‖σ‖ ^ k = ‖σ‖ ^ (k - (m + 1)) * ‖σ‖ ^ (m + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplitpow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hσ _) (pow_nonneg (norm_nonneg _) _)
    rw [norm_mul, norm_pow]
    calc ‖T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z)‖ * ‖σ‖ ^ k
        ≤ M jQ k * (S ^ (k - (m + 1)) * ‖σ‖ ^ (m + 1)) :=
          mul_le_mul hA hpow (pow_nonneg (norm_nonneg _) _) (hM0 _ _)
      _ = M jQ k * S ^ (k - (m + 1)) * ‖σ‖ ^ (m + 1) := by ring
  calc _ ≤ (∑ k ∈ Finset.range (m + 1), (8 * M jQ k / R) * Q1 * S ^ k) * ‖σ‖ ^ (m + 1) +
        (∑ k ∈ Finset.Ico (m + 1) J, M jQ k * S ^ (k - (m + 1))) * ‖σ‖ ^ (m + 1) := add_le_add hP hQ
    _ = _ := by ring

/-- **Optimal truncation of the formal sum at a fixed point**: at a point `y` of the polydisc, the difference between the
formal partial sum `H_J(y, s)` and the weighted coefficients `∑_{m<J} s^m formalSeries_m` is at most
`4 g^(jQ+1) jQ! (1/2)^J` when `s` lies in the disc of radius `S / 2`, `G J S ≤ 1/2` and `2 G² J S ≤ R/8`. -/
private theorem slowCore_E4 (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ J : ℕ) (hJ1 : 1 ≤ J)
    (G : ℝ) (hGi : ∀ i, (T.inner i).gevrey ≤ G) (hG0 : 0 ≤ G) (hgG : T.outer.gevrey ≤ G)
    (ζ' : Fin 3 → ℂ) {y : (Fin 2 → ℂ) × ComplexSpace a} (hy : y.2 ∈ room)
    (hζ : slowCoreZeta ζ' y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius)
    (hz : ‖y.1 0‖ < T.outer.formalRadius) {S : ℝ} (hS : 0 < S) (hGJS : G * ((J : ℝ) * S) ≤ 1 / 2)
    (hG2 : 2 * G ^ 2 * ((J : ℝ) * S) ≤ T.outer.radius / 8) {s : ℂ} (hs : ‖s‖ ≤ S / 2) :
    ‖slowCoreH T jQ J s ζ' y - slowCorePhi T jQ J s ζ' y‖ ≤
      4 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / 2) ^ J := by
  have hR0 : 0 < T.outer.radius := T.outer.radius_pos
  have hg1 : 1 ≤ T.outer.gevrey := T.outer.one_le_gevrey
  have hg0 : 0 ≤ T.outer.gevrey := by linarith
  set g := T.outer.gevrey with hgdef
  set R := T.outer.radius with hRdef
  set w := y.2 with hwdef
  set z := y.1 0 with hzdef
  set ζ := slowCoreZeta ζ' y.1 with hζdef
  have hJS : (J : ℝ) * S ≥ 0 := mul_nonneg (Nat.cast_nonneg _) hS.le
  have hJS' : T.outer.gevrey * ((J : ℝ) * S) ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_right hgG (mul_nonneg (Nat.cast_nonneg _) hS.le)) hGJS
  have hzR : ‖z‖ < T.outer.formalRadius := hz
  -- the memberships of the truncations in the disc of radius `S`
  have hmemT : ∀ t : ℕ, 1 ≤ t → t ≤ J → ∀ σ : ℂ, ‖σ‖ ≤ S →
      slowCoreUJ T t σ w z ∈ Metric.closedBall T.outer.center (3 / 4 * R) := by
    intro t ht1 htJ σ hσ
    have htS : (t : ℝ) * ‖σ‖ ≤ (J : ℝ) * S :=
      mul_le_mul (by exact_mod_cast htJ) hσ (norm_nonneg _) (Nat.cast_nonneg _)
    refine slowCore_UJ_mem T G hGi hG0 t ht1 σ hzR hy ?_ ?_
    · exact (mul_le_mul_of_nonneg_left htS hG0).trans hGJS
    · exact (mul_le_mul_of_nonneg_left htS (by positivity)).trans hG2
  -- the truncated formal function `Hf` and its analyticity on the disc
  set Hf : ℂ → ℂ := fun σ => ∑ k ∈ Finset.range J, T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z) * σ ^ k
    with hHfdef
  have hball : Metric.closedBall T.outer.center (3 / 4 * R) ⊆ Metric.ball T.outer.center R :=
    Metric.closedBall_subset_ball (by linarith)
  have hanal_t : ∀ t : ℕ, 1 ≤ t → t ≤ J → AnalyticOnNhd ℂ (fun σ : ℂ => ∑ k ∈ Finset.range t,
      T.outer.outerFormal jQ k ζ w (slowCoreUJ T t σ w z) * σ ^ k) (Metric.ball 0 S) := by
    intro t ht1 htJ σ hσ
    have hσ' : ‖σ‖ ≤ S := (Metric.mem_ball.mp hσ |>.le |> fun h => by
      rw [dist_zero_right] at h; exact h)
    exact slowCoreHsig_analyticAt T jQ t ζ w z hζ hy
      (hball (hmemT t ht1 htJ σ hσ'))
  have hbound : ∀ σ : ℂ, ‖σ‖ < S → ‖Hf σ‖ ≤ 2 * g ^ (jQ + 1) * (jQ.factorial : ℝ) := by
    intro σ hσ
    have hσ' : ‖σ‖ ≤ S := hσ.le
    have hmem := hball (hmemT J hJ1 le_rfl σ hσ')
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range J, ‖T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z) * σ ^ k‖ ≤
        g ^ (jQ + 1) * (jQ.factorial : ℝ) * (g ^ k * (k.factorial : ℝ) * S ^ k) := by
      intro k _
      rw [norm_mul, norm_pow]
      have hA := T.outer.outerFormal_bound jQ k ζ w _ hζ hy hmem
      have hpow : ‖σ‖ ^ k ≤ S ^ k := pow_le_pow_left₀ (norm_nonneg _) hσ' k
      calc ‖T.outer.outerFormal jQ k ζ w (slowCoreUJ T J σ w z)‖ * ‖σ‖ ^ k
          ≤ (g ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ)) * S ^ k :=
            mul_le_mul hA hpow (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = g ^ (jQ + 1) * (jQ.factorial : ℝ) * (g ^ k * (k.factorial : ℝ) * S ^ k) := by
            rw [show jQ + k + 1 = (jQ + 1) + k by ring, pow_add]
            ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hgeom := slowCore_factorial_geom g S J hg0 hS.le hJS'
    have : 0 ≤ g ^ (jQ + 1) * (jQ.factorial : ℝ) := by positivity
    nlinarith [hgeom, this]
  have htail := slowCore_one_variable_tail (r := S) hS (hanal_t J hJ1 le_rfl)
    (fun σ hσ => hbound σ (Metric.mem_ball.mp hσ |>.trans_eq' (by simp)) ) J (h := s) (by linarith)
  -- locality: the Taylor coefficients of `Hf` of order `j < J` are those of the truncation at `j + 1`
  have hloc : ∀ j ∈ Finset.range J, iteratedDeriv j Hf 0 = iteratedDeriv j (fun σ : ℂ => ∑ k ∈ Finset.range (j + 1),
      T.outer.outerFormal jQ k ζ w (slowCoreUJ T (j + 1) σ w z) * σ ^ k) 0 := by
    intro j hj
    have hjJ : j + 1 ≤ J := Finset.mem_range.mp hj
    obtain ⟨K, hK0, hK⟩ := slowCore_Hsig_diff_bound hr T jQ J j hjJ G hGi hG0 hζ hy hzR hS.le hGJS hG2
    exact slowCore_iteratedDeriv_eq_of_norm_sub_le hS hK0 (hanal_t J hJ1 le_rfl)
      (hanal_t (j + 1) (by omega) hjJ) j
      (fun h hh => hK h (by rw [Metric.mem_ball, dist_zero_right] at hh; exact hh.le)) le_rfl
  have hsum : ∑ j ∈ Finset.range J, iteratedDeriv j Hf 0 / (j.factorial : ℂ) * s ^ j = slowCorePhi T jQ J s ζ' y := by
    unfold slowCorePhi
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hloc j hj]
    have hF : T.formalSeries jQ j (ζ, w) = iteratedDeriv j (fun σ : ℂ => ∑ k ∈ Finset.range (j + 1),
        T.outer.outerFormal jQ k ζ w (slowCoreUJ T (j + 1) σ w z) * σ ^ k) 0 / (j.factorial : ℂ) := rfl
    rw [hF]
    ring
  have hHs : slowCoreH T jQ J s ζ' y = Hf s := rfl
  rw [hHs, ← hsum]
  calc ‖Hf s - ∑ j ∈ Finset.range J, iteratedDeriv j Hf 0 / (j.factorial : ℂ) * s ^ j‖
      ≤ 2 * (2 * g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (‖s‖ / S) ^ J := htail
    _ ≤ 2 * (2 * g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (1 / 2) ^ J := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hS.le) ?_ J) (by positivity)
        rw [div_le_iff₀ hS]
        linarith
    _ = 4 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / 2) ^ J := by
        rw [← hgdef]
        ring

/-- The formal series of one term is analytic at the points whose small arguments have norm at most `3 r` and
whose bounded argument lies in the room. -/
private theorem term_formalSeries_analyticAt (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper)
    (jQ jq : ℕ) {y : (Fin 5 → ℂ) × ComplexSpace a} (hy1 : ∀ t, ‖y.1 t‖ ≤ 3 * r) (hy2 : y.2 ∈ room) :
    AnalyticAt ℂ (T.formalSeries jQ jq) y := by
  have hnorm : ‖y.1‖ < T.outer.formalRadius :=
    lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by linarith)).2 hy1)
      (by linarith [T.outer.formalRadius_gt])
  exact formalAnalytic_series_analyticAt T jQ jq y hnorm hy2

/-- The `ζ'`-coefficients of the canonical formal coefficients of one term are absolutely summable on the ball of
radius `2 r`. Proof: the joint Taylor expansion of the formal series on the polydisc of radius `3 r`
(`hasSum_smallTaylorCoeff_polydisc`), restricted to the fibre of the small exponent `α` (`Summable.prod_factor`),
divided by the nonzero factor `r ^ α 0 * r ^ α 1`. -/
private theorem term_formalCoeff_summable (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper)
    (jQ jq : ℕ) (α : Fin 2 → ℕ) {ζ' : Fin 3 → ℂ} (hζ : ζ' ∈ Metric.ball 0 (2 * r))
    {w : ComplexSpace a} (hw : w ∈ room) :
    Summable (fun κ' : Fin 3 → ℕ => T.formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w *
      Hilbert16.AdditiveA.chargeMonomial ζ' κ') := by
  have hζi : ∀ i, ‖ζ' i‖ < 3 * r := fun i => by
    have h1 := norm_le_pi_norm ζ' i
    rw [mem_ball_zero_iff] at hζ
    linarith
  have hf : ∀ y : (Fin 5 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - ((0 : Fin 5 → ℂ), w).1 t‖ ≤ 3 * r) → AnalyticAt ℂ (T.formalSeries jQ jq) y := by
    intro y hy2 hy1
    exact term_formalSeries_analyticAt hr T jQ jq (fun t => by simpa using hy1 t) (by rw [hy2]; exact hw)
  have hh : ∀ t : Fin 5, ‖(![(r : ℂ), (r : ℂ), ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) t‖ < 3 * r := by
    intro t
    fin_cases t <;> simp [Complex.norm_real, abs_of_pos hr, hζi] <;> linarith
  have hH := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc (f := T.formalSeries jQ jq)
    (c := ((0 : Fin 5 → ℂ), w)) (by linarith) hf hh
  let e : (Fin 5 → ℕ) ≃ (Fin 2 → ℕ) × (Fin 3 → ℕ) :=
    { toFun := fun β => (![β 0, β 1], ![β 2, β 3, β 4])
      invFun := fun p => ![p.1 0, p.1 1, p.2 0, p.2 1, p.2 2]
      left_inv := fun β => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun p => by
        obtain ⟨p1, p2⟩ := p
        refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl }
  have hT := e.symm.hasSum_iff.mpr hH
  have hsum := hT.summable.prod_factor α
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hK : (r : ℂ) ^ α 0 * (r : ℂ) ^ α 1 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hrC) (pow_ne_zero _ hrC)
  refine (hsum.mul_left ((r : ℂ) ^ α 0 * (r : ℂ) ^ α 1)⁻¹).congr (fun κ' => ?_)
  simp [e, Function.comp, Hilbert16.AdditiveA.chargeMonomial, Fin.prod_univ_five, Fin.prod_univ_three]
  field_simp
  simp only [SlowChargeTerm.formalCoeff]
  ring

/-- Re-expansion of one term: the `ζ'`-series of its canonical formal coefficients is the `v`-Taylor coefficient of
its formal series at `ζ'`. -/
private theorem term_chargeSeries_formalCoeff (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper)
    (jQ jq : ℕ) (α : Fin 2 → ℕ) {ζ' : Fin 3 → ℂ} (hζ : ζ' ∈ Metric.ball 0 (2 * r))
    {w : ComplexSpace a} (hw : w ∈ room) :
    chargeSeries (fun κ' : Fin 3 → ℕ => T.formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' =
      smallTaylorCoeff (fun p : (Fin 2 → ℂ) × ComplexSpace a =>
        T.formalSeries jQ jq (![p.1 0, p.1 1, ζ' 0, ζ' 1, ζ' 2], p.2)) (0, w) α := by
  have hζi : ∀ i, ‖ζ' i‖ < 3 * r := fun i => by
    have h1 := norm_le_pi_norm ζ' i
    rw [mem_ball_zero_iff] at hζ
    linarith
  exact chargeSeries_smallTaylorCoeff_mixed (f := T.formalSeries jQ jq) (ρ := 3 * r) (by linarith)
    (fun y hy2 hy1 => term_formalSeries_analyticAt hr T jQ jq hy1 (by rw [hy2]; exact hw)) α hζi

private theorem slowCorePhi_analyticAt (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ J : ℕ) (s : ℂ)
    (ζ' : Fin 3 → ℂ) (hζ' : ∀ j, ‖ζ' j‖ < 2 * r) {y : (Fin 2 → ℂ) × ComplexSpace a}
    (hy1 : ∀ j, ‖y.1 j‖ ≤ 3 * r) (hy : y.2 ∈ room) :
    AnalyticAt ℂ (slowCorePhi T jQ J s ζ') y := by
  unfold slowCorePhi
  refine Finset.analyticAt_fun_sum _ (fun m _ => ?_)
  refine analyticAt_const.mul ?_
  have hpt : ∀ t, ‖(slowCoreZeta ζ' y.1) t‖ ≤ 3 * r := by
    intro t
    fin_cases t
    · exact hy1 0
    · exact hy1 1
    · exact (hζ' 0).le.trans (by linarith)
    · exact (hζ' 1).le.trans (by linarith)
    · exact (hζ' 2).le.trans (by linarith)
  have hA := term_formalSeries_analyticAt hr T jQ m (y := (slowCoreZeta ζ' y.1, y.2)) hpt hy
  exact AnalyticAt.comp (f := fun x : (Fin 2 → ℂ) × ComplexSpace a => (slowCoreZeta ζ' x.1, x.2))
    (g := fun p : (Fin 5 → ℂ) × ComplexSpace a => T.formalSeries jQ m p) hA
    ((slowCoreZeta_analyticAt ζ' y).prod analyticAt_snd)

/-- **The comparison of one term at a fixed truncation.** Under the size conditions on the polydisc of radius `ρ`, the
Taylor coefficient of the infinite-anchor profile and the weighted formal sum differ by at most
`(E1 + E2 + E4) / ρ ^ |α|`, with the three error terms of the chain (outer partial sums, jets, optimal truncation). -/
private theorem slowCore_term_core (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (α : Fin 2 → ℕ)
    (jQ J : ℕ) (hJ1 : 1 ≤ J) (q : ℂ) (ζ' : Fin 3 → ℂ) {w : ComplexSpace a} (hw : w ∈ room)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hζ' : ∀ j, ‖ζ' j‖ < 2 * r)
    (Gall : ℝ) (hGi : ∀ i, (T.inner i).gevrey ≤ Gall) (hG0 : 0 ≤ Gall) (hgG : T.outer.gevrey ≤ Gall)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρr : ρ ≤ r) (hρf : ρ ≤ T.outer.formalRadius / 2)
    (hρN : 4 * Gall * (ρ / T.outer.formalRadius) ^ (α 0 + 1) ≤ T.outer.radius / 8)
    (Cb : Fin T.slots → ℕ → ℝ) (hCb : ∀ i l, ‖(T.inner i).innerInfinite l q w‖ ≤ Cb i l)
    (hρU : ∀ i, ∑ l ∈ Finset.range (α 0), Cb i (l + 1) * ρ ^ (l + 1) ≤ T.outer.radius / 4)
    (S : ℝ) (hS : 0 < S) (hGJS : Gall * ((J : ℝ) * S) ≤ 1 / 2)
    (hG2 : 2 * Gall ^ 2 * ((J : ℝ) * S) ≤ T.outer.radius / 8) (hsS : ‖q⁻¹‖ ≤ S / 2)
    (CO dec : ℝ) (hO : ∀ (ζ : Fin 5 → ℂ) (u : ComplexSpace T.slots),
      ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) → u ∈ Metric.ball T.outer.center T.outer.radius →
        ‖T.outer.outer jQ q ζ w u - ∑ k ∈ Finset.range J, T.outer.outerFormal jQ k ζ w u * q⁻¹ ^ k‖ ≤
          CO * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖)))
    (Cj : Fin T.slots → ℕ → ℝ) (hCj0 : ∀ i l, 0 ≤ Cj i l)
    (hJet : ∀ i, ∀ l ∈ Finset.range (α 0 + 1),
      ‖(T.inner i).innerInfinite l q w - ∑ m ∈ Finset.range J,
        q⁻¹ ^ m * (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 / (l.factorial : ℂ))‖ ≤
          Cj i l * Real.exp (-(dec * ‖q‖))) :
    ‖smallTaylorCoeff (slowCorePsi T jQ q ζ' (α 0 + 1)) (0, w) α -
        smallTaylorCoeff (slowCorePhi T jQ J q⁻¹ ζ') (0, w) α‖ ≤
      (CO * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖)) +
        16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius *
          ((∑ l ∈ Finset.range (α 0 + 1), ρ ^ l) * (∑ i, ∑ l ∈ Finset.range (α 0 + 1), Cj i l) *
            Real.exp (-(dec * ‖q‖))) +
        4 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / 2) ^ J) / ρ ^ (∑ j, α j) := by
  have hR0 : 0 < T.outer.radius := T.outer.radius_pos
  have hRf : 0 < T.outer.formalRadius := by linarith [T.outer.formalRadius_gt]
  have hg1 : 1 ≤ T.outer.gevrey := T.outer.one_le_gevrey
  have hg0 : 0 ≤ T.outer.gevrey := by linarith
  have hSpos : 0 < S := hS
  -- the size of the small arguments on the polydisc
  have hζ2r : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, (∀ j, ‖y.1 j‖ ≤ ρ) →
      slowCoreZeta ζ' y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) := by
    intro y hy
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith)]
    intro j
    fin_cases j
    · exact lt_of_le_of_lt ((hy 0).trans hρr) (by linarith)
    · exact lt_of_le_of_lt ((hy 1).trans hρr) (by linarith)
    · exact hζ' 0
    · exact hζ' 1
    · exact hζ' 2
  have hζRf : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, (∀ j, ‖y.1 j‖ ≤ ρ) →
      slowCoreZeta ζ' y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) T.outer.formalRadius := by
    intro y hy
    exact Metric.ball_subset_ball (by linarith [T.outer.formalRadius_gt]) (hζ2r y hy)
  have hρRf : ρ < T.outer.formalRadius := by linarith
  have hz0 : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, (∀ j, ‖y.1 j‖ ≤ ρ) → ‖y.1 0‖ < T.outer.formalRadius :=
    fun y hy => lt_of_le_of_lt (hy 0) hρRf
  -- the sizes of the truncation parameter
  have hJs : (J : ℝ) * ‖q⁻¹‖ ≤ (J : ℝ) * S :=
    mul_le_mul_of_nonneg_left (hsS.trans (by linarith)) (Nat.cast_nonneg _)
  have hsJ1 : Gall * ((J : ℝ) * ‖q⁻¹‖) ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hJs hG0) hGJS
  have hsJ2 : 2 * Gall ^ 2 * ((J : ℝ) * ‖q⁻¹‖) ≤ T.outer.radius / 8 :=
    le_trans (mul_le_mul_of_nonneg_left hJs (by positivity)) hG2
  have hsJO : T.outer.gevrey * ((J : ℝ) * ‖q⁻¹‖) ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_right hgG (by positivity)) hsJ1
  -- memberships of the approximants on the polydisc
  have hUNc : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      slowCoreUN T q (α 0 + 1) y.2 (y.1 0) ∈ Metric.closedBall T.outer.center (3 / 4 * T.outer.radius) := by
    intro y hy hj
    have hsm : ∀ i, ∑ l ∈ Finset.range (α 0), Cb i (l + 1) * ‖y.1 0‖ ^ (l + 1) ≤ T.outer.radius / 4 := by
      intro i
      refine le_trans (Finset.sum_le_sum (fun l _ => ?_)) (hρU i)
      have hCbnn : 0 ≤ Cb i (l + 1) := (norm_nonneg _).trans (by simpa using hCb i (l + 1))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hj 0) _) hCbnn
    exact slowCore_UN_mem T q (α 0) hq (by rw [hy]; exact hw) Cb (fun i l => by rw [hy]; exact hCb i l)
      (fun i => by simpa using hsm i)
  have hUN : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      slowCoreUN T q (α 0 + 1) y.2 (y.1 0) ∈ Metric.ball T.outer.center T.outer.radius :=
    fun y hy hj => Metric.closedBall_subset_ball (by linarith) (hUNc y hy hj)
  -- the jet and truncation memberships
  have hz2 : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, (∀ j, ‖y.1 j‖ ≤ ρ) → ‖y.1 0‖ ≤ T.outer.formalRadius / 2 :=
    fun y hj => (hj 0).trans hρf
  have hUJc : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      slowCoreUJ T J q⁻¹ y.2 (y.1 0) ∈ Metric.closedBall T.outer.center (3 / 4 * T.outer.radius) := by
    intro y hy hj
    rw [hy]
    exact slowCore_UJ_mem T Gall hGi hG0 J hJ1 q⁻¹ (hz0 y hj) hw hsJ1 hsJ2
  have hUtc : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      slowCoreUt T J (α 0 + 1) q⁻¹ y.2 (y.1 0) ∈ Metric.closedBall T.outer.center (3 / 4 * T.outer.radius) := by
    intro y hy hj
    rw [hy]
    have hzle : ‖y.1 0‖ ≤ ρ := hj 0
    have hzs : 4 * Gall * (‖y.1 0‖ / T.outer.formalRadius) ^ (α 0 + 1) ≤ T.outer.radius / 8 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hRf.le)
        (div_le_div_of_nonneg_right hzle hRf.le) _) (by linarith)) hρN
    exact slowCore_Ut_mem hr T Gall hGi hG0 J (α 0 + 1) hJ1 q⁻¹ (hz2 y hj) hw hsJ1 hsJ2 hzs
  -- the five analyticity statements on the polydisc
  have hyroom : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → y.2 ∈ room := fun y hy => by rw [hy]; exact hw
  have hΨ : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      AnalyticAt ℂ (slowCorePsi T jQ q ζ' (α 0 + 1)) y := fun y hy hj =>
    slowCorePsi_analyticAt T jQ q ζ' (α 0 + 1) hq (hζ2r y hj) (hyroom y hy) (hUN y hy hj)
  have hΨf : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      AnalyticAt ℂ (slowCorePsf T jQ J q q⁻¹ ζ' (α 0 + 1)) y := fun y hy hj =>
    slowCorePsf_analyticAt T jQ J (α 0 + 1) q q⁻¹ ζ' hq (hζRf y hj) (hyroom y hy) (hUN y hy hj)
  have hΨt : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      AnalyticAt ℂ (slowCorePsft T jQ J (α 0 + 1) q⁻¹ ζ') y := fun y hy hj =>
    slowCorePsft_analyticAt hr T jQ J (α 0 + 1) q⁻¹ ζ' (hζRf y hj) (hyroom y hy)
      (Metric.closedBall_subset_ball (by linarith) (hUtc y hy hj))
  have hH : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      AnalyticAt ℂ (slowCoreH T jQ J q⁻¹ ζ') y := fun y hy hj =>
    slowCoreH_analyticAt T jQ J q⁻¹ ζ' (hζRf y hj) (hyroom y hy)
      (by rw [mem_ball_zero_iff]; exact hz0 y hj)
      (Metric.closedBall_subset_ball (by linarith) (hUJc y hy hj))
  have hΦ : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      AnalyticAt ℂ (slowCorePhi T jQ J q⁻¹ ζ') y := fun y hy hj =>
    slowCorePhi_analyticAt hr T jQ J q⁻¹ ζ' hζ' (fun j => (hj j).trans hρr |>.trans (by linarith))
      (hyroom y hy)
  -- the constant of the truncation term
  have hK0 : 0 ≤ 16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius *
      (4 * Gall / T.outer.formalRadius ^ (α 0 + 1)) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hg0 _)) (Nat.cast_nonneg _))
      hR0.le) (div_nonneg (by linarith) (pow_nonneg hRf.le _))
  -- the first error: outer partial sums at the infinite profile
  have h1 : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      ‖slowCorePsi T jQ q ζ' (α 0 + 1) y - slowCorePsf T jQ J q q⁻¹ ζ' (α 0 + 1) y‖ ≤
        CO * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖)) := by
    intro y hy hj
    unfold slowCorePsi slowCorePsf
    have hu' : slowCoreUN T q (α 0 + 1) w (y.1 0) ∈ Metric.ball T.outer.center T.outer.radius := by
      rw [← hy]; exact hUN y hy hj
    rw [hy]
    exact hO _ _ (hζ2r y hj) hu'
  -- the jets, per slot
  have hJet_y : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → ∀ i,
      ∀ l ∈ Finset.range (α 0 + 1), ‖(T.inner i).innerInfinite l q y.2 - ∑ m ∈ Finset.range J,
        q⁻¹ ^ m * (iteratedDeriv l (fun x => (T.inner i).innerFormal m x y.2) 0 / (l.factorial : ℂ))‖ ≤
          Cj i l * Real.exp (-(dec * ‖q‖)) := by
    intro y hy i l hl
    rw [hy]
    exact hJet i l hl
  have hCjt : ∀ i, ∀ l ∈ Finset.range (α 0 + 1), Cj i l ≤ ∑ i, ∑ l ∈ Finset.range (α 0 + 1), Cj i l := by
    intro i l hl
    exact le_trans (Finset.single_le_sum (fun l' _ => hCj0 i l') hl)
      (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun l' _ => hCj0 i' l')) (Finset.mem_univ i))
  have hCjt0 : 0 ≤ ∑ i, ∑ l ∈ Finset.range (α 0 + 1), Cj i l :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => hCj0 i l))
  have hρsum : 0 ≤ ∑ l ∈ Finset.range (α 0 + 1), ρ ^ l := Finset.sum_nonneg (fun l _ => pow_nonneg hρ0.le _)
  -- the second error: the jet approximation of the inner kernels
  have h2 : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      ‖slowCorePsf T jQ J q q⁻¹ ζ' (α 0 + 1) y - slowCorePsft T jQ J (α 0 + 1) q⁻¹ ζ' y‖ ≤
        16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius *
          ((∑ l ∈ Finset.range (α 0 + 1), ρ ^ l) * (∑ i, ∑ l ∈ Finset.range (α 0 + 1), Cj i l) *
            Real.exp (-(dec * ‖q‖))) := by
    intro y hy hj
    unfold slowCorePsf slowCorePsft
    have hL := slowCore_outer_sum_lipschitz T.outer jQ J q⁻¹ (hζRf y hj) (hyroom y hy) hsJO
      (hUNc y hy hj) (hUtc y hy hj)
    have hslot : ∀ i, ‖slowCoreUN T q (α 0 + 1) y.2 (y.1 0) i - slowCoreUt T J (α 0 + 1) q⁻¹ y.2 (y.1 0) i‖ ≤
        (∑ l ∈ Finset.range (α 0 + 1), ρ ^ l) * ((∑ i, ∑ l ∈ Finset.range (α 0 + 1), Cj i l) *
          Real.exp (-(dec * ‖q‖))) := by
      intro i
      refine (slowCore_jet_error T J (α 0 + 1) q q⁻¹ y.2 (y.1 0) (fun i l => Cj i l * Real.exp (-(dec * ‖q‖)))
        (hJet_y y hy) i).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun l hl => ?_)
      have h1' : ‖y.1 0‖ ^ l ≤ ρ ^ l := pow_le_pow_left₀ (norm_nonneg _) (hj 0) l
      have h3' : 0 ≤ Cj i l * Real.exp (-(dec * ‖q‖)) := mul_nonneg (hCj0 i l) (Real.exp_pos _).le
      have h2' : Cj i l * Real.exp (-(dec * ‖q‖)) ≤
          (∑ i, ∑ l ∈ Finset.range (α 0 + 1), Cj i l) * Real.exp (-(dec * ‖q‖)) :=
        mul_le_mul_of_nonneg_right (hCjt i l hl) (Real.exp_pos _).le
      exact mul_le_mul h1' h2' h3' (pow_nonneg hρ0.le _)
    have hdiffN : ‖slowCoreUN T q (α 0 + 1) y.2 (y.1 0) - slowCoreUt T J (α 0 + 1) q⁻¹ y.2 (y.1 0)‖ ≤
        (∑ l ∈ Finset.range (α 0 + 1), ρ ^ l) * ((∑ i, ∑ l ∈ Finset.range (α 0 + 1), Cj i l) *
          Real.exp (-(dec * ‖q‖))) :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg hρsum (mul_nonneg hCjt0 (Real.exp_pos _).le))).2 hslot
    have hpref : (0 : ℝ) ≤ 16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hg0 _)) (Nat.cast_nonneg _)) hR0.le
    refine hL.trans ?_
    calc 16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius * ‖slowCoreUN T q (α 0 + 1) y.2 (y.1 0) - slowCoreUt T J (α 0 + 1) q⁻¹ y.2 (y.1 0)‖
        ≤ 16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius *
          ((∑ l ∈ Finset.range (α 0 + 1), ρ ^ l) * (∑ i, ∑ l ∈ Finset.range (α 0 + 1), Cj i l) *
            Real.exp (-(dec * ‖q‖))) := by
          refine mul_le_mul_of_nonneg_left (hdiffN.trans (le_of_eq ?_)) hpref
          ring
      _ = _ := rfl
  -- the third error: the jet approximation against the formal inner kernels (locality in `v 0`)
  have h3 : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      ‖slowCorePsft T jQ J (α 0 + 1) q⁻¹ ζ' y - slowCoreH T jQ J q⁻¹ ζ' y‖ ≤
        (16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius *
          (4 * Gall / T.outer.formalRadius ^ (α 0 + 1))) * ‖y.1 0‖ ^ (α 0 + 1) := by
    intro y hy hj
    unfold slowCorePsft slowCoreH
    have hL := slowCore_outer_sum_lipschitz T.outer jQ J q⁻¹ (hζRf y hj) (hyroom y hy) hsJO
      (hUtc y hy hj) (hUJc y hy hj)
    have hdiffU : ‖slowCoreUt T J (α 0 + 1) q⁻¹ y.2 (y.1 0) - slowCoreUJ T J q⁻¹ y.2 (y.1 0)‖ ≤
        4 * Gall * (‖y.1 0‖ / T.outer.formalRadius) ^ (α 0 + 1) :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
        (pow_nonneg (div_nonneg (norm_nonneg _) hRf.le) _))).2
        (fun i => slowCore_Ut_error hr T Gall hGi hG0 J (α 0 + 1) q⁻¹ (hz2 y hj) (hyroom y hy) hsJ1 i)
    have hpref : (0 : ℝ) ≤ 16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hg0 _)) (Nat.cast_nonneg _)) hR0.le
    refine hL.trans ?_
    calc 16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius *
          ‖slowCoreUt T J (α 0 + 1) q⁻¹ y.2 (y.1 0) - slowCoreUJ T J q⁻¹ y.2 (y.1 0)‖
        ≤ 16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius *
          (4 * Gall * (‖y.1 0‖ / T.outer.formalRadius) ^ (α 0 + 1)) :=
          mul_le_mul_of_nonneg_left hdiffU hpref
      _ = (16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius *
          (4 * Gall / T.outer.formalRadius ^ (α 0 + 1))) * ‖y.1 0‖ ^ (α 0 + 1) := by
          rw [div_pow]
          ring
  -- the fourth error: optimal truncation of the formal sum
  have h4 : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      ‖slowCoreH T jQ J q⁻¹ ζ' y - slowCorePhi T jQ J q⁻¹ ζ' y‖ ≤
        4 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / 2) ^ J := fun y hy hj =>
    slowCore_E4 hr T jQ J hJ1 Gall hGi hG0 hgG ζ' (hyroom y hy) (hζRf y hj) (hz0 y hj) hS hGJS hG2 hsS
  exact slowCore_coef_compare hρ0 (α) (Nat.lt_succ_self (α 0)) hK0 hΨ hΨf hΨt hH hΦ h1 h2 h3 h4
/-- **Identification of the formal side**: the weighted sum of the charge series of the canonical formal coefficients is
the Taylor coefficient of the weighted formal sum `slowCorePhi`. -/
private theorem slowCore_formal_identity (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (α : Fin 2 → ℕ)
    (jQ J : ℕ) (q : ℂ) {ζ' : Fin 3 → ℂ} (hζ' : ζ' ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * r)) {w : ComplexSpace a}
    (hw : w ∈ room) {ρ : ℝ} (hρ0 : 0 < ρ) (hρr : ρ ≤ r) :
    ∑ jq ∈ Finset.range J, chargeSeries (fun κ' => T.formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' *
        q⁻¹ ^ jq =
      smallTaylorCoeff (slowCorePhi T jQ J q⁻¹ ζ') (0, w) α := by
  have hζ'2 : ∀ j, ‖ζ' j‖ < 2 * r := fun j => by
    have := norm_le_pi_norm ζ' j
    rw [mem_ball_zero_iff] at hζ'
    linarith
  have hanal : ∀ m : ℕ, ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ j, ‖y.1 j‖ ≤ ρ) →
      AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a => q⁻¹ ^ m *
        T.formalSeries jQ m (slowCoreZeta ζ' y.1, y.2)) y := by
    intro m y hy hj
    refine analyticAt_const.mul ?_
    have hpt : ∀ t, ‖(slowCoreZeta ζ' y.1) t‖ ≤ 3 * r := by
      intro t
      fin_cases t
      · exact (hj 0).trans (by linarith)
      · exact (hj 1).trans (by linarith)
      · exact (hζ'2 0).le.trans (by linarith)
      · exact (hζ'2 1).le.trans (by linarith)
      · exact (hζ'2 2).le.trans (by linarith)
    have hA := term_formalSeries_analyticAt hr T jQ m (y := (slowCoreZeta ζ' y.1, y.2)) hpt
      (by rw [hy]; exact hw)
    exact AnalyticAt.comp (f := fun x : (Fin 2 → ℂ) × ComplexSpace a => (slowCoreZeta ζ' x.1, x.2))
      (g := fun p : (Fin 5 → ℂ) × ComplexSpace a => T.formalSeries jQ m p) hA
      ((slowCoreZeta_analyticAt ζ' y).prod analyticAt_snd)
  have hsum := smallTaylorCoeff_finset_sum (Finset.range J)
    (fun m : ℕ => fun y : (Fin 2 → ℂ) × ComplexSpace a => q⁻¹ ^ m * T.formalSeries jQ m (slowCoreZeta ζ' y.1, y.2))
    (R := ρ) hρ0 (fun m _ y hy hj => hanal m y hy hj) (α)
  have hLHS : smallTaylorCoeff (slowCorePhi T jQ J q⁻¹ ζ') (0, w) α =
      ∑ m ∈ Finset.range J, smallTaylorCoeff (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        q⁻¹ ^ m * T.formalSeries jQ m (slowCoreZeta ζ' y.1, y.2)) (0, w) α := hsum
  rw [hLHS]
  refine Finset.sum_congr rfl (fun jq _ => ?_)
  rw [smallTaylorCoeff_const_mul hρ0 (q⁻¹ ^ jq) (fun y hy hj => ?_) α]
  · rw [mul_comm]
    congr 1
    exact term_chargeSeries_formalCoeff hr T jQ jq α hζ' hw
  · have hA := term_formalSeries_analyticAt hr T jQ jq (y := (slowCoreZeta ζ' y.1, y.2))
      (fun t => by
        fin_cases t
        · exact ((hj 0).trans (by linarith))
        · exact ((hj 1).trans (by linarith))
        · exact ((hζ'2 0).le.trans (by linarith))
        · exact ((hζ'2 1).le.trans (by linarith))
        · exact ((hζ'2 2).le.trans (by linarith)))
      (by rw [hy]; exact hw)
    exact AnalyticAt.comp (f := fun x : (Fin 2 → ℂ) × ComplexSpace a => (slowCoreZeta ζ' x.1, x.2))
      (g := fun p : (Fin 5 → ℂ) × ComplexSpace a => T.formalSeries jQ jq p) hA
      ((slowCoreZeta_analyticAt ζ' y).prod analyticAt_snd)

/-- The geometric truncation factor is dominated by the exponential decay: `(1/2)^J ≤ exp(-dec x)` when
`p x ≤ 2 J` and `dec ≤ (log 2) p / 2`. -/
private theorem slowCore_half_pow_le (J : ℕ) {x dec p : ℝ} (hx : 0 ≤ x) (hdec : 0 < dec)
    (hdecp : dec ≤ Real.log 2 * p / 2) (hJ : p * x ≤ 2 * (J : ℝ)) :
    (1 / 2 : ℝ) ^ J ≤ Real.exp (-(dec * x)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hhalf : (1 / 2 : ℝ) ^ J = Real.exp (-((J : ℝ) * Real.log 2)) := by
    have e1 : Real.exp (Real.log (1 / 2)) = 1 / 2 := Real.exp_log (by norm_num)
    have e2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [← e1, ← Real.exp_nat_mul, e2]
    congr 1
    ring
  rw [hhalf]
  apply Real.exp_le_exp.2
  have h1 : dec * x ≤ Real.log 2 * p / 2 * x := mul_le_mul_of_nonneg_right hdecp hx
  have h2 : Real.log 2 * (p * x) ≤ Real.log 2 * (2 * (J : ℝ)) := mul_le_mul_of_nonneg_left hJ hlog.le
  nlinarith

/-- Per term, the infinite-anchor coefficient is its optimal `q⁻¹` expansion with the canonical formal coefficients,
up to `e^{-decay ‖q‖}`. This is the statement of `exists_infinite_formal` for one term; the sum over the terms of a
prefactor reduces to it. Its proof is the sketch of `exists_infinite_formal` below. -/
private theorem term_infinite_formal (hr : 0 < r) (hθ₀ : 1 ≤ θ₀) (T : SlowChargeTerm d r θ₀ α₀ room upper)
    (α : Fin 2 → ℕ) :
    ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ζ' ∈ Metric.ball 0 (2 * r) → w ∈ room →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖T.infiniteCoeff jQ α q ζ' w -
              ∑ jq ∈ Finset.range J,
                chargeSeries (fun κ' => T.formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq‖ ≤
            constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by
  classical
  have hR0 : 0 < T.outer.radius := T.outer.radius_pos
  have hRf : 0 < T.outer.formalRadius := by linarith [T.outer.formalRadius_gt]
  have hg1 : 1 ≤ T.outer.gevrey := T.outer.one_le_gevrey
  have hgpos : 0 < T.outer.gevrey := by linarith
  -- a common bound for the Gevrey constants of the inner kernels and the outer series
  obtain ⟨Gall, hGall⟩ : ∃ Gall : ℝ, Gall = T.outer.gevrey + ∑ i, (T.inner i).gevrey := ⟨_, rfl⟩
  have hinn_nn : ∀ i, (0 : ℝ) ≤ (T.inner i).gevrey := fun i => by linarith [(T.inner i).one_le_gevrey]
  have hGi : ∀ i, (T.inner i).gevrey ≤ Gall := fun i => by
    have h1 : (T.inner i).gevrey ≤ ∑ j, (T.inner j).gevrey :=
      Finset.single_le_sum (fun j _ => hinn_nn j) (Finset.mem_univ i)
    rw [hGall]
    linarith
  have hgG : T.outer.gevrey ≤ Gall := by
    rw [hGall]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hinn_nn j)]
  have hGpos : 0 < Gall := by linarith
  have hG0 : 0 ≤ Gall := hGpos.le
  -- the size of the truncation parameter and the radius of the polydisc
  obtain ⟨c0, hc0pos, hc0a, hc0b⟩ : ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 / (2 * Gall) ∧
      c0 ≤ T.outer.radius / (16 * Gall ^ 2) :=
    ⟨min (1 / (2 * Gall)) (T.outer.radius / (16 * Gall ^ 2)),
      lt_min (div_pos one_pos (by linarith)) (div_pos hR0 (by nlinarith)),
      min_le_left _ _, min_le_right _ _⟩
  -- the inner infinite-anchor bounds, made nonnegative and uniform in `q, w`
  choose Cb0 hCb0 using fun (i : Fin T.slots) (l : ℕ) => (T.inner i).innerInfinite_bound l
  obtain ⟨Cb, hCb, hCbnn⟩ : ∃ Cb : Fin T.slots → ℕ → ℝ, (∀ i l (q : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room → ‖(T.inner i).innerInfinite l q w‖ ≤ Cb i l) ∧
      ∀ i l, 0 ≤ Cb i l :=
    ⟨fun i l => max (Cb0 i l) 0, fun i l q w hq hw => (hCb0 i l q w hq hw).trans (le_max_left _ _),
      fun i l => le_max_right _ _⟩
  obtain ⟨ρ, hρ0, hρr, hρf, hρ1, hρU, hρN⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧
      ρ ≤ T.outer.formalRadius / 2 ∧ ρ ≤ 1 ∧
      (∀ i, ∑ l ∈ Finset.range (α 0), Cb i (l + 1) * ρ ^ (l + 1) ≤ T.outer.radius / 4) ∧
      4 * Gall * (ρ / T.outer.formalRadius) ^ (α 0 + 1) ≤ T.outer.radius / 8 := by
    set C' : ℝ := ∑ i, ∑ l ∈ Finset.range (α 0), Cb i (l + 1) with hC'
    have hC'0 : 0 ≤ C' := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => hCbnn i (l + 1)))
    have hCi : ∀ i, ∑ l ∈ Finset.range (α 0), Cb i (l + 1) ≤ C' := fun i =>
      Finset.single_le_sum (f := fun i => ∑ l ∈ Finset.range (α 0), Cb i (l + 1))
        (fun j _ => Finset.sum_nonneg (fun l _ => hCbnn j (l + 1))) (Finset.mem_univ i)
    set ρ := min (min 1 r) (min (T.outer.formalRadius / 2)
      (min (T.outer.radius / (4 * (C' + 1))) (T.outer.radius * T.outer.formalRadius / (32 * Gall)))) with hρdef
    have hρpos : 0 < ρ := by
      refine lt_min (lt_min one_pos hr) (lt_min (by linarith) (lt_min ?_ ?_))
      · exact div_pos hR0 (by linarith)
      · exact div_pos (mul_pos hR0 hRf) (by linarith)
    have hρle1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hρler : ρ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
    have hρlef : ρ ≤ T.outer.formalRadius / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hρC : ρ * (C' + 1) ≤ T.outer.radius / 4 := by
      have h1 : ρ ≤ T.outer.radius / (4 * (C' + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      rw [le_div_iff₀ (by linarith)] at h1
      linarith
    have hρG : ρ * (32 * Gall) ≤ T.outer.radius * T.outer.formalRadius := by
      have h1 : ρ ≤ T.outer.radius * T.outer.formalRadius / (32 * Gall) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      rw [le_div_iff₀ (by linarith)] at h1
      linarith
    refine ⟨ρ, hρpos, hρler, hρlef, hρle1, fun i => ?_, ?_⟩
    · calc ∑ l ∈ Finset.range (α 0), Cb i (l + 1) * ρ ^ (l + 1)
          ≤ ∑ l ∈ Finset.range (α 0), Cb i (l + 1) * ρ := Finset.sum_le_sum (fun l _ => by
            apply mul_le_mul_of_nonneg_left _ (hCbnn i (l + 1))
            exact pow_le_of_le_one hρpos.le hρle1 (Nat.succ_ne_zero l))
        _ = ρ * ∑ l ∈ Finset.range (α 0), Cb i (l + 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun l _ => by ring)
        _ ≤ ρ * C' := mul_le_mul_of_nonneg_left (hCi i) hρpos.le
        _ ≤ T.outer.radius / 4 := by nlinarith [hρC, hC'0]
    · have hq1 : ρ / T.outer.formalRadius ≤ 1 := by
        rw [div_le_one hRf]
        linarith
      have hpow : (ρ / T.outer.formalRadius) ^ (α 0 + 1) ≤ ρ / T.outer.formalRadius :=
        pow_le_of_le_one (div_nonneg hρpos.le hRf.le) hq1 (Nat.succ_ne_zero _)
      calc 4 * Gall * (ρ / T.outer.formalRadius) ^ (α 0 + 1) ≤ 4 * Gall * (ρ / T.outer.formalRadius) :=
            mul_le_mul_of_nonneg_left hpow (by linarith)
        _ = 4 * Gall * ρ / T.outer.formalRadius := by ring
        _ ≤ T.outer.radius / 8 := by
          rw [div_le_iff₀ hRf]
          nlinarith [hρG]
  -- the proportion bound and the data of the outer series and the jets
  obtain ⟨pO, hpO, hOut⟩ := T.outer.outer_formal
  choose pI hpI hIf using fun (i : Fin T.slots) (l : ℕ) => (T.inner i).infinite_formal l
  obtain ⟨cI, hcI, hcIle⟩ := slowCore_exists_pos_le
    (fun x : Fin T.slots × Fin (α 0 + 1) => pI x.1 (x.2 : ℕ)) (fun x => hpI x.1 x.2)
  refine ⟨T.outer.gevrey, min (min pO cI) (c0 / 2), hgpos, lt_min (lt_min hpO hcI) (by linarith), ?_⟩
  intro p hp hle
  have hpO' : p ≤ pO := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hpc : p ≤ cI := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hpc0 : p ≤ c0 / 2 := hle.trans (min_le_right _ _)
  have hpI' : ∀ (i : Fin T.slots) (l : Fin (α 0 + 1)), p ≤ pI i (l : ℕ) := fun i l => hpc.trans (hcIle (i, l))
  obtain ⟨dO, CO, hdO, hCO, hOp⟩ := hOut p hp hpO'
  choose dI CI hdI hCI hIp using fun (i : Fin T.slots) (l : Fin (α 0 + 1)) => hIf i (l : ℕ) p hp (hpI' i l)
  obtain ⟨cdec, hcdec, hcdecle⟩ := slowCore_exists_pos_le
    (fun x : Option (Fin T.slots × Fin (α 0 + 1)) => x.elim dO (fun y => dI y.1 y.2))
    (fun x => by cases x with
      | none => exact hdO
      | some y => exact hdI y.1 y.2)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨dec, hdec, hdecO, hdecI, hdecp⟩ : ∃ dec : ℝ, 0 < dec ∧ dec ≤ dO ∧
      (∀ (i : Fin T.slots) (l : Fin (α 0 + 1)), dec ≤ dI i l) ∧ dec ≤ Real.log 2 * p / 2 :=
    ⟨min cdec (Real.log 2 * p / 2), lt_min hcdec (div_pos (mul_pos hlog hp) two_pos),
      (min_le_left _ _).trans (hcdecle none),
      fun i l => (min_le_left _ _).trans (hcdecle (some (i, l))),
      min_le_right _ _⟩
  -- the jet constants on the range `< α 0 + 1`
  set Cj : Fin T.slots → ℕ → ℝ := fun i l => if hl : l < α 0 + 1 then CI i ⟨l, hl⟩ else 0 with hCjdef
  have hCjl : ∀ i (l : ℕ) (hl : l < α 0 + 1), Cj i l = CI i ⟨l, hl⟩ := fun i l hl => dif_pos hl
  have hCj0 : ∀ i l, 0 ≤ Cj i l := by
    intro i l
    by_cases hl : l < α 0 + 1
    · rw [hCjl i l hl]; exact (hCI _ _).le
    · simp only [hCjdef, dif_neg hl, le_refl]
  -- the constant `K0` and the final constant
  set Cρ : ℝ := ∑ l ∈ Finset.range (α 0 + 1), ρ ^ l with hCρdef
  set CJ : ℝ := ∑ i, ∑ l ∈ Finset.range (α 0 + 1), Cj i l with hCJdef
  have hCρ0 : 0 ≤ Cρ := Finset.sum_nonneg (fun l _ => pow_nonneg hρ0.le _)
  have hCJ0 : 0 ≤ CJ := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => hCj0 i l))
  have hρS : 0 < ρ ^ (∑ j, α j) := pow_pos hρ0 _
  have hK0 : 0 < (CO + 16 * Cρ * CJ / T.outer.radius + 4) / ρ ^ (∑ j, α j) := by
    apply div_pos _ hρS
    have : 0 ≤ 16 * Cρ * CJ / T.outer.radius := div_nonneg (by positivity) hR0.le
    linarith
  refine ⟨dec, (CO + 16 * Cρ * CJ / T.outer.radius + 4) / ρ ^ (∑ j, α j), hdec, hK0, ?_⟩
  intro jQ q ζ' w hq hζ' hw J hJ1 hJ2
  have hq1 : θ₀ < q.re := hq.1
  have hqn : 1 < ‖q‖ := lt_of_lt_of_le (by linarith) (Complex.re_le_norm q)
  have hJpos : (0 : ℝ) < J := by
    have : 0 < p * ‖q‖ := mul_pos hp (by linarith)
    linarith
  have hJ1' : 1 ≤ J := by
    have : 0 < J := by exact_mod_cast hJpos
    omega
  -- the truncation parameter
  set S : ℝ := c0 / J with hSdef
  have hS : 0 < S := div_pos hc0pos hJpos
  have hJS : (J : ℝ) * S = c0 := by rw [hSdef]; field_simp
  have hGJS : Gall * ((J : ℝ) * S) ≤ 1 / 2 := by
    rw [hJS]
    calc Gall * c0 ≤ Gall * (1 / (2 * Gall)) := mul_le_mul_of_nonneg_left hc0a hG0
      _ = 1 / 2 := by field_simp
  have hG2 : 2 * Gall ^ 2 * ((J : ℝ) * S) ≤ T.outer.radius / 8 := by
    rw [hJS]
    calc 2 * Gall ^ 2 * c0 ≤ 2 * Gall ^ 2 * (T.outer.radius / (16 * Gall ^ 2)) :=
          mul_le_mul_of_nonneg_left hc0b (by positivity)
      _ = T.outer.radius / 8 := by field_simp; ring
  have hsS : ‖q⁻¹‖ ≤ S / 2 := by
    have key : (2 * (J : ℝ)) ≤ c0 * ‖q‖ := by nlinarith [hJ2, hpc0, norm_nonneg q]
    rw [norm_inv, hSdef, div_div, inv_eq_one_div, div_le_div_iff₀ (by linarith) (mul_pos hJpos two_pos)]
    linarith
  -- the outer bound at this truncation
  have hO : ∀ (ζ : Fin 5 → ℂ) (u : ComplexSpace T.slots),
      ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) → u ∈ Metric.ball T.outer.center T.outer.radius →
        ‖T.outer.outer jQ q ζ w u - ∑ k ∈ Finset.range J, T.outer.outerFormal jQ k ζ w u * q⁻¹ ^ k‖ ≤
          CO * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖)) := by
    intro ζ u hζ hu
    have h := hOp jQ q ζ w u hq hζ hw hu J hJ1 hJ2
    have hexp : Real.exp (-(dO * ‖q‖)) ≤ Real.exp (-(dec * ‖q‖)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hdecO (norm_nonneg q)))
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (mul_nonneg hCO.le (pow_nonneg hgpos.le _)) (Nat.cast_nonneg _))
  -- the jets at this truncation
  have hJet : ∀ i, ∀ l ∈ Finset.range (α 0 + 1),
      ‖(T.inner i).innerInfinite l q w - ∑ m ∈ Finset.range J,
        q⁻¹ ^ m * (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 / (l.factorial : ℂ))‖ ≤
          Cj i l * Real.exp (-(dec * ‖q‖)) := by
    intro i l hl
    have hl' : l < α 0 + 1 := Finset.mem_range.mp hl
    have h := hIp i ⟨l, hl'⟩ q w hq hw J hJ1 hJ2
    rw [hCjl i l hl']
    have hexp : Real.exp (-(dI i ⟨l, hl'⟩ * ‖q‖)) ≤ Real.exp (-(dec * ‖q‖)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hdecI i ⟨l, hl'⟩) (norm_nonneg q)))
    have e : ∑ m ∈ Finset.range J, q⁻¹ ^ m *
        (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 / (l.factorial : ℂ)) =
        ∑ m ∈ Finset.range J, (iteratedDeriv l (fun x => (T.inner i).innerFormal m x w) 0 /
          (l.factorial : ℂ)) * q⁻¹ ^ m :=
      Finset.sum_congr rfl (fun m _ => mul_comm _ _)
    rw [e]
    exact h.trans (mul_le_mul_of_nonneg_left hexp (hCI _ _).le)
  -- the comparison of one term
  have hζ'2 : ∀ j, ‖ζ' j‖ < 2 * r := fun j =>
    lt_of_le_of_lt (norm_le_pi_norm ζ' j) (by simpa using hζ')
  have hcore := slowCore_term_core hr T α jQ J hJ1' q ζ' hw hq hζ'2 Gall hGi hG0 hgG ρ hρ0 hρr hρf hρN
    Cb (fun i l => hCb i l q w hq hw) hρU S hS hGJS hG2 hsS CO dec hO Cj hCj0 hJet
  -- the identifications of both sides
  have hId1 : T.infiniteCoeff jQ α q ζ' w = smallTaylorCoeff (slowCorePsi T jQ q ζ' (α 0 + 1)) (0, w) α := rfl
  have hId2 := slowCore_formal_identity hr T α jQ J q hζ' hw hρ0 hρr
  rw [hId1, hId2]
  refine hcore.trans ?_
  -- the final algebra
  have hX0 : 0 ≤ T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖)) :=
    mul_nonneg (mul_nonneg (pow_nonneg hgpos.le _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  have hhalf := slowCore_half_pow_le J (x := ‖q‖) (dec := dec) (p := p) (norm_nonneg q) hdec hdecp hJ1
  have hnum : CO * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖)) +
      16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius *
        ((∑ l ∈ Finset.range (α 0 + 1), ρ ^ l) * (∑ i, ∑ l ∈ Finset.range (α 0 + 1), Cj i l) *
          Real.exp (-(dec * ‖q‖))) +
      4 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / 2) ^ J ≤
        (CO + 16 * Cρ * CJ / T.outer.radius + 4) *
          (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖))) := by
    have h4 : 4 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / 2) ^ J ≤
        4 * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖))) := by
      have hc : 0 ≤ 4 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hgpos.le _)) (Nat.cast_nonneg _)
      calc 4 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / 2) ^ J
          ≤ 4 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖)) :=
            mul_le_mul_of_nonneg_left hhalf hc
        _ = 4 * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖))) := by ring
    have hB : 16 * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) / T.outer.radius *
        ((∑ l ∈ Finset.range (α 0 + 1), ρ ^ l) * (∑ i, ∑ l ∈ Finset.range (α 0 + 1), Cj i l) *
          Real.exp (-(dec * ‖q‖))) =
        16 * Cρ * CJ / T.outer.radius * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖))) := by
      rw [hCρdef, hCJdef]
      ring
    have hA : CO * T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖)) =
        CO * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖))) := by ring
    have hsplit : (CO + 16 * Cρ * CJ / T.outer.radius + 4) *
        (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖))) =
        CO * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖))) +
          16 * Cρ * CJ / T.outer.radius * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖))) +
          4 * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖))) := by ring
    rw [hA, hB, hsplit]
    linarith [h4]
  have hdiv := div_le_div_of_nonneg_right hnum hρS.le
  calc _ ≤ _ := hdiv
    _ = (CO + 16 * Cρ * CJ / T.outer.radius + 4) / ρ ^ (∑ j, α j) *
          T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖)) := by
        field_simp

/-- The infinite-anchor profile coefficients of an expansion are their optimal `q⁻¹` expansions with the canonical
formal coefficients, up to `e^{-decay ‖q‖}`.
Proof sketch. Per term. (1) Re-expansion: for `ζ' ∈ ball 0 (2 r)`,
`chargeSeries (κ' ↦ formalCoeff jQ jq ![α 0, α 1, κ'] w) ζ'` is the `![α 0, α 1]` Taylor coefficient at `0` of
`v ↦ formalSeries jQ jq (![v 0, v 1, ζ'], w)` (absolute convergence on the polydisc of radius `< formalRadius`, uniqueness of
coefficients). (2) That coefficient is the `s^{jq}` coefficient of the `![α 0, α 1]` Taylor coefficient of the composition
`∑_k outerFormal jQ k (![v, ζ'], w) (∑_l innerFormal_i l (v 0) w s^l) s^k` (derivatives in `v` and `s` commute), whose inner
arguments up to `v 0`-degree `α 0` are `∑_{l} ∑_{β ≤ α 0} [z^β] innerFormal_i l s^l (v 0)^β`. (3) The left side is the
`![α 0, α 1]` coefficient of `infiniteSlice jQ (α 0 + 1) q ζ'`; expand `outer` (`outer_formal`, Cauchy in `v` on a small bidisc)
and the jets (`infinite_formal`: `innerInfinite_i β ≈ ∑_{l<J} [z^β] innerFormal_i l q⁻¹^l` up to `e^{-c‖q‖}`), then the
composition truncation of `exists_fringe_innerFormal` step (3) with the coefficient bounds from `outerFormal_bound`,
`innerFormal_bound` (Cauchy in `z` on `‖z‖ < formalRadius`). Constants depend on `α`. Sum over the terms of `π`.
Source: `06-additive.tex:993–1001,1018–1020,1299–1311`. -/
theorem exists_infinite_formal (hr : 0 < r) (hθ₀ : 1 ≤ θ₀)
    (E : SlowChargeExpansion d r θ₀ α₀ room upper) (π : ℤ × ℤ × ℕ × ℕ) (α : Fin 2 → ℕ) :
    ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ζ' ∈ Metric.ball 0 (2 * r) → w ∈ room →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖E.infinite π jQ α q ζ' w -
              ∑ jq ∈ Finset.range J,
                chargeSeries
                  (fun κ' => E.formal π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq‖ ≤
            constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by
  choose G0 p0 hG0 hp0 hP using fun t : Fin E.count => term_infinite_formal hr hθ₀ (E.term t) α
  obtain ⟨pmin, hpmin, hpmin_le⟩ := slowCore_exists_pos_le p0 hp0
  have hG0sum : 0 ≤ ∑ t, G0 t := Finset.sum_nonneg fun t _ => (hG0 t).le
  refine ⟨1 + ∑ t, G0 t, pmin, by linarith, hpmin, ?_⟩
  intro proportion hprop hle
  choose decay constant hdec hcon hbd using fun t : Fin E.count =>
    hP t proportion hprop (le_trans hle (hpmin_le t))
  obtain ⟨dmin, hdmin, hdmin_le⟩ := slowCore_exists_pos_le decay hdec
  have hCsum : 0 ≤ ∑ t, constant t := Finset.sum_nonneg fun t _ => (hcon t).le
  refine ⟨dmin, 1 + ∑ t, constant t, hdmin, by linarith, ?_⟩
  intro jQ q ζ' w hq hζ hw J hJ1 hJ2
  have hGpos : 0 < 1 + ∑ t, G0 t := by linarith
  have hformal : ∀ jq : ℕ,
      chargeSeries (fun κ' => E.formal π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' =
        ∑ t ∈ E.termsOf π,
          chargeSeries (fun κ' => (E.term t).formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' := by
    intro jq
    exact slowCore_chargeSeries_sum (E.termsOf π)
      (fun t κ' => (E.term t).formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ'
      (fun t _ => term_formalCoeff_summable hr (E.term t) jQ jq α hζ hw)
  have hdiff : E.infinite π jQ α q ζ' w - ∑ jq ∈ Finset.range J,
      chargeSeries (fun κ' => E.formal π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq =
      ∑ t ∈ E.termsOf π, ((E.term t).infiniteCoeff jQ α q ζ' w -
        ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' => (E.term t).formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' *
            q⁻¹ ^ jq) := by
    unfold SlowChargeExpansion.infinite
    simp only [hformal, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  have hGle : ∀ t, G0 t ≤ 1 + ∑ t, G0 t := fun t =>
    le_trans (Finset.single_le_sum (fun s _ => (hG0 s).le) (Finset.mem_univ t)) (by linarith)
  set K : ℝ := (1 + ∑ t, G0 t) ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dmin * ‖q‖)) with hKdef
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact mul_nonneg (mul_nonneg (pow_nonneg hGpos.le _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  have hterm : ∀ t ∈ E.termsOf π,
      ‖(E.term t).infiniteCoeff jQ α q ζ' w - ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' => (E.term t).formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' *
            q⁻¹ ^ jq‖ ≤ constant t * K := by
    intro t _
    have hexp : Real.exp (-(decay t * ‖q‖)) ≤ Real.exp (-(dmin * ‖q‖)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right (hdmin_le t) (norm_nonneg q)
      linarith
    have hpow : G0 t ^ (jQ + 1) ≤ (1 + ∑ t, G0 t) ^ (jQ + 1) :=
      pow_le_pow_left₀ (hG0 t).le (hGle t) _
    have h2 : G0 t ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay t * ‖q‖)) ≤
        (1 + ∑ t, G0 t) ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dmin * ‖q‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)) hexp (Real.exp_pos _).le
        (mul_nonneg (pow_nonneg hGpos.le _) (Nat.cast_nonneg _))
    calc ‖(E.term t).infiniteCoeff jQ α q ζ' w - ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' => (E.term t).formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' *
              q⁻¹ ^ jq‖
        ≤ constant t * G0 t ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay t * ‖q‖)) :=
          hbd t jQ q ζ' w hq hζ hw J hJ1 hJ2
      _ = constant t * (G0 t ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay t * ‖q‖))) := by ring
      _ ≤ constant t * ((1 + ∑ t, G0 t) ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dmin * ‖q‖))) :=
          mul_le_mul_of_nonneg_left h2 (hcon t).le
      _ = constant t * K := by rw [hKdef]
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ t ∈ E.termsOf π, ‖(E.term t).infiniteCoeff jQ α q ζ' w - ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' => (E.term t).formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' *
            q⁻¹ ^ jq‖
      ≤ ∑ t ∈ E.termsOf π, constant t * K := Finset.sum_le_sum hterm
    _ ≤ ∑ t, constant t * K :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ =>
          mul_nonneg (hcon t).le hK0
    _ = (∑ t, constant t) * K := by rw [Finset.sum_mul]
    _ ≤ (1 + ∑ t, constant t) * K := mul_le_mul_of_nonneg_right (by linarith) hK0
    _ = (1 + ∑ t, constant t) * (1 + ∑ t, G0 t) ^ (jQ + 1) * (jQ.factorial : ℝ) *
          Real.exp (-(dmin * ‖q‖)) := by rw [hKdef]; ring

end SlowChargeExpansion

end Hilbert16.AdditiveB
