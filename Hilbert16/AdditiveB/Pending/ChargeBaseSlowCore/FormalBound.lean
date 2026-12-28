import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.SmallTaylorCauchy
/-! # Cauchy bound of the formal coefficients of a slow expansion -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner chargeArguments chargeSeries
  chargeProfileSum)
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeExpansion

variable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}

/-- Geometric sums with ratio at most one half are at most two. -/
private theorem geom_sum_le_two {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 2) (n : ℕ) :
    ∑ i ∈ Finset.range n, τ ^ i ≤ 2 := by
  have h := geom_sum_mul τ n
  have hn : 0 ≤ τ ^ n := pow_nonneg h0 n
  have hS : 0 ≤ ∑ i ∈ Finset.range n, τ ^ i := Finset.sum_nonneg fun i _ => pow_nonneg h0 i
  nlinarith [mul_nonneg hS (by linarith : (0 : ℝ) ≤ 1 / 2 - τ)]

/-- A factorial is at most the power of any upper bound for its index. -/
private theorem factorial_le_pow_of_le {k N : ℕ} (h : k ≤ N) :
    (k.factorial : ℝ) ≤ (N : ℝ) ^ k := by
  have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
  have h2 : k ^ k ≤ N ^ k := Nat.pow_le_pow_left h k
  exact_mod_cast h1.trans h2

/-- The bound `(N + 1) ^ N ≤ e ^ (N + 1) N!`. -/
private theorem succ_pow_le_exp_mul_factorial (N : ℕ) :
    ((N : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) + 1) * (N.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (N : ℝ) + 1) (by positivity) (N + 1)
  have hf : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfpos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [hf, div_le_iff₀ (mul_pos hpos hfpos)] at h
  have hpow : ((N : ℝ) + 1) ^ (N + 1) = ((N : ℝ) + 1) ^ N * ((N : ℝ) + 1) := pow_succ _ _
  rw [hpow] at h
  refine le_of_mul_le_mul_right ?_ hpos
  calc ((N : ℝ) + 1) ^ N * ((N : ℝ) + 1)
      ≤ Real.exp ((N : ℝ) + 1) * (((N : ℝ) + 1) * (N.factorial : ℝ)) := h
    _ = Real.exp ((N : ℝ) + 1) * (N.factorial : ℝ) * ((N : ℝ) + 1) := by ring

/-- Cauchy's estimate for the `n`-th Taylor coefficient at `0` of a function that is differentiable on
the closed disc of radius `σ` and bounded there by `C`. -/
private theorem cauchy_iteratedDeriv_le {F : ℂ → ℂ} {σ C : ℝ} (n : ℕ) (hσ : 0 < σ)
    (hd : ∀ s : ℂ, ‖s‖ ≤ σ → DifferentiableAt ℂ F s) (hC : ∀ s : ℂ, ‖s‖ = σ → ‖F s‖ ≤ C) :
    ‖iteratedDeriv n F 0‖ ≤ n.factorial * C / σ ^ n := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hσ ⟨?_, ?_⟩ ?_
  · intro s hs
    exact (hd s (le_of_lt (mem_ball_zero_iff.mp hs))).differentiableWithinAt
  · rw [closure_ball (0 : ℂ) hσ.ne']
    intro s hs
    exact (hd s (mem_closedBall_zero_iff.mp hs)).continuousAt.continuousWithinAt
  · intro s hs
    exact hC s (mem_sphere_zero_iff_norm.mp hs)

/-- The `n`-th derivative in the first variable at `0` of a function of a pair is the derivative of the
joint map in the direction `(1, 0)`. -/
private theorem slice_iteratedDeriv_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (H : ℂ × P → ℂ) (U : Set (ℂ × P)) (hU : IsOpen U) (hH : AnalyticOnNhd ℂ H U) (n : ℕ)
    (p : P) (hp : ((0 : ℂ), p) ∈ U) :
    iteratedDeriv n (fun s : ℂ => H (s, p)) 0 =
      iteratedFDeriv ℂ n H ((0 : ℂ), p) (fun _ => ((1 : ℂ), (0 : P))) := by
  let L : ℂ →L[ℂ] ℂ × P := ContinuousLinearMap.inl ℂ ℂ P
  let c : ℂ × P := ((0 : ℂ), p)
  let f : ℂ × P → ℂ := fun z => H (z + c)
  let s : Set (ℂ × P) := (fun z => z + c) ⁻¹' U
  have hs : IsOpen s := hU.preimage (continuous_id.add continuous_const)
  have hfc : ContDiffOn ℂ n f s :=
    (hH.contDiffOn hU.uniqueDiffOn).comp ((contDiff_id.add contDiff_const).contDiffOn)
      (fun z hz => hz)
  have hLs : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have hx : L 0 ∈ s := by
    simp only [s, Set.mem_preimage, map_zero, zero_add]
    simpa [c] using hp
  have key := ContinuousLinearMap.iteratedFDerivWithin_comp_right L hfc hs.uniqueDiffOn
    hLs.uniqueDiffOn hx (i := n) (by exact_mod_cast le_rfl)
  have hcomp : f ∘ L = fun t : ℂ => H (t, p) := by
    funext t
    simp [f, c, L]
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hcomp]
  rw [iteratedFDerivWithin_of_isOpen n hLs (show (0 : ℂ) ∈ L ⁻¹' s from hx)] at key
  rw [iteratedFDerivWithin_of_isOpen n hs hx] at key
  rw [key]
  have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℂ) (f := H) n c (L 0)
  have hfun : (fun z => H (z + c)) = f := rfl
  rw [hfun] at hshift
  rw [hshift]
  simp [c, L]

/-- Evaluating a finite sum of `c l * 0 ^ l` gives the constant term. -/
private theorem sum_range_mul_zero_pow (f : ℕ → ℂ) (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), f l * (0 : ℂ) ^ l = f 0 := by
  rw [Finset.sum_range_succ']
  simp

/-- The first-variable derivative of order `n` at `0` of a function of a pair is analytic in the second
variable wherever the joint map is analytic at `(0, p)`. -/
private theorem analyticAt_slice_iteratedFDeriv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (H : ℂ × P → ℂ) (n : ℕ) (p0 : P) (hH : AnalyticAt ℂ H ((0 : ℂ), p0)) :
    AnalyticAt ℂ (fun p : P => iteratedFDeriv ℂ n H ((0 : ℂ), p) (fun _ => ((1 : ℂ), (0 : P))))
      p0 := by
  have hA : AnalyticOnNhd ℂ H {x : ℂ × P | AnalyticAt ℂ H x} := fun x hx => hx
  have hI : AnalyticOnNhd ℂ (iteratedFDeriv ℂ n H) {x : ℂ × P | AnalyticAt ℂ H x} :=
    hA.iteratedFDeriv n
  have hI0 : AnalyticAt ℂ (iteratedFDeriv ℂ n H) ((0 : ℂ), p0) := hI _ hH
  have hinr : AnalyticAt ℂ (fun p : P => ((0 : ℂ), p)) p0 :=
    (ContinuousLinearMap.inr ℂ ℂ P).analyticAt p0
  have hcomp : AnalyticAt ℂ (fun p : P => iteratedFDeriv ℂ n H ((0 : ℂ), p)) p0 :=
    hI0.comp hinr
  have hev := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => ℂ × P) ℂ
    (fun _ => ((1 : ℂ), (0 : P)))).analyticAt (iteratedFDeriv ℂ n H ((0 : ℂ), p0))
  exact AnalyticAt.comp (f := fun p : P => iteratedFDeriv ℂ n H ((0 : ℂ), p)) (x := p0) hev hcomp

/-- The `n`-th Taylor coefficient in the first variable of a joint analytic map is analytic in the
second variable. -/
private theorem analyticAt_iteratedDeriv_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (H : ℂ × P → ℂ) (n : ℕ) (p0 : P) (hH : AnalyticAt ℂ H ((0 : ℂ), p0)) :
    AnalyticAt ℂ (fun p : P => iteratedDeriv n (fun s : ℂ => H (s, p)) 0) p0 := by
  have hU : IsOpen {x : ℂ × P | AnalyticAt ℂ H x} := isOpen_analyticAt ℂ H
  have hA : AnalyticOnNhd ℂ H {x : ℂ × P | AnalyticAt ℂ H x} := fun x hx => hx
  have hV : IsOpen ((fun p : P => ((0 : ℂ), p)) ⁻¹' {x : ℂ × P | AnalyticAt ℂ H x}) :=
    hU.preimage (continuous_const.prodMk continuous_id)
  have hmem : p0 ∈ (fun p : P => ((0 : ℂ), p)) ⁻¹' {x : ℂ × P | AnalyticAt ℂ H x} := hH
  have hev : (fun p : P => iteratedDeriv n (fun s : ℂ => H (s, p)) 0) =ᶠ[nhds p0]
      (fun p : P => iteratedFDeriv ℂ n H ((0 : ℂ), p) (fun _ => ((1 : ℂ), (0 : P)))) := by
    filter_upwards [hV.mem_nhds hmem] with p hp
    exact slice_iteratedDeriv_eq H _ hU hA n p hp
  exact (analyticAt_slice_iteratedFDeriv H n p0 hH).congr hev.symm

/-- The formal series of a term is analytic jointly in the small arguments and the bounded arguments
at every point whose small part lies inside the formal radius of the outer series and whose bounded part
lies in the room. -/
private theorem formalSeries_analyticAt {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (t : SlowChargeTerm d r θ₀ α₀ room upper) (jQ jq : ℕ) (ζ0 : Fin 5 → ℂ)
    (w0 : ComplexSpace a) (hζ : ‖ζ0‖ < t.outer.formalRadius) (hw : w0 ∈ room) :
    AnalyticAt ℂ (t.formalSeries jQ jq) (ζ0, w0) := by
  let H : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) → ℂ := fun x =>
    ∑ k ∈ Finset.range (jq + 1), t.outer.outerFormal jQ k x.2.1 x.2.2
        (fun i => ∑ l ∈ Finset.range (jq + 1), (t.inner i).innerFormal l (x.2.1 0) x.2.2 * x.1 ^ l) *
      x.1 ^ k
  have hformal : t.formalSeries jQ jq =
      fun p => iteratedDeriv jq (fun s : ℂ => H (s, p)) 0 / (jq.factorial : ℂ) := rfl
  rw [hformal]
  have hz0 : ‖ζ0 0‖ < t.outer.formalRadius := lt_of_le_of_lt (norm_le_pi_norm ζ0 0) hζ
  have hzin : ∀ i : Fin t.slots, ζ0 0 ∈ Metric.ball (0 : ℂ) (t.inner i).formalRadius := fun i => by
    rw [mem_ball_zero_iff]
    exact lt_of_lt_of_le hz0 (t.formalRadius_le i)
  let x0 : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) := ((0 : ℂ), (ζ0, w0))
  let U : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) → ComplexSpace t.slots := fun x i =>
    ∑ l ∈ Finset.range (jq + 1), (t.inner i).innerFormal l (x.2.1 0) x.2.2 * x.1 ^ l
  have hζpt : AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => x.2.1) x0 :=
    analyticAt_fst.comp analyticAt_snd
  have hwpt : AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => x.2.2) x0 :=
    analyticAt_snd.comp analyticAt_snd
  have hz0pt : AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => x.2.1 0) x0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt _).comp hζpt
  have hpt : AnalyticAt ℂ
      (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => (x.2.1 0, x.2.2)) x0 :=
    hz0pt.prod hwpt
  have hinner : ∀ (i : Fin t.slots) (l : ℕ),
      AnalyticAt ℂ (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) =>
        (t.inner i).innerFormal l (x.2.1 0) x.2.2 * x.1 ^ l) x0 := by
    intro i l
    have hq : AnalyticAt ℂ (fun q : ℂ × ComplexSpace a => (t.inner i).innerFormal l q.1 q.2)
        (ζ0 0, w0) :=
      (t.inner i).innerFormal_analytic l (ζ0 0, w0) ⟨hzin i, hw⟩
    exact (AnalyticAt.comp (f := fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => (x.2.1 0, x.2.2))
      (x := x0) hq hpt).mul (analyticAt_fst.pow l)
  have hU : AnalyticAt ℂ U x0 :=
    analyticAt_pi_iff.2 fun i => Finset.analyticAt_fun_sum _ (fun l _ => hinner i l)
  have hUmem : U x0 ∈ Metric.ball t.outer.center t.outer.radius := by
    rw [Metric.mem_ball, dist_pi_lt_iff t.outer.radius_pos]
    intro i
    have h0 : U x0 i = (t.inner i).innerFormal 0 (ζ0 0) w0 := by
      show ∑ l ∈ Finset.range (jq + 1), (t.inner i).innerFormal l (ζ0 0) w0 * (0 : ℂ) ^ l = _
      exact sum_range_mul_zero_pow (fun l => (t.inner i).innerFormal l (ζ0 0) w0) jq
    rw [h0, dist_eq_norm]
    have hb := t.formal_mem i (ζ0 0) w0 hz0 hw
    linarith [t.outer.radius_pos]
  let G1 : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) →
      (Fin 5 → ℂ) × (ComplexSpace a × ComplexSpace t.slots) := fun x => (x.2.1, (x.2.2, U x))
  have hG1 : AnalyticAt ℂ G1 x0 := hζpt.prod (hwpt.prod hU)
  have hOk : ∀ k : ℕ, AnalyticAt ℂ
      (fun x : ℂ × ((Fin 5 → ℂ) × ComplexSpace a) => t.outer.outerFormal jQ k x.2.1 x.2.2 (U x)) x0 :=
    fun k => (t.outer.outerFormal_analytic jQ k (G1 x0)
      (Set.mk_mem_prod (mem_ball_zero_iff.2 hζ) (Set.mk_mem_prod hw hUmem))).comp hG1
  have hH : AnalyticAt ℂ H ((0 : ℂ), (ζ0, w0)) :=
    Finset.analyticAt_fun_sum _ (fun k _ => (hOk k).mul (analyticAt_fst.pow k))
  exact (analyticAt_iteratedDeriv_slice H jq (ζ0, w0) hH).div_const

/-- For one term and small arguments inside the formal radius, the formal series is bounded by a Cauchy estimate
on the circle of radius `c0 / (g (jq + 1))`, on which the inner kernels stay in the ball of the outer
series. -/
private theorem formalSeries_norm_le {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (t : SlowChargeTerm d r θ₀ α₀ room upper) (jQ jq : ℕ) (g c0 : ℝ)
    (hg1 : 1 ≤ g) (hgo : t.outer.gevrey ≤ g) (hgi : ∀ i, (t.inner i).gevrey ≤ g)
    (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hc0e : c0 ≤ t.outer.radius / (8 * g))
    (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (hζ : ‖ζ‖ < t.outer.formalRadius) (hw : w ∈ room) :
    ‖t.formalSeries jQ jq (ζ, w)‖ ≤
      2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) / (c0 / (g * ((jq : ℝ) + 1))) ^ jq := by
  have hg0 : 0 < g := lt_of_lt_of_le one_pos hg1
  have hN : (0 : ℝ) < (jq : ℝ) + 1 := by positivity
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = c0 / (g * ((jq : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hσdef]
  have hσpos : 0 < σ := by rw [hσdef]; exact div_pos hc0 (mul_pos hg0 hN)
  have hτ : g * σ * ((jq : ℝ) + 1) = c0 := by
    rw [hσdef]; field_simp
  have hz0 : ‖ζ 0‖ < t.outer.formalRadius := lt_of_le_of_lt (norm_le_pi_norm ζ 0) hζ
  have hzin : ∀ i : Fin t.slots, ‖ζ 0‖ < (t.inner i).formalRadius := fun i =>
    lt_of_lt_of_le hz0 (t.formalRadius_le i)
  have hinner_bound : ∀ (i : Fin t.slots) (k : ℕ),
      ‖(t.inner i).innerFormal k (ζ 0) w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ) := by
    intro i k
    have h := (t.inner i).innerFormal_bound k (ζ 0) w (hzin i) hw
    have hgp : (t.inner i).gevrey ^ (k + 1) ≤ g ^ (k + 1) :=
      pow_le_pow_left₀ (by linarith [(t.inner i).one_le_gevrey]) (hgi i) _
    exact h.trans (mul_le_mul_of_nonneg_right hgp (Nat.cast_nonneg _))
  let U : ℂ → ComplexSpace t.slots := fun s i =>
    ∑ l ∈ Finset.range (jq + 1), (t.inner i).innerFormal l (ζ 0) w * s ^ l
  have hUc : ∀ (s : ℂ) (i : Fin t.slots), U s i =
      ∑ l ∈ Finset.range jq, (t.inner i).innerFormal (l + 1) (ζ 0) w * s ^ (l + 1) +
        (t.inner i).innerFormal 0 (ζ 0) w := by
    intro s i
    simp only [U]
    rw [Finset.sum_range_succ']
    simp
  have h8 : 8 * (g * c0) ≤ t.outer.radius := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * g)).1 hc0e
    nlinarith
  have hUsum : ∀ (s : ℂ), ‖s‖ ≤ σ → ∀ i : Fin t.slots,
      ‖U s i - t.outer.center i‖ < t.outer.radius := by
    intro s hs i
    have hterm : ∀ l ∈ Finset.range jq,
        ‖(t.inner i).innerFormal (l + 1) (ζ 0) w * s ^ (l + 1)‖ ≤ g * c0 ^ (l + 1) := by
      intro l hl
      have hlq : l < jq := Finset.mem_range.mp hl
      rw [norm_mul, norm_pow]
      have hs' : ‖s‖ ^ (l + 1) ≤ σ ^ (l + 1) := pow_le_pow_left₀ (norm_nonneg _) hs _
      have hfac : ((l + 1).factorial : ℝ) ≤ ((jq : ℝ) + 1) ^ (l + 1) := by
        have := factorial_le_pow_of_le (k := l + 1) (N := jq + 1) (by omega)
        push_cast at this
        exact this
      have hc := hinner_bound i (l + 1)
      calc ‖(t.inner i).innerFormal (l + 1) (ζ 0) w‖ * ‖s‖ ^ (l + 1)
          ≤ (g ^ (l + 1 + 1) * ((l + 1).factorial : ℝ)) * σ ^ (l + 1) :=
            mul_le_mul hc hs' (pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (pow_nonneg hg0.le _) (Nat.cast_nonneg _))
        _ = g * (g ^ (l + 1) * ((l + 1).factorial : ℝ) * σ ^ (l + 1)) := by ring
        _ ≤ g * c0 ^ (l + 1) := by
            apply mul_le_mul_of_nonneg_left _ hg0.le
            calc g ^ (l + 1) * ((l + 1).factorial : ℝ) * σ ^ (l + 1)
                ≤ g ^ (l + 1) * ((jq : ℝ) + 1) ^ (l + 1) * σ ^ (l + 1) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hfac (pow_nonneg hg0.le _)) (pow_nonneg hσpos.le _)
              _ = (g * σ * ((jq : ℝ) + 1)) ^ (l + 1) := by rw [mul_pow, mul_pow]; ring
              _ = c0 ^ (l + 1) := by rw [hτ]
    have hsum_bound : ‖∑ l ∈ Finset.range jq,
        (t.inner i).innerFormal (l + 1) (ζ 0) w * s ^ (l + 1)‖ ≤ 2 * (g * c0) := by
      calc _ ≤ ∑ l ∈ Finset.range jq, ‖(t.inner i).innerFormal (l + 1) (ζ 0) w * s ^ (l + 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.range jq, g * c0 ^ (l + 1) := Finset.sum_le_sum hterm
        _ = g * c0 * ∑ l ∈ Finset.range jq, c0 ^ l := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l _
            ring
        _ ≤ g * c0 * 2 := mul_le_mul_of_nonneg_left (geom_sum_le_two hc0.le hc0h jq)
            (mul_nonneg hg0.le hc0.le)
        _ = 2 * (g * c0) := by ring
    have hcen := t.formal_mem i (ζ 0) w hz0 hw
    have heq : U s i - t.outer.center i =
        (∑ l ∈ Finset.range jq, (t.inner i).innerFormal (l + 1) (ζ 0) w * s ^ (l + 1)) +
          ((t.inner i).innerFormal 0 (ζ 0) w - t.outer.center i) := by
      rw [hUc s i]; ring
    rw [heq]
    have hR := t.outer.radius_pos
    calc ‖(∑ l ∈ Finset.range jq, (t.inner i).innerFormal (l + 1) (ζ 0) w * s ^ (l + 1)) +
          ((t.inner i).innerFormal 0 (ζ 0) w - t.outer.center i)‖
        ≤ ‖∑ l ∈ Finset.range jq, (t.inner i).innerFormal (l + 1) (ζ 0) w * s ^ (l + 1)‖ +
            ‖(t.inner i).innerFormal 0 (ζ 0) w - t.outer.center i‖ := norm_add_le _ _
      _ < t.outer.radius := by linarith
  have hUball : ∀ s : ℂ, ‖s‖ ≤ σ → U s ∈ Metric.ball t.outer.center t.outer.radius := by
    intro s hs
    rw [Metric.mem_ball, dist_pi_lt_iff t.outer.radius_pos]
    intro i
    rw [dist_eq_norm]
    exact hUsum s hs i
  have hOuter : ∀ (s : ℂ), ‖s‖ ≤ σ → ∀ k : ℕ,
      ‖t.outer.outerFormal jQ k ζ w (U s)‖ ≤
        g ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) := by
    intro s hs k
    have hb := t.outer.outerFormal_bound jQ k ζ w (U s) (mem_ball_zero_iff.2 hζ) hw (hUball s hs)
    have hgp : t.outer.gevrey ^ (jQ + k + 1) ≤ g ^ (jQ + k + 1) :=
      pow_le_pow_left₀ (by linarith [t.outer.one_le_gevrey]) hgo _
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hgp (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  let F : ℂ → ℂ := fun s => ∑ k ∈ Finset.range (jq + 1), t.outer.outerFormal jQ k ζ w (U s) * s ^ k
  have hkpow : ∀ k ∈ Finset.range (jq + 1), (g ^ k * (k.factorial : ℝ)) * σ ^ k ≤ c0 ^ k := by
    intro k hk
    have hkq : k ≤ jq + 1 := by have := Finset.mem_range.mp hk; omega
    have hf : (k.factorial : ℝ) ≤ ((jq : ℝ) + 1) ^ k := by
      have := factorial_le_pow_of_le (k := k) (N := jq + 1) hkq
      push_cast at this
      exact this
    calc (g ^ k * (k.factorial : ℝ)) * σ ^ k ≤ g ^ k * ((jq : ℝ) + 1) ^ k * σ ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (pow_nonneg hg0.le _))
            (pow_nonneg hσpos.le _)
      _ = (g * σ * ((jq : ℝ) + 1)) ^ k := by rw [mul_pow, mul_pow]; ring
      _ = c0 ^ k := by rw [hτ]
  have hF_sphere : ∀ s : ℂ, ‖s‖ = σ → ‖F s‖ ≤ 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) := by
    intro s hs
    have hsb : ‖s‖ ≤ σ := hs.le
    have hgj : (0 : ℝ) ≤ g ^ (jQ + 1) * (jQ.factorial : ℝ) :=
      mul_nonneg (pow_nonneg hg0.le _) (Nat.cast_nonneg _)
    calc ‖F s‖ ≤ ∑ k ∈ Finset.range (jq + 1),
          ‖t.outer.outerFormal jQ k ζ w (U s) * s ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (jq + 1), (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * c0 ^ k := by
          apply Finset.sum_le_sum
          intro k hk
          rw [norm_mul, norm_pow, hs]
          have hO := hOuter s hsb k
          have hk' := hkpow k hk
          calc ‖t.outer.outerFormal jQ k ζ w (U s)‖ * σ ^ k
              ≤ g ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) * σ ^ k :=
                mul_le_mul_of_nonneg_right hO (pow_nonneg hσpos.le _)
            _ = (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * ((g ^ k * (k.factorial : ℝ)) * σ ^ k) := by
                ring
            _ ≤ (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * c0 ^ k :=
                mul_le_mul_of_nonneg_left hk' hgj
      _ = (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * ∑ k ∈ Finset.range (jq + 1), c0 ^ k := by
          rw [Finset.mul_sum]
      _ ≤ (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (geom_sum_le_two hc0.le hc0h _) hgj
      _ = 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) := by ring
  have hF_diff : ∀ s : ℂ, ‖s‖ ≤ σ → DifferentiableAt ℂ F s := by
    intro s hs
    have hanU : AnalyticAt ℂ U s := analyticAt_pi_iff.2 fun i =>
      Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (analyticAt_id.pow l)
    have hG2 : AnalyticAt ℂ (fun s' : ℂ => (ζ, (w, U s'))) s :=
      analyticAt_const.prod (analyticAt_const.prod hanU)
    have hOk : ∀ k : ℕ, AnalyticAt ℂ (fun s' : ℂ => t.outer.outerFormal jQ k ζ w (U s')) s :=
      fun k => AnalyticAt.comp (x := s) (f := fun s' : ℂ => (ζ, (w, U s')))
        (t.outer.outerFormal_analytic jQ k (ζ, (w, U s))
          (Set.mk_mem_prod (mem_ball_zero_iff.2 hζ) (Set.mk_mem_prod hw (hUball s hs)))) hG2
    have hFa : AnalyticAt ℂ F s :=
      Finset.analyticAt_fun_sum _ fun k _ => (hOk k).mul (analyticAt_id.pow k)
    exact hFa.differentiableAt
  have hcauchy := cauchy_iteratedDeriv_le (F := F) jq hσpos hF_diff hF_sphere
  have hsf : t.formalSeries jQ jq (ζ, w) = iteratedDeriv jq F 0 / (jq.factorial : ℂ) := rfl
  rw [hsf, norm_div, Complex.norm_natCast]
  have hfpos : (0 : ℝ) < (jq.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos jq
  calc ‖iteratedDeriv jq F 0‖ / (jq.factorial : ℝ)
      ≤ ((jq.factorial : ℝ) * (2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ))) / σ ^ jq) /
          (jq.factorial : ℝ) := div_le_div_of_nonneg_right hcauchy hfpos.le
    _ = 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) / σ ^ jq := by
        field_simp

/-- Each term has a coefficient bound of the required shape with a constant depending on the term only. -/
private theorem term_formalCoeff_bound {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (hr : 0 < r) (t : SlowChargeTerm d r θ₀ α₀ room upper) :
    ∃ G : ℝ, 0 < G ∧ ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ room,
      ‖t.formalCoeff jQ jq κ w‖ ≤
        G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * (2 * r)) ^ (∑ i, κ i) := by
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = t.outer.gevrey + ∑ i, (t.inner i).gevrey := ⟨_, rfl⟩
  have hnn : ∀ i, 0 ≤ (t.inner i).gevrey := fun i => by linarith [(t.inner i).one_le_gevrey]
  have hsum_nn : 0 ≤ ∑ i, (t.inner i).gevrey := Finset.sum_nonneg fun i _ => hnn i
  have hg1 : 1 ≤ g := by rw [hgdef]; linarith [t.outer.one_le_gevrey]
  have hg0 : 0 < g := by linarith
  have hgo : t.outer.gevrey ≤ g := by rw [hgdef]; linarith
  have hgi : ∀ i, (t.inner i).gevrey ≤ g := fun i => by
    rw [hgdef]
    have := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    linarith [t.outer.one_le_gevrey]
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = min (1 / 2) (t.outer.radius / (8 * g)) := ⟨_, rfl⟩
  have hc0 : 0 < c0 := by
    rw [hc0def]; exact lt_min (by norm_num) (div_pos t.outer.radius_pos (by linarith))
  have hc0h : c0 ≤ 1 / 2 := by rw [hc0def]; exact min_le_left _ _
  have hc0e : c0 ≤ t.outer.radius / (8 * g) := by rw [hc0def]; exact min_le_right _ _
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = Real.exp 1 * g / c0 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hBdef]; exact div_pos (mul_pos (Real.exp_pos 1) hg0) hc0
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = 2 * Real.exp 1 * (B + g) := ⟨_, rfl⟩
  have hGpos : 0 < G := by
    rw [hGdef]; exact mul_pos (mul_pos two_pos (Real.exp_pos 1)) (by linarith)
  have hgG : g ≤ G := by
    rw [hGdef]; nlinarith
  have hBG : B ≤ G := by
    rw [hGdef]; nlinarith
  have hG2g : 2 * Real.exp 1 * g ≤ G := by
    rw [hGdef]; nlinarith
  refine ⟨G, hGpos, ?_⟩
  intro jQ jq κ w hw
  -- the Cauchy bound of the formal series on the polydisc of radius `4 r`
  have hρ : 0 < 4 * r := by linarith
  have hf : ∀ y : (Fin 5 → ℂ) × ComplexSpace a, y.2 = ((0 : Fin 5 → ℂ), w).2 →
      (∀ i, ‖y.1 i - ((0 : Fin 5 → ℂ), w).1 i‖ ≤ 4 * r) →
      AnalyticAt ℂ (t.formalSeries jQ jq) y ∧
        ‖t.formalSeries jQ jq y‖ ≤
          2 * Real.exp 1 * g ^ (jQ + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) * B ^ jq := by
    intro y hy2 hy1
    obtain ⟨ζ, v⟩ := y
    simp only at hy2 hy1
    subst hy2
    have hn : ‖ζ‖ ≤ 4 * r := by
      refine (pi_norm_le_iff_of_nonneg hρ.le).2 fun i => ?_
      simpa using hy1 i
    have hζ : ‖ζ‖ < t.outer.formalRadius :=
      lt_of_le_of_lt hn (by linarith [t.outer.formalRadius_gt])
    refine ⟨formalSeries_analyticAt t jQ jq ζ v hζ hw, ?_⟩
    have hS := formalSeries_norm_le t jQ jq g c0 hg1 hgo hgi hc0 hc0h hc0e ζ v hζ hw
    refine hS.trans ?_
    obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = c0 / (g * ((jq : ℝ) + 1)) := ⟨_, rfl⟩
    rw [← hσdef]
    have hN : (0 : ℝ) < (jq : ℝ) + 1 := by positivity
    have hσpos : 0 < σ := by rw [hσdef]; exact div_pos hc0 (mul_pos hg0 hN)
    have hBσ : B * σ = Real.exp 1 / ((jq : ℝ) + 1) := by
      rw [hBdef, hσdef]; field_simp
    have hkey : ((jq : ℝ) + 1) ^ jq ≤ Real.exp 1 ^ jq * Real.exp 1 * (jq.factorial : ℝ) := by
      have h := succ_pow_le_exp_mul_factorial jq
      have hexp : Real.exp ((jq : ℝ) + 1) = Real.exp 1 ^ jq * Real.exp 1 := by
        rw [Real.exp_add, ← Real.exp_nat_mul]; ring_nf
      rw [hexp] at h
      exact h
    have hq : 1 ≤ (Real.exp 1 * (jq.factorial : ℝ)) * (Real.exp 1 / ((jq : ℝ) + 1)) ^ jq := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hN jq), one_mul]
      nlinarith [hkey]
    rw [div_le_iff₀ (pow_pos hσpos jq)]
    have hrhs : 2 * Real.exp 1 * g ^ (jQ + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) * B ^ jq * σ ^ jq
        = 2 * (Real.exp 1 * (jq.factorial : ℝ)) * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) *
            (Real.exp 1 / ((jq : ℝ) + 1)) ^ jq := by
      rw [← hBσ, mul_pow]; ring
    rw [hrhs]
    have hX : (0 : ℝ) ≤ 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) :=
      mul_nonneg two_pos.le (mul_nonneg (pow_nonneg hg0.le _) (Nat.cast_nonneg _))
    calc 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ))
        = (2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ))) * 1 := by ring
      _ ≤ (2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ))) *
            ((Real.exp 1 * (jq.factorial : ℝ)) * (Real.exp 1 / ((jq : ℝ) + 1)) ^ jq) :=
          mul_le_mul_of_nonneg_left hq hX
      _ = 2 * (Real.exp 1 * (jq.factorial : ℝ)) * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) *
            (Real.exp 1 / ((jq : ℝ) + 1)) ^ jq := by ring
  -- the coefficient bound from the Cauchy estimate on the polydisc of radius `4 r`
  have hMG : 2 * Real.exp 1 * g ^ (jQ + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) * B ^ jq ≤
      G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by
    have hGpow : g ^ jQ * (2 * Real.exp 1 * g) ≤ G ^ (jQ + 1) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hg0.le hgG jQ) hG2g
        (mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos 1).le) hg0.le) (pow_nonneg hGpos.le _)
    have hBpow : B ^ jq ≤ G ^ jq := pow_le_pow_left₀ hB0.le hBG jq
    have hsplit : G ^ (jQ + jq + 1) = G ^ (jQ + 1) * G ^ jq := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    have h1 : g ^ jQ * (2 * Real.exp 1 * g) * B ^ jq ≤ G ^ (jQ + 1) * G ^ jq :=
      mul_le_mul hGpow hBpow (pow_nonneg hB0.le _) (pow_nonneg hGpos.le _)
    have h2 : 2 * Real.exp 1 * g ^ (jQ + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) * B ^ jq =
        (g ^ jQ * (2 * Real.exp 1 * g) * B ^ jq) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hcoeff := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc (f := t.formalSeries jQ jq)
    (c := ((0 : Fin 5 → ℂ), w)) (ρ := 4 * r)
    (M := 2 * Real.exp 1 * g ^ (jQ + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) * B ^ jq)
    hρ hf κ
  show ‖smallTaylorCoeff (t.formalSeries jQ jq) ((0 : Fin 5 → ℂ), w) κ‖ ≤ _
  refine hcoeff.trans ?_
  rw [show (2 : ℝ) * (2 * r) = 4 * r by ring]
  exact div_le_div_of_nonneg_right hMG (pow_nonneg hρ.le _)

/-- The canonical formal coefficients of an expansion satisfy the Gevrey–Cauchy bound with base `2 (2 r)`.
Proof sketch (Gevrey composition). Per term, with `g := max (outer.gevrey, max_i (inner i).gevrey)`, `ρ := radius`:
(1) on `‖ζ‖ ≤ 4 r` (inside `ball 0 formalRadius`), `w ∈ room`, and `|s| ≤ σ := ρ / (8 g² (jq + 1))`:
`∑_{1 ≤ l ≤ jq} ‖innerFormal_i l‖ |s|^l ≤ ∑_l g^{l+1} l! σ^l ≤ ρ / 4` (`l! σ^l ≤ (l σ)^l`, `l ≤ jq + 1`), so with `formal_mem`
the inner argument stays within `3 ρ / 4` of the center; then `|F(s)| ≤ ∑_{k ≤ jq} g^{jQ+k+1} jQ! k! σ^k ≤ 2 g^{jQ+1} jQ!`.
(2) Cauchy in `s` on `|s| = σ`: `‖formalSeries jQ jq (ζ, w)‖ ≤ 2 g^{jQ+1} jQ! σ^{-jq} ≤ 2 g^{jQ+1} jQ! (8 g²/ρ)^{jq} (jq + 1)^{jq}`,
and `(jq + 1)^{jq} ≤ e^{jq+1} jq!`. (3) `OneRateLayers.smallTaylorCoeff_norm_le_polydisc` at `c = (0, w)`, `ρ = 4 r`:
`‖formalCoeff‖ ≤ M / (4 r)^{|κ|}`. Take `G := 2 e (8 g² / ρ + 1) g` maximized over terms, times `count + 1` for the sum.
Source: `06-additive.tex:296–300,1162–1196,1279–1365`. -/
theorem exists_formal_bound (hr : 0 < r) (E : SlowChargeExpansion d r θ₀ α₀ room upper)
    (π : ℤ × ℤ × ℕ × ℕ) :
    ∃ G : ℝ, 0 < G ∧
      ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ room,
        ‖E.formal π jQ jq κ w‖ ≤
          G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * (2 * r)) ^ (∑ i, κ i) := by
  have hterm : ∀ t : Fin E.count, ∃ G : ℝ, 0 < G ∧ ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ room,
      ‖(E.term t).formalCoeff jQ jq κ w‖ ≤
        G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * (2 * r)) ^ (∑ i, κ i) :=
    fun t => term_formalCoeff_bound hr (E.term t)
  choose Gt hGt hGb using hterm
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ t, Gt t + 1 := ⟨_, rfl⟩
  have hGt_nn : ∀ t, 0 ≤ Gt t := fun t => (hGt t).le
  have hSum_nn : 0 ≤ ∑ t, Gt t := Finset.sum_nonneg fun t _ => hGt_nn t
  have hSpos : 0 < S := by rw [hS]; linarith
  have hGt_le : ∀ t, Gt t ≤ S := by
    intro t
    have := Finset.single_le_sum (fun j _ => hGt_nn j) (Finset.mem_univ t)
    rw [hS]; linarith
  refine ⟨((E.count : ℝ) + 1) * S, mul_pos (by positivity) hSpos, ?_⟩
  intro jQ jq κ w hw
  show ‖∑ t ∈ E.termsOf π, (E.term t).formalCoeff jQ jq κ w‖ ≤ _
  have hXpos : (0 : ℝ) < (2 * (2 * r)) ^ (∑ i, κ i) := pow_pos (by linarith) _
  have hcard : ((E.termsOf π).card : ℝ) ≤ (E.count : ℝ) := by
    have h1 : (E.termsOf π).card ≤ E.count := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast h1
  have hcount : (E.count : ℝ) + 1 ≤ ((E.count : ℝ) + 1) ^ (jQ + jq + 1) :=
    le_self_pow₀ (by linarith [(Nat.cast_nonneg E.count : (0 : ℝ) ≤ E.count)]) (by omega)
  calc ‖∑ t ∈ E.termsOf π, (E.term t).formalCoeff jQ jq κ w‖
      ≤ ∑ t ∈ E.termsOf π, ‖(E.term t).formalCoeff jQ jq κ w‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ E.termsOf π,
          S ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * (2 * r)) ^ (∑ i, κ i) := by
        apply Finset.sum_le_sum
        intro t _
        refine (hGb t jQ jq κ w hw).trans ?_
        apply div_le_div_of_nonneg_right _ hXpos.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hGt_nn t) (hGt_le t) _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ = ((E.termsOf π).card : ℝ) *
          (S ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * (2 * r)) ^ (∑ i, κ i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((E.count : ℝ) + 1) *
          (S ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * (2 * r)) ^ (∑ i, κ i)) := by
        apply mul_le_mul_of_nonneg_right (by linarith)
        exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hSpos.le _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) hXpos.le
    _ ≤ (((E.count : ℝ) + 1) * S) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * (2 * r)) ^ (∑ i, κ i) := by
        have hY : (0 : ℝ) ≤ S ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) :=
          mul_nonneg (mul_nonneg (pow_nonneg hSpos.le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        have hmain : ((E.count : ℝ) + 1) *
            (S ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)) ≤
            (((E.count : ℝ) + 1) * S) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by
          rw [mul_pow]
          have h := mul_le_mul_of_nonneg_right hcount hY
          calc ((E.count : ℝ) + 1) *
                (S ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
              ≤ ((E.count : ℝ) + 1) ^ (jQ + jq + 1) *
                (S ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)) := h
            _ = ((E.count : ℝ) + 1) ^ (jQ + jq + 1) * S ^ (jQ + jq + 1) *
                (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by ring
        calc ((E.count : ℝ) + 1) *
              (S ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * (2 * r)) ^ (∑ i, κ i))
            = ((E.count : ℝ) + 1) * (S ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)) /
                (2 * (2 * r)) ^ (∑ i, κ i) := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hmain hXpos.le

end SlowChargeExpansion

end Hilbert16.AdditiveB
