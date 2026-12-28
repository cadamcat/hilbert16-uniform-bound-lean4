import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.Pending.FiberChain
import Hilbert16.AdditiveA.Pending.FiberLegBound
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # The zero-data inverse of the fiber recursion -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem fiber_leg_A_monotone {Ω : Set ℂ} {a A : ℂ → ℂ} {ε : ℝ}
    (hε : ε = -1 ∨ ε = 1) (ha : ∀ w ∈ Ω, ‖a w + ε‖ ≤ 1 / 64)
    (hA : ∀ w ∈ Ω, HasDerivAt A (a w) w) {p p' : ℂ}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p + (τ : ℂ) * (p' - p) ∈ Ω)
    (hmono : ε * (p' - p).re ≤ 0) (hslope : ‖p' - p‖ ≤ 4 * |(p' - p).re|) :
    ∀ τ ∈ Icc (0 : ℝ) 1,
      (A p).re ≤ (A (p + (τ : ℂ) * (p' - p))).re ∧
      (A (p + (τ : ℂ) * (p' - p))).re ≤ (A p').re := by
  let d : ℂ := p' - p
  let γ : ℝ → ℂ := fun t => p + (t : ℂ) * d
  let f : ℝ → ℝ := fun t => (A (γ t)).re
  have hεmul : -ε * d.re = |d.re| := by
    rcases hε with h | h
    · rw [h]
      rw [h] at hmono
      rw [Complex.sub_re] at hmono
      have hm : 0 ≤ d.re := by
        change 0 ≤ p'.re - p.re
        nlinarith [hmono]
      simpa using (abs_of_nonneg hm).symm
    · rw [h]
      rw [h] at hmono
      rw [Complex.sub_re] at hmono
      have hm : d.re ≤ 0 := by
        change p'.re - p.re ≤ 0
        nlinarith [hmono]
      simpa using (abs_of_nonpos hm).symm
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt f (a (γ t) * d).re t := by
    intro t ht
    have hγmem : γ t ∈ Ω := by
      simpa [γ, d] using hseg t ht
    have hγfd : HasFDerivAt γ (d • Complex.ofRealCLM) t := by
      dsimp [γ, d]
      simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).mul_const (p' - p) |>.add_const p
    have hAfd : HasFDerivAt A ((a (γ t)) • (1 : ℂ →L[ℝ] ℂ)) (γ t) :=
      (hA (γ t) hγmem).complexToReal_fderiv
    have hcomp := hAfd.comp t hγfd
    have hre := (Complex.reCLM.hasFDerivAt).comp t hcomp
    have hreal := hre.hasDerivAt
    convert hreal using 1 <;>
      simp [f, Function.comp_def, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, d, mul_comm]
  have hnonneg : ∀ t ∈ interior (Icc (0 : ℝ) 1), 0 ≤ deriv f t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    have hγmem : γ t ∈ Ω := by
      simpa [γ, d] using hseg t ht'
    have ha' := ha (γ t) hγmem
    have herr : |((a (γ t) + ε) * d).re| ≤ (1 / 16 : ℝ) * |d.re| := by
      calc
        |((a (γ t) + ε) * d).re| ≤ ‖(a (γ t) + ε) * d‖ := Complex.abs_re_le_norm _
        _ = ‖a (γ t) + ε‖ * ‖d‖ := norm_mul _ _
        _ ≤ (1 / 64 : ℝ) * (4 * |d.re|) :=
          mul_le_mul ha' hslope (norm_nonneg _) (by norm_num)
        _ = (1 / 16 : ℝ) * |d.re| := by ring
    have hdecomp : a (γ t) * d = (-(ε : ℂ)) * d + (a (γ t) + ε) * d := by ring
    have hmain : ((-(ε : ℂ)) * d).re = |d.re| := by
      rw [Complex.mul_re]
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im]
      nlinarith [hεmul]
    rw [(hderiv t ht').deriv, hdecomp, Complex.add_re]
    have herr' : -|((a (γ t) + ε) * d).re| ≤ ((a (γ t) + ε) * d).re := neg_abs_le _
    linarith
  have hfcont : ContinuousOn f (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  have hfdiff : DifferentiableOn ℝ f (interior (Icc (0 : ℝ) 1)) := by
    intro t ht
    exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hmonoOn : MonotoneOn f (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hfcont hfdiff hnonneg
  intro t ht
  constructor
  · have h := hmonoOn (left_mem_Icc.mpr (by norm_num)) ht (by linarith [ht.1])
    simpa [f, γ, d] using h
  · have h := hmonoOn ht (right_mem_Icc.mpr (by norm_num)) (by linarith [ht.2])
    simpa [f, γ, d] using h

/- Proof sketch. Write `v = ε 9R`. The open ball `ball v (1/16)` lies in the domain (it is a
vertex ball). Inside it, the segment from `v` to `w` stays in the ball; along it `A` has
derivative of norm `≤ 1 + 1/64`, so `‖A w‖ ≤ (65/64)/16 < 1/15`, and
`‖H w‖ = ‖∫₀¹ exp (k A γ) F γ (w - v)‖ ≤ M_B ‖w - v‖ ≤ M_B / 16`
(`integral_eq_sub_of_hasDerivAt`, `hH0`). Outside the ball, take the chain of
`lateral_fiber_chain`. By the monotonicity part of `fiber_leg_bound` and `hA0`, `re A ≥ 0` at
every point of every leg (in particular at `w`), so `hMout` bounds `F` there. Telescope
`H w = Σ_{j<3} (H (p (j+1)) - H (p j))`; for each leg,
`exp (-k A w) = exp (-k (A w - A (p (j+1)))) exp (-k A (p (j+1)))` with
`re (A w - A (p (j+1))) ≥ 0` (monotonicity along the later legs), so each term is at most
`5 Mout / k` (`fiber_leg_bound`); the sum is at most `15 Mout / k`. -/
/-- Bounds for the primitive with zero data at the vertex `ε · factor · R` of
`exp (k A) F`, where `A` has derivative close to `-ε` and vanishes at the vertex:
on the vertex disk without the exponential (where also `‖A‖ ≤ 1/15`), outside it after
multiplication by `exp (-k A)` (where also `re A ≥ 0`). Source: `06-additive.tex:236–245,356–364`. -/
theorem lateral_fiber_kernel_bound (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) {ε k : ℝ}
    (hε : ε = -1 ∨ ε = 1) (hk : 1 ≤ k) {a A F H : ℂ → ℂ} {MB Mout : ℝ}
    (ha : ∀ w ∈ G.domain upper q R, ‖a w + ε‖ ≤ 1 / 64)
    (hA : ∀ w ∈ G.domain upper q R, HasDerivAt A (a w) w)
    (hA0 : A ((ε * (G.factor * R) : ℝ) : ℂ) = 0)
    (hF : ContinuousOn F (G.domain upper q R))
    (hH : ∀ w ∈ G.domain upper q R, HasDerivAt H (Complex.exp ((k : ℂ) * A w) * F w) w)
    (hH0 : H ((ε * (G.factor * R) : ℝ) : ℂ) = 0)
    (hMB : ∀ w ∈ G.domain upper q R, ‖w - ((ε * (G.factor * R) : ℝ) : ℂ)‖ < 1 / 16 →
      ‖Complex.exp ((k : ℂ) * A w) * F w‖ ≤ MB)
    (hMout : ∀ w ∈ G.domain upper q R, 0 ≤ (A w).re → ‖F w‖ ≤ Mout) :
    (∀ w ∈ G.domain upper q R, ‖w - ((ε * (G.factor * R) : ℝ) : ℂ)‖ < 1 / 16 →
      ‖A w‖ ≤ 1 / 15 ∧ ‖H w‖ ≤ MB / 16) ∧
      ∀ w ∈ G.domain upper q R, 1 / 16 ≤ ‖w - ((ε * (G.factor * R) : ℝ) : ℂ)‖ →
        0 ≤ (A w).re ∧ ‖Complex.exp (-((k : ℂ) * A w)) * H w‖ ≤ 15 * Mout / k := by
  rcases hG with ⟨hfactor, hslope, htilt, hobstacle, hradius, hpadding⟩
  have hεnorm : ‖(ε : ℂ)‖ = 1 := by
    rcases hε with h | h <;> simp [h]
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  have hεvertex : v = -((G.factor * R : ℝ) : ℂ) ∨
      v = ((G.factor * R : ℝ) : ℂ) := by
    rcases hε with h | h
    · left
      simp [v, h]
    · right
      simp [v, h]
  have hvertexBall : Metric.ball v (1 / 16) ⊆ G.domain upper q R := by
    intro z hz
    change z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∪
      Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius ∪
      Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius
    rw [hradius]
    rcases hεvertex with hv | hv
    · rw [hv] at hz
      exact Or.inl (Or.inr hz)
    · rw [hv] at hz
      exact Or.inr hz
  have hvdom : v ∈ G.domain upper q R := by
    apply hvertexBall
    simp [Metric.mem_ball]
  have hvzero : A v = 0 := hA0
  have hMBnonneg : 0 ≤ MB := by
    have h := hMB v hvdom (by simp [v])
    exact le_trans (norm_nonneg _) h
  constructor
  · intro w hw hnear
    have hwinball : w ∈ Metric.ball v (1 / 16) := by
      simpa [Metric.mem_ball, dist_eq_norm, v, sub_eq_add_neg, add_comm] using hnear
    have haBound : ∀ z ∈ Metric.ball v (1 / 16), ‖a z‖ ≤ 65 / 64 := by
      intro z hz
      have hzdom := hvertexBall hz
      have hh := ha z hzdom
      calc
        ‖a z‖ = ‖(a z + (ε : ℂ)) - ε‖ := by congr 1; ring
        _ ≤ ‖a z + ε‖ + ‖(ε : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 / 64 + 1 := add_le_add hh hεnorm.le
        _ = 65 / 64 := by norm_num
    have hAlip : ‖A w - A v‖ ≤ (65 / 64) * ‖w - v‖ :=
      (convex_ball v (1 / 16)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz => (hA z (hvertexBall hz)).hasDerivWithinAt)
        haBound (by simp) hwinball
    have hAest : ‖A w‖ ≤ 1 / 15 := by
      rw [show A w = A w - A v by simp [hvzero]]
      calc
        ‖A w - A v‖ ≤ (65 / 64) * ‖w - v‖ := hAlip
        _ ≤ (65 / 64) * (1 / 16) := mul_le_mul_of_nonneg_left hnear.le (by norm_num)
        _ ≤ 1 / 15 := by norm_num
    have hHBound : ∀ z ∈ Metric.ball v (1 / 16),
        ‖Complex.exp ((k : ℂ) * A z) * F z‖ ≤ MB := by
      intro z hz
      have hzdom := hvertexBall hz
      have hdist : ‖z - v‖ < 1 / 16 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact hMB z hzdom hdist
    have hHlip : ‖H w - H v‖ ≤ MB * ‖w - v‖ :=
      (convex_ball v (1 / 16)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz => (hH z (hvertexBall hz)).hasDerivWithinAt)
        hHBound (by simp) hwinball
    have hHest : ‖H w‖ ≤ MB / 16 := by
      have hHvzero : H v = 0 := by simpa [v] using hH0
      rw [show H w = H w - H v by rw [hHvzero]; simp]
      calc
        ‖H w - H v‖ ≤ MB * ‖w - v‖ := hHlip
        _ ≤ MB * (1 / 16) := mul_le_mul_of_nonneg_left hnear.le hMBnonneg
        _ = MB / 16 := by ring
    exact ⟨hAest, hHest⟩
  · intro w hw hfar
    obtain ⟨p, hp0, hp3, hlegs⟩ :=
      lateral_fiber_chain G ⟨hfactor, hslope, htilt, hobstacle, hradius, hpadding⟩
        upper q R hq hR ε hε w hw hfar
    have hmon : ∀ j : Fin 3, ∀ τ ∈ Icc (0 : ℝ) 1,
        (A (p j.castSucc)).re ≤ (A (p j.castSucc +
          (τ : ℂ) * (p j.succ - p j.castSucc))).re ∧
        (A (p j.castSucc + (τ : ℂ) * (p j.succ - p j.castSucc))).re ≤
          (A (p j.succ)).re := by
      intro j τ hτ
      exact fiber_leg_A_monotone hε ha hA (hlegs j).1 (hlegs j).2.1 (hlegs j).2.2 τ hτ
    have h01 : (A (p 0)).re ≤ (A (p 1)).re := by
      simpa using (hmon 0 1 (by norm_num)).1
    have h12 : (A (p 1)).re ≤ (A (p 2)).re := by
      simpa using (hmon 1 1 (by norm_num)).1
    have h23 : (A (p 2)).re ≤ (A (p 3)).re := by
      simpa using (hmon 2 1 (by norm_num)).1
    have hpos0 : 0 ≤ (A (p 0)).re := by rw [hp0, hA0]; simp
    have hpos1 : 0 ≤ (A (p 1)).re := hpos0.trans h01
    have hpos2 : 0 ≤ (A (p 2)).re := hpos1.trans h12
    have hpos3 : 0 ≤ (A w).re := by simpa [hp3] using hpos2.trans h23
    have hstart : ∀ j : Fin 3, 0 ≤ (A (p j.castSucc)).re := by
      intro j
      fin_cases j <;> assumption
    have hFbound : ∀ j : Fin 3, ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖F (p j.castSucc + (τ : ℂ) * (p j.succ - p j.castSucc))‖ ≤ Mout := by
      intro j τ hτ
      apply hMout _ ((hlegs j).1 τ hτ)
      exact (hstart j).trans (hmon j τ hτ).1
    have hstep : ∀ j : Fin 3,
        ‖Complex.exp (-((k : ℂ) * A (p j.succ))) *
          (H (p j.succ) - H (p j.castSucc))‖ ≤ 5 * Mout / k := by
      intro j
      exact (fiber_leg_bound hε hk ha hA hF hH (hlegs j).1 (hlegs j).2.1
        (hlegs j).2.2 (hFbound j)).2
    have hlast : ∀ j : Fin 3, (A (p j.succ)).re ≤ (A w).re := by
      intro j
      fin_cases j
      · rw [← hp3]
        exact h12.trans h23
      · rw [← hp3]
        exact h23
      · simp [hp3]
    have hk0 : 0 ≤ k := le_trans (by norm_num) hk
    have hfinalstep : ∀ j : Fin 3,
        ‖Complex.exp (-((k : ℂ) * A w)) *
          (H (p j.succ) - H (p j.castSucc))‖ ≤ 5 * Mout / k := by
      intro j
      let e := p j.succ
      have hdiff : 0 ≤ (A w).re - (A e).re := sub_nonneg.mpr (by simpa [e] using hlast j)
      have hexpOuter : ‖Complex.exp (-((k : ℂ) * (A w - A e)))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have harg : (-((k : ℂ) * (A w - A e))).re ≤ 0 := by
          rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, Complex.sub_re]
          nlinarith [hk0, hdiff]
        exact (Real.exp_le_exp.mpr harg).trans_eq (by simp)
      have hexpfactor : Complex.exp (-((k : ℂ) * A w)) =
          Complex.exp (-((k : ℂ) * (A w - A e))) * Complex.exp (-((k : ℂ) * A e)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      calc
        ‖Complex.exp (-((k : ℂ) * A w)) * (H (p j.succ) - H (p j.castSucc))‖ =
            ‖Complex.exp (-((k : ℂ) * (A w - A e))) *
              (Complex.exp (-((k : ℂ) * A e)) *
                (H (p j.succ) - H (p j.castSucc)))‖ := by rw [hexpfactor]; ring
        _ = ‖Complex.exp (-((k : ℂ) * (A w - A e)))‖ *
              ‖Complex.exp (-((k : ℂ) * A e)) *
                (H (p j.succ) - H (p j.castSucc))‖ := norm_mul _ _
        _ ≤ 1 * (5 * Mout / k) :=
          mul_le_mul hexpOuter (hstep j) (norm_nonneg _) (by norm_num)
        _ = 5 * Mout / k := by ring
    have hstartzero : H (p 0) = 0 := by
      rw [hp0]
      exact (by simpa [v] using hH0)
    have htel : H w = ∑ j : Fin 3, (H (p j.succ) - H (p j.castSucc)) := by
      calc
        H w = H (p 3) := by rw [hp3]
        _ = H (p 3) - H (p 0) := by rw [hstartzero]; simp
        _ = ∑ j : Fin 3, (H (p j.succ) - H (p j.castSucc)) := by
          simp [Fin.sum_univ_three]
          abel
    have hsum : Complex.exp (-((k : ℂ) * A w)) * H w =
        ∑ j : Fin 3, Complex.exp (-((k : ℂ) * A w)) *
          (H (p j.succ) - H (p j.castSucc)) := by
      rw [htel, Finset.mul_sum]
    refine ⟨hpos3, ?_⟩
    calc
      ‖Complex.exp (-((k : ℂ) * A w)) * H w‖ =
          ‖∑ j : Fin 3, Complex.exp (-((k : ℂ) * A w)) *
            (H (p j.succ) - H (p j.castSucc))‖ := by rw [hsum]
      _ ≤ ∑ j : Fin 3, ‖Complex.exp (-((k : ℂ) * A w)) *
            (H (p j.succ) - H (p j.castSucc))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, 5 * Mout / k := Finset.sum_le_sum (fun j _ => hfinalstep j)
      _ = 15 * Mout / k := by simp; ring

end Hilbert16.AdditiveA
