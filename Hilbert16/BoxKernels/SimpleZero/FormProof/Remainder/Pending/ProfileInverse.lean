import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.RootBranch
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Inverse of the profile change
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric Filter Asymptotics
open scoped ComplexConjugate BigOperators Topology

/-
Proof sketch:
Put `φ = pot / bbar` (reads `(ω, X)`, analytic on `baseBoxC ρb`, `|φ| ≤ 4 Kh ‖X‖ / m`, real on real
points) and `Qm = 1 + Σ_{q ∈ Q} |q|`. The equation `profChange (ω, X) = Y` means
`X = Y ⊙ e^{-r s}` with the scalar `s = φ(ω, X)`, i.e. `s = φ(ω, Y ⊙ e^{-r s})`. Apply
`exists_uniform_analytic_root` (RootBranch.lean) to `f(β, s) = s - φ(mkArgC ω (Y ⊙ e^{-r s}) 0)`,
`β = (ω, Y) ∈ ComplexSpace (k + r)` (`Fin.append`), centre `β₀ = (ω₀, 0)`, `z₀ = 0`, on a radius
`r₀ ≤ ρb / (2 e^{Qm})`, `r₀ ≤ 1` (so the argument stays in `baseBoxC ρb`), bound `B = 1 + 4 Kh ρb / m`,
margin `c = 1` (`f(β₀, ·) = id` since `pot(ω₀, 0) = 0`). With its `δ₁, δ₂`, take
`δ ≤ δ₁`, `δ ≤ m δ₂ / (8 Kh)` and `Ξ(y) = Y ⊙ e^{-r R(β)}`, `Cp = e^{Qm δ₂}` (and `Cp δ ≤ ρb`).
Right inverse: the root equation. Left inverse: `s* = φ(w)` solves the equation for
`Y = profChange w` and `|s*| ≤ 4 Kh δ / m < δ₂`, so uniqueness gives `s* = R(β)`. Bounds:
`|e^{± r_j s}| ≤ e^{Qm |s|}`. Reality: for real `β`, `f(β, ·)` is real on the real axis, so `star (R β)`
is also a root in the ball (reflection: `f(β, conj s) = conj f(β, s)` by the identity theorem in one
variable), hence equal to `R β`.
-/

/-- Ordinary block of an assembled argument. -/
@[simp] private lemma ordC_mkArgC {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argOrdC (mkArgC ω X z) = ω := by
  funext i; simp [argOrdC, mkArgC]

/-- Profile block of an assembled argument. -/
@[simp] private lemma profC_mkArgC {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argProfC (mkArgC ω X z) = X := by
  funext i; simp [argProfC, mkArgC]

/-- State coordinate of an assembled argument. -/
@[simp] private lemma lastC_mkArgC {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    mkArgC ω X z (Fin.last _) = z := by
  simp [mkArgC, Fin.append_right_eq_snoc]

private lemma castSucc_eq_castAdd1 {n : ℕ} (i : Fin n) :
    Fin.castSucc i = Fin.castAdd 1 i := by
  apply Fin.ext
  rfl

private lemma append_sub_append {n p : ℕ} (a a' : ComplexSpace n) (b b' : ComplexSpace p) :
    Fin.append a b - Fin.append a' b' = Fin.append (a - a') (b - b') := by
  funext i
  refine Fin.addCases (motive := fun i =>
      (Fin.append a b - Fin.append a' b') i = Fin.append (a - a') (b - b') i) ?_ ?_ i
  · intro j
    simp [Fin.append_left, Pi.sub_apply]
  · intro j
    simp [Fin.append_right, Pi.sub_apply]

private lemma pi_norm_append_le {n p : ℕ} (a : ComplexSpace n) (b : ComplexSpace p) :
    ‖Fin.append a b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg a))]
  intro i
  refine Fin.addCases (motive := fun i => ‖Fin.append a b i‖ ≤ max ‖a‖ ‖b‖) ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    exact (norm_le_pi_norm a j).trans (le_max_left _ _)
  · intro j
    rw [Fin.append_right]
    exact (norm_le_pi_norm b j).trans (le_max_right _ _)

private lemma block_norm_le {k r : ℕ} {β β₀ : ComplexSpace (k + r)} {ω₀ : ComplexSpace k}
    (hβ₀ : β₀ = Fin.append ω₀ 0) :
    ‖(fun i => β (Fin.castAdd r i)) - ω₀‖ ≤ ‖β - β₀‖ ∧
      ‖fun j => β (Fin.natAdd k j)‖ ≤ ‖β - β₀‖ := by
  constructor
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have h : ((fun i => β (Fin.castAdd r i)) - ω₀) i = (β - β₀) (Fin.castAdd r i) := by
      simp [hβ₀, Pi.sub_apply, Fin.append_left]
    rw [h]
    exact norm_le_pi_norm _ _
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    have h : β (Fin.natAdd k j) = (β - β₀) (Fin.natAdd k j) := by
      simp [hβ₀, Pi.sub_apply, Fin.append_right, sub_zero]
    rw [h]
    exact norm_le_pi_norm _ _

private lemma norm_rat_cast (q : ℚ) : ‖(q : ℂ)‖ = |(q : ℝ)| := by
  have hcoe : ((q : ℚ) : ℂ) = (((q : ℚ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoe, Complex.norm_real, Real.norm_eq_abs]

private lemma expMul_norm_le (q : ℚ) (s : ℂ) {Qm : ℝ} (hq : |(q : ℝ)| ≤ Qm) :
    ‖Complex.exp ((q : ℂ) * s)‖ ≤ Real.exp (Qm * ‖s‖) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  calc ((q : ℂ) * s).re
      ≤ ‖(q : ℂ) * s‖ := Complex.re_le_norm _
    _ ≤ ‖(q : ℂ)‖ * ‖s‖ := norm_mul_le _ _
    _ = |(q : ℝ)| * ‖s‖ := by rw [norm_rat_cast]
    _ ≤ Qm * ‖s‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)

private lemma expNegMul_norm_le (q : ℚ) (s : ℂ) {Qm : ℝ} (hq : |(q : ℝ)| ≤ Qm) :
    ‖Complex.exp (-(q : ℂ) * s)‖ ≤ Real.exp (Qm * ‖s‖) := by
  have hcoe : ((-q : ℚ) : ℂ) = -((q : ℚ) : ℂ) := by push_cast; rfl
  rw [show (-(q : ℂ) * s) = ((-q : ℚ) : ℂ) * s by rw [hcoe]]
  simpa [abs_neg] using expMul_norm_le (-q) s (by simpa [abs_neg] using hq)

private lemma expMul_norm_lt (q : ℚ) (s : ℂ) {Qm ρ : ℝ} (hQm : 0 < Qm)
    (hq : |(q : ℝ)| ≤ Qm) (hs : ‖s‖ < ρ) :
    ‖Complex.exp ((q : ℂ) * s)‖ < Real.exp (Qm * ρ) := by
  exact (expMul_norm_le q s hq).trans_lt
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hs hQm))

private lemma expNegMul_norm_lt (q : ℚ) (s : ℂ) {Qm ρ : ℝ} (hQm : 0 < Qm)
    (hq : |(q : ℝ)| ≤ Qm) (hs : ‖s‖ < ρ) :
    ‖Complex.exp (-(q : ℂ) * s)‖ < Real.exp (Qm * ρ) := by
  exact (expNegMul_norm_le q s hq).trans_lt
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hs hQm))

private lemma scaled_profile_norm_lt {r : ℕ} (Y : ComplexSpace r) (rt : Fin r → ℚ) (s : ℂ)
    {Qm ρ : ℝ} (hQm : 0 < Qm) (hρ : 0 < ρ) (hY : ‖Y‖ < ρ) (hs : ‖s‖ < ρ)
    (hrt : ∀ j, |(rt j : ℝ)| ≤ Qm) :
    ‖fun j => Y j * Complex.exp (-(rt j : ℂ) * s)‖ < ρ * Real.exp (Qm * ρ) := by
  have hpos : 0 < ρ * Real.exp (Qm * ρ) := by positivity
  rw [pi_norm_lt_iff hpos]
  intro j
  rw [norm_mul]
  have hexp : ‖Complex.exp (-(rt j : ℂ) * s)‖ < Real.exp (Qm * ρ) :=
    expNegMul_norm_lt (rt j) s hQm (hrt j) hs
  have hexp_pos : 0 < ‖Complex.exp (-(rt j : ℂ) * s)‖ :=
    norm_pos_iff.mpr (Complex.exp_ne_zero _)
  calc ‖Y j‖ * ‖Complex.exp (-(rt j : ℂ) * s)‖
      ≤ ‖Y‖ * ‖Complex.exp (-(rt j : ℂ) * s)‖ :=
        mul_le_mul_of_nonneg_right (norm_le_pi_norm Y j) (norm_nonneg _)
    _ < ρ * ‖Complex.exp (-(rt j : ℂ) * s)‖ := mul_lt_mul_of_pos_right hY hexp_pos
    _ < ρ * Real.exp (Qm * ρ) := mul_lt_mul_of_pos_left hexp hρ

private lemma norm_quot_le {m Kh Xn : ℝ} {pot bbar : ℂ} (hm : 0 < m) (hKh : 0 ≤ Kh)
    (hXn : 0 ≤ Xn) (hblo : m / 4 ≤ ‖bbar‖) (hpbd : ‖pot‖ ≤ Kh * Xn) :
    ‖pot / bbar‖ ≤ 4 * Kh * Xn / m := by
  have hm4 : 0 < m / 4 := by positivity
  rw [norm_div]
  calc ‖pot‖ / ‖bbar‖
      ≤ Kh * Xn / ‖bbar‖ := div_le_div_of_nonneg_right hpbd (norm_nonneg _)
    _ ≤ Kh * Xn / (m / 4) :=
        div_le_div_of_nonneg_left (mul_nonneg hKh hXn) hm4 hblo
    _ = 4 * Kh * Xn / m := by field_simp [hm.ne']

private lemma baseBoxC_mono {k r : ℕ} {ω₀ : ComplexSpace k} {s t : ℝ} (hst : s ≤ t) :
    baseBoxC (r := r) ω₀ s ⊆ baseBoxC (r := r) ω₀ t := by
  intro w hw
  exact ⟨hw.1.trans_le hst, hw.2.trans_le hst⟩

private lemma mem_baseBoxC_mkArgC {k r : ℕ} {ω₀ : ComplexSpace k} {ρ : ℝ}
    {ω : ComplexSpace k} {X : ComplexSpace r} (hω : ‖ω - ω₀‖ < ρ) (hX : ‖X‖ < ρ) :
    mkArgC ω X 0 ∈ baseBoxC (r := r) ω₀ ρ := by
  refine ⟨?_, ?_⟩
  · simpa [ordC_mkArgC] using hω
  · simpa [profC_mkArgC] using hX

private lemma analyticAt_coord {n : ℕ} (i : Fin n) (u : ComplexSpace n) :
    AnalyticAt ℂ (fun v => v i) u :=
  (ContinuousLinearMap.proj i : ComplexSpace n →L[ℂ] ℂ).analyticAt u

/-- Replace the profile by `Y ⊙ e^{-r s}` and clear the state. -/
private def profileScaledArg (k r : ℕ) (rt : Fin r → ℚ) (u : ComplexSpace (k + r + 1)) :
    ComplexSpace (k + r + 1) :=
  mkArgC (argOrdC u)
    (fun j => argProfC u j * Complex.exp (-(rt j : ℂ) * u (Fin.last (k + r)))) 0

private lemma profileScaledArg_mkArgC (k r : ℕ) (rt : Fin r → ℚ) (ω : ComplexSpace k)
    (Y : ComplexSpace r) (z : ℂ) :
    profileScaledArg k r rt (mkArgC ω Y z) =
      mkArgC ω (fun j => Y j * Complex.exp (-(rt j : ℂ) * z)) 0 := by
  unfold profileScaledArg
  rw [ordC_mkArgC, profC_mkArgC, lastC_mkArgC]

private lemma analyticAt_profileScaledArg (k r : ℕ) (rt : Fin r → ℚ)
    (u : ComplexSpace (k + r + 1)) : AnalyticAt ℂ (profileScaledArg k r rt) u := by
  rw [analyticAt_pi_iff]
  intro i
  refine Fin.lastCases (motive := fun i =>
      AnalyticAt ℂ (fun v => profileScaledArg k r rt v i) u) ?_ ?_ i
  · have heq : (fun v => profileScaledArg k r rt v (Fin.last (k + r))) =
        fun _ : ComplexSpace (k + r + 1) => (0 : ℂ) := by
      funext v
      simp [profileScaledArg, lastC_mkArgC]
    rw [heq]
    exact analyticAt_const
  · intro j
    refine Fin.addCases (motive := fun j =>
        AnalyticAt ℂ (fun v => profileScaledArg k r rt v (Fin.castSucc j)) u) ?_ ?_ j
    · intro a
      have hidx : Fin.castSucc (Fin.castAdd r a) = Fin.castAdd 1 (Fin.castAdd r a) :=
        castSucc_eq_castAdd1 _
      have heq : (fun v => profileScaledArg k r rt v (Fin.castSucc (Fin.castAdd r a))) =
          fun v => v (Fin.castAdd 1 (Fin.castAdd r a)) := by
        funext v
        rw [hidx]
        simpa [profileScaledArg, argOrdC] using
          congrFun (ordC_mkArgC (argOrdC v)
            (fun j => argProfC v j * Complex.exp (-(rt j : ℂ) * v (Fin.last (k + r)))) 0) a
      rw [heq]
      exact analyticAt_coord (Fin.castAdd 1 (Fin.castAdd r a)) u
    · intro a
      have hidx : Fin.castSucc (Fin.natAdd k a) = Fin.castAdd 1 (Fin.natAdd k a) :=
        castSucc_eq_castAdd1 _
      have heq : (fun v => profileScaledArg k r rt v (Fin.castSucc (Fin.natAdd k a))) =
          fun v => v (Fin.castAdd 1 (Fin.natAdd k a)) *
            Complex.exp (-(rt a : ℂ) * v (Fin.last (k + r))) := by
        funext v
        rw [hidx]
        simpa [profileScaledArg, argProfC] using
          congrFun (profC_mkArgC (argOrdC v)
            (fun j => argProfC v j * Complex.exp (-(rt j : ℂ) * v (Fin.last (k + r)))) 0) a
      rw [heq]
      have hproj : AnalyticAt ℂ (fun v => v (Fin.castAdd 1 (Fin.natAdd k a))) u :=
        analyticAt_coord (Fin.castAdd 1 (Fin.natAdd k a)) u
      have hlast : AnalyticAt ℂ (fun v => v (Fin.last (k + r))) u :=
        analyticAt_coord (Fin.last (k + r)) u
      have hconst : AnalyticAt ℂ (fun _ : ComplexSpace (k + r + 1) => -(rt a : ℂ)) u :=
        analyticAt_const
      exact hproj.mul (hconst.mul hlast).cexp'

/-- The joint ordinary and profile block. -/
private def betaOf (k r : ℕ) (y : ComplexSpace (k + r + 1)) : ComplexSpace (k + r) :=
  Fin.append (argOrdC y) (argProfC y)

private lemma analyticAt_betaOf (k r : ℕ) (u : ComplexSpace (k + r + 1)) :
    AnalyticAt ℂ (betaOf k r) u := by
  rw [analyticAt_pi_iff]
  intro i
  refine Fin.addCases (motive := fun i => AnalyticAt ℂ (fun y => betaOf k r y i) u) ?_ ?_ i
  · intro a
    have heq : (fun y => betaOf k r y (Fin.castAdd r a)) =
        fun y => y (Fin.castAdd 1 (Fin.castAdd r a)) := by
      funext y
      simp [betaOf, argOrdC, Fin.append_left]
    rw [heq]
    exact analyticAt_coord (Fin.castAdd 1 (Fin.castAdd r a)) u
  · intro a
    have heq : (fun y => betaOf k r y (Fin.natAdd k a)) =
        fun y => y (Fin.castAdd 1 (Fin.natAdd k a)) := by
      funext y
      simp [betaOf, argProfC, Fin.append_right]
    rw [heq]
    exact analyticAt_coord (Fin.castAdd 1 (Fin.natAdd k a)) u

private lemma rbAppend_eq_mkArgC (k r : ℕ) (ω : ComplexSpace k) (Y : ComplexSpace r) (z : ℂ) :
    rbAppendCLM (k + r) (Fin.append ω Y, z) = mkArgC ω Y z := by
  rw [rbAppendCLM_apply]
  rfl

private lemma im_mul_of_im_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) : (a * b).im = 0 := by
  rw [← Complex.conj_eq_iff_im] at ha hb ⊢
  rw [map_mul, ha, hb]

private lemma im_div_of_im_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hb0 : b ≠ 0) :
    (a / b).im = 0 := by
  have ha' : a = (a.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [ha, Complex.ofReal_im]
  have hb' : b = (b.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [hb, Complex.ofReal_im]
  have hre : b.re ≠ 0 := by
    intro h
    apply hb0
    rw [hb', h, Complex.ofReal_zero]
  rw [ha', hb']
  have : ((a.re : ℂ) / (b.re : ℂ)) = (((a.re / b.re) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [this, Complex.ofReal_im]

private lemma im_exp_rat_real (q : ℚ) (t : ℝ) : (Complex.exp ((q : ℂ) * (t : ℂ))).im = 0 := by
  have hcoe : (q : ℂ) * (t : ℂ) = ((((q : ℝ) * t) : ℝ) : ℂ) := by push_cast; ring
  rw [hcoe, Complex.exp_ofReal_im]

/-- A holomorphic function on a disk about `0`, real on the real interval, commutes with
conjugation. -/
private theorem holomorphic_conj_symm_zero {F : ℂ → ℂ} {ρ : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ))
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) ρ → (F (t : ℂ)).im = 0) :
    ∀ w ∈ ball (0 : ℂ) ρ, F (conj w) = conj (F w) := by
  have hconj_ball : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) ρ → conj w ∈ ball (0 : ℂ) ρ := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    simpa [sub_zero, Complex.norm_conj] using hw
  have hg : AnalyticOnNhd ℂ (fun w => conj (F (conj w))) (ball (0 : ℂ) ρ) := by
    have hd : DifferentiableOn ℂ (fun w => conj (F (conj w))) (ball (0 : ℂ) ρ) := by
      intro w hw
      have hderiv := (hF _ (hconj_ball hw)).differentiableAt.hasDerivAt
      have hnew : HasDerivAt (fun z => conj (F (conj z))) (conj (deriv F (conj w))) w := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero] at hderiv ⊢
        have hstar : Tendsto (fun z : ℂ => conj z) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
          have h := (continuous_star.continuousAt (x := (0 : ℂ))).tendsto
          rw [star_zero] at h
          refine Tendsto.congr' ?_ h
          filter_upwards with z
          exact (starRingEnd_apply z).symm
        have hcomp := hderiv.comp_tendsto hstar
        refine IsLittleO.of_norm_norm (hcomp.norm_norm.congr' ?_ ?_)
        · filter_upwards with u
          simp only [Function.comp_apply]
          have harg : conj (w + u) = conj w + conj u := by simp
          rw [harg]
          have hrem : conj (F (conj w + conj u) - F (conj w) - (conj u) • deriv F (conj w)) =
              conj (F (conj w + conj u)) - conj (F (conj w)) -
                u • conj (deriv F (conj w)) := by
            simp [map_sub, map_smul, Complex.conj_conj]
          rw [← hrem, Complex.norm_conj]
        · filter_upwards with u
          simp [Complex.norm_conj]
      exact hnew.differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd isOpen_ball
  intro w hw
  have hρ : 0 < ρ := pos_of_mem_ball hw
  have heq : EqOn F (fun w => conj (F (conj w))) (ball (0 : ℂ) ρ) := by
    apply hF.eqOn_of_preconnected_of_frequently_eq hg (convex_ball (0 : ℂ) ρ).isPreconnected
      (mem_ball_self hρ)
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    have hmin : 0 < min ε ρ := lt_min hε hρ
    set t : ℝ := min ε ρ / 2
    have htpos : 0 < t := by
      dsimp [t]
      exact div_pos hmin (by norm_num)
    have hdist : dist (t : ℂ) (0 : ℂ) = t := by
      rw [dist_eq_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
    have htρ : (t : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball, hdist]
      exact (half_lt_self hmin).trans_le (min_le_right _ _)
    refine ⟨(t : ℂ), hsub ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, hdist]
      exact (half_lt_self hmin).trans_le (min_le_left _ _)
    · intro hzero
      have := congrArg Complex.re hzero
      simp only [Complex.ofReal_re, Complex.zero_re] at this
      linarith
    · rw [Complex.conj_ofReal]
      have him := hreal t htρ
      rw [← Complex.conj_eq_iff_im] at him
      exact him.symm
  have := heq (hconj_ball hw)
  simp only [Complex.conj_conj] at this
  exact this

/-- The profile change `X ↦ X e^{r H / b̄}` has an analytic inverse `Ξ(ω, Y)` near
`Y = 0`, with linear bounds both ways, real on real points.
Source: 10-terminal.tex:220–245. -/
theorem exists_profile_inverse (Q : Finset ℚ) (m ρb Kh : ℝ) (hm : 0 < m) (hρb : 0 < ρb)
    (hKh : 0 < Kh) :
    ∃ δ Cp : ℝ, 0 < δ ∧ δ ≤ ρb ∧ 1 ≤ Cp ∧ Cp * δ ≤ ρb ∧
      ∀ (k r : ℕ) (rt : Fin r → ℚ), (∀ j, rt j ≠ 0 ∧ rt j ∈ Q) →
      ∀ (ω₀ : Space k) (bbar pot : ComplexSpace (k + r + 1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → bbar w = bbar w') →
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w') →
        AnalyticOnNhd ℂ bbar (baseBoxC (complexify ω₀) ρb) →
        AnalyticOnNhd ℂ pot (baseBoxC (complexify ω₀) ρb) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb, m / 4 ≤ ‖bbar w‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb, ‖pot w‖ ≤ Kh * ‖argProfC w‖) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρb →
          (bbar (complexify x)).im = 0 ∧ (pot (complexify x)).im = 0) →
        ∃ Ξ : ComplexSpace (k + r + 1) → ComplexSpace r,
          (∀ y y', argOrdC y = argOrdC y' → argProfC y = argProfC y' → Ξ y = Ξ y') ∧
          AnalyticOnNhd ℂ Ξ (baseBoxC (complexify ω₀) δ) ∧
          (∀ y ∈ baseBoxC (complexify ω₀) δ, ‖Ξ y‖ ≤ Cp * ‖argProfC y‖) ∧
          (∀ y ∈ baseBoxC (complexify ω₀) δ,
            profChange rt pot bbar (mkArgC (argOrdC y) (Ξ y) 0) = argProfC y) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) δ, ‖profChange rt pot bbar w‖ < δ →
            Ξ (mkArgC (argOrdC w) (profChange rt pot bbar w) 0) = argProfC w) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) δ,
            ‖profChange rt pot bbar w‖ ≤ Cp * ‖argProfC w‖) ∧
          (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) δ →
            ∀ j, (Ξ (complexify x) j).im = 0) := by
  set Qm : ℝ := 1 + ∑ q ∈ Q, |(q : ℝ)| with hQm_def
  have hsum_nonneg : 0 ≤ ∑ q ∈ Q, |(q : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hQm1 : 1 ≤ Qm := by
    rw [hQm_def]
    linarith
  have hQm : 0 < Qm := lt_of_lt_of_le zero_lt_one hQm1
  set r₀ : ℝ := min 1 (ρb / (2 * Real.exp Qm)) with hr₀_def
  have hexpQm : 0 < Real.exp Qm := Real.exp_pos _
  have hr₀ : 0 < r₀ := by
    rw [hr₀_def]
    exact lt_min zero_lt_one (div_pos hρb (by positivity))
  have hr₀1 : r₀ ≤ 1 := by rw [hr₀_def]; exact min_le_left _ _
  have hr₀exp : r₀ ≤ ρb / (2 * Real.exp Qm) := by rw [hr₀_def]; exact min_le_right _ _
  have hr₀_exp_le : r₀ * Real.exp Qm ≤ ρb / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hr₀exp hexpQm.le
    have hcancel : ρb / (2 * Real.exp Qm) * Real.exp Qm = ρb / 2 := by field_simp
    rwa [hcancel] at hmul
  have hQmr₀ : Qm * r₀ ≤ Qm := by
    simpa using mul_le_mul_of_nonneg_left hr₀1 hQm.le
  have hr₀_scaled : r₀ * Real.exp (Qm * r₀) ≤ ρb / 2 := by
    have hexp_le : Real.exp (Qm * r₀) ≤ Real.exp Qm := Real.exp_le_exp.mpr hQmr₀
    calc r₀ * Real.exp (Qm * r₀)
        ≤ r₀ * Real.exp Qm := mul_le_mul_of_nonneg_left hexp_le hr₀.le
      _ ≤ ρb / 2 := hr₀_exp_le
  have hr₀ρ : r₀ ≤ ρb :=
    (le_mul_of_one_le_right hr₀.le (Real.one_le_exp_iff.mpr hQm.le)).trans
      (hr₀_exp_le.trans (half_le_self hρb.le))
  set B : ℝ := 1 + 4 * Kh * ρb / m with hB_def
  have hB : 0 < B := by rw [hB_def]; positivity
  obtain ⟨δ₁, δ₂, _, hδ₁, hδ₁8, hδ₂, hδ₂8, _, hroot⟩ :=
    exists_uniform_analytic_root B r₀ (1 : ℝ) hB hr₀ zero_lt_one
  set Cp : ℝ := Real.exp (Qm * δ₂) with hCp_def
  have hCp : 1 ≤ Cp := by
    rw [hCp_def, Real.one_le_exp_iff]
    exact mul_nonneg hQm.le hδ₂.le
  have hCp_pos : 0 < Cp := lt_of_lt_of_le zero_lt_one hCp
  set δ : ℝ := min δ₁ (min (m * δ₂ / (8 * Kh)) (ρb / Cp)) with hδ_def
  have hδpos : 0 < δ := by
    rw [hδ_def]
    exact lt_min hδ₁ (lt_min (by positivity) (div_pos hρb hCp_pos))
  have hδδ₁ : δ ≤ δ₁ := by rw [hδ_def]; exact min_le_left _ _
  have hδmid : δ ≤ m * δ₂ / (8 * Kh) := by
    rw [hδ_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδCp : δ ≤ ρb / Cp := by
    rw [hδ_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hCpδ : Cp * δ ≤ ρb := by
    calc Cp * δ
        ≤ Cp * (ρb / Cp) := mul_le_mul_of_nonneg_left hδCp hCp_pos.le
      _ = ρb := by field_simp
  have hδρ : δ ≤ ρb := hδCp.trans (div_le_self hρb.le hCp)
  have h4 : 4 * Kh * δ / m ≤ δ₂ / 2 := by
    have hstep : 4 * Kh * δ / m ≤ 4 * Kh * (m * δ₂ / (8 * Kh)) / m := by
      apply div_le_div_of_nonneg_right _ hm.le
      exact mul_le_mul_of_nonneg_left hδmid (by positivity)
    have heq : 4 * Kh * (m * δ₂ / (8 * Kh)) / m = δ₂ / 2 := by
      field_simp [hm.ne', hKh.ne']
      ring
    exact hstep.trans (le_of_eq heq)
  refine ⟨δ, Cp, hδpos, hδρ, hCp, hCpδ, ?_⟩
  intro k r rt hrt ω₀ bbar pot hbRead hpRead hban hpan hblo hpbd hreal
  have hrate : ∀ j, |(rt j : ℝ)| ≤ Qm := by
    intro j
    have hsingle : |(rt j : ℝ)| ≤ ∑ q ∈ Q, |(q : ℝ)| :=
      Finset.single_le_sum (f := fun q : ℚ => |(q : ℝ)|) (fun _ _ => abs_nonneg _) (hrt j).2
    have hsum : ∑ q ∈ Q, |(q : ℝ)| ≤ Qm := by
      rw [hQm_def]
      linarith
    exact hsingle.trans hsum
  have hr₀8 : r₀ / 8 ≤ r₀ := by linarith
  let β₀ : ComplexSpace (k + r) := Fin.append (complexify ω₀) (0 : ComplexSpace r)
  let f : ComplexSpace (k + r + 1) → ℂ := fun u =>
    u (Fin.last (k + r)) -
      pot (profileScaledArg k r rt u) / bbar (profileScaledArg k r rt u)
  have hdist_lt {β : ComplexSpace (k + r)} {z : ℂ} (hβ : β ∈ ball β₀ r₀)
      (hz : z ∈ ball (0 : ℂ) r₀) :
      ‖β - β₀‖ < r₀ ∧ ‖z‖ < r₀ := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm] at hβ
      simpa using hβ
    · rw [mem_ball, dist_eq_norm] at hz
      simpa [sub_zero] using hz
  have hbox : ∀ β ∈ ball β₀ r₀, ∀ z ∈ ball (0 : ℂ) r₀,
      let ω : ComplexSpace k := fun i => β (Fin.castAdd r i)
      let Y : ComplexSpace r := fun j => β (Fin.natAdd k j)
      let X : ComplexSpace r := fun j => Y j * Complex.exp (-(rt j : ℂ) * z)
      mkArgC ω X 0 ∈ baseBoxC (r := r) (complexify ω₀) ρb ∧ ‖X‖ < ρb ∧ ‖ω - complexify ω₀‖ < ρb := by
    intro β hβ z hz
    obtain ⟨hβn, hzn⟩ := hdist_lt hβ hz
    obtain ⟨hord, hYn⟩ := block_norm_le (β := β) (β₀ := β₀) (ω₀ := complexify ω₀) rfl
    have hord' : ‖(fun i => β (Fin.castAdd r i)) - complexify ω₀‖ < ρb :=
      (hord.trans_lt hβn).trans_le hr₀ρ
    have hYn' : ‖fun j => β (Fin.natAdd k j)‖ < r₀ := hYn.trans_lt hβn
    have hXraw := scaled_profile_norm_lt (fun j => β (Fin.natAdd k j)) rt z hQm hr₀ hYn' hzn hrate
    have hXρ : ‖fun j => β (Fin.natAdd k j) * Complex.exp (-(rt j : ℂ) * z)‖ < ρb :=
      hXraw.trans_le (hr₀_scaled.trans (half_le_self hρb.le))
    refine ⟨mem_baseBoxC_mkArgC hord' hXρ, hXρ, hord'⟩
  have hFan : ∀ β ∈ ball β₀ r₀, ∀ z ∈ ball (0 : ℂ) r₀,
      AnalyticAt ℂ f (rbAppendCLM (k + r) (β, z)) := by
    intro β hβ z hz
    set ω : ComplexSpace k := fun i => β (Fin.castAdd r i)
    set Y : ComplexSpace r := fun j => β (Fin.natAdd k j)
    set X : ComplexSpace r := fun j => Y j * Complex.exp (-(rt j : ℂ) * z)
    have happ : β = Fin.append ω Y := by
      funext i
      refine Fin.addCases (motive := fun i => β i = Fin.append ω Y i) ?_ ?_ i
      · intro a; simp [ω, Fin.append_left]
      · intro a; simp [Y, Fin.append_right]
    have hmem := (hbox β hβ z hz).1
    have hps_eq : profileScaledArg k r rt (mkArgC ω Y z) = mkArgC ω X 0 := by
      rw [profileScaledArg_mkArgC]
    set p : ComplexSpace (k + r + 1) := rbAppendCLM (k + r) (β, z)
    have hp : p = mkArgC ω Y z := by
      simp only [p]
      rw [happ, rbAppend_eq_mkArgC]
    have hpt : profileScaledArg k r rt p ∈ baseBoxC (r := r) (complexify ω₀) ρb := by
      rw [hp, hps_eq]
      simpa [ω, Y, X] using hmem
    have hpot := (hpan _ hpt).comp (analyticAt_profileScaledArg k r rt p)
    have hbbar := (hban _ hpt).comp (analyticAt_profileScaledArg k r rt p)
    have hne : bbar (profileScaledArg k r rt p) ≠ 0 := by
      intro h0
      have hblo0 := hblo _ hpt
      rw [h0, norm_zero] at hblo0
      linarith
    have hlast : AnalyticAt ℂ (fun u => u (Fin.last (k + r))) p :=
      analyticAt_coord (Fin.last (k + r)) p
    have hdiv : AnalyticAt ℂ ((pot ∘ profileScaledArg k r rt) / (bbar ∘ profileScaledArg k r rt)) p :=
      hpot.div hbbar hne
    have hsub : AnalyticAt ℂ ((fun u => u (Fin.last (k + r))) -
        (pot ∘ profileScaledArg k r rt) / (bbar ∘ profileScaledArg k r rt)) p :=
      hlast.sub hdiv
    have hf_eq : f = (fun u => u (Fin.last (k + r))) -
        (pot ∘ profileScaledArg k r rt) / (bbar ∘ profileScaledArg k r rt) := by
      funext u
      simp [f, Function.comp_def]
    rw [hf_eq]
    exact hsub
  have hFbd : ∀ β ∈ ball β₀ r₀, ∀ z ∈ ball (0 : ℂ) r₀,
      ‖f (rbAppendCLM (k + r) (β, z))‖ ≤ B := by
    intro β hβ z hz
    set ω : ComplexSpace k := fun i => β (Fin.castAdd r i)
    set Y : ComplexSpace r := fun j => β (Fin.natAdd k j)
    set X : ComplexSpace r := fun j => Y j * Complex.exp (-(rt j : ℂ) * z)
    have happ : β = Fin.append ω Y := by
      funext i
      refine Fin.addCases (motive := fun i => β i = Fin.append ω Y i) ?_ ?_ i
      · intro a; simp [ω, Fin.append_left]
      · intro a; simp [Y, Fin.append_right]
    obtain ⟨hmem, hXρ, _⟩ := hbox β hβ z hz
    have hmemX : mkArgC ω X 0 ∈ baseBoxC (r := r) (complexify ω₀) ρb := by
      simpa [ω, Y, X] using hmem
    have hz1 : ‖z‖ < 1 := (hdist_lt hβ hz).2.trans_le hr₀1
    have hφle : ‖pot (mkArgC ω X 0) / bbar (mkArgC ω X 0)‖ ≤ 4 * Kh * ‖X‖ / m := by
      simpa [profC_mkArgC] using
        norm_quot_le hm hKh.le (norm_nonneg _) (hblo _ hmemX) (hpbd _ hmemX)
    have hφlt : ‖pot (mkArgC ω X 0) / bbar (mkArgC ω X 0)‖ < 4 * Kh * ρb / m := by
      calc ‖pot (mkArgC ω X 0) / bbar (mkArgC ω X 0)‖
          ≤ 4 * Kh * ‖X‖ / m := hφle
        _ < 4 * Kh * ρb / m := by
            apply div_lt_div_of_pos_right _ hm
            exact mul_lt_mul_of_pos_left hXρ (by positivity)
    have hf_eq : f (rbAppendCLM (k + r) (β, z)) =
        z - pot (mkArgC ω X 0) / bbar (mkArgC ω X 0) := by
      simp only [f]
      rw [happ, rbAppend_eq_mkArgC, profileScaledArg_mkArgC, lastC_mkArgC]
    rw [hf_eq]
    have hsum : ‖z‖ + ‖pot (mkArgC ω X 0) / bbar (mkArgC ω X 0)‖ < B := by
      rw [hB_def]
      linarith
    exact ((norm_sub_le _ _).trans_lt hsum).le
  have hw0 : mkArgC (complexify ω₀) (0 : ComplexSpace r) 0 ∈
      baseBoxC (r := r) (complexify ω₀) ρb :=
    mem_baseBoxC_mkArgC (by simp [sub_self, norm_zero, hρb]) (by simp [norm_zero, hρb])
  have hpot0 : pot (mkArgC (complexify ω₀) (0 : ComplexSpace r) 0) = 0 := by
    exact norm_le_zero_iff.mp (by simpa [profC_mkArgC] using hpbd _ hw0)
  have hslice : ∀ z : ℂ, f (rbAppendCLM (k + r) (β₀, z)) = z := by
    intro z
    have hX0 : (fun j => (0 : ComplexSpace r) j * Complex.exp (-(rt j : ℂ) * z)) = 0 := by
      funext j; simp
    simp only [f]
    rw [show β₀ = Fin.append (complexify ω₀) (0 : ComplexSpace r) from rfl]
    rw [rbAppend_eq_mkArgC, profileScaledArg_mkArgC, hX0, lastC_mkArgC, hpot0]
    simp [zero_div, sub_zero]
  have hFzero : f (rbAppendCLM (k + r) (β₀, (0 : ℂ))) = 0 := by
    simpa using hslice 0
  have hFderiv : (1 : ℝ) ≤ ‖deriv (fun z => f (rbAppendCLM (k + r) (β₀, z))) (0 : ℂ)‖ := by
    have hid : (fun z : ℂ => f (rbAppendCLM (k + r) (β₀, z))) = fun z => z := by
      funext z; exact hslice z
    rw [hid]
    have hder : deriv (fun z : ℂ => z) (0 : ℂ) = 1 := by
      rw [deriv_id'']
    rw [hder, norm_one]
  obtain ⟨R, hRan, hRspec⟩ := hroot f β₀ (0 : ℂ) hFan hFbd hFzero hFderiv
  let Ξ : ComplexSpace (k + r + 1) → ComplexSpace r :=
    fun y j => argProfC y j * Complex.exp (-(rt j : ℂ) * R (betaOf k r y))
  have hphi_lt : ∀ w ∈ baseBoxC (r := r) (complexify ω₀) δ,
      ‖pot w / bbar w‖ < δ₂ := by
    intro w hw
    have hwρ : w ∈ baseBoxC (r := r) (complexify ω₀) ρb := baseBoxC_mono hδρ hw
    have hle := norm_quot_le hm hKh.le (norm_nonneg _) (hblo w hwρ) (hpbd w hwρ)
    have hstrict : 4 * Kh * ‖argProfC w‖ / m < 4 * Kh * δ / m := by
      apply div_lt_div_of_pos_right _ hm
      exact mul_lt_mul_of_pos_left hw.2 (by positivity)
    calc ‖pot w / bbar w‖
        ≤ 4 * Kh * ‖argProfC w‖ / m := hle
      _ < 4 * Kh * δ / m := hstrict
      _ ≤ δ₂ / 2 := h4
      _ < δ₂ := half_lt_self hδ₂
  have hbeta_ball : ∀ y ∈ baseBoxC (r := r) (complexify ω₀) δ,
      betaOf k r y ∈ ball β₀ δ₁ := by
    intro y hy
    rw [mem_ball, dist_eq_norm]
    have hnorm : ‖betaOf k r y - β₀‖ ≤ max ‖argOrdC y - complexify ω₀‖ ‖argProfC y‖ := by
      rw [betaOf, show β₀ = Fin.append (complexify ω₀) (0 : ComplexSpace r) from rfl,
        append_sub_append]
      have happ := pi_norm_append_le (argOrdC y - complexify ω₀) (argProfC y - 0)
      simpa using happ
    exact (hnorm.trans_lt (max_lt hy.1 hy.2)).trans_le hδδ₁
  refine ⟨Ξ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y y' hO hP
    have hβ : betaOf k r y = betaOf k r y' := by simp [betaOf, hO, hP]
    funext j
    simp [Ξ, hP, hβ]
  · rw [analyticOnNhd_pi_iff]
    intro j y hy
    have hβ := hbeta_ball y hy
    have hR : AnalyticAt ℂ R (betaOf k r y) := hRan _ hβ
    have hcomp : AnalyticAt ℂ (R ∘ betaOf k r) y :=
      hR.comp (analyticAt_betaOf k r y)
    have hconst : AnalyticAt ℂ (fun _ : ComplexSpace (k + r + 1) => -(rt j : ℂ)) y :=
      analyticAt_const
    have hexp : AnalyticAt ℂ (fun y => Complex.exp (-(rt j : ℂ) * R (betaOf k r y))) y := by
      have hmul : AnalyticAt ℂ ((fun _ => -(rt j : ℂ)) * (R ∘ betaOf k r)) y :=
        hconst.mul hcomp
      simpa [Function.comp_def] using hmul.cexp'
    have hproj : AnalyticAt ℂ (fun y => argProfC y j) y := by
      simpa [argProfC] using analyticAt_coord (Fin.castAdd 1 (Fin.natAdd k j)) y
    change AnalyticAt ℂ (fun y =>
      argProfC y j * Complex.exp (-(rt j : ℂ) * R (betaOf k r y))) y
    exact AnalyticAt.comp₂ (analyticAt_mul (argProfC y j,
      Complex.exp (-(rt j : ℂ) * R (betaOf k r y)))) hproj hexp
  · intro y hy
    have hβ := hbeta_ball y hy
    have hRn : ‖R (betaOf k r y)‖ < δ₂ := by
      have hball := (hRspec _ hβ).1
      rw [mem_ball, dist_eq_norm] at hball
      simpa [sub_zero] using hball
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ Cp * ‖argProfC y‖)]
    intro j
    have hcoord : Ξ y j =
        argProfC y j * Complex.exp (-(rt j : ℂ) * R (betaOf k r y)) := by
      simp [Ξ]
    rw [hcoord, norm_mul]
    have hexp : ‖Complex.exp (-(rt j : ℂ) * R (betaOf k r y))‖ < Cp := by
      rw [hCp_def]
      exact expNegMul_norm_lt (rt j) (R (betaOf k r y)) hQm (hrate j) hRn
    calc ‖argProfC y j‖ * ‖Complex.exp (-(rt j : ℂ) * R (betaOf k r y))‖
        ≤ ‖argProfC y‖ * ‖Complex.exp (-(rt j : ℂ) * R (betaOf k r y))‖ :=
          mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (norm_nonneg _)
      _ ≤ ‖argProfC y‖ * Cp := mul_le_mul_of_nonneg_left hexp.le (norm_nonneg _)
      _ = Cp * ‖argProfC y‖ := mul_comm _ _
  · intro y hy
    set β : ComplexSpace (k + r) := betaOf k r y
    set s : ℂ := R β
    have hβ := hbeta_ball y hy
    have hf0 := (hRspec _ hβ).2.1
    have hs_eq : s = pot (mkArgC (argOrdC y) (Ξ y) 0) / bbar (mkArgC (argOrdC y) (Ξ y) 0) := by
      have happ : β = Fin.append (argOrdC y) (argProfC y) := by simp [β, betaOf]
      have hf0β : f (rbAppendCLM (k + r) (β, s)) = 0 := by
        simpa [β, s] using hf0
      rw [happ, rbAppend_eq_mkArgC] at hf0β
      simp only [f] at hf0β
      rw [profileScaledArg_mkArgC, lastC_mkArgC] at hf0β
      have hΞ : Ξ y = fun j => argProfC y j * Complex.exp (-(rt j : ℂ) * s) := by
        funext j; simp [Ξ, s, β]
      rw [← hΞ] at hf0β
      exact sub_eq_zero.mp hf0β
    funext j
    rw [profChange, profC_mkArgC]
    have hΞj : Ξ y j = argProfC y j * Complex.exp (-(rt j : ℂ) * s) := by simp [Ξ, s, β]
    rw [hΞj, mul_assoc, ← Complex.exp_add, mul_div_assoc, ← hs_eq]
    have hexp0 : -(rt j : ℂ) * s + (rt j : ℂ) * s = 0 := by ring
    rw [hexp0, Complex.exp_zero, mul_one]
  · intro w hw hYlt
    set ω : ComplexSpace k := argOrdC w
    set X : ComplexSpace r := argProfC w
    set sStar : ℂ := pot w / bbar w
    set Y : ComplexSpace r := profChange rt pot bbar w
    have hwρ : w ∈ baseBoxC (r := r) (complexify ω₀) ρb := baseBoxC_mono hδρ hw
    have hs_lt : ‖sStar‖ < δ₂ := hphi_lt w hw
    have hread_pot : pot (mkArgC ω X 0) = pot w := by
      apply hpRead
      · simp [ω, ordC_mkArgC]
      · simp [X, profC_mkArgC]
    have hread_b : bbar (mkArgC ω X 0) = bbar w := by
      apply hbRead
      · simp [ω, ordC_mkArgC]
      · simp [X, profC_mkArgC]
    have hcancel : ∀ j, Y j * Complex.exp (-(rt j : ℂ) * sStar) = X j := by
      intro j
      have hYj : Y j = X j * Complex.exp ((rt j : ℂ) * sStar) := by
        dsimp only [Y, X, profChange, sStar]
        rw [mul_div_assoc]
      rw [hYj, mul_assoc, ← Complex.exp_add]
      have : Complex.exp ((rt j : ℂ) * sStar + -(rt j : ℂ) * sStar) = Complex.exp 0 := by
        congr 1
        ring
      rw [this, Complex.exp_zero, mul_one]
    set β : ComplexSpace (k + r) := Fin.append ω Y
    have hβn : ‖β - β₀‖ < δ := by
      rw [show β₀ = Fin.append (complexify ω₀) (0 : ComplexSpace r) from rfl, append_sub_append]
      have hle := pi_norm_append_le (ω - complexify ω₀) (Y - 0)
      have hmax : max ‖ω - complexify ω₀‖ ‖Y - 0‖ < δ := by
        apply max_lt
        · simpa [ω] using hw.1
        · simpa [sub_zero] using hYlt
      exact hle.trans_lt (by simpa [sub_zero] using hmax)
    have hβball : β ∈ ball β₀ δ₁ := by
      rw [mem_ball, dist_eq_norm]
      exact hβn.trans_le hδδ₁
    have hsball : sStar ∈ ball (0 : ℂ) δ₂ := by
      rw [mem_ball, dist_eq_norm, sub_zero]
      exact hs_lt
    have hf0 : f (rbAppendCLM (k + r) (β, sStar)) = 0 := by
      simp only [f]
      rw [rbAppend_eq_mkArgC, profileScaledArg_mkArgC, lastC_mkArgC]
      have hXeq : (fun j => Y j * Complex.exp (-(rt j : ℂ) * sStar)) = X := by
        funext j; exact hcancel j
      rw [hXeq, hread_pot, hread_b]
      simp [sStar]
    have hs_eq : sStar = R β := (hRspec _ hβball).2.2.2.1 sStar hsball hf0
    have hbeta : betaOf k r (mkArgC ω Y 0) = β := by
      simp [betaOf, β, ordC_mkArgC, profC_mkArgC]
    funext j
    have hΞj : Ξ (mkArgC ω Y 0) j =
        Y j * Complex.exp (-(rt j : ℂ) * R (betaOf k r (mkArgC ω Y 0))) := by
      simp [Ξ, profC_mkArgC]
    rw [hΞj, hbeta, ← hs_eq]
    exact hcancel j
  · intro w hw
    have hwρ : w ∈ baseBoxC (r := r) (complexify ω₀) ρb := baseBoxC_mono hδρ hw
    set s : ℂ := pot w / bbar w
    have hs : ‖s‖ < δ₂ := hphi_lt w hw
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ Cp * ‖argProfC w‖)]
    intro j
    rw [profChange, norm_mul, mul_div_assoc]
    have hexp : ‖Complex.exp ((rt j : ℂ) * s)‖ < Cp := by
      rw [hCp_def]
      exact expMul_norm_lt (rt j) s hQm (hrate j) hs
    calc ‖argProfC w j‖ * ‖Complex.exp ((rt j : ℂ) * (pot w / bbar w))‖
        = ‖argProfC w j‖ * ‖Complex.exp ((rt j : ℂ) * s)‖ := by simp [s]
      _ ≤ ‖argProfC w‖ * ‖Complex.exp ((rt j : ℂ) * s)‖ :=
          mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (norm_nonneg _)
      _ ≤ ‖argProfC w‖ * Cp := mul_le_mul_of_nonneg_left hexp.le (norm_nonneg _)
      _ = Cp * ‖argProfC w‖ := mul_comm _ _
  · intro x hx j
    set y : ComplexSpace (k + r + 1) := complexify x
    have hy : y ∈ baseBoxC (r := r) (complexify ω₀) δ := hx
    set β : ComplexSpace (k + r) := betaOf k r y
    have hβ := hbeta_ball y hy
    have hβr : β ∈ ball β₀ r₀ := by
      rw [mem_ball, dist_eq_norm] at hβ ⊢
      exact hβ.trans_le (hδ₁8.trans hr₀8)
    have hβim : ∀ i, (β i).im = 0 := by
      intro i
      refine Fin.addCases (motive := fun i => (β i).im = 0) ?_ ?_ i
      · intro a
        simp [β, betaOf, y, argOrdC, complexify, Fin.append_left, Complex.ofReal_im]
      · intro a
        simp [β, betaOf, y, argProfC, complexify, Fin.append_right, Complex.ofReal_im]
    let g : ℂ → ℂ := fun t => f (rbAppendCLM (k + r) (β, t))
    have hgan : AnalyticOnNhd ℂ g (ball (0 : ℂ) r₀) := by
      intro t ht
      have hpair : AnalyticAt ℂ (fun t : ℂ => rbAppendCLM (k + r) (β, t)) t :=
        AnalyticAt.comp₂ ((rbAppendCLM (k + r)).analyticAt (β, t)) analyticAt_const analyticAt_id
      have hgcomp : AnalyticAt ℂ (f ∘ fun t : ℂ => rbAppendCLM (k + r) (β, t)) t :=
        AnalyticAt.comp (g := f) (f := fun t : ℂ => rbAppendCLM (k + r) (β, t)) (x := t)
          (hFan β hβr t ht) hpair
      simpa [g, Function.comp_def] using hgcomp
    have hgreal : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) r₀ → (g (t : ℂ)).im = 0 := by
      intro t ht
      have htn : ‖(t : ℂ)‖ < r₀ := by
        rw [mem_ball, dist_eq_norm] at ht
        simpa [sub_zero] using ht
      have hβn : ‖β - β₀‖ < r₀ := by
        rw [mem_ball, dist_eq_norm] at hβr
        simpa using hβr
      set ω : ComplexSpace k := fun i => β (Fin.castAdd r i)
      set Y : ComplexSpace r := fun j => β (Fin.natAdd k j)
      set X : ComplexSpace r := fun j => Y j * Complex.exp (-(rt j : ℂ) * (t : ℂ))
      obtain ⟨hord, hYn⟩ := block_norm_le (β := β) (β₀ := β₀) (ω₀ := complexify ω₀) rfl
      have hord' : ‖ω - complexify ω₀‖ < ρb := (hord.trans_lt hβn).trans_le hr₀ρ
      have hYn' : ‖Y‖ < r₀ := hYn.trans_lt hβn
      have hXρ : ‖X‖ < ρb :=
        (scaled_profile_norm_lt Y rt (t : ℂ) hQm hr₀ hYn' htn hrate).trans_le
          (hr₀_scaled.trans (half_le_self hρb.le))
      have hmem : mkArgC ω X 0 ∈ baseBoxC (r := r) (complexify ω₀) ρb :=
        mem_baseBoxC_mkArgC hord' hXρ
      have hXim : ∀ j, (X j).im = 0 := by
        intro j
        have hYim : (Y j).im = 0 := by
          have hidx : (Y j) = β (Fin.natAdd k j) := rfl
          rw [hidx]
          exact hβim _
        have hexpim : (Complex.exp (-(rt j : ℂ) * (t : ℂ))).im = 0 := by
          have hcoe : (-(rt j : ℂ) * (t : ℂ)) = (((-rt j : ℚ) : ℂ) * (t : ℂ)) := by
            have hc : ((-rt j : ℚ) : ℂ) = -((rt j : ℚ) : ℂ) := by push_cast; rfl
            rw [hc]
          rw [hcoe]
          exact im_exp_rat_real (-rt j) t
        exact im_mul_of_im_zero hYim hexpim
      have him_coord : ∀ i, ((mkArgC ω X 0) i).im = 0 := by
        intro i
        refine Fin.lastCases (motive := fun i => ((mkArgC ω X 0) i).im = 0) ?_ ?_ i
        · simp [lastC_mkArgC, Complex.zero_im]
        · intro j
          refine Fin.addCases (motive := fun j =>
              ((mkArgC ω X 0) (Fin.castSucc j)).im = 0) ?_ ?_ j
          · intro a
            rw [castSucc_eq_castAdd1, show (mkArgC ω X 0) (Fin.castAdd 1 (Fin.castAdd r a)) =
                ω a from congrFun (ordC_mkArgC ω X 0) a]
            have : ω a = β (Fin.castAdd r a) := rfl
            rw [this]
            exact hβim _
          · intro a
            rw [castSucc_eq_castAdd1, show (mkArgC ω X 0) (Fin.castAdd 1 (Fin.natAdd k a)) =
                X a from congrFun (profC_mkArgC ω X 0) a]
            exact hXim a
      let xr : Space (k + r + 1) := fun i => ((mkArgC ω X 0) i).re
      have hxr : mkArgC ω X 0 = complexify xr := by
        funext i
        apply Complex.ext
        · simp [xr, complexify]
        · simp [xr, complexify, him_coord i, Complex.ofReal_im]
      have hrealp := hreal xr (by rw [← hxr]; exact hmem)
      have hps : profileScaledArg k r rt (rbAppendCLM (k + r) (β, (t : ℂ))) = mkArgC ω X 0 := by
        have happ : β = Fin.append ω Y := by
          funext i
          refine Fin.addCases (motive := fun i => β i = Fin.append ω Y i) ?_ ?_ i
          · intro a; simp [ω, Fin.append_left]
          · intro a; simp [Y, Fin.append_right]
        rw [happ, rbAppend_eq_mkArgC, profileScaledArg_mkArgC]
      have hgt : g (t : ℂ) = (t : ℂ) - pot (mkArgC ω X 0) / bbar (mkArgC ω X 0) := by
        have happ : β = Fin.append ω Y := by
          funext i
          refine Fin.addCases (motive := fun i => β i = Fin.append ω Y i) ?_ ?_ i
          · intro a; simp [ω, Fin.append_left]
          · intro a; simp [Y, Fin.append_right]
        simp only [g, f]
        have hlast : rbAppendCLM (k + r) (β, (t : ℂ)) (Fin.last (k + r)) = (t : ℂ) := by
          rw [happ, rbAppend_eq_mkArgC, lastC_mkArgC]
        rw [hps, hlast]
      have hbne : bbar (mkArgC ω X 0) ≠ 0 := by
        intro h0
        have := hblo _ hmem
        rw [h0, norm_zero] at this
        linarith
      have hpotim : (pot (mkArgC ω X 0)).im = 0 := by
        rw [hxr]; exact hrealp.2
      have hbim : (bbar (mkArgC ω X 0)).im = 0 := by
        rw [hxr]; exact hrealp.1
      have hdivim := im_div_of_im_zero hpotim hbim hbne
      rw [hgt, Complex.sub_im, Complex.ofReal_im, hdivim, sub_zero]
    have hsym := holomorphic_conj_symm_zero hgan hgreal
    have hRball : R β ∈ ball (0 : ℂ) δ₂ := (hRspec _ hβ).1
    have hRzero : g (R β) = 0 := (hRspec _ hβ).2.1
    have hRin : R β ∈ ball (0 : ℂ) r₀ := by
      rw [mem_ball, dist_eq_norm] at hRball ⊢
      exact hRball.trans_le (hδ₂8.trans hr₀8)
    have hconj_ball : conj (R β) ∈ ball (0 : ℂ) δ₂ := by
      rw [mem_ball, dist_eq_norm] at hRball ⊢
      simpa [sub_zero, Complex.norm_conj] using hRball
    have hconj_zero : g (conj (R β)) = 0 := by
      rw [hsym _ hRin, hRzero, map_zero]
    have huniq := (hRspec _ hβ).2.2.2.1 (conj (R β)) hconj_ball hconj_zero
    have hRim : (R β).im = 0 := by
      rw [← Complex.conj_eq_iff_im]
      simpa [β] using huniq
    have hYim : (argProfC y j).im = 0 := by
      simp [y, argProfC, complexify, Complex.ofReal_im]
    have hexpim : (Complex.exp (-(rt j : ℂ) * R β)).im = 0 := by
      have hRre : R β = ((R β).re : ℂ) := by
        apply Complex.ext
        · rfl
        · simp [hRim, Complex.ofReal_im]
      rw [hRre]
      have hcoe : (-(rt j : ℂ) * ((R β).re : ℂ)) =
          (((-rt j : ℚ) : ℂ) * ((R β).re : ℂ)) := by
        have hc : ((-rt j : ℚ) : ℂ) = -((rt j : ℚ) : ℂ) := by push_cast; rfl
        rw [hc]
      rw [hcoe]
      exact im_exp_rat_real (-rt j) (R β).re
    have hprod : Ξ y j = argProfC y j * Complex.exp (-(rt j : ℂ) * R β) := by
      simp [Ξ, β]
    rw [hprod]
    exact im_mul_of_im_zero hYim hexpim

end Hilbert16.BoxKernels
