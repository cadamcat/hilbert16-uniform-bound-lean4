import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Algebra.Module.Equiv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Uniform analytic inverse of a diagonal exponential profile change

Let `h` be analytic in an ordinary block and a profile block, bounded by `M`
and `L`-Lipschitz in the profile block on a ball of radius `R/2`. The profile
change `X ↦ (X_j exp(β_j h(o, X)))_j` has an analytic inverse on a polydisc
whose radius depends only on `R`, `M`, `L` and a bound for the weights. The
inverse is the unique fixed point of `X ↦ (Y_j exp(-β_j h(o, X)))_j` in the
closed ball of radius `R/2`.
-/

noncomputable section

open scoped Topology

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric Filter

/-- The uniform inverse radius. -/
def diagExpRadius (R M L βmax : ℝ) : ℝ :=
  Real.exp (-(βmax * M)) * min (R / 4) (1 / (2 * (βmax * L) + 2))

/-- The diagonal exponential profile change. -/
def diagExpChange {k s : ℕ} (β : Fin s → ℝ) (h : ComplexSpace k × ComplexSpace s → ℂ)
    (o : ComplexSpace k) (X : ComplexSpace s) : ComplexSpace s :=
  fun j => X j * Complex.exp ((β j : ℂ) * h (o, X))

/-- The complex exponential has a uniform Lipschitz bound on a left half-plane. -/
theorem diagExp_exp_lipschitzOn_re_le {B : ℝ} :
    LipschitzOnWith (Real.toNNReal (Real.exp B)) Complex.exp {z : ℂ | z.re ≤ B} := by
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℂ)
    (s := {z : ℂ | z.re ≤ B}) (f := Complex.exp) (C := Real.toNNReal (Real.exp B))
  · intro z hz
    exact Complex.differentiableAt_exp
  · intro z hz
    rw [(Complex.hasDerivAt_exp z).hasFDerivAt.fderiv]
    rw [ContinuousLinearMap.nnnorm_toSpanSingleton]
    have hn : ‖Complex.exp z‖ ≤ Real.exp B := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr hz
    have hreal : (‖Complex.exp z‖₊ : ℝ) ≤ (Real.toNNReal (Real.exp B) : ℝ) := by
      simpa [coe_nnnorm', Real.coe_toNNReal', Real.exp_nonneg] using hn
    exact NNReal.coe_le_coe.mp hreal
  · exact convex_halfSpace_re_le B

/-- An analytic equation with an invertible derivative in its unknown has an analytic local
solution. -/
theorem analyticAt_implicit_section
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {f : E × F → G} {u : E × F}
    (hf : AnalyticAt ℂ f u)
    (hinv : (fderiv ℂ f u ∘L ContinuousLinearMap.inr ℂ E F).IsInvertible)
    (hzero : f u = 0) :
    ∃ g : E → F, AnalyticAt ℂ g u.1 ∧ g u.1 = u.2 ∧
      ∀ᶠ a in 𝓝 u.1, f (a, g a) = 0 := by
  let df := hf.hasStrictFDerivAt
  let φ := df.implicitFunctionDataOfProdDomain hinv
  let g : E → F := fun a => (φ.implicitFunction (0 : G) a).2
  have hprod : AnalyticAt ℂ φ.prodFun φ.pt := by
    change AnalyticAt ℂ (fun z : E × F => (f z, z.1)) u
    exact hf.prod analyticAt_fst
  have huncurry : AnalyticAt ℂ φ.implicitFunction.uncurry (φ.prodFun φ.pt) := by
    obtain ⟨p, hpat⟩ := hprod
    obtain ⟨r, hpball⟩ := hpat
    let hp : HasFPowerSeriesAt φ.prodFun p φ.pt := hpball.hasFPowerSeriesAt
    let e : (E × F) ≃L[ℂ] (G × E) :=
      φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv
        φ.range_leftDeriv φ.range_rightDeriv φ.isCompl_ker
    have hderiv : fderiv ℂ φ.prodFun φ.pt = (e : (E × F) →L[ℂ] (G × E)) :=
      φ.hasStrictFDerivAt.hasFDerivAt.fderiv
    have hp1 : p 1 = (continuousMultilinearCurryFin1 ℂ (E × F) (G × E)).symm
        (e : (E × F) →L[ℂ] (G × E)) := by
      apply (continuousMultilinearCurryFin1 ℂ (E × F) (G × E)).injective
      calc
        continuousMultilinearCurryFin1 ℂ (E × F) (G × E) (p 1) =
            fderiv ℂ φ.prodFun φ.pt := (HasFPowerSeriesAt.fderiv_eq hp).symm
        _ = (e : (E × F) →L[ℂ] (G × E)) := hderiv
        _ = continuousMultilinearCurryFin1 ℂ (E × F) (G × E)
            ((continuousMultilinearCurryFin1 ℂ (E × F) (G × E)).symm
              (e : (E × F) →L[ℂ] (G × E))) := by simp
    have hR : AnalyticAt ℂ φ.toOpenPartialHomeomorph.symm (φ.prodFun φ.pt) := by
      have hseries := φ.toOpenPartialHomeomorph.hasFPowerSeriesAt_symm
        φ.pt_mem_toOpenPartialHomeomorph_source hp hp1
      simpa using hseries.analyticAt
    rw [φ.implicitFunction_def, Function.uncurry_curry]
    exact hR
  have hproject : AnalyticAt ℂ
      (fun z : G × E => (φ.implicitFunction.uncurry z).2) (f u, u.1) := by
    exact AnalyticAt.comp (g := fun z : E × F => z.2)
      (f := φ.implicitFunction.uncurry) (x := (f u, u.1))
      (analyticAt_snd (𝕜 := ℂ)
        (p := φ.implicitFunction.uncurry (f u, u.1))) huncurry
  have hprojectZero : AnalyticAt ℂ
      (fun z : G × E => (φ.implicitFunction.uncurry z).2) (0, u.1) := by
    rw [← hzero]
    exact hproject
  have hparameter : AnalyticAt ℂ (fun a : E => ((0 : G), a)) u.1 :=
    (analyticAt_const (v := (0 : G)) (x := u.1)).prod analyticAt_id
  have hg : AnalyticAt ℂ g u.1 := by
    change AnalyticAt ℂ
      ((fun z : G × E => (φ.implicitFunction.uncurry z).2) ∘ fun a => (0, a)) u.1
    exact AnalyticAt.comp (g := fun z : G × E => (φ.implicitFunction.uncurry z).2)
      (f := fun a : E => (0, a)) (x := u.1) hprojectZero hparameter
  have hφbase : φ.implicitFunction (f u) u.1 = u := by
    simpa [φ, df] using φ.implicitFunction_apply_image.self_of_nhds
  have hgbase : g u.1 = u.2 := by
    change (φ.implicitFunction (0 : G) u.1).2 = u.2
    rw [← hzero]
    exact congrArg Prod.snd hφbase
  have hroot : ∀ᶠ a in 𝓝 u.1, f (a, g a) = 0 := by
    simpa [g, hzero, HasStrictFDerivAt.implicitFunctionOfProdDomain] using
      df.eventually_apply_implicitFunctionOfProdDomain hinv
  exact ⟨g, hg, hgbase, hroot⟩

/-- The diagonal exponential equation is equivalent to its fixed-point equation. -/
theorem diagExpChange_eq_iff_fixedPoint {k s : ℕ} (β : Fin s → ℝ)
    (h : ComplexSpace k × ComplexSpace s → ℂ) (o : ComplexSpace k)
    (X Y : ComplexSpace s) :
    diagExpChange β h o X = Y ↔
      (fun j => Y j * Complex.exp (-((β j : ℂ) * h (o, X)))) = X := by
  constructor
  · intro he
    funext j
    have hj := congrFun he j
    dsimp [diagExpChange] at hj
    calc
      Y j * Complex.exp (-((β j : ℂ) * h (o, X))) =
          (X j * Complex.exp ((β j : ℂ) * h (o, X))) *
            Complex.exp (-((β j : ℂ) * h (o, X))) := by rw [← hj]
      _ = X j := by
        rw [mul_assoc, ← Complex.exp_add]
        simp
  · intro he
    funext j
    have hj := congrFun he j
    calc
      X j * Complex.exp ((β j : ℂ) * h (o, X)) =
          (Y j * Complex.exp (-((β j : ℂ) * h (o, X)))) *
            Complex.exp ((β j : ℂ) * h (o, X)) := by rw [← hj]
      _ = Y j := by
        rw [mul_assoc, ← Complex.exp_add]
        simp

/-- Uniform analytic inverse of the diagonal exponential profile change. -/
theorem diag_exp_inverse {k s : ℕ} (β : Fin s → ℝ) (βmax : ℝ) (hβmax : 0 ≤ βmax)
    (hβ : ∀ j, |β j| ≤ βmax)
    (h : ComplexSpace k × ComplexSpace s → ℂ) (oc : ComplexSpace k) (δ R M L : ℝ)
    (hδ : 0 < δ) (hR : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (han : AnalyticOnNhd ℂ h (ball oc δ ×ˢ ball (0 : ComplexSpace s) R))
    (hbd : ∀ w ∈ ball oc δ ×ˢ ball (0 : ComplexSpace s) R, ‖h w‖ ≤ M)
    (hlip : ∀ o ∈ ball oc δ, ∀ X ∈ closedBall (0 : ComplexSpace s) (R / 2),
      ∀ X' ∈ closedBall (0 : ComplexSpace s) (R / 2), ‖h (o, X) - h (o, X')‖ ≤ L * ‖X - X'‖) :
    ∃ Ψ : ComplexSpace k × ComplexSpace s → ComplexSpace s,
      AnalyticOnNhd ℂ Ψ (ball oc δ ×ˢ ball (0 : ComplexSpace s) (diagExpRadius R M L βmax)) ∧
      (∀ w ∈ ball oc δ ×ˢ ball (0 : ComplexSpace s) (diagExpRadius R M L βmax),
        ‖Ψ w‖ ≤ R / 2 ∧ diagExpChange β h w.1 (Ψ w) = w.2) ∧
      (∀ o ∈ ball oc δ, ∀ X ∈ closedBall (0 : ComplexSpace s) (R / 2),
        ‖diagExpChange β h o X‖ < diagExpRadius R M L βmax →
          Ψ (o, diagExpChange β h o X) = X) := by
  classical
  let ρ : ℝ := diagExpRadius R M L βmax
  let B : ℝ := βmax * M
  let q : ℝ := βmax * L
  let S : Set (ComplexSpace s) := closedBall 0 (R / 2)
  let D : Set (ComplexSpace k × ComplexSpace s) := ball oc δ ×ˢ ball 0 ρ
  have hB : 0 ≤ B := mul_nonneg hβmax hM
  have hq : 0 ≤ q := mul_nonneg hβmax hL
  have hρpos : 0 < ρ := by
    dsimp [ρ, diagExpRadius]
    positivity
  have hscale : ρ * Real.exp B = min (R / 4) (1 / (2 * q + 2)) := by
    dsimp [ρ, diagExpRadius, B, q]
    calc
      Real.exp (-(βmax * M)) * min (R / 4) (1 / (2 * (βmax * L) + 2)) *
          Real.exp (βmax * M) =
        (Real.exp (-(βmax * M)) * Real.exp (βmax * M)) *
          min (R / 4) (1 / (2 * (βmax * L) + 2)) := by ring
      _ = min (R / 4) (1 / (2 * (βmax * L) + 2)) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        ring
  have hfiber : ∀ o ∈ ball oc δ, ∀ Y ∈ ball (0 : ComplexSpace s) ρ,
      ∃ X : ComplexSpace s, X ∈ S ∧ ‖X‖ < R / 4 ∧
        diagExpChange β h o X = Y ∧
        (∀ X' ∈ S, diagExpChange β h o X' = Y → X' = X) ∧
        LipschitzOnWith (1 / 2 : NNReal)
          (fun X' : ComplexSpace s => fun j => Y j *
            Complex.exp (-((β j : ℂ) * h (o, X')))) S := by
    intro o ho Y hY
    let T : ComplexSpace s → ComplexSpace s := fun X j =>
      Y j * Complex.exp (-((β j : ℂ) * h (o, X)))
    have hYnorm : ‖Y‖ < ρ := by
      have := Metric.mem_ball.mp hY
      simpa [dist_zero_right] using this
    have hYexp : ‖Y‖ * Real.exp B < min (R / 4) (1 / (2 * q + 2)) := by
      calc
        ‖Y‖ * Real.exp B < ρ * Real.exp B :=
          mul_lt_mul_of_pos_right hYnorm (Real.exp_pos B)
        _ = min (R / 4) (1 / (2 * q + 2)) := hscale
    have hYexpR : ‖Y‖ * Real.exp B < R / 4 :=
      lt_of_lt_of_le hYexp (min_le_left _ _)
    have hYexpq : ‖Y‖ * Real.exp B < 1 / (2 * q + 2) :=
      lt_of_lt_of_le hYexp (min_le_right _ _)
    have hXroom (X : ComplexSpace s) (hX : X ∈ S) :
        (o, X) ∈ ball oc δ ×ˢ ball (0 : ComplexSpace s) R := by
      refine ⟨ho, ?_⟩
      have hXnorm : ‖X‖ ≤ R / 2 := by
        simpa [S, dist_zero_right] using Metric.mem_closedBall.mp hX
      apply Metric.mem_ball.mpr
      simpa [dist_zero_right] using lt_of_le_of_lt hXnorm (by linarith)
    have harg (X : ComplexSpace s) (hX : X ∈ S) (j : Fin s) :
        (-((β j : ℂ) * h (o, X))).re ≤ B := by
      have hh := hbd (o, X) (hXroom X hX)
      calc
        (-((β j : ℂ) * h (o, X))).re ≤ |(-((β j : ℂ) * h (o, X))).re| := le_abs_self _
        _ ≤ ‖-((β j : ℂ) * h (o, X))‖ := Complex.abs_re_le_norm _
        _ = |β j| * ‖h (o, X)‖ := by simp
        _ ≤ βmax * M := mul_le_mul (hβ j) hh (norm_nonneg _) hβmax
    have hexp (X : ComplexSpace s) (hX : X ∈ S) (j : Fin s) :
        ‖Complex.exp (-((β j : ℂ) * h (o, X)))‖ ≤ Real.exp B := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (harg X hX j)
    have hTbound (X : ComplexSpace s) (hX : X ∈ S) :
        ‖T X‖ ≤ ‖Y‖ * Real.exp B := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
      intro j
      dsimp [T]
      calc
        ‖Y j * Complex.exp (-((β j : ℂ) * h (o, X)))‖ =
            ‖Y j‖ * ‖Complex.exp (-((β j : ℂ) * h (o, X)))‖ := norm_mul _ _
        _ ≤ ‖Y j‖ * Real.exp B :=
            mul_le_mul_of_nonneg_left (hexp X hX j) (norm_nonneg _)
        _ ≤ ‖Y‖ * Real.exp B :=
            mul_le_mul_of_nonneg_right (norm_le_pi_norm Y j) (Real.exp_nonneg _)
    have hTmaps : MapsTo T S S := by
      intro X hX
      change T X ∈ closedBall (0 : ComplexSpace s) (R / 2)
      rw [Metric.mem_closedBall, dist_zero_right]
      apply le_of_lt
      calc
        ‖T X‖ ≤ ‖Y‖ * Real.exp B := hTbound X hX
        _ < R / 4 := hYexpR
        _ < R / 2 := by linarith
    let C : ℝ := ‖Y‖ * Real.exp B * q
    have hCnonneg : 0 ≤ C := by positivity
    have hCsmall : C < 1 / 2 := by
      calc
        C = (‖Y‖ * Real.exp B) * q := rfl
        _ ≤ (1 / (2 * q + 2)) * q :=
          mul_le_mul_of_nonneg_right hYexpq.le hq
        _ < 1 / 2 := by
          have hden : 0 < 2 * q + 2 := by positivity
          have : q / (2 * q + 2) < 1 / 2 := by
            rw [div_lt_iff₀ hden]
            nlinarith
          simpa [div_eq_mul_inv, mul_comm] using this
    have hTlip : LipschitzOnWith (1 / 2 : NNReal) T S := by
      refine LipschitzOnWith.of_dist_le_mul
        (K := (1 / 2 : NNReal)) (f := T) (s := S) ?_
      intro X hX X' hX'
      have hcoord (j : Fin s) :
          ‖T X j - T X' j‖ ≤ C * ‖X - X'‖ := by
        let a : ℂ := -((β j : ℂ) * h (o, X))
        let b : ℂ := -((β j : ℂ) * h (o, X'))
        have ha : a ∈ {z : ℂ | z.re ≤ B} := harg X hX j
        have hb : b ∈ {z : ℂ | z.re ≤ B} := harg X' hX' j
        have hexpDiff : ‖Complex.exp a - Complex.exp b‖ ≤
            Real.exp B * ‖a - b‖ := by
          have h := (diagExp_exp_lipschitzOn_re_le (B := B)).dist_le_mul a ha b hb
          simpa [dist_eq_norm, Real.coe_toNNReal', Real.exp_nonneg] using h
        have hargDiff : ‖a - b‖ ≤ q * ‖X - X'‖ := by
          have hcomplex : a - b = -((β j : ℂ) * (h (o, X) - h (o, X'))) := by
            dsimp [a, b]
            ring
          rw [hcomplex, norm_neg, norm_mul]
          calc
            ‖(β j : ℂ)‖ * ‖h (o, X) - h (o, X')‖ ≤
                βmax * ‖h (o, X) - h (o, X')‖ :=
                  mul_le_mul_of_nonneg_right (by simpa using hβ j) (norm_nonneg _)
            _ ≤ βmax * (L * ‖X - X'‖) :=
                  mul_le_mul_of_nonneg_left (hlip o ho X hX X' hX') hβmax
            _ = q * ‖X - X'‖ := by dsimp [q]; ring
        have hscaled : ‖Complex.exp a - Complex.exp b‖ ≤
            Real.exp B * (q * ‖X - X'‖) :=
          hexpDiff.trans (mul_le_mul_of_nonneg_left hargDiff (Real.exp_nonneg B))
        have hTeq : T X j - T X' j = Y j * (Complex.exp a - Complex.exp b) := by
          dsimp [T, a, b]
          ring
        rw [hTeq, norm_mul]
        calc
          ‖Y j‖ * ‖Complex.exp a - Complex.exp b‖ ≤
              ‖Y j‖ * (Real.exp B * (q * ‖X - X'‖)) :=
                mul_le_mul_of_nonneg_left hscaled (norm_nonneg _)
          _ ≤ ‖Y‖ * (Real.exp B * (q * ‖X - X'‖)) :=
                mul_le_mul_of_nonneg_right (norm_le_pi_norm Y j)
                  (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hq (norm_nonneg _)))
          _ = C * ‖X - X'‖ := by dsimp [C]; ring
      have hvec : ‖T X - T X'‖ ≤ C * ‖X - X'‖ := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCnonneg (norm_nonneg _))]
        intro j
        exact hcoord j
      have hnormdist : ‖T X - T X'‖ ≤ (1 / 2 : ℝ) * ‖X - X'‖ :=
        (hvec.trans (mul_le_mul_of_nonneg_right hCsmall.le (norm_nonneg _)))
      simpa [dist_eq_norm] using hnormdist
    have hcontract : ContractingWith (1 / 2 : NNReal) (hTmaps.restrict T S S) := by
      refine ⟨by norm_num, hTlip.mapsToRestrict hTmaps⟩
    have hzeroS : (0 : ComplexSpace s) ∈ S := by
      change (0 : ComplexSpace s) ∈ closedBall (0 : ComplexSpace s) (R / 2)
      exact Metric.mem_closedBall_self (show 0 ≤ R / 2 by linarith)
    obtain ⟨X, hXS, hfix, -, -⟩ := hcontract.exists_fixedPoint'
      isClosed_closedBall.isComplete hTmaps hzeroS (edist_ne_top _ _)
    have hfixEq : T X = X := hfix.eq
    have hXsmall : ‖X‖ < R / 4 := by
      calc
        ‖X‖ = ‖T X‖ := by rw [hfixEq]
        _ ≤ ‖Y‖ * Real.exp B := hTbound X hXS
        _ < R / 4 := hYexpR
    have hchange : diagExpChange β h o X = Y := by
      funext j
      have hj : Y j * Complex.exp (-((β j : ℂ) * h (o, X))) = X j :=
        congrFun hfixEq j
      calc
        X j * Complex.exp ((β j : ℂ) * h (o, X)) =
            (Y j * Complex.exp (-((β j : ℂ) * h (o, X)))) *
              Complex.exp ((β j : ℂ) * h (o, X)) := by rw [← hj]
        _ = Y j := by
          rw [mul_assoc, ← Complex.exp_add]
          simp
    refine ⟨X, hXS, hXsmall, hchange, ?_, hTlip⟩
    intro X' hX' hchange'
    have hfixX : T X' = X' := by
      ext j
      dsimp [T]
      have hj := congrFun hchange' j
      dsimp [diagExpChange] at hj
      rw [← hj, mul_assoc, ← Complex.exp_add]
      simp
    have hdist := hTlip.dist_le_mul X' hX' X hXS
    have hdist' : dist X' X ≤ (1 / 2 : ℝ) * dist X' X := by
      simpa [hfixX, hfixEq] using hdist
    have hzero : dist X' X = 0 := by
      have hnonneg : 0 ≤ dist X' X := dist_nonneg
      nlinarith
    exact dist_eq_zero.mp hzero
  let Ψ : ComplexSpace k × ComplexSpace s → ComplexSpace s := fun w =>
    if hw : w ∈ D then Classical.choose (hfiber w.1 hw.1 w.2 hw.2) else 0
  let Tfull : (ComplexSpace k × ComplexSpace s) × ComplexSpace s → ComplexSpace s :=
    fun p j => p.1.2 j * Complex.exp (-((β j : ℂ) * h (p.1.1, p.2)))
  let F : (ComplexSpace k × ComplexSpace s) × ComplexSpace s → ComplexSpace s :=
    (fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s => p.2) - Tfull
  have hΨspec (w : ComplexSpace k × ComplexSpace s) (hw : w ∈ D) :
      Ψ w ∈ S ∧ ‖Ψ w‖ < R / 4 ∧ diagExpChange β h w.1 (Ψ w) = w.2 ∧
        (∀ X' ∈ S, diagExpChange β h w.1 X' = w.2 → X' = Ψ w) ∧
        LipschitzOnWith (1 / 2 : NNReal)
          (fun X' : ComplexSpace s => fun j => w.2 j *
            Complex.exp (-((β j : ℂ) * h (w.1, X')))) S := by
    dsimp [Ψ]
    rw [dif_pos hw]
    exact Classical.choose_spec (hfiber w.1 hw.1 w.2 hw.2)
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · intro w hw
    have hwD : w ∈ D := by simpa [D, ρ] using hw
    have hwball : w ∈ ball oc δ ×ˢ ball (0 : ComplexSpace s) ρ := by
      simpa [D] using hwD
    rcases hΨspec w hwD with ⟨hxS, hxsmall, hxchange, huniq, hLipSpec⟩
    let x0 : ComplexSpace s := Ψ w
    let u : (ComplexSpace k × ComplexSpace s) × ComplexSpace s := (w, x0)
    have hxball : x0 ∈ ball (0 : ComplexSpace s) R := by
      apply Metric.mem_ball.mpr
      have hnorm : ‖x0‖ < R := by
        dsimp [x0]
        linarith [hxsmall, hR]
      simpa [dist_zero_right] using hnorm
    have hroom : (w.1, x0) ∈ ball oc δ ×ˢ ball (0 : ComplexSpace s) R :=
      ⟨hwball.1, hxball⟩
    have hparamO : AnalyticAt ℂ (fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s => p.1.1) u := by
      exact AnalyticAt.comp (g := fun z : ComplexSpace k × ComplexSpace s => z.1)
        (f := fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s => p.1)
        (x := u) (analyticAt_fst (p := w)) (analyticAt_fst (p := u))
    have hparamX : AnalyticAt ℂ
        (fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s => p.2) u :=
      analyticAt_snd (p := u)
    have hinput : AnalyticAt ℂ
        (fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s => (p.1.1, p.2)) u :=
      hparamO.prod hparamX
    have hH : AnalyticAt ℂ
        (fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s => h (p.1.1, p.2)) u := by
      exact AnalyticAt.comp (g := h)
        (f := fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s => (p.1.1, p.2))
        (x := u) (han (w.1, x0) hroom) hinput
    have hTanalytic : AnalyticAt ℂ Tfull u := by
      apply AnalyticAt.pi
      intro j
      have hYvec : AnalyticAt ℂ
          (fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s => p.1.2) u := by
        exact AnalyticAt.comp (g := fun z : ComplexSpace k × ComplexSpace s => z.2)
          (f := fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s => p.1)
          (x := u) (analyticAt_snd (p := w)) (analyticAt_fst (p := u))
      have hYcoord : AnalyticAt ℂ
          (fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s => p.1.2 j) u := by
        exact AnalyticAt.comp (g := fun y : ComplexSpace s => y j)
          (f := fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s => p.1.2)
          (x := u) ((ContinuousLinearMap.proj (R := ℂ) j).analyticAt w.2) hYvec
      have hβh : AnalyticAt ℂ
          (fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s =>
            (β j : ℂ) * h (p.1.1, p.2)) u := by
        exact (analyticAt_const (v := (β j : ℂ)) (x := u)).mul hH
      have harg : AnalyticAt ℂ
          (fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s =>
            -((β j : ℂ) * h (p.1.1, p.2))) u := hβh.neg
      have hexp : AnalyticAt ℂ
          (fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s =>
            Complex.exp (-((β j : ℂ) * h (p.1.1, p.2)))) u := harg.cexp'
      change AnalyticAt ℂ
        (fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s =>
          p.1.2 j * Complex.exp (-((β j : ℂ) * h (p.1.1, p.2)))) u
      exact hYcoord.mul hexp
    have hFanalytic : AnalyticAt ℂ F u := by
      have hsnd : AnalyticAt ℂ
          (fun p : (ComplexSpace k × ComplexSpace s) × ComplexSpace s => p.2) u :=
        analyticAt_snd (p := u)
      exact hsnd.sub hTanalytic
    have hFzero : F u = 0 := by
      change x0 - Tfull (w, x0) = 0
      have hfix : Tfull (w, x0) = x0 := by
        exact (diagExpChange_eq_iff_fixedPoint β h w.1 x0 w.2).mp hxchange
      rw [hfix]
      simp
    let Tf : ComplexSpace s → ComplexSpace s := fun z => Tfull (w, z)
    have hpair : AnalyticAt ℂ (fun z : ComplexSpace s => (w, z)) x0 :=
      (analyticAt_const (v := w) (x := x0)).prod analyticAt_id
    have hTfanalytic : AnalyticAt ℂ Tf x0 := by
      exact AnalyticAt.comp hTanalytic hpair
    have hxhalf : x0 ∈ ball (0 : ComplexSpace s) (R / 2) := by
      apply Metric.mem_ball.mpr
      have hxnorm : ‖x0‖ < R / 2 := by
        dsimp [x0]
        linarith [hxsmall, hR]
      simpa [dist_zero_right] using hxnorm
    have hballNhds : ball (0 : ComplexSpace s) (R / 2) ∈ 𝓝 x0 :=
      isOpen_ball.mem_nhds hxhalf
    have hballSub : ball (0 : ComplexSpace s) (R / 2) ⊆ S := by
      intro z hz
      change z ∈ closedBall (0 : ComplexSpace s) (R / 2)
      apply Metric.mem_closedBall.mpr
      simpa [dist_zero_right] using (Metric.mem_ball.mp hz).le
    have hSnhds : S ∈ 𝓝 x0 := Filter.mem_of_superset hballNhds hballSub
    have hTfLip : LipschitzOnWith (1 / 2 : NNReal) Tf S := by
      simpa [Tf, Tfull] using hLipSpec
    have hderBound : ‖fderiv ℂ Tf x0‖ ≤ (1 / 2 : ℝ) := by
      have hder := norm_fderiv_le_of_lipschitzOn ℂ hSnhds hTfLip
      simpa using hder
    have hpairDeriv : HasFDerivAt (fun z : ComplexSpace s => (w, z))
        (ContinuousLinearMap.inr ℂ (ComplexSpace k × ComplexSpace s) (ComplexSpace s)) x0 := by
      convert (hasFDerivAt_const w x0).prodMk (hasFDerivAt_id x0) using 1
      ext z <;> simp
      all_goals rfl
    have hFfullDeriv : HasFDerivAt F (fderiv ℂ F u) u :=
      hFanalytic.differentiableAt.hasFDerivAt
    have hFcompose : HasFDerivAt (fun z : ComplexSpace s => F (w, z))
        ((fderiv ℂ F u).comp
          (ContinuousLinearMap.inr ℂ (ComplexSpace k × ComplexSpace s) (ComplexSpace s))) x0 :=
      hFfullDeriv.comp x0 hpairDeriv
    have hFfiber : HasFDerivAt (fun z : ComplexSpace s => F (w, z))
        (ContinuousLinearMap.id ℂ (ComplexSpace s) - fderiv ℂ Tf x0) x0 := by
      change HasFDerivAt (fun z : ComplexSpace s => z - Tf z) _ x0
      exact (hasFDerivAt_id x0).sub hTfanalytic.differentiableAt.hasFDerivAt
    have hJ : (fderiv ℂ F u).comp
        (ContinuousLinearMap.inr ℂ (ComplexSpace k × ComplexSpace s) (ComplexSpace s)) =
        ContinuousLinearMap.id ℂ (ComplexSpace s) - fderiv ℂ Tf x0 :=
      hFcompose.unique hFfiber
    let J : ComplexSpace s →L[ℂ] ComplexSpace s :=
      ContinuousLinearMap.id ℂ (ComplexSpace s) - fderiv ℂ Tf x0
    have hJnear : ‖(1 : ComplexSpace s →L[ℂ] ComplexSpace s) - J‖ < 1 := by
      have hJid : (1 : ComplexSpace s →L[ℂ] ComplexSpace s) - J = fderiv ℂ Tf x0 := by
        change ContinuousLinearMap.id ℂ (ComplexSpace s) -
          (ContinuousLinearMap.id ℂ (ComplexSpace s) - fderiv ℂ Tf x0) = fderiv ℂ Tf x0
        abel
      calc
        ‖(1 : ComplexSpace s →L[ℂ] ComplexSpace s) - J‖ = ‖fderiv ℂ Tf x0‖ := by
          rw [hJid]
        _ ≤ 1 / 2 := hderBound
        _ < 1 := by norm_num
    have hJinv : J.IsInvertible := by
      let v := Units.oneSub ((1 : ComplexSpace s →L[ℂ] ComplexSpace s) - J) hJnear
      have hv : (v : ComplexSpace s →L[ℂ] ComplexSpace s) = J := by
        simp [v, J, Units.val_oneSub]
      let e : ComplexSpace s ≃L[ℂ] ComplexSpace s :=
        ContinuousLinearEquiv.unitsEquiv ℂ (ComplexSpace s) v
      refine ⟨e, ?_⟩
      ext z
      simp [e, hv]
    have hinv : ((fderiv ℂ F u).comp
        (ContinuousLinearMap.inr ℂ (ComplexSpace k × ComplexSpace s) (ComplexSpace s))).IsInvertible := by
      rw [hJ]
      exact hJinv
    obtain ⟨g, hganalytic, hgbase, hgeq⟩ :=
      analyticAt_implicit_section hFanalytic hinv hFzero
    have hDopen : IsOpen D := by
      dsimp [D]
      exact IsOpen.prod isOpen_ball isOpen_ball
    have hDmem : D ∈ 𝓝 w := hDopen.mem_nhds hwD
    have hxBallMem : ball (0 : ComplexSpace s) (R / 2) ∈ 𝓝 x0 :=
      isOpen_ball.mem_nhds hxhalf
    have hgeventS : ∀ᶠ z in 𝓝 w, g z ∈ S := by
      have hxBallMem' : ball (0 : ComplexSpace s) (R / 2) ∈ 𝓝 (g w) := by
        rw [hgbase]
        exact hxBallMem
      have hpre := hganalytic.continuousAt.preimage_mem_nhds hxBallMem'
      filter_upwards [hpre] with z hz
      change g z ∈ closedBall (0 : ComplexSpace s) (R / 2)
      exact Metric.ball_subset_closedBall hz
    have hlocalEq : Ψ =ᶠ[𝓝 w] g := by
      filter_upwards [hDmem, hgeventS, hgeq] with z hzD hzS hroot
      rcases hΨspec z hzD with ⟨-, -, -, huniq, -⟩
      have hfixg : Tfull (z, g z) = g z := by
        have hsub := sub_eq_zero.mp hroot
        exact hsub.symm
      have hchangeg : diagExpChange β h z.1 (g z) = z.2 :=
        (diagExpChange_eq_iff_fixedPoint β h z.1 (g z) z.2).2 (by
          simpa [Tfull] using hfixg)
      exact (huniq (g z) hzS hchangeg).symm
    exact hganalytic.congr hlocalEq.symm
  · intro w hw
    rcases hΨspec w (by simpa [D, ρ] using hw) with ⟨hmem, hsmall, hchange, -, -⟩
    refine ⟨?_, hchange⟩
    have hrad : R / 4 ≤ R / 2 := by linarith
    exact hsmall.le.trans hrad
  · intro o ho X hX hsmall
    have hY : diagExpChange β h o X ∈ ball (0 : ComplexSpace s) ρ := by
      apply Metric.mem_ball.mpr
      simpa [dist_zero_right] using hsmall
    have hw : (o, diagExpChange β h o X) ∈ D := by
      exact ⟨ho, hY⟩
    rcases hΨspec (o, diagExpChange β h o X) hw with ⟨-, -, -, huniq, -⟩
    exact (huniq X hX rfl).symm

end Hilbert16.TerminalAnnuli
