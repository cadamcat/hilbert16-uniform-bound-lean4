import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Basic
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Additive action step: `exists_additive_remainder`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

/-
Proof sketch:
The profile change `X ↦ Y = shiftProf rt shift (ω, X)` is tangent to the identity:
`‖Y - X‖ ≤ K ‖X‖²` with `K` from `Ks`, `Q` (`|h^{r_j} - 1| ≤ c ‖h - 1‖`). On a small polydisc
`‖ω - ω₀‖ < ρ₄`, `‖Y‖ < 2ρ₃` it has an analytic inverse `X(ω, Y)` with `‖X(ω, Y)‖ ≤ 2 ‖Y‖`,
`X(ω, shiftProf(ω, X)) = X` (contraction `X ↦ Y - (shiftProf(ω, X) - X)`, analytic dependence by
the holomorphic implicit function theorem), real for real `(ω, Y)`. Define, on the open set where
everything is defined,
`ĝ(ω, (Y, ρ), v) = L.rem(ω, profChange rt L.pot L.bbar (ω, X(ω, Y)), v) ·
  (λ H₀ h^λ + R)(ω, X(ω, Y)) / (λ L.bbar (ω, X(ω, Y)))`
(it ignores the slot `ρ`). It is bounded (L.rem by `M₁`, `‖L.bbar‖ ≥ m/4`, `‖pot‖ ≤ Kh`,
`‖h‖ ≤ 3/2`, `‖rest‖ ≤ Kh ρ₁`), analytic, real on reals, and vanishes at `Y = 0` because
`L.rem_zero`. The identity: at `w` with small `X` and state, `X(ω, Y(w)) = X(w)`, and
`L.rem_eq` gives `L.rem(ω, profChange, lin) · b = bbar · D_r lin`; multiply by
`(λ H₀ h^λ + R)/(λ bbar) · λ`. The sizes: `‖shiftProf‖ ≤ (3/2)^{max |r|} ‖X‖`, and
`‖ratioC‖ ≤ Kh ‖X‖ / (mb · (1/2)^{|λ|})`. Choose `C₂ ≥ C₁` and `ρ₃ ≤ ρ₂ / (4 C₁)` so that the
remainder argument of the identity lies in the domain and `L.rem_eq`'s hypotheses hold.
-/
namespace AdditiveProfile

open Filter
open scoped Topology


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
  · exact convex_halfSpace_le (.mk Complex.add_re Complex.smul_re) B

theorem analytic_inverse_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) (c : E) (hf : AnalyticAt ℂ f c)
    (i : E ≃L[ℂ] F) (hi : fderiv ℂ f c = i.toContinuousLinearMap) :
    ∃ g : F → E, AnalyticAt ℂ g (f c) ∧ g (f c) = c ∧
      (∀ᶠ x in 𝓝 c, g (f x) = x) ∧ (∀ᶠ y in 𝓝 (f c), f (g y) = y) := by
  have hd : HasStrictFDerivAt f i.toContinuousLinearMap c := by
    rw [← hi]
    exact hf.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph f
  have hc : c ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp⟩ := hf
  have hcoeff : p 1 = (continuousMultilinearCurryFin1 ℂ E F).symm i.toContinuousLinearMap := by
    apply (continuousMultilinearCurryFin1 ℂ E F).injective
    rw [(continuousMultilinearCurryFin1 ℂ E F).apply_symm_apply]
    exact hp.fderiv_eq.symm.trans hi
  have hg : AnalyticAt ℂ R.symm (f c) :=
    (R.hasFPowerSeriesAt_symm hc hp hcoeff).analyticAt
  refine ⟨R.symm, hg, ?_, ?_, ?_⟩
  · exact R.left_inv hc
  · exact R.eventually_left_inverse hc
  · exact R.eventually_right_inverse' hc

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
  let D := fderiv ℂ f u
  obtain ⟨e, he⟩ := hinv
  have hde (x : F) : D (0, x) = e x := by
    have hh := congrArg (fun t : F →L[ℂ] G => t x) he
    exact hh.symm
  have hsplit (p : E × F) : D p = D (p.1, 0) + e p.2 := by
    calc
      D p = D ((p.1, 0) + (0, p.2)) := by congr 1 <;> simp
      _ = D (p.1, 0) + D (0, p.2) := D.map_add _ _
      _ = D (p.1, 0) + e p.2 := by rw [hde]
  let L : E × F →L[ℂ] E × G := (ContinuousLinearMap.fst ℂ E F).prod D
  let Dl : E →L[ℂ] G := D.comp (ContinuousLinearMap.inl ℂ E F)
  let Li : E × G →L[ℂ] E × F := (ContinuousLinearMap.fst ℂ E G).prod
    (e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℂ E G - Dl.comp (ContinuousLinearMap.fst ℂ E G)))
  have hleft : Function.LeftInverse Li L := by
    intro p
    apply Prod.ext
    · rfl
    · change e.symm (D p - D (p.1, 0)) = p.2
      rw [hsplit p]
      simp
  have hright : Function.RightInverse Li L := by
    intro p
    apply Prod.ext
    · rfl
    · change D (p.1, e.symm (p.2 - D (p.1, 0))) = p.2
      rw [hsplit]
      simp
  let i : (E × F) ≃L[ℂ] (E × G) := ContinuousLinearEquiv.equivOfInverse L Li hleft hright
  let P : E × F → E × G := fun z => (z.1, f z)
  have hPan : AnalyticAt ℂ P u := analyticAt_fst.prod hf
  have hPder : HasFDerivAt P L u := (hasFDerivAt_fst (p := u)).prodMk hf.differentiableAt.hasFDerivAt
  have hi : fderiv ℂ P u = i.toContinuousLinearMap := hPder.fderiv
  obtain ⟨R, hRan, hRu, _, hReq⟩ := analytic_inverse_at P u hPan i hi
  have hPu : P u = (u.1, 0) := by simp [P, hzero]
  rw [hPu] at hRan hRu hReq
  let g : E → F := fun a => (R (a, 0)).2
  have hinput : AnalyticAt ℂ (fun a : E => (a, (0 : G))) u.1 :=
    analyticAt_id.prod analyticAt_const
  have hRinput : AnalyticAt ℂ (fun a : E => R (a, 0)) u.1 :=
    AnalyticAt.comp (g := R) (f := fun a : E => (a, (0 : G))) (x := u.1) hRan hinput
  have hg : AnalyticAt ℂ g u.1 :=
    AnalyticAt.comp (g := fun z : E × F => z.2) (f := fun a => R (a, 0)) (x := u.1)
      analyticAt_snd hRinput
  refine ⟨g, hg, congrArg Prod.snd hRu, ?_⟩
  have hnear : ∀ᶠ a in 𝓝 u.1, P (R (a, 0)) = (a, 0) :=
    hinput.continuousAt.tendsto.eventually hReq
  filter_upwards [hnear] with a ha
  have hfst : (R (a, 0)).1 = a := congrArg Prod.fst ha
  have hsnd : f (R (a, 0)) = 0 := congrArg Prod.snd ha
  have heq : R (a, 0) = (a, g a) := Prod.ext hfst rfl
  simpa only [heq] using hsnd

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
    (hreal : ∀ w ∈ ball oc δ ×ˢ ball (0 : ComplexSpace s) R,
      (∀ i, (w.1 i).im = 0) → (∀ j, (w.2 j).im = 0) → (h w).im = 0)
    (hlip : ∀ o ∈ ball oc δ, ∀ X ∈ closedBall (0 : ComplexSpace s) (R / 2),
      ∀ X' ∈ closedBall (0 : ComplexSpace s) (R / 2), ‖h (o, X) - h (o, X')‖ ≤ L * ‖X - X'‖) :
    ∃ Ψ : ComplexSpace k × ComplexSpace s → ComplexSpace s,
      AnalyticOnNhd ℂ Ψ (ball oc δ ×ˢ ball (0 : ComplexSpace s) (diagExpRadius R M L βmax)) ∧
      (∀ w ∈ ball oc δ ×ˢ ball (0 : ComplexSpace s) (diagExpRadius R M L βmax),
        ‖Ψ w‖ ≤ R / 2 ∧ diagExpChange β h w.1 (Ψ w) = w.2) ∧
      (∀ o ∈ ball oc δ, ∀ X ∈ closedBall (0 : ComplexSpace s) (R / 2),
        ‖diagExpChange β h o X‖ < diagExpRadius R M L βmax →
          Ψ (o, diagExpChange β h o X) = X) ∧
      (∀ w ∈ ball oc δ ×ˢ ball (0 : ComplexSpace s) (diagExpRadius R M L βmax),
        (∀ i, (w.1 i).im = 0) → (∀ j, (w.2 j).im = 0) →
          ∀ j, (Ψ w j).im = 0) := by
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
            Complex.exp (-((β j : ℂ) * h (o, X')))) S ∧
        ((∀ i, (o i).im = 0) → (∀ j, (Y j).im = 0) → ∀ j, (X j).im = 0) := by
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
    obtain ⟨X, hXS, hfix, htend, -⟩ := hcontract.exists_fixedPoint'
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
    have hXreal : (∀ i, (o i).im = 0) → (∀ j, (Y j).im = 0) →
        ∀ j, (X j).im = 0 := by
      intro hoReal hYReal
      have hTreal : ∀ z ∈ S, (∀ j, (z j).im = 0) → ∀ j, (T z j).im = 0 := by
        intro z hz hzReal j
        have hhr := hreal (o, z) (hXroom z hz) hoReal hzReal
        simp [T, Complex.mul_im, Complex.exp_im, hhr, hYReal j]
      have hiter : ∀ n : ℕ, ∀ j, ((T^[n]) 0 j).im = 0 := by
        intro n
        induction n with
        | zero => intro j; simp
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hTreal _ (hTmaps.iterate n hzeroS) ih
      have hclosed : IsClosed {z : ComplexSpace s | ∀ j, (z j).im = 0} := by
        have hc : IsClosed (⋂ j : Fin s, {z : ComplexSpace s | (z j).im = 0}) :=
          isClosed_iInter fun j => isClosed_eq
            (Complex.continuous_im.comp (continuous_apply j)) continuous_const
        simpa only [Set.iInter_setOf] using hc
      exact hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hiter)
    refine ⟨X, hXS, hXsmall, hchange, ?_, hTlip, hXreal⟩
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
            Complex.exp (-((β j : ℂ) * h (w.1, X')))) S ∧
        ((∀ i, (w.1 i).im = 0) → (∀ j, (w.2 j).im = 0) → ∀ j, (Ψ w j).im = 0) := by
    dsimp [Ψ]
    rw [dif_pos hw]
    exact Classical.choose_spec (hfiber w.1 hw.1 w.2 hw.2)
  refine ⟨Ψ, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hwD : w ∈ D := by simpa [D, ρ] using hw
    have hwball : w ∈ ball oc δ ×ˢ ball (0 : ComplexSpace s) ρ := by
      simpa [D] using hwD
    rcases hΨspec w hwD with ⟨hxS, hxsmall, hxchange, huniq, hLipSpec, -⟩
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
      rcases hΨspec z hzD with ⟨-, -, -, huniq, -, -⟩
      have hfixg : Tfull (z, g z) = g z := by
        have hsub := sub_eq_zero.mp hroot
        exact hsub.symm
      have hchangeg : diagExpChange β h z.1 (g z) = z.2 :=
        (diagExpChange_eq_iff_fixedPoint β h z.1 (g z) z.2).2 (by
          simpa [Tfull] using hfixg)
      exact (huniq (g z) hzS hchangeg).symm
    exact hganalytic.congr hlocalEq.symm
  · intro w hw
    rcases hΨspec w (by simpa [D, ρ] using hw) with ⟨hmem, hsmall, hchange, -, -, -⟩
    refine ⟨?_, hchange⟩
    have hrad : R / 4 ≤ R / 2 := by linarith
    exact hsmall.le.trans hrad
  · intro o ho X hX hsmall
    have hY : diagExpChange β h o X ∈ ball (0 : ComplexSpace s) ρ := by
      apply Metric.mem_ball.mpr
      simpa [dist_zero_right] using hsmall
    have hw : (o, diagExpChange β h o X) ∈ D := by
      exact ⟨ho, hY⟩
    rcases hΨspec (o, diagExpChange β h o X) hw with ⟨-, -, -, huniq, -, -⟩
    exact (huniq X hX rfl).symm


  · intro w hw hoReal hYReal
    exact (hΨspec w (by simpa [D, ρ] using hw)).2.2.2.2.2 hoReal hYReal

theorem lipschitz_of_bounded_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {c : E} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hM : ∀ x ∈ ball c R, ‖f x‖ ≤ M)
    {x y : E} (hx : x ∈ closedBall c (R / 2)) (hy : y ∈ closedBall c (R / 2)) :
    ‖f x - f y‖ ≤ (4 * M / R) * ‖x - y‖ := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM c (mem_ball_self hR))
  by_cases hxy : x = y
  · subst hxy; simp
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hx' : ‖x - c‖ ≤ R / 2 := by rw [← dist_eq_norm]; exact hx
  have hy' : ‖y - c‖ ≤ R / 2 := by rw [← dist_eq_norm]; exact hy
  set ρ : ℝ := (R / 2) / ‖x - y‖ with hρ
  have hρpos : 0 < ρ := div_pos (by linarith) hd
  set ψ : ℂ → ℂ := fun lam => f (y + lam • (x - y)) with hψ
  have hline : ∀ lam ∈ ball (0 : ℂ) ρ, y + lam • (x - y) ∈ ball c R := by
    intro lam hlam
    rw [mem_ball, dist_zero_right] at hlam
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖lam • (x - y)‖ < R / 2 := by
      rw [norm_smul]
      have := mul_lt_mul_of_pos_right hlam hd
      rwa [hρ, div_mul_cancel₀ _ hd.ne'] at this
    calc ‖y + lam • (x - y) - c‖ = ‖(y - c) + lam • (x - y)‖ := by congr 1; abel
      _ ≤ ‖y - c‖ + ‖lam • (x - y)‖ := norm_add_le _ _
      _ < R := by linarith
  by_cases hρ1 : 1 < ρ
  · have hdiff : DifferentiableOn ℂ ψ (ball (0 : ℂ) ρ) := by
      intro lam hlam
      have hd1 : DifferentiableAt ℂ (fun lam : ℂ => y + lam • (x - y)) lam :=
        (differentiableAt_const _).add (differentiableAt_id.smul_const _)
      exact ((hf.differentiableAt (isOpen_ball.mem_nhds (hline lam hlam))).comp lam
        hd1).differentiableWithinAt
    have hmaps : MapsTo ψ (ball (0 : ℂ) ρ) (closedBall (ψ 0) (2 * M)) := by
      intro lam hlam
      rw [mem_closedBall, dist_eq_norm]
      have h0 : y + (0 : ℂ) • (x - y) ∈ ball c R := hline 0 (mem_ball_self hρpos)
      calc ‖ψ lam - ψ 0‖ ≤ ‖ψ lam‖ + ‖ψ 0‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM _ (hline lam hlam)) (hM _ h0)
        _ = 2 * M := by ring
    have h1mem : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball, dist_zero_right, norm_one]; exact hρ1
    have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1mem
    rw [dist_zero_right, norm_one, mul_one] at hS
    have e1 : ψ 1 = f x := by simp [hψ]
    have e0 : ψ 0 = f y := by simp [hψ]
    rw [e1, e0, dist_eq_norm] at hS
    calc ‖f x - f y‖ ≤ 2 * M / ρ := hS
      _ = (4 * M / R) * ‖x - y‖ := by rw [hρ]; field_simp; ring
  · rw [not_lt] at hρ1
    have hbig : R / 2 ≤ ‖x - y‖ := by
      rw [hρ, div_le_one hd] at hρ1; exact hρ1
    have hxb : x ∈ ball c R := by
      rw [mem_ball, dist_eq_norm]; linarith
    have hyb : y ∈ ball c R := by
      rw [mem_ball, dist_eq_norm]; linarith
    calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM x hxb) (hM y hyb)
      _ = (4 * M / R) * (R / 2) := by field_simp; ring
      _ ≤ (4 * M / R) * ‖x - y‖ := mul_le_mul_of_nonneg_left hbig (by positivity)


@[simp] theorem last_pack {k r : ℕ} (o : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    mkArgC o X z (Fin.last _) = z := by
  simp [mkArgC, Fin.append_right_eq_snoc]

theorem near_one_slit {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) : z ∈ Complex.slitPlane := by
  have h := Complex.mem_slitPlane_of_norm_lt_one
    (show ‖z - 1‖ < 1 by linarith)
  have he : 1 + (z - 1) = z := by ring
  rwa [he] at h

theorem near_one_log {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) : ‖Complex.log z‖ ≤ 1 := by
  let S : Set ℂ := closedBall 1 (1 / 2)
  have hnear : ∀ w ∈ S, ‖w - 1‖ ≤ 1 / 2 := by
    intro w hw
    simpa only [S, mem_closedBall, dist_eq_norm] using hw
  have hd : ∀ w ∈ S, DifferentiableAt ℂ Complex.log w := by
    intro w hw
    exact (Complex.hasDerivAt_log (near_one_slit (hnear w hw))).differentiableAt
  have hbd : ∀ w ∈ S, ‖deriv Complex.log w‖ ≤ 2 := by
    intro w hw
    rw [(Complex.hasDerivAt_log (near_one_slit (hnear w hw))).deriv, norm_inv]
    have hl : (1 / 2 : ℝ) ≤ ‖w‖ := by
      have hh := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one, norm_sub_rev] at hh
      linarith [hnear w hw]
    have hi := one_div_le_one_div_of_le (by norm_num : 0 < (1 / 2 : ℝ)) hl
    simpa only [one_div, inv_div, inv_inv, one_mul] using hi
  have h1 : (1 : ℂ) ∈ S := mem_closedBall_self (by norm_num)
  have hzS : z ∈ S := by simpa only [S, mem_closedBall, dist_eq_norm] using hz
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le hd hbd (convex_closedBall 1 (1 / 2)) h1 hzS
  simp only [Complex.log_one, sub_zero] at hh
  linarith

theorem norm_cpow_le_exp {z a : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    ‖z ^ a‖ ≤ Real.exp ‖a‖ := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (near_one_slit hz)),
    Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc
    (Complex.log z * a).re ≤ ‖Complex.log z * a‖ := Complex.re_le_norm _
    _ = ‖Complex.log z‖ * ‖a‖ := norm_mul _ _
    _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right (near_one_log hz) (norm_nonneg _)
    _ = ‖a‖ := one_mul _

theorem norm_inv_cpow_le_exp {z a : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    ‖(z ^ a)⁻¹‖ ≤ Real.exp ‖a‖ := by
  simpa only [← Complex.cpow_neg, norm_neg] using
    (norm_cpow_le_exp (a := -a) hz)

theorem real_vector {n : ℕ} {z : ComplexSpace n} (hz : ∀ i, (z i).im = 0) :
    complexify (fun i => (z i).re) = z := by
  funext i
  apply Complex.ext <;> simp [complexify, hz i]

theorem analyticAt_pack {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k r : ℕ} {p : E} {o : E → ComplexSpace k} {X : E → ComplexSpace r} {v : E → ℂ}
    (ho : AnalyticAt ℂ o p) (hX : AnalyticAt ℂ X p) (hv : AnalyticAt ℂ v p) :
    AnalyticAt ℂ (fun u => mkArgC (o u) (X u) (v u)) p := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (motive := fun i =>
    AnalyticAt ℂ (fun u => mkArgC (o u) (X u) (v u) i) p) ?_ ?_ i
  · intro j
    refine Fin.addCases (motive := fun j =>
      AnalyticAt ℂ (fun u => mkArgC (o u) (X u) (v u) (Fin.castAdd 1 j)) p) ?_ ?_ j
    · intro j
      simpa only [mkArgC, Fin.append_left, Fin.append_right, Function.comp_def, ContinuousLinearMap.proj_apply] using
        (((ContinuousLinearMap.proj (R := ℂ) j).analyticAt _).comp ho)
    · intro j
      simpa only [mkArgC, Fin.append_left, Fin.append_right, Function.comp_def, ContinuousLinearMap.proj_apply] using
        (((ContinuousLinearMap.proj (R := ℂ) j).analyticAt _).comp hX)
  · intro j
    simpa only [mkArgC, Fin.append_left, Fin.append_right] using hv

theorem analyticAt_ord {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    AnalyticAt ℂ (argOrdC (k := k) (r := r)) w := by
  apply AnalyticAt.pi
  intro i
  exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt w

theorem analyticAt_prof {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    AnalyticAt ℂ (argProfC (k := k) (r := r)) w := by
  apply AnalyticAt.pi
  intro i
  exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt w

theorem transport_identity {k r : ℕ} {g : ComplexSpace (k + r + 1) → ℂ}
    {rt : Fin r → ℚ} {ω₀ : ComplexSpace k} {ζ₀ : ℂ} {ρ₁ ρ₂ M₁ C₁ : ℝ}
    (L : ZeroLinearization g rt ω₀ ζ₀ ρ₁ ρ₂ M₁ C₁) {lam : ℚ} (hlam : lam ≠ 0)
    (pot rest shift : ComplexSpace (k + r + 1) → ℂ)
    {w : ComplexSpace (k + r + 1)} (hw : w ∈ baseBoxC ω₀ ρ₁)
    (hz : ‖w (Fin.last _) - L.root w‖ < ρ₂ / C₁)
    (hX : ‖argProfC w‖ < ρ₂ / C₁) :
    (L.rem.value (mkArgC (argOrdC w) (profChange rt L.pot L.bbar w) (L.lin w)) *
        (pot (zeroProfC w) * shift w ^ (lam : ℂ) + rest w / (lam : ℂ)) / L.bbar w) *
        ((lam : ℂ) * stateDeriv g (setStateC w (L.root w))) =
      ((lam : ℂ) * pot (zeroProfC w) * shift w ^ (lam : ℂ) + rest w) *
        rateEuler rt L.lin w := by
  have heq := L.rem_eq w hw hz hX
  have hb := L.bbar_ne w hw
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  calc
    _ = ((pot (zeroProfC w) * shift w ^ (lam : ℂ) + rest w / (lam : ℂ)) *
        (lam : ℂ) / L.bbar w) *
        (L.rem.value (mkArgC (argOrdC w) (profChange rt L.pot L.bbar w) (L.lin w)) *
          stateDeriv g (setStateC w (L.root w))) := by ring
    _ = _ := by rw [heq]; field_simp [hb, hl]

theorem pack_real {k r : ℕ} {o : ComplexSpace k} {X : ComplexSpace r} {v : ℂ}
    (ho : ∀ i, (o i).im = 0) (hX : ∀ j, (X j).im = 0) (hv : v.im = 0) :
    ∀ i, (mkArgC o X v i).im = 0 := by
  intro i
  refine Fin.addCases (motive := fun i => (mkArgC o X v i).im = 0) ?_ ?_ i
  · intro j
    refine Fin.addCases (motive := fun j =>
      (mkArgC o X v (Fin.castAdd 1 j)).im = 0) ?_ ?_ j
    · intro j; simpa only [mkArgC, Fin.append_left, Fin.append_right] using ho j
    · intro j; simpa only [mkArgC, Fin.append_left, Fin.append_right] using hX j
  · intro j; simpa only [mkArgC, Fin.append_left, Fin.append_right] using hv

theorem near_one_log_real {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) (hr : z.im = 0) :
    (Complex.log z).im = 0 := by
  have hre : 0 < z.re := by
    rcases Complex.mem_slitPlane_iff.mp (near_one_slit hz) with h | h
    · exact h
    · exact False.elim (h hr)
  have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hr]
  rw [he, ← Complex.ofReal_log hre.le]
  simp

/-- Uniform inversion of the profile change by a shift near one.
Source: 10-terminal.tex:287–292. -/
theorem shift_inverse {k r : ℕ} (rt : Fin r → ℚ) (A ρ Ks : ℝ)
    (hA : 0 ≤ A) (hrt : ∀ j, ‖(rt j : ℂ)‖ ≤ A) (hρ : 0 < ρ)
    (hKs : 0 < Ks) (hsmall : Ks * ρ ≤ 1 / 2)
    (o₀ : Space k) (shift : ComplexSpace (k + r + 1) → ℂ)
    (hread : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → shift w = shift w')
    (han : AnalyticOnNhd ℂ shift (baseBoxC (complexify o₀) ρ))
    (hnear : ∀ w ∈ baseBoxC (complexify o₀) ρ, ‖shift w - 1‖ ≤ Ks * ‖argProfC w‖)
    (hreal : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify o₀) ρ →
      (shift (complexify x)).im = 0) :
    ∃ Ψ : ComplexSpace k × ComplexSpace r → ComplexSpace r,
      AnalyticOnNhd ℂ Ψ
        (ball (complexify o₀) ρ ×ˢ ball 0 (diagExpRadius ρ 1 (4 / ρ) A)) ∧
      (∀ w ∈ ball (complexify o₀) ρ ×ˢ ball 0 (diagExpRadius ρ 1 (4 / ρ) A),
        ‖Ψ w‖ ≤ Real.exp A * ‖w.2‖ ∧
        shiftProf rt shift (mkArgC w.1 (Ψ w) 0) = w.2) ∧
      (∀ w ∈ baseBoxC (complexify o₀) ρ, ‖argProfC w‖ ≤ ρ / 2 →
        ‖shiftProf rt shift w‖ < diagExpRadius ρ 1 (4 / ρ) A →
          Ψ (argOrdC w, shiftProf rt shift w) = argProfC w) ∧
      (∀ w ∈ ball (complexify o₀) ρ ×ˢ ball 0 (diagExpRadius ρ 1 (4 / ρ) A),
        (∀ i, (w.1 i).im = 0) → (∀ j, (w.2 j).im = 0) → ∀ j, (Ψ w j).im = 0) := by
  let H : ComplexSpace k × ComplexSpace r → ℂ :=
    fun w => Complex.log (shift (mkArgC w.1 w.2 0))
  let U : Set (ComplexSpace k × ComplexSpace r) := ball (complexify o₀) ρ ×ˢ ball 0 ρ
  have hpack : ∀ w ∈ U, mkArgC w.1 w.2 0 ∈ baseBoxC (complexify o₀) ρ := by
    intro w hw
    exact ⟨by simpa [U, argOrdC_mkArgC, mem_ball, dist_eq_norm] using hw.1,
      by simpa [U, argProfC_mkArgC, mem_ball, dist_zero_right] using hw.2⟩
  have hhalf : ∀ w ∈ baseBoxC (complexify o₀) ρ, ‖shift w - 1‖ ≤ 1 / 2 := by
    intro w hw
    exact (hnear w hw).trans ((mul_le_mul_of_nonneg_left hw.2.le hKs.le).trans hsmall)
  have hHan : AnalyticOnNhd ℂ H U := by
    intro w hw
    have hp : AnalyticAt ℂ (fun w : ComplexSpace k × ComplexSpace r => mkArgC w.1 w.2 0) w :=
      analyticAt_pack analyticAt_fst analyticAt_snd analyticAt_const
    have hs : AnalyticAt ℂ (fun w : ComplexSpace k × ComplexSpace r =>
        shift (mkArgC w.1 w.2 0)) w :=
      AnalyticAt.comp (g := shift) (f := fun w : ComplexSpace k × ComplexSpace r => mkArgC w.1 w.2 0)
        (x := w) (han _ (hpack w hw)) hp
    exact hs.clog (near_one_slit (hhalf _ (hpack w hw)))
  have hHbd : ∀ w ∈ U, ‖H w‖ ≤ 1 := by
    intro w hw
    exact near_one_log (hhalf _ (hpack w hw))
  have hHreal : ∀ w ∈ U, (∀ i, (w.1 i).im = 0) → (∀ j, (w.2 j).im = 0) → (H w).im = 0 := by
    intro w hw ho hX
    have hp := pack_real ho hX (show (0 : ℂ).im = 0 by simp)
    have he := real_vector hp
    have hs : (shift (mkArgC w.1 w.2 0)).im = 0 := by
      have hh := hreal (fun i => (mkArgC w.1 w.2 0 i).re) (by rw [he]; exact hpack w hw)
      simpa only [he] using hh
    exact near_one_log_real (hhalf _ (hpack w hw)) hs
  have hHlip : ∀ o ∈ ball (complexify o₀) ρ, ∀ X ∈ closedBall (0 : ComplexSpace r) (ρ / 2),
      ∀ X' ∈ closedBall (0 : ComplexSpace r) (ρ / 2),
        ‖H (o, X) - H (o, X')‖ ≤ (4 / ρ) * ‖X - X'‖ := by
    intro o ho X hX X' hX'
    have ha : DifferentiableOn ℂ (fun X : ComplexSpace r => H (o, X)) (ball 0 ρ) := by
      intro z hz
      exact ((hHan (o, z) ⟨ho, hz⟩).comp
        (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
    have hb : ∀ X ∈ ball (0 : ComplexSpace r) ρ, ‖H (o, X)‖ ≤ 1 :=
      fun X hX => hHbd (o, X) ⟨ho, hX⟩
    simpa using lipschitz_of_bounded_ball hρ ha hb hX hX'
  have hβ : ∀ j, |(rt j : ℝ)| ≤ A := by
    intro j
    simpa using hrt j
  obtain ⟨Ψ, hΨan, hΨright, hΨleft, hΨreal⟩ :=
    diag_exp_inverse (fun j => (rt j : ℝ)) A hA hβ H (complexify o₀) ρ ρ 1 (4 / ρ)
      hρ hρ (by norm_num) (by positivity) hHan hHbd hHreal hHlip
  have hchange : ∀ o X, mkArgC o X 0 ∈ baseBoxC (complexify o₀) ρ →
      diagExpChange (fun j => (rt j : ℝ)) H o X = shiftProf rt shift (mkArgC o X 0) := by
    intro o X hw
    funext j
    dsimp [diagExpChange, shiftProf, H]
    rw [argProfC_mkArgC, Complex.cpow_def_of_ne_zero
      (Complex.slitPlane_ne_zero (near_one_slit (hhalf _ hw)))]
    congr 2
    push_cast
    ring
  refine ⟨Ψ, hΨan, ?_, ?_, hΨreal⟩
  · intro w hw
    have hs := hΨright w hw
    have hroom : mkArgC w.1 (Ψ w) 0 ∈ baseBoxC (complexify o₀) ρ := by
      refine ⟨?_, ?_⟩
      · simpa [argOrdC_mkArgC, mem_ball, dist_eq_norm] using hw.1
      · rw [argProfC_mkArgC]
        exact hs.1.trans_lt (by linarith)
    refine ⟨?_, (hchange _ _ hroom).symm.trans hs.2⟩
    have hfix := (diagExpChange_eq_iff_fixedPoint (fun j => (rt j : ℝ)) H w.1 (Ψ w) w.2).mp hs.2
    rw [← hfix]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).mpr
    intro j
    have hexp : ‖Complex.exp (-((rt j : ℝ) * H (w.1, Ψ w)))‖ ≤ Real.exp A := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc
        (-((rt j : ℝ) * H (w.1, Ψ w))).re ≤ ‖-((rt j : ℝ) * H (w.1, Ψ w))‖ := Complex.re_le_norm _
        _ = |(rt j : ℝ)| * ‖H (w.1, Ψ w)‖ := by simp
        _ ≤ A * 1 := mul_le_mul (hβ j) (hHbd (w.1, Ψ w) ⟨hw.1, by
          simpa only [mem_ball, dist_zero_right] using hs.1.trans_lt (by linarith : ρ / 2 < ρ)⟩) (norm_nonneg _) hA
        _ = A := mul_one _
    calc
      ‖w.2 j * Complex.exp (-((rt j : ℝ) * H (w.1, Ψ w)))‖ ≤ ‖w.2 j‖ * Real.exp A := by
        rw [norm_mul]; gcongr
      _ ≤ ‖w.2‖ * Real.exp A := mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (Real.exp_nonneg _)
      _ = Real.exp A * ‖w.2‖ := mul_comm _ _
  · intro w hw hX hY
    have hp : mkArgC (argOrdC w) (argProfC w) 0 ∈ baseBoxC (complexify o₀) ρ := by
      simpa only [baseBoxC, mem_setOf_eq, argOrdC_mkArgC, argProfC_mkArgC] using hw
    have hs : shift (mkArgC (argOrdC w) (argProfC w) 0) = shift w :=
      hread _ w (argOrdC_mkArgC _ _ _) (argProfC_mkArgC _ _ _)
    have hc : diagExpChange (fun j => (rt j : ℝ)) H (argOrdC w) (argProfC w) = shiftProf rt shift w := by
      rw [hchange _ _ hp]
      funext j
      simp only [shiftProf, argProfC_mkArgC, hs]
    have ho : argOrdC w ∈ ball (complexify o₀) ρ := by simpa [mem_ball, dist_eq_norm] using hw.1
    have hXb : argProfC w ∈ closedBall (0 : ComplexSpace r) (ρ / 2) := by
      simpa only [mem_closedBall, dist_zero_right] using hX
    simpa only [hc] using hΨleft _ ho _ hXb (by rwa [hc])

def finiteNorm (Q : Finset ℚ) : ℝ := 1 + ∑ q ∈ Q, ‖(q : ℂ)‖

theorem finiteNorm_one_le (Q : Finset ℚ) : 1 ≤ finiteNorm Q := by
  have h : 0 ≤ ∑ q ∈ Q, ‖(q : ℂ)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  dsimp [finiteNorm]
  linarith

theorem norm_le_finiteNorm {Q : Finset ℚ} {q : ℚ} (hq : q ∈ Q) :
    ‖(q : ℂ)‖ ≤ finiteNorm Q := by
  have h : ‖(q : ℂ)‖ ≤ ∑ q ∈ Q, ‖(q : ℂ)‖ :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) hq
  dsimp [finiteNorm]
  linarith

def finiteInvNorm (Q : Finset ℚ) : ℝ := 1 + ∑ q ∈ Q, ‖(q : ℂ)⁻¹‖

theorem finiteInvNorm_one_le (Q : Finset ℚ) : 1 ≤ finiteInvNorm Q := by
  have h : 0 ≤ ∑ q ∈ Q, ‖(q : ℂ)⁻¹‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  dsimp [finiteInvNorm]
  linarith

theorem inv_norm_le_finiteInvNorm {Q : Finset ℚ} {q : ℚ} (hq : q ∈ Q) :
    ‖(q : ℂ)⁻¹‖ ≤ finiteInvNorm Q := by
  have h : ‖(q : ℂ)⁻¹‖ ≤ ∑ q ∈ Q, ‖(q : ℂ)⁻¹‖ :=
    Finset.single_le_sum (f := fun q : ℚ => ‖(q : ℂ)⁻¹‖) (fun _ _ => norm_nonneg _) hq
  dsimp [finiteInvNorm]
  linarith

theorem shift_size {k r : ℕ} {rt : Fin r → ℚ} {shift : ComplexSpace (k + r + 1) → ℂ}
    {w : ComplexSpace (k + r + 1)} {A : ℝ}
    (hrt : ∀ j, ‖(rt j : ℂ)‖ ≤ A) (hh : ‖shift w - 1‖ ≤ 1 / 2) :
    ‖shiftProf rt shift w‖ ≤ Real.exp A * ‖argProfC w‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).mpr
  intro j
  change ‖argProfC w j * shift w ^ (rt j : ℂ)‖ ≤ _
  rw [norm_mul]
  calc
    ‖argProfC w j‖ * ‖shift w ^ (rt j : ℂ)‖ ≤ ‖argProfC w j‖ * Real.exp A := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_cpow_le_exp hh).trans (Real.exp_le_exp.mpr (hrt j))
    _ ≤ ‖argProfC w‖ * Real.exp A :=
      mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (Real.exp_nonneg _)
    _ = _ := mul_comm _ _

theorem ratio_size {k r : ℕ} {lam : ℚ} {pot rest shift : ComplexSpace (k + r + 1) → ℂ}
    {w : ComplexSpace (k + r + 1)} {A Kh mb : ℝ}
    (hmb : 0 < mb) (hlam : ‖(lam : ℂ)‖ ≤ A)
    (hrest : ‖rest w‖ ≤ Kh * ‖argProfC w‖)
    (hbase : mb ≤ ‖(lam : ℂ) * pot (zeroProfC w)‖)
    (hh : ‖shift w - 1‖ ≤ 1 / 2) (hKh : 0 < Kh) :
    ‖ratioC lam pot rest shift w‖ ≤ (Kh * Real.exp A / mb) * ‖argProfC w‖ := by
  have hi : ‖((lam : ℂ) * pot (zeroProfC w))⁻¹‖ ≤ 1 / mb := by
    simpa only [norm_inv, one_div] using one_div_le_one_div_of_le hmb hbase
  have hs : ‖(shift w ^ (lam : ℂ))⁻¹‖ ≤ Real.exp A :=
    (norm_inv_cpow_le_exp hh).trans (Real.exp_le_exp.mpr hlam)
  have he : ratioC lam pot rest shift w =
      rest w * (shift w ^ (lam : ℂ))⁻¹ * ((lam : ℂ) * pot (zeroProfC w))⁻¹ := by
    unfold ratioC
    rw [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, norm_mul, norm_mul]
  calc
    ‖rest w‖ * ‖(shift w ^ (lam : ℂ))⁻¹‖ * ‖((lam : ℂ) * pot (zeroProfC w))⁻¹‖ ≤
        (Kh * ‖argProfC w‖) * Real.exp A * (1 / mb) := by
      gcongr
    _ = _ := by ring

theorem real_value_of_coords {n : ℕ} {S : Set (ComplexSpace n)}
    {f : ComplexSpace n → ℂ}
    (hf : ∀ x : Space n, complexify x ∈ S → (f (complexify x)).im = 0)
    {w : ComplexSpace n} (hw : w ∈ S) (hr : ∀ i, (w i).im = 0) : (f w).im = 0 := by
  have he := real_vector hr
  have h := hf (fun i => (w i).re) (by rwa [he])
  rwa [he] at h

theorem profChange_real {k r : ℕ} (rt : Fin r → ℚ)
    (H B : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1))
    (hw : ∀ i, (w i).im = 0) (hH : (H w).im = 0) (hB : (B w).im = 0) :
    ∀ j, (profChange rt H B w j).im = 0 := by
  intro j
  simp [profChange, Complex.mul_im, Complex.div_im, Complex.exp_im,
    hH, hB, show (argProfC w j).im = 0 from hw _]

theorem cpow_real {z : ℂ} (a : ℚ) (hz : ‖z - 1‖ ≤ 1 / 2) (hr : z.im = 0) :
    (z ^ (a : ℂ)).im = 0 := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (near_one_slit hz))]
  simp [Complex.exp_im, Complex.mul_im, near_one_log_real hz hr]

end AdditiveProfile

open AdditiveProfile

/-- The additive remainder `ĝ(ω, (Y, γ/w), v)` of the additive action form,
from the remainder `g̃` of the linearized clock form, by inverting the profile
change `Y = X h^r`. Source: 10-terminal.tex:283–306. -/
theorem exists_additive_remainder (D : ℕ) (Q Λ : Finset ℚ)
    (ρ₁ ρ₂ M₁ C₁ Kb m Kh Ks mb : ℝ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hM₁ : 0 < M₁) (hC₁ : 1 ≤ C₁)
    (hKb : 0 < Kb) (hm : 0 < m) (hKh : 0 < Kh) (hKs : 0 < Ks) (hmb : 0 < mb)
    (hKsρ : Ks * ρ₁ ≤ 1 / 2) :
    ∃ ρ₄ ρ₃ M₂ C₂ : ℝ, 0 < ρ₄ ∧ ρ₄ ≤ ρ₁ ∧ 0 < ρ₃ ∧ 0 < M₂ ∧ 1 ≤ C₂ ∧
      ∀ (k r : ℕ), k + r + 1 ≤ D → ∀ (rt : Fin r → ℚ), (∀ j, rt j ≠ 0 ∧ rt j ∈ Q) →
      ∀ lam : ℚ, lam ∈ Λ → lam ≠ 0 →
      ∀ (g : ComplexSpace (k + r + 1) → ℂ) (ω₀ : Space k) (ζ₀ : ℂ)
        (L : ZeroLinearization g rt (complexify ω₀) ζ₀ ρ₁ ρ₂ M₁ C₁),
        (∀ w ∈ baseBoxC (complexify ω₀) ρ₁, m / 4 ≤ ‖L.bbar w‖ ∧ ‖L.bbar w‖ ≤ Kb) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρ₁, m / 2 ≤ ‖stateDeriv g (setStateC w (L.root w))‖ ∧
          ‖stateDeriv g (setStateC w (L.root w))‖ ≤ Kb) →
        ∀ (pot rest shift : ComplexSpace (k + r + 1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w') →
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → rest w = rest w') →
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → shift w = shift w') →
        AnalyticOnNhd ℂ pot (baseBoxC (complexify ω₀) ρ₁) →
        AnalyticOnNhd ℂ rest (baseBoxC (complexify ω₀) ρ₁) →
        AnalyticOnNhd ℂ shift (baseBoxC (complexify ω₀) ρ₁) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρ₁, ‖pot w‖ ≤ Kh) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρ₁, ‖rest w‖ ≤ Kh * ‖argProfC w‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρ₁, mb ≤ ‖(lam : ℂ) * pot (zeroProfC w)‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρ₁, ‖shift w - 1‖ ≤ Ks * ‖argProfC w‖) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρ₁ →
          (pot (complexify x)).im = 0 ∧ (rest (complexify x)).im = 0 ∧
            (shift (complexify x)).im = 0) →
        ∃ remA : BoundedAnalyticField (k + (r + 1) + 1), remA.bound = M₂ ∧
          polyC (r := r + 1) (complexify ω₀) 0 ρ₄ ∩
            {w | ‖argProfC w‖ < ρ₃ ∧ ‖w (Fin.last _)‖ < ρ₃} ⊆ remA.domain ∧
          (∀ w ∈ remA.domain, argProfC w = 0 → remA.value w = 0) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρ₄, ‖shiftProf rt shift w‖ ≤ C₂ * ‖argProfC w‖) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρ₄,
            ‖ratioC lam pot rest shift w‖ ≤ C₂ * ‖argProfC w‖) ∧
          ∀ w, w ∈ baseBoxC (complexify ω₀) ρ₄ → ‖w (Fin.last _) - L.root w‖ < ρ₃ / C₂ →
            ‖argProfC w‖ < ρ₃ / C₂ →
            remA.value (mkArgC (argOrdC w)
                (Fin.snoc (shiftProf rt shift w) (ratioC lam pot rest shift w)) (L.lin w)) *
                ((lam : ℂ) * stateDeriv g (setStateC w (L.root w))) =
              ((lam : ℂ) * pot (zeroProfC w) * shift w ^ ((lam : ℚ) : ℂ) + rest w) *
                rateEuler rt L.lin w := by
  classical
  let A := finiteNorm Q
  let T := finiteNorm Λ
  let J := finiteInvNorm Λ
  let E := Real.exp A
  let C := C₁ * E
  let δ := diagExpRadius ρ₁ 1 (4 / ρ₁) A
  let ρ₃ := min δ (min (ρ₁ / (4 * C)) (ρ₂ / (4 * C)))
  let B := Kh * Real.exp T + Kh * ρ₁ * J
  let M₂ := M₁ * B / (m / 4) + 1
  let C₂ := max C₁ (max E (Kh * Real.exp T / mb)) + 1
  have hA : 1 ≤ A := finiteNorm_one_le Q
  have hT : 1 ≤ T := finiteNorm_one_le Λ
  have hJ : 1 ≤ J := finiteInvNorm_one_le Λ
  have hAp : 0 < A := by linarith
  have hTp : 0 < T := by linarith
  have hJp : 0 < J := by linarith
  have hE : 1 ≤ E := by
    dsimp [E]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have hEp : 0 < E := Real.exp_pos _
  have hEC : E ≤ C := by
    dsimp [C]
    nlinarith
  have hC : 1 ≤ C := hE.trans hEC
  have hCp : 0 < C := by linarith
  have hδ : 0 < δ := by
    dsimp [δ, diagExpRadius]
    positivity
  have hρ₃ : 0 < ρ₃ := by dsimp [ρ₃]; positivity
  have hρ₃δ : ρ₃ ≤ δ := min_le_left _ _
  have hCρ₁ : C * ρ₃ ≤ ρ₁ / 4 := by
    have h : ρ₃ ≤ ρ₁ / (4 * C) := (min_le_right _ _).trans (min_le_left _ _)
    have hh := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp h
    nlinarith
  have hCρ₂ : C * ρ₃ ≤ ρ₂ / 4 := by
    have h : ρ₃ ≤ ρ₂ / (4 * C) := (min_le_right _ _).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp h
    nlinarith
  have hρ₃C : ρ₃ ≤ C * ρ₃ := by nlinarith
  have hρ₃₁ : ρ₃ < ρ₁ := by linarith
  have hρ₃₂ : ρ₃ < ρ₂ := by linarith
  have hEρ₁ : E * ρ₃ < ρ₁ := by
    have hh := mul_le_mul_of_nonneg_right hEC hρ₃.le
    linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hM₂ : 0 < M₂ := by dsimp [M₂]; positivity
  have hC₂₁ : C₁ ≤ C₂ := by dsimp [C₂]; linarith [le_max_left C₁ (max E (Kh * Real.exp T / mb))]
  have hC₂E : E ≤ C₂ := by
    dsimp [C₂]
    linarith [le_max_right C₁ (max E (Kh * Real.exp T / mb)), le_max_left E (Kh * Real.exp T / mb)]
  have hC₂R : Kh * Real.exp T / mb ≤ C₂ := by
    dsimp [C₂]
    linarith [le_max_right C₁ (max E (Kh * Real.exp T / mb)), le_max_right E (Kh * Real.exp T / mb)]
  have hC₂ : 1 ≤ C₂ := hC₁.trans hC₂₁
  have hC₂p : 0 < C₂ := by linarith
  refine ⟨ρ₁, ρ₃, M₂, C₂, hρ₁, le_rfl, hρ₃, hM₂, hC₂, ?_⟩
  intro k r hdim rt hrt lam hlam hlam0 g ω₀ ζ₀ L hbbar hb
    pot rest shift hpotread hrestread hshiftread hpotan hrestan hshiftan hpotbd hrestbd
    hpotbase hshiftbd hreal
  have hrtA : ∀ j, ‖(rt j : ℂ)‖ ≤ A := fun j => norm_le_finiteNorm (hrt j).2
  have hlamT : ‖(lam : ℂ)‖ ≤ T := norm_le_finiteNorm hlam
  have hlamJ : ‖(lam : ℂ)⁻¹‖ ≤ J := inv_norm_le_finiteInvNorm hlam
  have hhalf : ∀ w ∈ baseBoxC (complexify ω₀) ρ₁, ‖shift w - 1‖ ≤ 1 / 2 := by
    intro w hw
    exact (hshiftbd w hw).trans ((mul_le_mul_of_nonneg_left hw.2.le hKs.le).trans hKsρ)
  obtain ⟨Ψ, hΨan, hΨright, hΨleft, hΨreal⟩ :=
    shift_inverse rt A ρ₁ Ks (by linarith) hrtA hρ₁ hKs hKsρ ω₀ shift
      hshiftread hshiftan hshiftbd (fun x hx => (hreal x hx).2.2)
  let Y : ComplexSpace (k + (r + 1) + 1) → ComplexSpace r :=
    fun y j => argProfC y (Fin.castSucc j)
  let P : ComplexSpace (k + (r + 1) + 1) → ComplexSpace k × ComplexSpace r :=
    fun y => (argOrdC y, Y y)
  let U : Set (ComplexSpace (k + (r + 1) + 1)) :=
    {y | ‖argOrdC y - complexify ω₀‖ < ρ₁ ∧ ‖Y y‖ < ρ₃ ∧ ‖y (Fin.last _)‖ < ρ₃}
  have hYnorm : ∀ y, ‖Y y‖ ≤ ‖argProfC y‖ := by
    intro y
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    exact norm_le_pi_norm (argProfC y) (Fin.castSucc j)
  have hYan : ∀ y, AnalyticAt ℂ Y y := by
    intro y
    apply AnalyticAt.pi
    intro j
    exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt y
  have hPan : ∀ y, AnalyticAt ℂ P y := fun y => (analyticAt_ord y).prod (hYan y)
  have hPmem : ∀ y ∈ U, P y ∈ ball (complexify ω₀) ρ₁ ×ˢ ball 0 δ := by
    intro y hy
    exact ⟨by simpa only [P, mem_ball, dist_eq_norm] using hy.1,
      by simpa only [P, mem_ball, dist_zero_right] using hy.2.1.trans_le hρ₃δ⟩
  let W : ComplexSpace (k + (r + 1) + 1) → ComplexSpace (k + r + 1) :=
    fun y => mkArgC (argOrdC y) (Ψ (P y)) 0
  have hWsize : ∀ y ∈ U, ‖argProfC (W y)‖ ≤ E * ‖Y y‖ := by
    intro y hy
    simpa only [W, P, E, argProfC_mkArgC] using (hΨright (P y) (hPmem y hy)).1
  have hWmem : ∀ y ∈ U, W y ∈ baseBoxC (complexify ω₀) ρ₁ := by
    intro y hy
    refine ⟨by simpa only [W, argOrdC_mkArgC] using hy.1, ?_⟩
    calc
      ‖argProfC (W y)‖ ≤ E * ‖Y y‖ := hWsize y hy
      _ < E * ρ₃ := mul_lt_mul_of_pos_left hy.2.1 hEp
      _ < ρ₁ := hEρ₁
  have hWan : ∀ y ∈ U, AnalyticAt ℂ W y := by
    intro y hy
    exact analyticAt_pack (analyticAt_ord y)
      ((hΨan _ (hPmem y hy)).comp (hPan y)) analyticAt_const
  have hProfan : ∀ w ∈ baseBoxC (complexify ω₀) ρ₁,
      AnalyticAt ℂ (profChange rt L.pot L.bbar) w := by
    intro w hw
    apply AnalyticAt.pi
    intro j
    have hcoord : AnalyticAt ℂ (fun w : ComplexSpace (k + r + 1) => argProfC w j) w :=
      (ContinuousLinearMap.proj (R := ℂ) _).analyticAt w
    exact hcoord.mul (((analyticAt_const.mul (L.pot_analytic w hw)).div
      (L.bbar_analytic w hw) (L.bbar_ne w hw)).cexp')
  let Z : ComplexSpace (k + (r + 1) + 1) → ComplexSpace (k + r + 1) :=
    fun y => mkArgC (argOrdC y) (profChange rt L.pot L.bbar (W y)) (y (Fin.last _))
  have hZprof : ∀ y ∈ U,
      ‖profChange rt L.pot L.bbar (W y)‖ < ρ₁ ∧
      ‖profChange rt L.pot L.bbar (W y)‖ < ρ₂ := by
    intro y hy
    have hsize : ‖profChange rt L.pot L.bbar (W y)‖ < C * ρ₃ := by
      calc
        ‖profChange rt L.pot L.bbar (W y)‖ ≤ C₁ * ‖argProfC (W y)‖ := L.prof_size _ (hWmem y hy)
        _ ≤ C₁ * (E * ‖Y y‖) := mul_le_mul_of_nonneg_left (hWsize y hy) (by linarith)
        _ = C * ‖Y y‖ := by dsimp [C]; ring
        _ < C * ρ₃ := mul_lt_mul_of_pos_left hy.2.1 hCp
    constructor <;> linarith
  have hZmem : ∀ y ∈ U, Z y ∈ L.rem.domain := by
    intro y hy
    apply L.rem_room
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa only [Z, argOrdC_mkArgC] using hy.1
    · simpa only [Z, argProfC_mkArgC] using (hZprof y hy).1
    · simpa only [Z, last_pack, sub_zero] using hy.2.2.trans hρ₃₁
    · simpa only [Z, argProfC_mkArgC] using (hZprof y hy).2
    · simpa only [Z, last_pack, sub_zero] using hy.2.2.trans hρ₃₂
  have hZan : ∀ y ∈ U, AnalyticAt ℂ Z y := by
    intro y hy
    exact analyticAt_pack (analyticAt_ord y)
      ((hProfan _ (hWmem y hy)).comp (hWan y hy))
      ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt y)
  let F : ComplexSpace (k + (r + 1) + 1) → ℂ := fun y =>
    L.rem.value (Z y) *
      (pot (zeroProfC (W y)) * shift (W y) ^ (lam : ℂ) + rest (W y) / (lam : ℂ)) / L.bbar (W y)
  have hFbd : ∀ y ∈ U, ‖F y‖ ≤ M₂ := by
    intro y hy
    have hw := hWmem y hy
    have hp : ‖pot (zeroProfC (W y))‖ ≤ Kh := hpotbd _ (zeroProfC_mem hρ₁ hw)
    have hs : ‖shift (W y) ^ (lam : ℂ)‖ ≤ Real.exp T :=
      (norm_cpow_le_exp (hhalf _ hw)).trans (Real.exp_le_exp.mpr hlamT)
    have hr : ‖rest (W y) / (lam : ℂ)‖ ≤ Kh * ρ₁ * J := by
      rw [div_eq_mul_inv, norm_mul]
      have hh : ‖rest (W y)‖ ≤ Kh * ρ₁ :=
        (hrestbd _ hw).trans (mul_le_mul_of_nonneg_left hw.2.le hKh.le)
      exact mul_le_mul hh hlamJ (norm_nonneg _) (by positivity)
    have hnum : ‖pot (zeroProfC (W y)) * shift (W y) ^ (lam : ℂ) + rest (W y) / (lam : ℂ)‖ ≤ B := by
      calc
        _ ≤ ‖pot (zeroProfC (W y)) * shift (W y) ^ (lam : ℂ)‖ + ‖rest (W y) / (lam : ℂ)‖ := norm_add_le _ _
        _ ≤ Kh * Real.exp T + Kh * ρ₁ * J := by rw [norm_mul]; gcongr
        _ = B := rfl
    have hrem : ‖L.rem.value (Z y)‖ ≤ M₁ := by
      simpa only [L.rem_bound] using L.rem.bounded _ (hZmem y hy)
    have hden : m / 4 ≤ ‖L.bbar (W y)‖ := (hbbar _ hw).1
    have hnum' : ‖L.rem.value (Z y) *
        (pot (zeroProfC (W y)) * shift (W y) ^ (lam : ℂ) + rest (W y) / (lam : ℂ))‖ ≤ M₁ * B := by
      rw [norm_mul]
      exact mul_le_mul hrem hnum (norm_nonneg _) hM₁.le
    calc
      ‖F y‖ ≤ M₁ * B / (m / 4) := by
        dsimp only [F]
        rw [norm_div]
        gcongr
      _ ≤ M₂ := by dsimp [M₂]; linarith
  have hFan : AnalyticOnNhd ℂ F U := by
    intro y hy
    have hw := hWmem y hy
    have hwan := hWan y hy
    have hzero : AnalyticAt ℂ (fun y => zeroProfC (W y)) y := by
      have hlast : AnalyticAt ℂ (fun w : ComplexSpace (k + r + 1) => w (Fin.last _)) (W y) :=
        (ContinuousLinearMap.proj (R := ℂ) (Fin.last (k + r))).analyticAt (W y)
      have hzero' : AnalyticAt ℂ (zeroProfC (k := k) (r := r)) (W y) :=
        analyticAt_pack (analyticAt_ord _) analyticAt_const hlast
      exact hzero'.comp hwan
    have hp : AnalyticAt ℂ (fun y => pot (zeroProfC (W y))) y :=
      AnalyticAt.comp (g := pot) (f := fun y => zeroProfC (W y)) (x := y)
        (hpotan _ (zeroProfC_mem hρ₁ hw)) hzero
    have hs := ((hshiftan _ hw).comp hwan).cpow
      (analyticAt_const (v := (lam : ℂ))) (near_one_slit (hhalf _ hw))
    exact (((L.rem.analytic _ (hZmem y hy)).comp (hZan y hy)).mul
      ((hp.mul hs).add (((hrestan _ hw).comp hwan).div_const (c := (lam : ℂ))))).div
      ((L.bbar_analytic _ hw).comp hwan) (L.bbar_ne _ hw)
  have hFreal : ∀ x : Space (k + (r + 1) + 1), complexify x ∈ U → (F (complexify x)).im = 0 := by
    intro x hx
    let y := complexify x
    have hy : y ∈ U := hx
    have ho : ∀ i, (argOrdC y i).im = 0 := by intro i; simp [y, argOrdC, complexify]
    have hY : ∀ j, (Y y j).im = 0 := by intro j; simp [Y, y, argProfC, complexify]
    have hwr : ∀ i, (W y i).im = 0 :=
      pack_real ho (hΨreal _ (hPmem y hy) ho hY) (by simp)
    have hw := hWmem y hy
    have hpr := real_value_of_coords L.pot_real hw hwr
    have hbr := real_value_of_coords L.bbar_real hw hwr
    have hzr : ∀ i, (Z y i).im = 0 :=
      pack_real ho (profChange_real rt L.pot L.bbar (W y) hwr hpr hbr) (by simp [y, complexify])
    have hrr := real_value_of_coords L.rem.real_values (hZmem y hy) hzr
    have hzeroR : ∀ i, (zeroProfC (W y) i).im = 0 :=
      pack_real (fun i => hwr _) (by intro j; simp) (hwr _)
    have hpotR := real_value_of_coords (fun x hx => (hreal x hx).1)
      (zeroProfC_mem hρ₁ hw) hzeroR
    have hrestR := real_value_of_coords (fun x hx => (hreal x hx).2.1) hw hwr
    have hshiftR := real_value_of_coords (fun x hx => (hreal x hx).2.2) hw hwr
    have hpowR := cpow_real lam (hhalf _ hw) hshiftR
    change (F y).im = 0
    simp [F, Complex.mul_im, Complex.div_im, Complex.add_im, hrr, hpotR, hrestR, hpowR, hbr]
  have hUopen : IsOpen U := by
    have ho : Continuous (argOrdC (k := k) (r := r + 1)) :=
      continuous_iff_continuousAt.mpr (fun y => (analyticAt_ord y).continuousAt)
    have hY : Continuous Y := continuous_iff_continuousAt.mpr (fun y => (hYan y).continuousAt)
    exact (isOpen_lt ((ho.sub continuous_const).norm) continuous_const).inter
      ((isOpen_lt hY.norm continuous_const).inter
        (isOpen_lt (continuous_apply (Fin.last _)).norm continuous_const))
  let remA : BoundedAnalyticField (k + (r + 1) + 1) :=
    { domain := U, domain_open := hUopen, value := F, analytic := hFan,
      bound := M₂, bound_positive := hM₂, bounded := hFbd, real_values := hFreal }
  refine ⟨remA, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨hy.1.1, (hYnorm y).trans_lt hy.2.1, hy.2.2⟩
  · intro y hy hzero
    have hYzero : Y y = 0 := by funext j; simp only [Y, hzero, Pi.zero_apply]
    have hΨzero : Ψ (P y) = 0 := by
      apply norm_le_zero_iff.mp
      have hh := (hΨright _ (hPmem y hy)).1
      simpa only [P, hYzero, norm_zero, mul_zero] using hh
    have hPzero : argProfC (Z y) = 0 := by
      simp only [Z, argProfC_mkArgC]
      funext j
      simp [profChange, W, argProfC_mkArgC, hΨzero]
    have hh := L.rem_zero (Z y) (hZmem y hy) hPzero
    change F y = 0
    simp only [F, hh, zero_mul, zero_div]
  · intro w hw
    exact (shift_size hrtA (hhalf w hw)).trans
      (mul_le_mul_of_nonneg_right hC₂E (norm_nonneg _))
  · intro w hw
    exact (ratio_size hmb hlamT (hrestbd w hw) (hpotbase w hw) (hhalf w hw) hKh).trans
      (mul_le_mul_of_nonneg_right hC₂R (norm_nonneg _))
  · intro w hw hz hX
    have hXρ : ‖argProfC w‖ < ρ₃ :=
      hX.trans_le (div_le_self hρ₃.le hC₂)
    have hXhalf : ‖argProfC w‖ ≤ ρ₁ / 2 := by
      have hh := hρ₃C.trans hCρ₁
      linarith
    have hYsmall : ‖shiftProf rt shift w‖ < ρ₃ := by
      have hs := (shift_size hrtA (hhalf w hw)).trans
        (mul_le_mul_of_nonneg_right hC₂E (norm_nonneg _))
      exact hs.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hC₂p).mp hX)
    have hleft : Ψ (argOrdC w, shiftProf rt shift w) = argProfC w :=
      hΨleft w hw hXhalf (hYsmall.trans_le hρ₃δ)
    let y := mkArgC (argOrdC w)
      (Fin.snoc (shiftProf rt shift w) (ratioC lam pot rest shift w)) (L.lin w)
    have hYeq : Y y = shiftProf rt shift w := by
      funext j
      simp [Y, y, argProfC_mkArgC]
    have hPeq : P y = (argOrdC w, shiftProf rt shift w) := by
      simp only [P, y, argOrdC_mkArgC, hYeq]
    have hWord : argOrdC (W y) = argOrdC w := by simp only [W, y, argOrdC_mkArgC]
    have hWprof : argProfC (W y) = argProfC w := by simp only [W, argProfC_mkArgC, hPeq, hleft]
    have hWeq : ∀ f : ComplexSpace (k + r + 1) → ℂ,
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → f w = f w') → f (W y) = f w :=
      fun f hf => hf _ _ hWord hWprof
    have hpc : profChange rt L.pot L.bbar (W y) = profChange rt L.pot L.bbar w := by
      funext j
      simp only [profChange, hWprof, hWeq L.pot L.pot_read, hWeq L.bbar L.bbar_read]
    have hp0 : pot (zeroProfC (W y)) = pot (zeroProfC w) := by
      apply hpotread <;> simp only [zeroProfC, argOrdC_mkArgC, argProfC_mkArgC, hWord]
    have hZeq : Z y = mkArgC (argOrdC w) (profChange rt L.pot L.bbar w) (L.lin w) := by
      simp only [Z, y, argOrdC_mkArgC, hpc, last_pack]
    have hz₂ : ‖w (Fin.last _) - L.root w‖ < ρ₂ / C₁ := by
      have hh : ρ₃ / C₂ ≤ ρ₂ / C₁ := by
        apply (div_le_div_iff₀ hC₂p (by linarith : 0 < C₁)).mpr
        calc
          ρ₃ * C₁ ≤ ρ₂ * C₁ := mul_le_mul_of_nonneg_right hρ₃₂.le (by linarith)
          _ ≤ ρ₂ * C₂ := mul_le_mul_of_nonneg_left hC₂₁ hρ₂.le
      exact hz.trans_le hh
    have hX₂ : ‖argProfC w‖ < ρ₂ / C₁ := by
      have hh : ρ₃ / C₂ ≤ ρ₂ / C₁ := by
        apply (div_le_div_iff₀ hC₂p (by linarith : 0 < C₁)).mpr
        calc
          ρ₃ * C₁ ≤ ρ₂ * C₁ := mul_le_mul_of_nonneg_right hρ₃₂.le (by linarith)
          _ ≤ ρ₂ * C₂ := mul_le_mul_of_nonneg_left hC₂₁ hρ₂.le
      exact hX.trans_le hh
    change F y * _ = _
    dsimp only [F]
    rw [hZeq, hp0, hWeq shift hshiftread, hWeq rest hrestread, hWeq L.bbar L.bbar_read]
    exact transport_identity L hlam0 pot rest shift hw hz₂ hX₂


end Hilbert16.BoxKernels
