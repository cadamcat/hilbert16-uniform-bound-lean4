import Hilbert16.Blueprint.Elimination.CommonDomains.RootTube
import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.EliminationNumerics.InverseDerivatives
import Hilbert16.EliminationNumerics.ReplayInverse
import Hilbert16.EliminationNumerics.ReplayMap
/-!
# The replayed branch

The perturbed root is read off from the inverse of the graph map at height
zero. It is analytic, solves the perturbed equation, stays close to the center
root, is unique in the trial tube and has a regular unknown-block Jacobian.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric ContinuousLinearMap
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n p K : ℕ}

namespace ReplayInput

variable (I : ReplayInput n p K)

/-- The perturbed field along the center root. -/
def w (x : Space n) : Space p := I.Ψ (Fin.append x (I.root x))

theorem Φ_z₀ : I.Φ I.z₀ = 0 := I.root_eq I.x₀ I.x₀_mem

theorem G_append (x : Space n) (v : Space p) :
    I.G (Fin.append x v) = Fin.append x (I.Ψ (Fin.append x v)) := by
  simp [G]

theorem norm_Ψ_le {z : Space (n + p)} (hz : z ∈ rootTube I.x₀ I.root I.Sx I.Su)
    (hΦ : I.Φ z = 0) : ‖I.Ψ z‖ ≤ I.ε := by
  have h := I.E_bound 0 (Nat.zero_le _) z hz
  rw [norm_iteratedFDeriv_zero, hΦ, sub_zero] at h
  exact h

theorem root_mem_tube {x : Space n} (hx : x ∈ ball I.x₀ I.Sx) :
    Fin.append x (I.root x) ∈ rootTube I.x₀ I.root I.Sx I.Su :=
  append_mem_rootTube hx (by simp [I.Su_pos.le])

theorem norm_w_le {x : Space n} (hx : x ∈ ball I.x₀ I.Sx) : ‖I.w x‖ ≤ I.ε :=
  I.norm_Ψ_le (I.root_mem_tube hx) (I.root_eq x hx)

theorem dist_append_le (x x' : Space n) (v v' : Space p) :
    dist (Fin.append x v) (Fin.append x' v') ≤ max (dist x x') (dist v v') := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, append_sub_append]
  exact norm_append_le _ _

end ReplayInput

/-- The replayed branch and its properties. -/
structure Branch (I : ReplayInput n p K) (σ τ ζ : ℝ) where
  B : Space n → Space p
  analytic : AnalyticOnNhd ℝ B (ball I.x₀ σ)
  in_tube : ∀ x ∈ ball I.x₀ σ, Fin.append x (B x) ∈ rootTube I.x₀ I.root I.Sx I.Su
  equation : ∀ x ∈ ball I.x₀ σ, I.Ψ (Fin.append x (B x)) = 0
  close : ∀ x ∈ ball I.x₀ σ, ‖B x - I.root x‖ ≤ ζ
  unique : ∀ x ∈ ball I.x₀ σ, ∀ v, ‖v - I.root x‖ ≤ τ →
    I.Ψ (Fin.append x v) = 0 → v = B x
  jacobian : ∀ x ∈ ball I.x₀ σ, ∃ J' : Space p ≃L[ℝ] Space p,
    fderiv ℝ (fun v => I.Ψ (Fin.append x v)) (B x) = (J' : Space p →L[ℝ] Space p) ∧
    ‖(J'.symm : Space p →L[ℝ] Space p)‖ ≤ 2 * I.lJ

theorem exists_branch (I : ReplayInput n p K) {CΨ ρ : ℝ} (H : GraphInverse I CΨ ρ)
    (hK : 2 ≤ K) (hρ : 0 < ρ) (hρx : ρ ≤ I.Sx) (hρu : ρ * (1 + I.ΛR) ≤ I.Su)
    {σ τ : ℝ} (hσ : 0 < σ) (hσV : σ ≤ ρ / (4 * I.lG)) (hεV : 3 * I.ε < ρ / (4 * I.lG))
    (hσR : σ + I.ΛR * σ < ρ) (hτ : τ + I.ΛR * σ < ρ) (hτu : τ ≤ I.Su)
    (hζ : inverseKappa CΨ 1 * (I.lG * I.ΛG) * I.ε < τ)
    (hjac : I.lJ * (I.ε + I.ΛΦ * (inverseKappa CΨ 1 * (I.lG * I.ΛG) * I.ε)) ≤ 1 / 2) :
    ∃ Br : Branch I σ τ (inverseKappa CΨ 1 * (I.lG * I.ΛG) * I.ε),
      ∀ x ∈ ball I.x₀ σ, Br.B x = unknownBlock (H.h (Fin.append x 0)) ∧
        I.root x = unknownBlock (H.h (Fin.append x (I.w x))) ∧
        Fin.append x 0 ∈ ball (I.G I.z₀) (ρ / (4 * I.lG)) ∧
        Fin.append x (I.w x) ∈ ball (I.G I.z₀) (ρ / (4 * I.lG)) := by
  have hsub := I.ball_sub_tube (by omega) hρx hρu
  have hΛR := I.ΛR_ge
  have hε := I.ε_pos
  set V := ball (I.G I.z₀) (ρ / (4 * I.lG)) with hV
  set H1 := inverseKappa CΨ 1 * (I.lG * I.ΛG) with hH1
  have hGz₀ : I.G I.z₀ = Fin.append I.x₀ (I.Ψ I.z₀) := I.G_append _ _
  have hΨz₀ : ‖I.Ψ I.z₀‖ ≤ I.ε := I.norm_Ψ_le I.z₀_mem_tube I.Φ_z₀
  have hσx : σ ≤ I.Sx := by nlinarith
  have hball : ∀ x ∈ ball I.x₀ σ, x ∈ ball I.x₀ I.Sx := fun x hx => ball_subset_ball hσx hx
  have hmem0 : ∀ x ∈ ball I.x₀ σ, Fin.append x 0 ∈ V := by
    intro x hx
    rw [hV, mem_ball, hGz₀]
    refine lt_of_le_of_lt (ReplayInput.dist_append_le _ _ _ _) (max_lt ?_ ?_)
    · exact lt_of_lt_of_le (mem_ball.1 hx) hσV
    · rw [dist_eq_norm, zero_sub, norm_neg]; linarith
  have hmemw : ∀ x ∈ ball I.x₀ σ, Fin.append x (I.w x) ∈ V := by
    intro x hx
    rw [hV, mem_ball, hGz₀]
    refine lt_of_le_of_lt (ReplayInput.dist_append_le _ _ _ _) (max_lt ?_ ?_)
    · exact lt_of_lt_of_le (mem_ball.1 hx) hσV
    · rw [dist_eq_norm]
      have := I.norm_w_le (hball x hx)
      linarith [norm_sub_le (I.w x) (I.Ψ I.z₀)]
  have hRball : ∀ x ∈ ball I.x₀ σ, Fin.append x (I.root x) ∈ ball I.z₀ ρ := by
    intro x hx
    rw [mem_ball]
    refine lt_of_le_of_lt (ReplayInput.dist_append_le _ _ _ _) (max_lt ?_ ?_)
    · have := mem_ball.1 hx; linarith [mul_nonneg (by linarith : (0:ℝ) ≤ I.ΛR) hσ.le]
    · rw [dist_eq_norm]
      have h1 := I.norm_root_sub_le (hball x hx) (by omega)
      have h2 : ‖x - I.x₀‖ < σ := by rw [← dist_eq_norm]; exact mem_ball.1 hx
      nlinarith
  -- Differentiability and Lipschitz bound of the inverse on the image ball.
  have hdiff : ∀ y ∈ V, DifferentiableAt ℝ H.h y := fun y hy =>
    ((H.smooth.differentiableOn (by norm_cast; omega)) y hy).differentiableAt
      (isOpen_ball.mem_nhds hy)
  have hlip : ∀ y ∈ V, ‖fderiv ℝ H.h y‖ ≤ H1 := fun y hy => by
    have := H.deriv_bound 1 le_rfl (by omega) y hy
    rw [norm_iteratedFDeriv_one, pow_one, pow_one] at this
    exact this
  set B : Space n → Space p := fun x => unknownBlock (H.h (Fin.append x 0)) with hBdef
  have hrepr : ∀ x ∈ ball I.x₀ σ, H.h (Fin.append x 0) = Fin.append x (B x) := by
    intro x hx
    have hr := H.right _ (hmem0 x hx)
    have hs : sourceBlock (H.h (Fin.append x 0)) = x := by
      have := congrArg sourceBlock hr
      rwa [show I.G (H.h (Fin.append x 0)) = Fin.append (sourceBlock (H.h (Fin.append x 0)))
        (I.Ψ (H.h (Fin.append x 0))) from rfl, sourceBlock_append, sourceBlock_append] at this
    rw [← append_blocks (H.h (Fin.append x 0)), hs]
  have hroot : ∀ x ∈ ball I.x₀ σ, I.root x = unknownBlock (H.h (Fin.append x (I.w x))) := by
    intro x hx
    have hl := H.left _ (hRball x hx) (by rw [I.G_append]; exact hmemw x hx)
    rw [I.G_append] at hl
    rw [show I.Ψ (Fin.append x (I.root x)) = I.w x from rfl] at hl
    rw [hl, unknownBlock_append]
  have heq : ∀ x ∈ ball I.x₀ σ, I.Ψ (Fin.append x (B x)) = 0 := by
    intro x hx
    have hr := H.right _ (hmem0 x hx)
    rw [hrepr x hx, I.G_append] at hr
    have := congrArg unknownBlock hr
    simpa using this
  have hBball : ∀ x ∈ ball I.x₀ σ, Fin.append x (B x) ∈ ball I.z₀ ρ := fun x hx => by
    rw [← hrepr x hx]; exact H.maps _ (hmem0 x hx)
  have hclose : ∀ x ∈ ball I.x₀ σ, ‖B x - I.root x‖ ≤ H1 * I.ε := by
    intro x hx
    rw [hroot x hx]
    calc ‖B x - unknownBlock (H.h (Fin.append x (I.w x)))‖
        = ‖unknownBlock (H.h (Fin.append x 0) - H.h (Fin.append x (I.w x)))‖ := rfl
      _ ≤ ‖H.h (Fin.append x 0) - H.h (Fin.append x (I.w x))‖ := norm_unknownBlock_le _
      _ ≤ H1 * ‖Fin.append x 0 - Fin.append x (I.w x)‖ :=
          (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le hdiff hlip (hmemw x hx)
            (hmem0 x hx)
      _ ≤ H1 * I.ε := by
          have hH1 : 0 ≤ H1 := le_trans (norm_nonneg _) (hlip _ (hmem0 x hx))
          refine mul_le_mul_of_nonneg_left ?_ hH1
          rw [append_sub_append, sub_self]
          refine (norm_append_le _ _).trans (max_le (by simp [hε.le]) ?_)
          rw [zero_sub, norm_neg]; exact I.norm_w_le (hball x hx)
  refine ⟨{
    B := B
    analytic := fun x hx => by
      have h1 : AnalyticAt ℝ H.h (srcIncl n p x) := H.analytic _ (hmem0 x hx)
      exact ((unkProj n p).analyticAt _).comp (h1.comp ((srcIncl n p).analyticAt x))
    in_tube := fun x hx => hsub (hBball x hx)
    equation := heq
    close := hclose
    unique := fun x hx v hv hΨv => by
      have hvball : Fin.append x v ∈ ball I.z₀ ρ := by
        rw [mem_ball]
        refine lt_of_le_of_lt (ReplayInput.dist_append_le _ _ _ _) (max_lt ?_ ?_)
        · have := mem_ball.1 hx; linarith [mul_nonneg (by linarith : (0:ℝ) ≤ I.ΛR) hσ.le]
        · rw [dist_eq_norm]
          have h1 := I.norm_root_sub_le (hball x hx) (by omega)
          have h2 : ‖x - I.x₀‖ < σ := by rw [← dist_eq_norm]; exact mem_ball.1 hx
          have h3 : ‖v - I.root I.x₀‖ ≤ ‖v - I.root x‖ + ‖I.root x - I.root I.x₀‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          nlinarith
      have hG : I.G (Fin.append x v) = I.G (Fin.append x (B x)) := by
        rw [I.G_append, I.G_append, hΨv, heq x hx]
      have := H.inj hvball (hBball x hx) hG
      simpa using congrArg unknownBlock this
    jacobian := fun x hx => by
      have hxS := hball x hx
      have hBt := hsub (hBball x hx)
      have hRt := I.root_mem_tube hxS
      have hJ := I.J_eq x hxS
      rw [ReplayInput.fderiv_partial (I.Φ_differentiableAt (I.tubeΦ hRt))] at hJ
      rw [ReplayInput.fderiv_partial (I.Ψ_differentiableAt (I.tubeΨ hBt))]
      have hB := hclose x hx
      -- Mean value for the derivative of the center field along the fiber.
      have hfib : ‖fderiv ℝ I.Φ (Fin.append x (B x)) - fderiv ℝ I.Φ (Fin.append x (I.root x))‖ ≤
          I.ΛΦ * ‖B x - I.root x‖ := by
        set S := closedBall (I.root x) τ
        have hSt : ∀ v ∈ S, Fin.append x v ∈ rootTube I.x₀ I.root I.Sx I.Su := fun v hv =>
          append_mem_rootTube hxS (by rw [← dist_eq_norm]; exact hv.trans hτu)
        have hd : ∀ v ∈ S, DifferentiableAt ℝ (fun v' => fderiv ℝ I.Φ (Fin.append x v')) v := by
          intro v hv
          have hc : ContDiffAt ℝ 2 I.Φ (Fin.append x v) :=
            (I.Φ_contDiffOn 2).contDiffAt (I.domΦ_open.mem_nhds (I.tubeΦ (hSt v hv)))
          have hfd : DifferentiableAt ℝ (fderiv ℝ I.Φ) (Fin.append x v) :=
            (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
          exact hfd.comp v (ReplayInput.hasFDerivAt_append_right x v).differentiableAt
        have hbd : ∀ v ∈ S, ‖fderiv ℝ (fun v' => fderiv ℝ I.Φ (Fin.append x v')) v‖ ≤ I.ΛΦ := by
          intro v hv
          have hc : ContDiffAt ℝ 2 I.Φ (Fin.append x v) :=
            (I.Φ_contDiffOn 2).contDiffAt (I.domΦ_open.mem_nhds (I.tubeΦ (hSt v hv)))
          have hfd : DifferentiableAt ℝ (fderiv ℝ I.Φ) (Fin.append x v) :=
            (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
          rw [ReplayInput.fderiv_partial hfd]
          refine (opNorm_comp_le _ _).trans ?_
          have h2 := I.Φ_bound 2 (by norm_num) hK _ (hSt v hv)
          rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
          have := norm_unkIncl_le (n := n) (p := p)
          have := norm_nonneg (fderiv ℝ (fderiv ℝ I.Φ) (Fin.append x v))
          nlinarith
        have hBS : B x ∈ S := by
          rw [mem_closedBall, dist_eq_norm]; linarith
        exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le hd hbd
          (mem_closedBall_self (le_trans (mul_nonneg (le_trans (norm_nonneg _)
            (hlip _ (hmem0 x hx))) hε.le) hζ.le)) hBS
      have hnear : ‖fderiv ℝ I.Ψ (Fin.append x (B x)) ∘L unkIncl n p -
          ((I.J x : Space p ≃L[ℝ] Space p) : Space p →L[ℝ] Space p)‖ ≤
            I.ε + I.ΛΦ * (H1 * I.ε) := by
        rw [← hJ]
        have hE : fderiv ℝ (fun y => I.Ψ y - I.Φ y) (Fin.append x (B x)) =
            fderiv ℝ I.Ψ (Fin.append x (B x)) - fderiv ℝ I.Φ (Fin.append x (B x)) :=
          ((I.Ψ_differentiableAt (I.tubeΨ hBt)).hasFDerivAt.sub
            (I.Φ_differentiableAt (I.tubeΦ hBt)).hasFDerivAt).fderiv
        have hE1 := I.E_bound 1 (by omega) _ hBt
        rw [norm_iteratedFDeriv_one, hE] at hE1
        have hsplit : fderiv ℝ I.Ψ (Fin.append x (B x)) ∘L unkIncl n p -
            fderiv ℝ I.Φ (Fin.append x (I.root x)) ∘L unkIncl n p =
            ((fderiv ℝ I.Ψ (Fin.append x (B x)) - fderiv ℝ I.Φ (Fin.append x (B x))) +
              (fderiv ℝ I.Φ (Fin.append x (B x)) - fderiv ℝ I.Φ (Fin.append x (I.root x)))) ∘L
              unkIncl n p := by
          ext v; simp
        rw [hsplit]
        refine (opNorm_comp_le _ _).trans ?_
        have := norm_unkIncl_le (n := n) (p := p)
        have h1 := norm_add_le (fderiv ℝ I.Ψ (Fin.append x (B x)) -
          fderiv ℝ I.Φ (Fin.append x (B x)))
          (fderiv ℝ I.Φ (Fin.append x (B x)) - fderiv ℝ I.Φ (Fin.append x (I.root x)))
        have h2 : I.ΛΦ * ‖B x - I.root x‖ ≤ I.ΛΦ * (H1 * I.ε) :=
          mul_le_mul_of_nonneg_left hB (by linarith [I.ΛΦ_ge])
        have h3 := norm_nonneg ((fderiv ℝ I.Ψ (Fin.append x (B x)) -
          fderiv ℝ I.Φ (Fin.append x (B x))) +
          (fderiv ℝ I.Φ (Fin.append x (B x)) - fderiv ℝ I.Φ (Fin.append x (I.root x))))
        have h4 := norm_nonneg (unkIncl n p)
        nlinarith
      obtain ⟨e, he, hes⟩ := exists_equiv_of_near (I.J x) _ (I.J_bound x hxS) hnear hjac
      exact ⟨e, he.symm, hes⟩ }, ?_⟩
  intro x hx
  exact ⟨rfl, hroot x hx, hmem0 x hx, hmemw x hx⟩

end Hilbert16.EliminationNumerics
