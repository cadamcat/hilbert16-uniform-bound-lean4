import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.ResidualKernelFar
import Hilbert16.AdditiveB.Pending.ResidualKernelPolygon
import Hilbert16.AdditiveB.Pending.ResidualKernelStart
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # The weighted zero-data inverse of the lateral transport operator -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

private lemma mem_domain_cases (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (Δ : ℤ) {w : ℂ}
    (hw : w ∈ G.domain upper q R) :
    w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∨
    (w ∈ Metric.ball (residualStartVertex G R Δ) G.vertexRadius ∧
      w ∉ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) ∨
    (w ∈ Metric.ball (residualFarVertex G R Δ) G.vertexRadius ∧
      w ∉ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) := by
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon at hw
  simp only [mem_union] at hw
  have heq : (-((G.factor * R : ℝ) : ℂ)) = ((-(G.factor * R) : ℝ) : ℂ) := by push_cast; rfl
  rcases hw with (hw_poly | hw_ball1) | hw_ball2
  · exact Or.inl hw_poly
  · by_cases hp : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper
    · exact Or.inl hp
    · rw [heq] at hw_ball1
      unfold residualStartVertex residualFarVertex residualLeftVertex residualRightVertex
      split_ifs with hpos
      · exact Or.inr (Or.inl ⟨hw_ball1, hp⟩)
      · exact Or.inr (Or.inr ⟨hw_ball1, hp⟩)
  · by_cases hp : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper
    · exact Or.inl hp
    · unfold residualStartVertex residualFarVertex residualLeftVertex residualRightVertex
      split_ifs with hpos
      · exact Or.inr (Or.inr ⟨hw_ball2, hp⟩)
      · exact Or.inr (Or.inl ⟨hw_ball2, hp⟩)

private lemma div_mul_exp_le {C Δ E : ℝ} (hC : 0 < C) (hΔ : 0 < Δ) (hE : 1 ≤ E) :
    C / Δ ≤ C * E / Δ := by
  have : C ≤ C * E := by
    calc C = C * 1 := (mul_one C).symm
      _ ≤ C * E := mul_le_mul_of_nonneg_left hE hC.le
  exact div_le_div_of_nonneg_right this hΔ.le

private lemma exp_rate_div_eight_ge_one (Δ : ℤ) (lamL lamR : ℝ) (hL : 0 ≤ lamL) (hR : 0 ≤ lamR) :
    1 ≤ Real.exp ((if 0 < Δ then lamR else lamL) / 8) := by
  have hrate : 0 ≤ (if 0 < Δ then lamR else lamL) / 8 := by
    split_ifs <;> linarith
  calc 1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp ((if 0 < Δ then lamR else lamL) / 8) := Real.exp_le_exp.mpr hrate

/- Proof sketch. Obtain `(C₁, θ₁, J₁)`, `(C₂, θ₂, J₂)`, `(C₃, θ₃, J₃)` from
`residual_kernel_polygon`, `residual_kernel_start`, `residual_kernel_far` at `K`; take
`C₀ := C₁ + C₂ + C₃`, `θ₀ := max θ₁ (max θ₂ θ₃)`, `J := J₁ + J₂ + J₃`. Nonnegativity and the ratio
bound add up (`1 ≤ exp (λ/8)` for the first two). For the kernel bound at `w` in the domain:
`M ≥ 0` (from `‖f w‖ ≤ M * weight`, `0 < weight`); the domain is the polygon union the two vertex
balls (`G.domain`, `additiveExtendedPolygon`), so `w` is in the polygon, or in the start ball
outside it, or in the far ball outside it (`residualStartVertex`/`residualFarVertex` are the two
vertices in either order); apply the corresponding bound with `θ₀` and `Jᵢ ≤ J`. -/
/-- The zero-data inverse of the lateral transport operator `t' + (Δ (1 + γ/w) + κ/w) t` is
bounded in the vertex weights on the whole extended polygon, with a constant depending only on
`Δ`, the power and the rates, uniformly in the side, the clocks and the anchor; the constant is
at most `C₀ exp (λ/8) / |Δ|` when the power is at most `K |Δ|`, where `λ` is the rate at the
opposite vertex. Source: `06-additive.tex:215–228,333–347`. -/
theorem residual_kernel_bound (K : ℝ) (hK : 0 ≤ K) : ∃ C₀ θ₀ : ℝ, 0 < C₀ ∧ 1 < θ₀ ∧
    ∃ J : ℤ → ℝ → ℝ → ℝ → ℝ, ∀ (Δ : ℤ) (κ lamL lamR : ℝ), Δ ≠ 0 →
      2 * max (Δ : ℝ) 0 ≤ lamL → 2 * max (-(Δ : ℝ)) 0 ≤ lamR →
      0 ≤ J Δ κ lamL lamR ∧
      (|κ| ≤ K * |(Δ : ℝ)| →
        J Δ κ lamL lamR ≤ C₀ * Real.exp ((if 0 < Δ then lamR else lamL) / 8) / |(Δ : ℝ)|) ∧
      ∀ G : AdditiveLateralGeometry, StandardGeometry G → θ₀ ≤ G.threshold →
        ResidualKernelBound G θ₀ Δ κ lamL lamR (J Δ κ lamL lamR) := by
  obtain ⟨C₁, θ₁, hC₁, hθ₁, J₁, hJ₁⟩ := residual_kernel_polygon K hK
  obtain ⟨C₂, θ₂, hC₂, hθ₂, J₂, hJ₂⟩ := residual_kernel_start K hK
  obtain ⟨C₃, θ₃, hC₃, hθ₃, J₃, hJ₃⟩ := residual_kernel_far K hK
  let C₀ := C₁ + C₂ + C₃
  let θ₀ := max θ₁ (max θ₂ θ₃)
  let J := fun Δ κ lamL lamR => J₁ Δ κ lamL lamR + J₂ Δ κ lamL lamR + J₃ Δ κ lamL lamR
  refine ⟨C₀, θ₀, by linarith, ?_, ⟨J, ?_⟩⟩
  · calc 1 < θ₁ := hθ₁
      _ ≤ θ₀ := le_max_left θ₁ _
  · intro Δ κ lamL lamR hΔ hlamL hlamR
    have hlamL_nonneg : 0 ≤ lamL := by
      have : 0 ≤ max (Δ : ℝ) 0 := le_max_right _ _
      linarith
    have hlamR_nonneg : 0 ≤ lamR := by
      have : 0 ≤ max (-(Δ : ℝ)) 0 := le_max_right _ _
      linarith
    have h1 := hJ₁ Δ κ lamL lamR hΔ hlamL_nonneg hlamR_nonneg
    have h2 := hJ₂ Δ κ lamL lamR hΔ hlamL hlamR
    have h3 := hJ₃ Δ κ lamL lamR hΔ hlamL_nonneg hlamR_nonneg
    rcases h1 with ⟨hJ₁_nonneg, hJ₁_ratio, hJ₁_bound⟩
    rcases h2 with ⟨hJ₂_nonneg, hJ₂_ratio, hJ₂_bound⟩
    rcases h3 with ⟨hJ₃_nonneg, hJ₃_ratio, hJ₃_bound⟩
    have hJ_nonneg : 0 ≤ J Δ κ lamL lamR := by
      dsimp [J]
      linarith
    refine ⟨hJ_nonneg, ?_, ?_⟩
    · intro hκ
      have hΔ_pos : 0 < |(Δ : ℝ)| := by
        have : (Δ : ℝ) ≠ 0 := by exact_mod_cast hΔ
        exact abs_pos.mpr this
      have hE_ge := exp_rate_div_eight_ge_one Δ lamL lamR hlamL_nonneg hlamR_nonneg
      have hJ₁_le : J₁ Δ κ lamL lamR ≤ C₁ * Real.exp ((if 0 < Δ then lamR else lamL) / 8) / |(Δ : ℝ)| :=
        (hJ₁_ratio hκ).trans (div_mul_exp_le hC₁ hΔ_pos hE_ge)
      have hJ₂_le : J₂ Δ κ lamL lamR ≤ C₂ * Real.exp ((if 0 < Δ then lamR else lamL) / 8) / |(Δ : ℝ)| :=
        (hJ₂_ratio hκ).trans (div_mul_exp_le hC₂ hΔ_pos hE_ge)
      have hJ₃_le := hJ₃_ratio hκ
      dsimp [J, C₀]
      calc J₁ Δ κ lamL lamR + J₂ Δ κ lamL lamR + J₃ Δ κ lamL lamR
        _ ≤ C₁ * Real.exp ((if 0 < Δ then lamR else lamL) / 8) / |(Δ : ℝ)| +
            C₂ * Real.exp ((if 0 < Δ then lamR else lamL) / 8) / |(Δ : ℝ)| +
            C₃ * Real.exp ((if 0 < Δ then lamR else lamL) / 8) / |(Δ : ℝ)| := by linarith
        _ = (C₁ + C₂ + C₃) * Real.exp ((if 0 < Δ then lamR else lamL) / 8) / |(Δ : ℝ)| := by ring
    · intro G hG hθG
      have hθ₁_le : θ₁ ≤ θ₀ := le_max_left θ₁ _
      have hθ₂_le : θ₂ ≤ θ₀ := (le_max_left θ₂ _).trans (le_max_right θ₁ _)
      have hθ₃_le : θ₃ ≤ θ₀ := (le_max_right θ₂ _).trans (le_max_right θ₁ _)
      have hB₁ := hJ₁_bound θ₀ hθ₁_le G hG hθG
      have hB₂ := hJ₂_bound θ₀ hθ₂_le G hG hθG
      have hB₃ := hJ₃_bound θ₀ hθ₃_le G hG hθG
      unfold ResidualKernelBound ResidualKernelBoundOn
      intro upper q R hq hR γ hγ t f M hf_cont hf_bound ht_deriv ht_zero w hw_dom _
      have hM_nonneg : 0 ≤ M := by
        have hwt_pos : 0 < residualWeight G upper q R lamL lamR w := Real.exp_pos _
        have hfb := hf_bound w hw_dom
        have : 0 ≤ M * residualWeight G upper q R lamL lamR w := (norm_nonneg (f w)).trans hfb
        nlinarith
      have hwt_nonneg : 0 ≤ residualWeight G upper q R lamL lamR w := (Real.exp_pos _).le
      have hMwt_nonneg : 0 ≤ M * residualWeight G upper q R lamL lamR w := mul_nonneg hM_nonneg hwt_nonneg
      have hJ₁_le_J : J₁ Δ κ lamL lamR ≤ J Δ κ lamL lamR := by dsimp [J]; linarith
      have hJ₂_le_J : J₂ Δ κ lamL lamR ≤ J Δ κ lamL lamR := by dsimp [J]; linarith
      have hJ₃_le_J : J₃ Δ κ lamL lamR ≤ J Δ κ lamL lamR := by dsimp [J]; linarith
      have h_le_J : ∀ J_i, J_i ≤ J Δ κ lamL lamR →
          J_i * M * residualWeight G upper q R lamL lamR w ≤
            J Δ κ lamL lamR * M * residualWeight G upper q R lamL lamR w := by
        intro J_i hle
        calc J_i * M * residualWeight G upper q R lamL lamR w
          _ = J_i * (M * residualWeight G upper q R lamL lamR w) := by ring
          _ ≤ J Δ κ lamL lamR * (M * residualWeight G upper q R lamL lamR w) :=
            mul_le_mul_of_nonneg_right hle hMwt_nonneg
          _ = J Δ κ lamL lamR * M * residualWeight G upper q R lamL lamR w := by ring
      rcases mem_domain_cases G upper q R Δ hw_dom with hw_poly | hw_start | hw_far
      · have h1 := hB₁ upper q R hq hR γ hγ t f M hf_cont hf_bound ht_deriv ht_zero w hw_dom hw_poly
        exact h1.trans (h_le_J _ hJ₁_le_J)
      · have h2 := hB₂ upper q R hq hR γ hγ t f M hf_cont hf_bound ht_deriv ht_zero w hw_dom hw_start
        exact h2.trans (h_le_J _ hJ₂_le_J)
      · have h3 := hB₃ upper q R hq hR γ hγ t f M hf_cont hf_bound ht_deriv ht_zero w hw_dom hw_far
        exact h3.trans (h_le_J _ hJ₃_le_J)

end Hilbert16.AdditiveB
