import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.ResidualIntegratingFactor
import Hilbert16.AdditiveB.Pending.ResidualLegIntegral
import Hilbert16.AdditiveB.Pending.ResidualLogSegment
import Hilbert16.AdditiveB.Pending.ResidualPolygonChain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # The zero-data inverse of the lateral transport operator at polygon targets -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

open MeasureTheory in
private lemma integral_exp_decay_le (u : ℝ) :
    ∫ τ in (0 : ℝ)..1, u * Real.exp (u * (τ - 1)) ≤ 1 := by
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ => Real.exp (u * (τ - 1))) (u * Real.exp (u * (τ - 1))) τ := by
    intro τ _
    have hsub : HasDerivAt (fun τ => τ - 1) 1 τ :=
      (hasDerivAt_sub_const_iff 1).mpr (hasDerivAt_id' τ)
    have h1 : HasDerivAt (fun τ => u * (τ - 1)) u τ := by
      simpa using HasDerivAt.const_mul u hsub
    have hexp := HasDerivAt.exp h1
    rw [mul_comm] at hexp
    exact hexp
  have hint : IntervalIntegrable (fun τ => u * Real.exp (u * (τ - 1))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply Continuous.continuousOn
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [hFTC]
  have h0 : 0 ≤ Real.exp (u * (0 - 1)) := (Real.exp_pos _).le
  simp only [sub_self, mul_zero, Real.exp_zero]
  linarith

private lemma leg_exp_integral_le {c ℓ : ℝ} (hc : 0 < c) (hℓ : 0 ≤ ℓ) :
    ℓ * ∫ τ in (0 : ℝ)..1, Real.exp (-c * ℓ * (1 - τ)) ≤ 1 / c := by
  by_cases h0 : ℓ = 0
  · subst h0
    simp [hc.le]
  · have h1 := integral_exp_decay_le (c * ℓ)
    have heq : (fun τ => (c * ℓ) * Real.exp ((c * ℓ) * (τ - 1))) =
        (fun τ => (c * ℓ) * Real.exp (-c * ℓ * (1 - τ))) := by
      funext τ
      congr 2
      ring
    rw [heq] at h1
    rw [intervalIntegral.integral_const_mul] at h1
    have hmul : (ℓ * ∫ τ in (0 : ℝ)..1, Real.exp (-c * ℓ * (1 - τ))) * c ≤ 1 := by
      calc (ℓ * ∫ τ in (0 : ℝ)..1, Real.exp (-c * ℓ * (1 - τ))) * c
        _ = (c * ℓ) * ∫ τ in (0 : ℝ)..1, Real.exp (-c * ℓ * (1 - τ)) := by ring
        _ ≤ 1 := h1
    exact (le_div_iff₀ hc).mpr hmul

open MeasureTheory in
private lemma leg_exp_integral_with_shift_le {c ℓ S : ℝ} (hc : 0 < c) (hℓ : 0 ≤ ℓ) (hS : 0 ≤ S) :
    ℓ * ∫ τ in (0 : ℝ)..1, Real.exp (-c * ((1 - τ) * ℓ + S)) ≤ 1 / c := by
  have hle : ∀ τ ∈ Icc (0 : ℝ) 1,
      Real.exp (-c * ((1 - τ) * ℓ + S)) ≤ Real.exp (-c * ℓ * (1 - τ)) := by
    intro τ _
    apply Real.exp_le_exp.mpr
    have : -c * ((1 - τ) * ℓ + S) = -c * ℓ * (1 - τ) - c * S := by ring
    rw [this]
    have : 0 ≤ c * S := mul_nonneg hc.le hS
    linarith
  have hcont1 : ContinuousOn (fun τ => Real.exp (-c * ((1 - τ) * ℓ + S))) (Icc 0 1) := by
    apply Continuous.continuousOn
    fun_prop
  have hcont2 : ContinuousOn (fun τ => Real.exp (-c * ℓ * (1 - τ))) (Icc 0 1) := by
    apply Continuous.continuousOn
    fun_prop
  have hint_le := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hcont1.intervalIntegrable_of_Icc zero_le_one)
    (hcont2.intervalIntegrable_of_Icc zero_le_one) hle
  have hmul := mul_le_mul_of_nonneg_left hint_le hℓ
  exact hmul.trans (leg_exp_integral_le hc hℓ)

private lemma residualWeight_of_polygon (G : AdditiveLateralGeometry) (upper : Bool) (q R lamL lamR : ℝ)
    (w : ℂ) (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) :
    residualWeight G upper q R lamL lamR w = 1 := by
  have hL : residualLeftExcess G upper q R w = 0 := by
    unfold residualLeftExcess
    split_ifs with h
    · exact False.elim (h.2 hw)
    · rfl
  have hR : residualRightExcess G upper q R w = 0 := by
    unfold residualRightExcess
    split_ifs with h
    · exact False.elim (h.2 hw)
    · rfl
  unfold residualWeight
  rw [hL, hR]
  ring_nf
  exact Real.exp_zero

private lemma residualWeight_start_vertex (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R lamL lamR : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (Δ : ℤ) :
    residualWeight G upper q R lamL lamR (residualStartVertex G R Δ) = 1 := by
  unfold residualWeight residualStartVertex
  have hq1 : 1 < q := G.threshold_large.trans hq
  rcases hG with ⟨hfactor, _, _, _, hvertex, _⟩
  split_ifs
  · have hL : residualLeftExcess G upper q R (residualLeftVertex G R) = 0 := by
      unfold residualLeftExcess
      split_ifs
      · simp
      · rfl
    have hR : residualRightExcess G upper q R (residualLeftVertex G R) = 0 := by
      unfold residualRightExcess residualLeftVertex residualRightVertex
      split_ifs with h
      · exfalso
        rcases h with ⟨hball, _⟩
        simp only [Metric.mem_ball, dist_eq_norm] at hball
        push_cast at hball
        have heq : -(↑G.factor * ↑R : ℂ) - ↑G.factor * ↑R = -(((2 * G.factor * R : ℝ) : ℂ)) := by
          push_cast; ring
        rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs, hfactor, hvertex] at hball
        have hpos : (0 : ℝ) ≤ 2 * 9 * R := by linarith
        rw [abs_of_nonneg hpos] at hball
        linarith
      · rfl
    rw [hL, hR]
    ring_nf
    exact Real.exp_zero
  · have hR : residualRightExcess G upper q R (residualRightVertex G R) = 0 := by
      unfold residualRightExcess
      split_ifs
      · simp
      · rfl
    have hL : residualLeftExcess G upper q R (residualRightVertex G R) = 0 := by
      unfold residualLeftExcess residualLeftVertex residualRightVertex
      split_ifs with h
      · exfalso
        rcases h with ⟨hball, _⟩
        simp only [Metric.mem_ball, dist_eq_norm] at hball
        push_cast at hball
        have heq : (↑G.factor * ↑R : ℂ) - -(↑G.factor * ↑R : ℂ) = (((2 * G.factor * R : ℝ) : ℂ)) := by
          push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_eq_abs, hfactor, hvertex] at hball
        have hpos : (0 : ℝ) ≤ 2 * 9 * R := by linarith
        rw [abs_of_nonneg hpos] at hball
        linarith
      · rfl
    rw [hL, hR]
    ring_nf
    exact Real.exp_zero

private lemma polygon_norm_gt (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (w : ℂ)
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) :
    q / 256 < ‖w‖ := by
  rcases hG with ⟨_, _, htilt, hobstacle, _, _⟩
  simp only [additivePolygon, Set.mem_ofPred_eq] at hw
  rcases hw with ⟨_, _, _, him⟩
  rw [htilt, hobstacle] at him
  have himNorm : q / 128 - |w.re| / 16 < (if upper then w.im else -w.im) := by
    convert him using 1; ring
  by_cases hRe : q / 128 ≤ |w.re|
  · calc
      q / 256 < q / 128 := by linarith [G.threshold_large.trans hq]
      _ ≤ |w.re| := hRe
      _ ≤ ‖w‖ := Complex.abs_re_le_norm w
  · have hRe' : |w.re| < q / 128 := lt_of_not_ge hRe
    have him' : q / 128 - |w.re| / 16 < |w.im| := by
      cases upper with
      | false =>
          have hle : -w.im ≤ |w.im| := by
            calc
              -w.im ≤ |-w.im| := le_abs_self _
              _ = |w.im| := abs_neg _
          exact lt_of_lt_of_le himNorm hle
      | true =>
          exact lt_of_lt_of_le himNorm (le_abs_self _)
    have himLower : q / 128 - q / 2048 < |w.im| := by
      calc
        q / 128 - q / 2048 < q / 128 - |w.re| / 16 := by nlinarith
        _ < |w.im| := him'
    have hconstant : q / 256 < q / 128 - q / 2048 := by
      have : 0 < q := by linarith [G.threshold_large.trans hq]
      linarith
    exact lt_trans hconstant (lt_of_lt_of_le himLower (Complex.abs_im_le_norm w))

private lemma start_vertex_norm_gt (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (ε : ℝ) (hε : ε = -1 ∨ ε = 1) :
    q / 256 < ‖((ε * (G.factor * R) : ℝ) : ℂ)‖ := by
  rcases hG with ⟨hfactor, _, _, _, _, _⟩
  rw [hfactor]
  have hq1 : 0 < q := by linarith [G.threshold_large.trans hq]
  have he : ‖((ε * (9 * R) : ℝ) : ℂ)‖ = 9 * R := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h9R : 0 ≤ 9 * R := by linarith
    rcases hε with rfl | rfl
    · rw [neg_one_mul, abs_neg, abs_of_nonneg h9R]
    · rw [one_mul, abs_of_nonneg h9R]
  rw [he]
  calc q / 256 < q := by linarith
    _ < 4 * q := by linarith
    _ < R := hR
    _ < 9 * R := by linarith

private lemma chain_segment_domain (G : AdditiveLateralGeometry) (_hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (_hq : G.threshold < q) (_hR : 4 * q < R) (ε : ℝ)
    (hε : ε = -1 ∨ ε = 1)
    (p : Fin 3 → ℂ) (hp0 : p 0 = ((ε * (G.factor * R) : ℝ) : ℂ))
    (hchain : ∀ k : Fin 2, ∀ τ ∈ Ioc (0 : ℝ) 1, p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (k : Fin 2) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈ G.domain upper q R := by
  by_cases hpos : 0 < τ
  · have hmem := hchain k τ ⟨hpos, hτ.2⟩
    unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
    exact Or.inl (Or.inl hmem)
  · have h0 : τ = 0 := by linarith [hτ.1]
    subst h0
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    fin_cases k
    · dsimp
      rw [hp0]
      unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
      rcases hε with rfl | rfl
      · exact Or.inl (Or.inr (Metric.mem_ball.mpr (by simp [dist_self, G.vertexRadius_positive])))
      · exact Or.inr (Metric.mem_ball.mpr (by simp [dist_self, G.vertexRadius_positive]))
    · dsimp
      have hleg0 := hchain 0 1 ⟨zero_lt_one, le_refl 1⟩
      change p 0 + (1 : ℂ) * (p 1 - p 0) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper at hleg0
      have h1 : p 0 + (1 : ℂ) * (p 1 - p 0) = p 1 := by ring
      rw [h1] at hleg0
      unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
      exact Or.inl (Or.inl hleg0)

private lemma chain_segment_norm_gt (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (ε : ℝ)
    (hε : ε = -1 ∨ ε = 1)
    (p : Fin 3 → ℂ) (hp0 : p 0 = ((ε * (G.factor * R) : ℝ) : ℂ))
    (hchain : ∀ k : Fin 2, ∀ τ ∈ Ioc (0 : ℝ) 1, p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (k : Fin 2) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    q / 256 < ‖p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc)‖ := by
  by_cases hpos : 0 < τ
  · have hmem := hchain k τ ⟨hpos, hτ.2⟩
    exact polygon_norm_gt G hG upper q R hq _ hmem
  · have h0 : τ = 0 := by linarith [hτ.1]
    subst h0
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    fin_cases k
    · dsimp
      rw [hp0]
      exact start_vertex_norm_gt G hG q R hq hR ε hε
    · dsimp
      have hleg0 := hchain 0 1 ⟨zero_lt_one, le_refl 1⟩
      change p 0 + (1 : ℂ) * (p 1 - p 0) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper at hleg0
      have h1 : p 0 + (1 : ℂ) * (p 1 - p 0) = p 1 := by ring
      rw [h1] at hleg0
      exact polygon_norm_gt G hG upper q R hq _ hleg0

private lemma eps_mul_re_le_neg_quarter (ε : ℝ) (hε : ε = -1 ∨ ε = 1) (d : ℂ)
    (h_re : ε * d.re ≤ 0) (h_norm : ‖d‖ ≤ 4 * |d.re|) :
    ε * d.re ≤ - ‖d‖ / 4 := by
  have hd_abs : |d.re| = - (ε * d.re) := by
    rcases hε with rfl | rfl
    · simp only [neg_mul, one_mul] at h_re ⊢
      have : 0 ≤ d.re := by linarith
      rw [abs_of_nonneg this]
      ring
    · simp only [one_mul] at h_re ⊢
      have : d.re ≤ 0 := by linarith
      rw [abs_of_nonpos this]
  have h4 : ‖d‖ / 4 ≤ |d.re| := by linarith
  rw [hd_abs] at h4
  linarith

private lemma chain_decay_re (Δ : ℤ) (hΔ : Δ ≠ 0) (ε : ℝ) (hε_cases : ε = -1 ∨ ε = 1)
    (hε : ε = if 0 < Δ then -1 else 1)
    (p : Fin 3 → ℂ) (w : ℂ) (hp2 : p 2 = w)
    (hchain_leg : ∀ k : Fin 2, ε * (p k.succ - p k.castSucc).re ≤ 0 ∧
      ‖p k.succ - p k.castSucc‖ ≤ 4 * |(p k.succ - p k.castSucc).re| ∧
      ε * (w - p k.succ).re ≤ 0)
    (k : Fin 2) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let d := p k.succ - p k.castSucc;
    let S := if k = 0 then ‖p 2 - p 1‖ else 0;
    let s := (1 - τ) * ‖d‖ + S;
    - (Δ : ℝ) * (w - (p k.castSucc + (τ : ℂ) * d)).re ≤ - |(Δ : ℝ)| * s / 4 := by
  intro d S s
  have hdiff : w - (p k.castSucc + (τ : ℂ) * d) = ((1 - τ : ℝ) : ℂ) * d + (w - p k.succ) := by
    dsimp [d]
    push_cast
    ring
  have hre : (w - (p k.castSucc + (τ : ℂ) * d)).re = (1 - τ) * d.re + (w - p k.succ).re := by
    rw [hdiff]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have heps : ε * (w - (p k.castSucc + (τ : ℂ) * d)).re = (1 - τ) * (ε * d.re) + ε * (w - p k.succ).re := by
    rw [hre]
    ring
  have hd_quarter := eps_mul_re_le_neg_quarter ε hε_cases d (hchain_leg k).1 (hchain_leg k).2.1
  have h1τ_pos : 0 ≤ 1 - τ := by linarith [hτ.2]
  have hterm1 : (1 - τ) * (ε * d.re) ≤ - (1 - τ) * ‖d‖ / 4 := by
    have := mul_le_mul_of_nonneg_left hd_quarter h1τ_pos
    linarith
  have hterm2 : ε * (w - p k.succ).re ≤ - S / 4 := by
    fin_cases k
    · dsimp [S]
      have hleg1 := hchain_leg 1
      have heq : w.re - (p 1).re = (p 2 - p 1).re := by
        rw [← hp2]
        rfl
      rw [heq]
      have := eps_mul_re_le_neg_quarter ε hε_cases (p 2 - p 1) hleg1.1 hleg1.2.1
      exact this
    · dsimp [S]
      rw [← hp2]
      simp
  have heps_le : ε * (w - (p k.castSucc + (τ : ℂ) * d)).re ≤ - s / 4 := by
    dsimp [s]
    calc ε * (w - (p k.castSucc + (τ : ℂ) * d)).re
      _ = (1 - τ) * (ε * d.re) + ε * (w - p k.succ).re := heps
      _ ≤ - (1 - τ) * ‖d‖ / 4 + (- S / 4) := add_le_add hterm1 hterm2
      _ = - ((1 - τ) * ‖d‖ + S) / 4 := by ring
  by_cases hpos : 0 < Δ
  · have hε_val : ε = -1 := by simp [hε, hpos]
    rw [hε_val] at heps_le
    have hre_ge : s / 4 ≤ (w - (p k.castSucc + (τ : ℂ) * d)).re := by linarith
    have hΔ_pos : 0 < (Δ : ℝ) := by exact_mod_cast hpos
    have hΔ_abs : |(Δ : ℝ)| = (Δ : ℝ) := abs_of_pos hΔ_pos
    rw [hΔ_abs]
    nlinarith
  · have hΔ_neg : (Δ : ℝ) < 0 := by
      have : Δ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hΔ
      exact_mod_cast this
    have hε_val : ε = 1 := by simp [hε, hpos]
    rw [hε_val] at heps_le
    simp only [one_mul] at heps_le
    have hΔ_abs : |(Δ : ℝ)| = - (Δ : ℝ) := abs_of_neg hΔ_neg
    rw [hΔ_abs]
    nlinarith







private lemma convex_combo_mem_Icc {τ u : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    τ + u * (1 - τ) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · have : 0 ≤ u * (1 - τ) := mul_nonneg hu.1 (by linarith [hτ.2])
    linarith [hτ.1]
  · have : 0 ≤ (1 - u) * (1 - τ) := mul_nonneg (by linarith [hu.2]) (by linarith [hτ.2])
    linarith

private lemma chain_leg_subsegment_domain (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (ε : ℝ)
    (hε : ε = -1 ∨ ε = 1)
    (p : Fin 3 → ℂ) (hp0 : p 0 = ((ε * (G.factor * R) : ℝ) : ℂ))
    (hchain : ∀ k : Fin 2, ∀ τ ∈ Ioc (0 : ℝ) 1, p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (k : Fin 2) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    let d := p k.succ - p k.castSucc;
    let ζ := p k.castSucc + (τ : ℂ) * d;
    ζ + (u : ℂ) * (p k.succ - ζ) ∈ G.domain upper q R ∧
      q / 256 ≤ ‖ζ + (u : ℂ) * (p k.succ - ζ)‖ := by
  intro d ζ
  have hcombo : τ + u * (1 - τ) ∈ Icc (0 : ℝ) 1 := convex_combo_mem_Icc hτ hu
  have heq : ζ + (u : ℂ) * (p k.succ - ζ) = p k.castSucc + ((τ + u * (1 - τ) : ℝ) : ℂ) * d := by
    dsimp [ζ, d]
    push_cast
    ring
  rw [heq]
  refine ⟨chain_segment_domain G hG upper q R hq hR ε hε p hp0 hchain k (τ + u * (1 - τ)) hcombo,
    le_of_lt (chain_segment_norm_gt G hG upper q R hq hR ε hε p hp0 hchain k (τ + u * (1 - τ)) hcombo)⟩

private lemma chain_log_bound (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) (p : Fin 3 → ℂ) (hp0 : p 0 = ((ε * (G.factor * R) : ℝ) : ℂ))
    (w : ℂ) (hp2 : p 2 = w)
    (hchain : ∀ k : Fin 2, ∀ τ ∈ Ioc (0 : ℝ) 1, p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (k : Fin 2) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let d := p k.succ - p k.castSucc;
    let S := if k = 0 then ‖p 2 - p 1‖ else 0;
    let s := (1 - τ) * ‖d‖ + S;
    let ζ := p k.castSucc + (τ : ℂ) * d;
    ‖G.logarithm upper q R w - G.logarithm upper q R ζ‖ ≤ 256 * s / q ∧
      (G.logarithm upper q R w - G.logarithm upper q R ζ).re = Real.log ‖w‖ - Real.log ‖ζ‖ := by
  intro d S s ζ
  have hq_pos : 0 < q := by
    have : 1 < G.threshold := G.threshold_large
    linarith
  have hr_pos : 0 < q / 256 := by linarith
  fin_cases k
  · dsimp [d, S, s, ζ]
    have hsub_len : ‖p 1 - (p 0 + (τ : ℂ) * (p 1 - p 0))‖ = (1 - τ) * ‖p 1 - p 0‖ := by
      have : p 1 - (p 0 + (τ : ℂ) * (p 1 - p 0)) = ((1 - τ : ℝ) : ℂ) * (p 1 - p 0) := by
        push_cast
        ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ.2])]
    have hseg0 : ∀ u ∈ Icc (0 : ℝ) 1, (p 0 + (τ : ℂ) * (p 1 - p 0)) + (u : ℂ) * (p 1 - (p 0 + (τ : ℂ) * (p 1 - p 0))) ∈ G.domain upper q R :=
      fun u hu => (chain_leg_subsegment_domain G hG upper q R hq hR ε hε p hp0 hchain 0 τ hτ u hu).1
    have hfar0 : ∀ u ∈ Icc (0 : ℝ) 1, q / 256 ≤ ‖(p 0 + (τ : ℂ) * (p 1 - p 0)) + (u : ℂ) * (p 1 - (p 0 + (τ : ℂ) * (p 1 - p 0)))‖ :=
      fun u hu => (chain_leg_subsegment_domain G hG upper q R hq hR ε hε p hp0 hchain 0 τ hτ u hu).2
    have hlog0 := residual_log_segment G upper q R hq hR hr_pos hseg0 hfar0
    rw [hsub_len] at hlog0
    have hdiv0 : (1 - τ) * ‖p 1 - p 0‖ / (q / 256) = 256 * ((1 - τ) * ‖p 1 - p 0‖) / q := by
      have : q ≠ 0 := by linarith
      field_simp
    rw [hdiv0] at hlog0
    have hτ0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hseg1 : ∀ u ∈ Icc (0 : ℝ) 1, p 1 + (u : ℂ) * (p 2 - p 1) ∈ G.domain upper q R := by
      intro u hu
      have := (chain_leg_subsegment_domain G hG upper q R hq hR ε hε p hp0 hchain 1 0 hτ0 u hu).1
      dsimp at this
      simp only [zero_mul, add_zero] at this
      exact this
    have hfar1 : ∀ u ∈ Icc (0 : ℝ) 1, q / 256 ≤ ‖p 1 + (u : ℂ) * (p 2 - p 1)‖ := by
      intro u hu
      have := (chain_leg_subsegment_domain G hG upper q R hq hR ε hε p hp0 hchain 1 0 hτ0 u hu).2
      dsimp at this
      simp only [zero_mul, add_zero] at this
      exact this
    have hlog1 := residual_log_segment G upper q R hq hR hr_pos hseg1 hfar1
    have hdiv1 : ‖p 2 - p 1‖ / (q / 256) = 256 * ‖p 2 - p 1‖ / q := by
      have : q ≠ 0 := by linarith
      field_simp
    rw [hdiv1] at hlog1
    have hsum : G.logarithm upper q R (p 2) - G.logarithm upper q R (p 0 + (τ : ℂ) * (p 1 - p 0)) =
        (G.logarithm upper q R (p 2) - G.logarithm upper q R (p 1)) +
        (G.logarithm upper q R (p 1) - G.logarithm upper q R (p 0 + (τ : ℂ) * (p 1 - p 0))) := by ring
    rw [← hp2]
    constructor
    · rw [hsum]
      calc ‖(G.logarithm upper q R (p 2) - G.logarithm upper q R (p 1)) +
              (G.logarithm upper q R (p 1) - G.logarithm upper q R (p 0 + (τ : ℂ) * (p 1 - p 0)))‖
        _ ≤ ‖G.logarithm upper q R (p 2) - G.logarithm upper q R (p 1)‖ +
            ‖G.logarithm upper q R (p 1) - G.logarithm upper q R (p 0 + (τ : ℂ) * (p 1 - p 0))‖ := norm_add_le _ _
        _ ≤ 256 * ‖p 2 - p 1‖ / q + 256 * ((1 - τ) * ‖p 1 - p 0‖) / q := add_le_add hlog1.1 hlog0.1
        _ = 256 * ((1 - τ) * ‖p 1 - p 0‖ + ‖p 2 - p 1‖) / q := by ring
    · rw [← Complex.sub_re, hsum, Complex.add_re, hlog1.2, hlog0.2]
      ring
  · dsimp [d, S, s, ζ]
    have hsub_len : ‖p 2 - (p 1 + (τ : ℂ) * (p 2 - p 1))‖ = (1 - τ) * ‖p 2 - p 1‖ := by
      have : p 2 - (p 1 + (τ : ℂ) * (p 2 - p 1)) = ((1 - τ : ℝ) : ℂ) * (p 2 - p 1) := by
        push_cast
        ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ.2])]
    have hseg1 : ∀ u ∈ Icc (0 : ℝ) 1, (p 1 + (τ : ℂ) * (p 2 - p 1)) + (u : ℂ) * (p 2 - (p 1 + (τ : ℂ) * (p 2 - p 1))) ∈ G.domain upper q R :=
      fun u hu => (chain_leg_subsegment_domain G hG upper q R hq hR ε hε p hp0 hchain 1 τ hτ u hu).1
    have hfar1 : ∀ u ∈ Icc (0 : ℝ) 1, q / 256 ≤ ‖(p 1 + (τ : ℂ) * (p 2 - p 1)) + (u : ℂ) * (p 2 - (p 1 + (τ : ℂ) * (p 2 - p 1)))‖ :=
      fun u hu => (chain_leg_subsegment_domain G hG upper q R hq hR ε hε p hp0 hchain 1 τ hτ u hu).2
    have hlog1 := residual_log_segment G upper q R hq hR hr_pos hseg1 hfar1
    rw [hsub_len] at hlog1
    have hdiv1 : (1 - τ) * ‖p 2 - p 1‖ / (q / 256) = 256 * ((1 - τ) * ‖p 2 - p 1‖) / q := by
      have : q ≠ 0 := by linarith
      field_simp
    rw [hdiv1] at hlog1
    rw [← hp2]
    constructor
    · calc ‖G.logarithm upper q R (p 2) - G.logarithm upper q R (p 1 + (τ : ℂ) * (p 2 - p 1))‖
        _ ≤ 256 * ((1 - τ) * ‖p 2 - p 1‖) / q := hlog1.1
        _ = 256 * ((1 - τ) * ‖p 2 - p 1‖ + 0) / q := by ring
    · exact hlog1.2

private lemma chain_mobius_bound (Δ : ℤ) (θ₁ : ℝ) (hθ₁ : 8192 ≤ θ₁) (γ : ℂ) (q : ℝ) (hq_pos : 0 < q)
    (hγ : θ₁ * ‖γ‖ ≤ q) {s : ℝ} (hs : 0 ≤ s) {Ldiff : ℂ} (hL : ‖Ldiff‖ ≤ 256 * s / q) :
    |((Δ : ℂ) * γ * Ldiff).re| ≤ |(Δ : ℝ)| * s / 32 := by
  have h1 : |((Δ : ℂ) * γ * Ldiff).re| ≤ ‖(Δ : ℂ) * γ * Ldiff‖ := Complex.abs_re_le_norm _
  have h2 : ‖(Δ : ℂ) * γ * Ldiff‖ = |(Δ : ℝ)| * ‖γ‖ * ‖Ldiff‖ := by
    simp only [norm_mul, Complex.norm_intCast]
  have hγ_le : ‖γ‖ ≤ q / θ₁ := by
    have : 0 < θ₁ := by linarith
    exact (le_div_iff₀ this).mpr (by linarith [hγ])
  have h3 : ‖γ‖ * ‖Ldiff‖ ≤ (q / θ₁) * (256 * s / q) :=
    mul_le_mul hγ_le hL (norm_nonneg _) (by positivity)
  have h4 : (q / θ₁) * (256 * s / q) = 256 * s / θ₁ := by
    have : q ≠ 0 := ne_of_gt hq_pos
    field_simp
  have h5 : 256 * s / θ₁ ≤ s / 32 := by
    have : 256 * s / θ₁ ≤ 256 * s / 8192 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num) hθ₁
    linarith
  calc |((Δ : ℂ) * γ * Ldiff).re|
    _ ≤ |(Δ : ℝ)| * ‖γ‖ * ‖Ldiff‖ := by rw [← h2]; exact h1
    _ = |(Δ : ℝ)| * (‖γ‖ * ‖Ldiff‖) := by ring
    _ ≤ |(Δ : ℝ)| * (s / 32) := by
      have hΔ_nonneg : 0 ≤ |(Δ : ℝ)| := abs_nonneg _
      have : ‖γ‖ * ‖Ldiff‖ ≤ s / 32 := by linarith [h3, h4, h5]
      exact mul_le_mul_of_nonneg_left this hΔ_nonneg
    _ = |(Δ : ℝ)| * s / 32 := by ring

private lemma chain_power_ratio_bound (Δ : ℤ) (κ K θ₁ q : ℝ) (hK : 0 ≤ K)
    (hθ₁ : 8192 * K ≤ θ₁) (hq : θ₁ < q) (hκ : |κ| ≤ K * |(Δ : ℝ)|)
    {s : ℝ} (hs : 0 ≤ s) {Ldiff : ℂ} (hL : ‖Ldiff‖ ≤ 256 * s / q) :
    |((κ : ℂ) * Ldiff).re| ≤ |(Δ : ℝ)| * s / 32 := by
  have h1 : |((κ : ℂ) * Ldiff).re| ≤ ‖(κ : ℂ) * Ldiff‖ := Complex.abs_re_le_norm _
  have h2 : ‖(κ : ℂ) * Ldiff‖ = |κ| * ‖Ldiff‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h3 : |κ| * ‖Ldiff‖ ≤ (K * |(Δ : ℝ)|) * (256 * s / q) := by
    apply mul_le_mul hκ hL (norm_nonneg _)
    have : 0 ≤ |(Δ : ℝ)| := abs_nonneg _
    nlinarith
  have hq_pos : 0 < q := by
    have : 0 ≤ 8192 * K := by linarith
    linarith
  have h4 : (K * |(Δ : ℝ)|) * (256 * s / q) = |(Δ : ℝ)| * s * (256 * K / q) := by ring
  have h5 : 256 * K / q ≤ (1 : ℝ) / 32 := by
    by_cases hK0 : K = 0
    · subst hK0; simp
    · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
      have : 8192 * K < q := by linarith
      rw [div_le_iff₀ hq_pos]
      linarith
  calc |((κ : ℂ) * Ldiff).re|
    _ ≤ |κ| * ‖Ldiff‖ := by rw [← h2]; exact h1
    _ ≤ |(Δ : ℝ)| * s * (256 * K / q) := by linarith [h3, h4]
    _ ≤ |(Δ : ℝ)| * s * (1 / 32) := by
      have : 0 ≤ |(Δ : ℝ)| * s := mul_nonneg (abs_nonneg _) hs
      exact mul_le_mul_of_nonneg_left h5 this
    _ = |(Δ : ℝ)| * s / 32 := by ring

private lemma chain_dist_le_s (p : Fin 3 → ℂ) (w : ℂ) (hp2 : p 2 = w)
    (k : Fin 2) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let d := p k.succ - p k.castSucc;
    let S := if k = 0 then ‖p 2 - p 1‖ else 0;
    let s := (1 - τ) * ‖d‖ + S;
    let ζ := p k.castSucc + (τ : ℂ) * d;
    0 ≤ s ∧ ‖w - ζ‖ ≤ s ∧ ‖ζ - w‖ ≤ s := by
  intro d S s ζ
  have hs_nonneg : 0 ≤ s := by
    dsimp [s, S]
    have : 0 ≤ (1 - τ) * ‖d‖ := mul_nonneg (by linarith [hτ.2]) (norm_nonneg _)
    split_ifs with h0
    · exact add_nonneg this (norm_nonneg _)
    · linarith
  have hdist : ‖w - ζ‖ ≤ s := by
    fin_cases k
    · dsimp [d, S, s, ζ]
      have hdecomp : w - (p 0 + (τ : ℂ) * (p 1 - p 0)) = (p 2 - p 1) + ((1 - τ : ℝ) : ℂ) * (p 1 - p 0) := by
        rw [← hp2]
        push_cast
        ring
      rw [hdecomp]
      calc ‖(p 2 - p 1) + ((1 - τ : ℝ) : ℂ) * (p 1 - p 0)‖
        _ ≤ ‖p 2 - p 1‖ + ‖((1 - τ : ℝ) : ℂ) * (p 1 - p 0)‖ := norm_add_le _ _
        _ = ‖p 2 - p 1‖ + (1 - τ) * ‖p 1 - p 0‖ := by
          congr 1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ.2])]
        _ = (1 - τ) * ‖p 1 - p 0‖ + ‖p 2 - p 1‖ := by ring
    · dsimp [d, S, s, ζ]
      have hdecomp : w - (p 1 + (τ : ℂ) * (p 2 - p 1)) = ((1 - τ : ℝ) : ℂ) * (p 2 - p 1) := by
        rw [← hp2]
        push_cast
        ring
      rw [hdecomp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ.2])]
      linarith
  have hdist' : ‖ζ - w‖ ≤ s := by
    rw [norm_sub_rev]
    exact hdist
  exact ⟨hs_nonneg, hdist, hdist'⟩

private lemma log_modulus_diff_le {w ζ : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hw : 1 / 256 < ‖w‖) (hζ : 1 / 256 < ‖ζ‖) (hdist : ‖w - ζ‖ ≤ s) :
    |Real.log ‖ζ‖ - Real.log ‖w‖| ≤ Real.log (1 + 256 * s) := by
  have hw_pos : 0 < ‖w‖ := by linarith
  have hζ_pos : 0 < ‖ζ‖ := by linarith
  have hdiff : |‖ζ‖ - ‖w‖| ≤ s := by
    have := abs_norm_sub_norm_le ζ w
    have hd' : ‖ζ - w‖ ≤ s := by rw [norm_sub_rev]; exact hdist
    linarith
  rcases le_total ‖w‖ ‖ζ‖ with hle | hle
  · have h_ratio : ‖ζ‖ / ‖w‖ ≤ 1 + 256 * s := by
      have : ‖ζ‖ - ‖w‖ ≤ s := by linarith [(le_abs_self _).trans hdiff]
      have : ‖ζ‖ ≤ ‖w‖ + s := by linarith
      calc ‖ζ‖ / ‖w‖
        _ ≤ (‖w‖ + s) / ‖w‖ := div_le_div_of_nonneg_right (by linarith) hw_pos.le
        _ = 1 + s / ‖w‖ := by rw [add_div, div_self (ne_of_gt hw_pos)]
        _ ≤ 1 + s / (1 / 256) := by
          have : 1 / 256 ≤ ‖w‖ := le_of_lt hw
          have : s / ‖w‖ ≤ s / (1 / 256) := div_le_div_of_nonneg_left hs (by norm_num) this
          linarith
        _ = 1 + 256 * s := by ring
    have hlog_pos : 0 ≤ Real.log ‖ζ‖ - Real.log ‖w‖ := by
      rw [sub_nonneg]
      exact Real.log_le_log hw_pos hle
    rw [abs_of_nonneg hlog_pos]
    rw [← Real.log_div (ne_of_gt hζ_pos) (ne_of_gt hw_pos)]
    exact Real.log_le_log (by positivity) h_ratio
  · have h_ratio : ‖w‖ / ‖ζ‖ ≤ 1 + 256 * s := by
      have : ‖w‖ - ‖ζ‖ ≤ s := by
        have : -(‖ζ‖ - ‖w‖) ≤ s := (neg_le_abs _).trans hdiff
        linarith
      have : ‖w‖ ≤ ‖ζ‖ + s := by linarith
      calc ‖w‖ / ‖ζ‖
        _ ≤ (‖ζ‖ + s) / ‖ζ‖ := div_le_div_of_nonneg_right (by linarith) hζ_pos.le
        _ = 1 + s / ‖ζ‖ := by rw [add_div, div_self (ne_of_gt hζ_pos)]
        _ ≤ 1 + s / (1 / 256) := by
          have : 1 / 256 ≤ ‖ζ‖ := le_of_lt hζ
          have : s / ‖ζ‖ ≤ s / (1 / 256) := div_le_div_of_nonneg_left hs (by norm_num) this
          linarith
        _ = 1 + 256 * s := by ring
    have hlog_neg : Real.log ‖ζ‖ - Real.log ‖w‖ ≤ 0 := by
      rw [sub_nonpos]
      exact Real.log_le_log hζ_pos hle
    rw [abs_of_nonpos hlog_neg]
    rw [neg_sub, ← Real.log_div (ne_of_gt hw_pos) (ne_of_gt hζ_pos)]
    exact Real.log_le_log (by positivity) h_ratio

private lemma log_one_add_mul_le {s c : ℝ} (hs : 0 ≤ s) (hc : 1 ≤ c) :
    Real.log (1 + 256 * s) ≤ Real.log c + 256 * s / c := by
  have hc_pos : 0 < c := by linarith
  have h_exp := Real.add_one_le_exp (256 * s / c)
  rw [add_comm] at h_exp
  have h1 : 1 + 256 * s ≤ c * Real.exp (256 * s / c) := by
    calc 1 + 256 * s
      _ ≤ c + 256 * s := by linarith
      _ = c * (1 + 256 * s / c) := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt hc_pos)]
      _ ≤ c * Real.exp (256 * s / c) := mul_le_mul_of_nonneg_left h_exp (by linarith)
  have hpos1 : 0 < 1 + 256 * s := by linarith
  have hlog := Real.log_le_log hpos1 h1
  rw [Real.log_mul (ne_of_gt hc_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
  exact hlog

private lemma kappa_mul_div_c_le (Δ : ℤ) (hΔ : Δ ≠ 0) (κ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    let c := max 1 (8192 * |κ| / |(Δ : ℝ)|);
    |κ| * (256 * s / c) ≤ |(Δ : ℝ)| * s / 32 := by
  intro c
  have hΔ_pos : 0 < |(Δ : ℝ)| := by
    have : (Δ : ℝ) ≠ 0 := by exact_mod_cast hΔ
    exact abs_pos.mpr this
  by_cases hκ0 : κ = 0
  · subst hκ0
    simp
    positivity
  · have hc_ge : 8192 * |κ| / |(Δ : ℝ)| ≤ c := le_max_right _ _
    have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
    have h8192 : 8192 * |κ| ≤ c * |(Δ : ℝ)| := (div_le_iff₀ hΔ_pos).mp hc_ge
    have hdiv : |κ| / c ≤ |(Δ : ℝ)| / 8192 := by
      rw [div_le_iff₀ hc_pos]
      rw [div_mul_eq_mul_div]
      rw [le_div_iff₀ (by norm_num)]
      linarith
    calc |κ| * (256 * s / c)
      _ = (|κ| / c) * (256 * s) := by ring
      _ ≤ (|(Δ : ℝ)| / 8192) * (256 * s) := mul_le_mul_of_nonneg_right hdiv (by linarith)
      _ = |(Δ : ℝ)| * s / 32 := by ring

private lemma continuousOn_logarithm (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) :
    ContinuousOn (G.logarithm upper q R) (G.domain upper q R) := fun w hw =>
  (G.derivative upper q R w hq hR hw).continuousAt.continuousWithinAt

private lemma continuousOn_integrating_factor (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R)
    (Δ : ℤ) (κ : ℝ) (γ : ℂ) (f : ℂ → ℂ) (hf : ContinuousOn f (G.domain upper q R)) :
    ContinuousOn (fun w => Complex.exp ((Δ : ℂ) * (w + γ * G.logarithm upper q R w) +
      (κ : ℂ) * G.logarithm upper q R w) * f w) (G.domain upper q R) := by
  have hlog := continuousOn_logarithm G upper q R hq hR
  have hlin : ContinuousOn (fun w : ℂ => w + γ * G.logarithm upper q R w) (G.domain upper q R) :=
    continuousOn_id.add (continuousOn_const.mul hlog)
  have hΦ : ContinuousOn (fun w => (Δ : ℂ) * (w + γ * G.logarithm upper q R w) +
      (κ : ℂ) * G.logarithm upper q R w) (G.domain upper q R) :=
    (continuousOn_const.mul hlin).add (continuousOn_const.mul hlog)
  have hexp : ContinuousOn (fun w => Complex.exp ((Δ : ℂ) * (w + γ * G.logarithm upper q R w) +
      (κ : ℂ) * G.logarithm upper q R w)) (G.domain upper q R) :=
    fun w hw => (Complex.continuous_exp.continuousAt).comp_continuousWithinAt (hΦ w hw)
  exact hexp.mul hf

private lemma leg_contribution_bound (Δ : ℤ) (hΔ : Δ ≠ 0) (M A_case ℓ S : ℝ)
    (hM : 0 ≤ M) (hA : 0 ≤ A_case) (hℓ : 0 ≤ ℓ) (hS : 0 ≤ S) :
    let c := (3 / 16 : ℝ) * |(Δ : ℝ)|;
    let g := fun τ : ℝ => M * A_case * Real.exp (-c * ((1 - τ) * ℓ + S));
    ℓ * ∫ τ in (0 : ℝ)..1, g τ ≤ (16 / 3) * M * A_case / |(Δ : ℝ)| := by
  intro c g
  have hΔ_pos : 0 < |(Δ : ℝ)| := by
    have : (Δ : ℝ) ≠ 0 := by exact_mod_cast hΔ
    exact abs_pos.mpr this
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have h_int : (∫ τ in (0 : ℝ)..1, g τ) = (M * A_case) * ∫ τ in (0 : ℝ)..1, Real.exp (-c * ((1 - τ) * ℓ + S)) := by
    dsimp [g]
    exact intervalIntegral.integral_const_mul (M * A_case) _
  rw [h_int]
  have h_assoc : ℓ * ((M * A_case) * ∫ τ in (0 : ℝ)..1, Real.exp (-c * ((1 - τ) * ℓ + S))) =
      (M * A_case) * (ℓ * ∫ τ in (0 : ℝ)..1, Real.exp (-c * ((1 - τ) * ℓ + S))) := by ring
  rw [h_assoc]
  have h_leg := leg_exp_integral_with_shift_le hc_pos hℓ hS
  have h_c_inv : 1 / c = (16 / 3) / |(Δ : ℝ)| := by
    dsimp [c]
    have : (3 : ℝ) ≠ 0 := by norm_num
    have : (16 : ℝ) ≠ 0 := by norm_num
    have : |(Δ : ℝ)| ≠ 0 := ne_of_gt hΔ_pos
    field_simp
  rw [h_c_inv] at h_leg
  have hMA_nonneg : 0 ≤ M * A_case := mul_nonneg hM hA
  calc (M * A_case) * (ℓ * ∫ τ in (0 : ℝ)..1, Real.exp (-c * ((1 - τ) * ℓ + S)))
    _ ≤ (M * A_case) * ((16 / 3) / |(Δ : ℝ)|) := mul_le_mul_of_nonneg_left h_leg hMA_nonneg
    _ = (16 / 3) * M * A_case / |(Δ : ℝ)| := by ring

private lemma residualStartVertex_eq (G : AdditiveLateralGeometry) (R : ℝ) (Δ : ℤ) :
    residualStartVertex G R Δ = (((if 0 < Δ then (-1 : ℝ) else 1) * (G.factor * R) : ℝ) : ℂ) := by
  unfold residualStartVertex residualLeftVertex residualRightVertex
  split_ifs
  · push_cast; ring
  · push_cast; ring

/- Proof sketch. Take `θ₀ := 8192 * (1 + K) + 2`, `C₀ := 16`, and
`J Δ κ _ _ := if |κ| ≤ K |Δ| then 16 / |Δ| else 16 * A / |Δ|` with
`A := (max 1 (8192 * |κ| / |Δ|)) ^ |κ|` (`Real.rpow`). Fix a polygon target `w`, the sign
`ε := if 0 < Δ then -1 else 1` (so `ε factor R` is `residualStartVertex G R Δ`), and the chain `p` of
`residual_polygon_chain`. With `Φ w := Δ (w + γ L w) + κ L w` and `H := exp Φ · t`
(`residual_integrating_factor`; `H (p 0) = 0`), `t w = Σ_{k<2} exp (-Φ w) (H (p (k+1)) - H (p k))`.
For `ζ` on leg `k`, let `s` be the chain length from `ζ` to `w`. Then:
(a) `-Δ re (w - ζ) ≤ -|Δ| s / 4` (legs move away from the start vertex, `‖d‖ ≤ 4 |re d|`, and do
not pass `w`); (b) points of the polygon have modulus `> q/256` (if `|re ζ| < q/16` the obstacle
line gives `|im ζ| > q/256`), so `‖L w - L ζ‖ ≤ 256 s / q` and
`|re (Δ γ (L w - L ζ))| ≤ |Δ| s / 32` by `θ₁ ‖γ‖ ≤ q` (`residual_log_segment` on each leg);
(c) `re (κ (L w - L ζ)) = κ (log ‖w‖ - log ‖ζ‖)`, at most `|Δ| s / 32` when `|κ| ≤ K |Δ|`
(same bound, `θ₁ ≥ 8192 K`), and at most `|κ| log (1 + 256 s)` always, with
`(1 + 256 s) ^ |κ| ≤ A exp (|Δ| s / 32)` (`1 + x ≤ c exp (x / c)` for `c ≥ 1`).
So `‖exp (Φ ζ - Φ w)‖ ≤ exp (-(3/16) |Δ| s)` (ratio case) or `A exp (-(3/16) |Δ| s)`. The weight is
`1` on the polygon and at the vertex (its excess there is `0`), so `‖f ζ‖ ≤ M`. By
`residual_leg_integral` with `g τ = M exp (-(3/16) |Δ| ((1 - τ) ℓ_k + S_{k+1}))` (`ℓ_k` the leg length,
`S_{k+1}` the later length) each leg contributes at most `(16/3) M / |Δ|`; two legs give `J`. -/
/-- At targets in the polygon, the zero-data inverse of the lateral transport operator is
bounded by `C₀ / |Δ|` when the power is at most `K |Δ|`, and by a finite constant depending
only on `Δ` and the power otherwise, uniformly in the side, the clocks and the anchor.
Source: `06-additive.tex:215–228,333–347`. -/
theorem residual_kernel_polygon (K : ℝ) (hK : 0 ≤ K) : ∃ C₀ θ₀ : ℝ, 0 < C₀ ∧ 1 < θ₀ ∧
    ∃ J : ℤ → ℝ → ℝ → ℝ → ℝ, ∀ (Δ : ℤ) (κ lamL lamR : ℝ), Δ ≠ 0 → 0 ≤ lamL → 0 ≤ lamR →
      0 ≤ J Δ κ lamL lamR ∧ (|κ| ≤ K * |(Δ : ℝ)| → J Δ κ lamL lamR ≤ C₀ / |(Δ : ℝ)|) ∧
      ∀ θ₁, θ₀ ≤ θ₁ → ∀ G : AdditiveLateralGeometry, StandardGeometry G → θ₁ ≤ G.threshold →
        ResidualKernelBoundOn G θ₁ Δ κ lamL lamR (J Δ κ lamL lamR)
          (fun upper q R => additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) := by
  refine ⟨16, 8192 * (1 + K) + 2, by norm_num, by linarith [hK], ?_⟩
  let A := fun (Δ : ℤ) (κ : ℝ) => Real.rpow (max 1 (8192 * |κ| / |(Δ : ℝ)|)) |κ|
  let J := fun (Δ : ℤ) (κ _ _ : ℝ) =>
    if |κ| ≤ K * |(Δ : ℝ)| then 16 / |(Δ : ℝ)| else 16 * A Δ κ / |(Δ : ℝ)|
  refine ⟨J, ?_⟩
  intro Δ κ lamL lamR hΔ _ _
  have hΔ_pos : 0 < |(Δ : ℝ)| := by
    have : (Δ : ℝ) ≠ 0 := by exact_mod_cast hΔ
    exact abs_pos.mpr this
  have hA_pos : ∀ Δ' κ', 0 ≤ A Δ' κ' := by
    intro Δ' κ'
    dsimp [A]
    have hc_pos : 0 < max 1 (8192 * |κ'| / |(Δ' : ℝ)|) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact (Real.rpow_pos_of_pos hc_pos _).le
  have hJ_nonneg : 0 ≤ J Δ κ lamL lamR := by
    dsimp [J]
    split_ifs
    · positivity
    · have : 0 ≤ 16 * A Δ κ := mul_nonneg (by norm_num) (hA_pos Δ κ)
      exact div_nonneg this (by positivity)
  have hJ_ratio : |κ| ≤ K * |(Δ : ℝ)| → J Δ κ lamL lamR ≤ 16 / |(Δ : ℝ)| := by
    intro hratio
    dsimp [J]
    exact le_of_eq (if_pos hratio)
  refine ⟨hJ_nonneg, hJ_ratio, ?_⟩
  intro θ₁ hθ₁ G hG hθG
  unfold ResidualKernelBoundOn
  intro upper q R hq hR γ hγ t f M hf_cont hf_bound ht_deriv ht_zero w _ hw_poly
  have hq_pos : 0 < q := by
    have := G.threshold_large
    linarith
  have hθ₁_lt_q : θ₁ < q := lt_of_le_of_lt hθG hq
  have hθ₁_ge : 8192 ≤ θ₁ := by linarith [hK, hθ₁]
  have hwt_w : residualWeight G upper q R lamL lamR w = 1 :=
    residualWeight_of_polygon G upper q R lamL lamR w hw_poly
  rw [hwt_w, mul_one]
  have hw_dom : w ∈ G.domain upper q R := by
    unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
    exact Or.inl (Or.inl hw_poly)
  have hM_nonneg : 0 ≤ M := by
    have := hf_bound w hw_dom
    rw [hwt_w] at this
    linarith [norm_nonneg (f w)]
  let A_case := if |κ| ≤ K * |(Δ : ℝ)| then 1 else A Δ κ
  have hA_case_nonneg : 0 ≤ A_case := by
    dsimp [A_case]
    split_ifs
    · norm_num
    · exact hA_pos Δ κ
  let ε : ℝ := if 0 < Δ then -1 else 1
  have hε_cases : ε = -1 ∨ ε = 1 := by
    dsimp [ε]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hε_eq : ε = if 0 < Δ then -1 else 1 := rfl
  obtain ⟨p, hp0, hp2, hchain_all⟩ :=
    residual_polygon_chain G hG upper q R hq hR ε hε_cases w hw_poly
  have hchain_legs : ∀ k : Fin 2, ε * (p k.succ - p k.castSucc).re ≤ 0 ∧
      ‖p k.succ - p k.castSucc‖ ≤ 4 * |(p k.succ - p k.castSucc).re| ∧
      ε * (w - p k.succ).re ≤ 0 := fun k => (hchain_all k).2
  have hchain_seg : ∀ k : Fin 2, ∀ τ ∈ Ioc (0 : ℝ) 1, p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := fun k => (hchain_all k).1
  let Φ := fun z : ℂ => (Δ : ℂ) * (z + γ * G.logarithm upper q R z) + (κ : ℂ) * G.logarithm upper q R z
  let H := fun z : ℂ => Complex.exp (Φ z) * t z
  have hH_deriv : ∀ z ∈ G.domain upper q R, HasDerivAt H (Complex.exp (Φ z) * f z) z :=
    fun z hz => residual_integrating_factor G upper q R hq hR Δ κ γ t f ht_deriv z hz
  have hH_cont : ContinuousOn (fun z => Complex.exp (Φ z) * f z) (G.domain upper q R) :=
    continuousOn_integrating_factor G upper q R hq hR Δ κ γ f hf_cont
  have hstart : residualStartVertex G R Δ = ((ε * (G.factor * R) : ℝ) : ℂ) := residualStartVertex_eq G R Δ
  have hp0_start : p 0 = residualStartVertex G R Δ := by rw [hp0, ← hstart]
  have hH_p0 : H (p 0) = 0 := by dsimp [H]; rw [hp0_start, ht_zero, mul_zero]
  have hH_p2 : H (p 2) = Complex.exp (Φ w) * t w := by dsimp [H]; rw [hp2]
  have htel : (∑ k : Fin 2, (H (p k.succ) - H (p k.castSucc))) = Complex.exp (Φ w) * t w := by
    rw [Fin.sum_univ_two]
    change (H (p (1 : Fin 3)) - H (p 0)) + (H (p (2 : Fin 3)) - H (p (1 : Fin 3))) = Complex.exp (Φ w) * t w
    rw [hH_p0, hH_p2]
    ring
  have htw : t w = ∑ k : Fin 2, Complex.exp (- Φ w) * (H (p k.succ) - H (p k.castSucc)) := by
    have hmul : Complex.exp (- Φ w) * (Complex.exp (Φ w) * t w) = t w := by
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [← hmul, ← htel, Finset.mul_sum]
  have hnorm_tw : ‖t w‖ ≤ ∑ k : Fin 2, ‖Complex.exp (- Φ w) * (H (p k.succ) - H (p k.castSucc))‖ := by
    rw [htw]
    exact norm_sum_le _ _
  have hbound_leg : ∀ k : Fin 2,
      ‖Complex.exp (- Φ w) * (H (p k.succ) - H (p k.castSucc))‖ ≤ (16 / 3) * M * A_case / |(Δ : ℝ)| := by
    intro k
    let d := p k.succ - p k.castSucc
    let S := if k = 0 then ‖p 2 - p 1‖ else 0
    let c := (3 / 16 : ℝ) * |(Δ : ℝ)|
    let g := fun τ : ℝ => M * A_case * Real.exp (-c * ((1 - τ) * ‖d‖ + S))
    have hg_cont : ContinuousOn g (Icc 0 1) := by
      have h1 : Continuous (fun τ : ℝ => -c * ((1 - τ) * ‖d‖ + S)) :=
        continuous_const.mul (((continuous_const.sub continuous_id).mul_const _).add continuous_const)
      have h2 : Continuous (fun τ : ℝ => Real.exp (-c * ((1 - τ) * ‖d‖ + S))) := Real.continuous_exp.comp h1
      have h3 : Continuous g := continuous_const.mul h2
      exact h3.continuousOn
    have hseg_dom : ∀ τ ∈ Icc (0 : ℝ) 1, p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈ G.domain upper q R :=
      fun τ hτ => chain_segment_domain G hG upper q R hq hR ε hε_cases p hp0 hchain_seg k τ hτ
    have hg_bound : ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖Complex.exp (Φ (p k.castSucc + (τ : ℂ) * d) - Φ w)‖ *
        ‖f (p k.castSucc + (τ : ℂ) * d)‖ ≤ g τ := by
      intro τ hτ
      let ζ := p k.castSucc + (τ : ℂ) * d
      let s := (1 - τ) * ‖d‖ + S
      have hs_data := chain_dist_le_s p w hp2 k τ hτ
      have hs_nonneg : 0 ≤ s := hs_data.1
      have hdist_wζ : ‖w - ζ‖ ≤ s := hs_data.2.1
      have hζ_dom : ζ ∈ G.domain upper q R := hseg_dom τ hτ
      have hf_ζ := hf_bound ζ hζ_dom
      have hwt_ζ : residualWeight G upper q R lamL lamR ζ = 1 := by
        by_cases hτpos : 0 < τ
        · have := hchain_seg k τ ⟨hτpos, hτ.2⟩
          exact residualWeight_of_polygon G upper q R lamL lamR ζ this
        · have hτ0 : τ = 0 := by linarith [hτ.1]
          subst hτ0
          dsimp [ζ]
          simp only [zero_mul, add_zero]
          fin_cases k
          · dsimp
            rw [hp0_start]
            exact residualWeight_start_vertex G hG upper q R lamL lamR hq hR Δ
          · dsimp
            have heq : p 1 = p (0 : Fin 2).castSucc + ((1 : ℝ) : ℂ) * (p (0 : Fin 2).succ - p (0 : Fin 2).castSucc) := by
              push_cast
              ring
            have h1_in : p 1 ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
              rw [heq]
              exact hchain_seg 0 1 (by constructor <;> norm_num)
            exact residualWeight_of_polygon G upper q R lamL lamR (p 1) h1_in
      rw [hwt_ζ, mul_one] at hf_ζ
      have hdecay := chain_decay_re Δ hΔ ε hε_cases hε_eq p w hp2 hchain_legs k τ hτ
      have hlog_bound := chain_log_bound G hG upper q R hq hR ε hε_cases p hp0 w hp2 hchain_seg k τ hτ
      have hL_norm : ‖G.logarithm upper q R w - G.logarithm upper q R ζ‖ ≤ 256 * s / q := hlog_bound.1
      have hL_re : (G.logarithm upper q R w - G.logarithm upper q R ζ).re = Real.log ‖w‖ - Real.log ‖ζ‖ := hlog_bound.2
      have hmobius := chain_mobius_bound Δ θ₁ hθ₁_ge γ q hq_pos hγ hs_nonneg hL_norm
      have hpow_re : ((κ : ℂ) * (G.logarithm upper q R w - G.logarithm upper q R ζ)).re =
          κ * (Real.log ‖w‖ - Real.log ‖ζ‖) := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hL_re]
      have hre_diff : (Φ ζ - Φ w).re = - (Δ : ℝ) * (w.re - ζ.re) -
          ((Δ : ℂ) * γ * (G.logarithm upper q R w - G.logarithm upper q R ζ)).re -
          ((κ : ℂ) * (G.logarithm upper q R w - G.logarithm upper q R ζ)).re := by
        have hΦ_diff : Φ ζ - Φ w = - (((Δ : ℝ) : ℂ) * (w - ζ)) -
            (Δ : ℂ) * γ * (G.logarithm upper q R w - G.logarithm upper q R ζ) -
            (κ : ℂ) * (G.logarithm upper q R w - G.logarithm upper q R ζ) := by
          dsimp [Φ, ζ]
          ring
        rw [hΦ_diff]
        rw [Complex.sub_re, Complex.sub_re]
        congr 1
        congr 1
        rw [Complex.neg_re]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re]
        ring
      have hdecay_sub : (w - (p k.castSucc + (τ : ℂ) * d)).re = w.re - ζ.re := Complex.sub_re w _
      have hdecay_re : - (Δ : ℝ) * (w.re - ζ.re) ≤ - |(Δ : ℝ)| * s / 4 := by
        rw [← hdecay_sub]
        exact hdecay
      have hexp_le : Real.exp (Φ ζ - Φ w).re ≤ A_case * Real.exp (-c * s) := by
        by_cases hratio : |κ| ≤ K * |(Δ : ℝ)|
        · have hpow := chain_power_ratio_bound Δ κ K θ₁ q hK (by linarith [hK, hθ₁]) hθ₁_lt_q hratio hs_nonneg hL_norm
          have hre_le : (Φ ζ - Φ w).re ≤ -c * s := by
            rw [hre_diff]
            dsimp [c]
            linarith [hdecay_re, (neg_le_abs _).trans hmobius, (neg_le_abs _).trans hpow]
          dsimp [A_case]
          rw [if_pos hratio, one_mul]
          exact Real.exp_le_exp.mpr hre_le
        · have hw_gt : 1 / 256 < ‖w‖ := by
            have := polygon_norm_gt G hG upper q R hq w hw_poly
            have : 1 / 256 < q / 256 := by linarith
            linarith
          have hζ_gt : 1 / 256 < ‖ζ‖ := by
            have := chain_segment_norm_gt G hG upper q R hq hR ε hε_cases p hp0 hchain_seg k τ hτ
            have : 1 / 256 < q / 256 := by linarith
            linarith
          have hlog_mod := log_modulus_diff_le hs_nonneg hw_gt hζ_gt hdist_wζ
          have hterm_pow : - ((κ : ℂ) * (G.logarithm upper q R w - G.logarithm upper q R ζ)).re ≤
              |κ| * Real.log (1 + 256 * s) := by
            rw [hpow_re]
            have : κ * (Real.log ‖w‖ - Real.log ‖ζ‖) = - (κ * (Real.log ‖ζ‖ - Real.log ‖w‖)) := by ring
            rw [this, neg_neg]
            calc κ * (Real.log ‖ζ‖ - Real.log ‖w‖)
              _ ≤ |κ * (Real.log ‖ζ‖ - Real.log ‖w‖)| := le_abs_self _
              _ = |κ| * |Real.log ‖ζ‖ - Real.log ‖w‖| := abs_mul _ _
              _ ≤ |κ| * Real.log (1 + 256 * s) := mul_le_mul_of_nonneg_left hlog_mod (abs_nonneg _)
          let c_max := max 1 (8192 * |κ| / |(Δ : ℝ)|)
          have hc_max_ge1 : 1 ≤ c_max := le_max_left 1 _
          have hlog_one_add := log_one_add_mul_le hs_nonneg hc_max_ge1
          have hkappa_c := kappa_mul_div_c_le Δ hΔ κ hs_nonneg
          dsimp at hkappa_c
          have hpow_decay : - ((κ : ℂ) * (G.logarithm upper q R w - G.logarithm upper q R ζ)).re ≤
              |κ| * Real.log c_max + |(Δ : ℝ)| * s / 32 := by
            calc - ((κ : ℂ) * (G.logarithm upper q R w - G.logarithm upper q R ζ)).re
              _ ≤ |κ| * Real.log (1 + 256 * s) := hterm_pow
              _ ≤ |κ| * (Real.log c_max + 256 * s / c_max) := mul_le_mul_of_nonneg_left hlog_one_add (abs_nonneg _)
              _ = |κ| * Real.log c_max + |κ| * (256 * s / c_max) := by ring
              _ ≤ |κ| * Real.log c_max + |(Δ : ℝ)| * s / 32 := by linarith [hkappa_c]
          have hre_le : (Φ ζ - Φ w).re ≤ |κ| * Real.log c_max - (3 / 16 : ℝ) * |(Δ : ℝ)| * s := by
            rw [hre_diff]
            linarith [hdecay_re, (neg_le_abs _).trans hmobius, hpow_decay]
          dsimp [A_case, A]
          rw [if_neg hratio]
          have hc_pos : 0 < c_max := lt_of_lt_of_le (by norm_num) hc_max_ge1
          have hrpow_eq : c_max ^ |κ| = Real.exp (|κ| * Real.log c_max) := by
            rw [Real.rpow_def_of_pos hc_pos, mul_comm]
          calc Real.exp (Φ ζ - Φ w).re
            _ ≤ Real.exp (|κ| * Real.log c_max - (3 / 16 : ℝ) * |(Δ : ℝ)| * s) := Real.exp_le_exp.mpr hre_le
            _ = Real.exp (|κ| * Real.log c_max) * Real.exp (- c * s) := by
              have : |κ| * Real.log c_max - (3 / 16 : ℝ) * |(Δ : ℝ)| * s = |κ| * Real.log c_max + (- c * s) := by dsimp [c]; ring
              rw [this, Real.exp_add]
            _ = c_max ^ |κ| * Real.exp (- c * s) := by rw [← hrpow_eq]
      have hnorm_exp : ‖Complex.exp (Φ ζ - Φ w)‖ = Real.exp (Φ ζ - Φ w).re := Complex.norm_exp _
      rw [hnorm_exp]
      calc Real.exp (Φ ζ - Φ w).re * ‖f ζ‖
        _ ≤ (A_case * Real.exp (-c * s)) * M :=
          mul_le_mul hexp_le hf_ζ (norm_nonneg _) (mul_nonneg hA_case_nonneg (Real.exp_pos _).le)
        _ = g τ := by dsimp [g, s]; ring
    have hleg_int := residual_leg_integral hH_deriv hH_cont hseg_dom (Φ w) hg_cont hg_bound
    have hS_nonneg : 0 ≤ S := by
      dsimp [S]
      split_ifs with h0
      · exact norm_nonneg _
      · linarith
    have hcontrib := leg_contribution_bound Δ hΔ M A_case ‖d‖ S hM_nonneg hA_case_nonneg (norm_nonneg _) hS_nonneg
    exact hleg_int.trans hcontrib
  have hsum_le : (∑ k : Fin 2, ‖Complex.exp (- Φ w) * (H (p k.succ) - H (p k.castSucc))‖) ≤
      J Δ κ lamL lamR * M := by
    calc (∑ k : Fin 2, ‖Complex.exp (- Φ w) * (H (p k.succ) - H (p k.castSucc))‖)
      _ ≤ ∑ _k : Fin 2, (16 / 3) * M * A_case / |(Δ : ℝ)| := Finset.sum_le_sum (fun k _ => hbound_leg k)
      _ = 2 * ((16 / 3) * M * A_case / |(Δ : ℝ)|) := by rw [Fin.sum_univ_two]; ring
      _ = (32 / 3) * M * A_case / |(Δ : ℝ)| := by ring
      _ ≤ 16 * M * A_case / |(Δ : ℝ)| := by
        have h32 : (32 / 3 : ℝ) ≤ 16 := by norm_num
        have h_nonneg : 0 ≤ M * A_case / |(Δ : ℝ)| := by
          have : 0 ≤ M * A_case := mul_nonneg hM_nonneg hA_case_nonneg
          exact div_nonneg this (by positivity)
        calc (32 / 3 : ℝ) * M * A_case / |(Δ : ℝ)|
          _ = (32 / 3 : ℝ) * (M * A_case / |(Δ : ℝ)|) := by ring
          _ ≤ 16 * (M * A_case / |(Δ : ℝ)|) := mul_le_mul_of_nonneg_right h32 h_nonneg
          _ = 16 * M * A_case / |(Δ : ℝ)| := by ring
      _ = J Δ κ lamL lamR * M := by
        dsimp [J, A_case]
        split_ifs <;> ring
  exact hnorm_tw.trans hsum_le

end Hilbert16.AdditiveB
