import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ChargeDescriptionDeriv
import Hilbert16.Blueprint.Controls
/-!
# Kernel pieces with a ratio cap

The kernel pieces of `ChargeDescriptionDeriv.lean` (one prefactor of one charge of a charge
description, with its analytic, Gevrey, anchor-retirement and formal-retirement estimates), with
the fringe read only where the ratio argument stays within a fixed factor of its actual size,
`‖ζ 0‖ ^ d * R < cap * ‖q‖`, as in `AdditiveChargeDescription`. This file: the structure, the
pieces of a description, sums, restriction and scaling.
Source: `06-additive.tex:1077–1078,1197–1208`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom)

namespace WordJets

open Hilbert16.AdditiveA
open scoped BigOperators

/-- A kernel tuple `(fringe, formal, infinite)` for one `(upper, n, π)` with the estimates of a
charge description, the fringe estimates read where `‖ζ 0‖ ^ d * R < cap * ‖q‖`. -/
structure CapPiece (a d : ℕ) (radius : ℝ) (inner : Set ℂ)
    (room : Set (ComplexSpace a)) (spread cap : ℝ) where
  fringe : ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ
  formal : ℕ → ℕ → (Fin 5 → ℕ) → ComplexSpace a → ℂ
  infinite : ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ
  fringe_analytic : ∀ j (R : ℝ),
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => fringe j R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius ∧ p.2.2 ∈ room ∧
        ‖p.2.1 0‖ ^ d * R < cap * ‖p.1‖}
  fringe_gevrey : ∃ G : ℝ, 0 < G ∧
    ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 radius →
        w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
          ‖fringe j R q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)
  formal_analytic : ∀ jQ jq κ, AnalyticOnNhd ℂ (formal jQ jq κ) room
  formal_bound : ∃ G : ℝ, 0 < G ∧
    ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ room,
      ‖formal jQ jq κ w‖ ≤
        G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i)
  inner_formal : ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 radius →
      w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖fringe jQ R q ζ w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ => formal jQ jq κ w) ζ * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))
  infinite_analytic : ∀ jQ α,
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => infinite jQ α p.1 p.2.1 p.2.2)
      (inner ×ˢ Metric.ball 0 radius ×ˢ room)
  infinite_anchor : ∃ G : ℝ, 0 < G ∧ ∀ N : ℕ, ∃ constant : ℝ,
    0 < constant ∧ ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 (radius / 2) →
      w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
        ‖fringe jQ R q ζ w - chargeProfileSum N (infinite jQ) q ζ w‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)
  infinite_formal : ∀ (α : Fin 2 → ℕ), ∃ G proportion₀ : ℝ, 0 < G ∧
    0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ζ' ∈ Metric.ball 0 radius → w ∈ room →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖infinite jQ α q ζ' w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ' => formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
                ζ' * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))

/-- The `inner_formal` clause of a capped kernel piece, for given kernels. -/
abbrev CapPiece.InnerFormalProp {a : ℕ} (d : ℕ) (radius : ℝ) (inner : Set ℂ)
    (room : Set (ComplexSpace a)) (spread cap : ℝ)
    (fringe : ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (formal : ℕ → ℕ → (Fin 5 → ℕ) → ComplexSpace a → ℂ) : Prop :=
  ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 radius →
      w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖fringe jQ R q ζ w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ => formal jQ jq κ w) ζ * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))

/-- The `infinite_anchor` clause of a capped kernel piece, for given kernels. -/
abbrev CapPiece.InfiniteAnchorProp {a : ℕ} (d : ℕ) (radius : ℝ) (inner : Set ℂ)
    (room : Set (ComplexSpace a)) (spread cap : ℝ)
    (fringe : ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (infinite : ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ) : Prop :=
  ∃ G : ℝ, 0 < G ∧ ∀ N : ℕ, ∃ constant : ℝ,
    0 < constant ∧ ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 (radius / 2) →
      w ∈ room → ‖ζ 0‖ ^ d * R < cap * ‖q‖ →
        ‖fringe jQ R q ζ w - chargeProfileSum N (infinite jQ) q ζ w‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)

/-- The kernel piece of one prefactor of one charge of a capped charge description. -/
def CapPiece.ofBase {a d : ℕ} {radius spread cap : ℝ}
    {clocks : Bool → Set (ℂ × ℂ)} {inner : Bool → Set ℂ} {room : Set (ComplexSpace a)}
    {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (B : AdditiveChargeDescription d radius clocks inner room spread cap F)
    (upper : Bool) (n : ℕ) (π : ℤ × ℤ × ℕ × ℕ) :
    CapPiece a d radius (inner upper) room spread cap where
  fringe := B.fringe upper n π
  formal := B.formal upper n π
  infinite := B.infinite upper n π
  fringe_analytic := B.fringe_analytic upper n π
  fringe_gevrey := B.fringe_gevrey upper n π
  formal_analytic := B.formal_analytic upper n π
  formal_bound := B.formal_bound upper n π
  inner_formal := B.inner_formal upper n π
  infinite_analytic := B.infinite_analytic upper n π
  infinite_anchor := B.infinite_anchor upper n π
  infinite_formal := B.infinite_formal upper n π

def CapPiece.zero {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hr : 0 < radius) (hsp : 0 < spread) :
    CapPiece a d radius inner room spread cap where
  fringe _ _ _ _ _ := 0
  formal _ _ _ _ := 0
  infinite _ _ _ _ _ := 0
  fringe_analytic _ _ := analyticOnNhd_const
  fringe_gevrey := ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ => by simp only [norm_zero]; positivity⟩
  formal_analytic _ _ _ := analyticOnNhd_const
  formal_bound := ⟨1, one_pos, fun _ _ _ _ _ => by simp only [norm_zero]; positivity⟩
  inner_formal := ⟨1, 1, one_pos, one_pos, fun _ _ _ =>
    ⟨1, 1, one_pos, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      simp only [chargeSeries, zero_mul, tsum_zero, Finset.sum_const_zero, sub_self, norm_zero]
      positivity⟩⟩
  infinite_analytic _ _ := analyticOnNhd_const
  infinite_anchor := ⟨1, one_pos, fun _ =>
    ⟨1, one_pos, fun _ R q _ _ _ hqR _ _ _ => by
      have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
      simp only [chargeProfileSum, zero_mul, Finset.sum_const_zero, sub_self, norm_zero]
      positivity⟩⟩
  infinite_formal _ := ⟨1, 1, one_pos, one_pos, fun _ _ _ =>
    ⟨1, 1, one_pos, one_pos, fun _ _ _ _ _ _ _ _ _ _ => by
      simp only [chargeSeries, zero_mul, tsum_zero, Finset.sum_const_zero, sub_self, norm_zero]
      positivity⟩⟩

lemma CapPiece.formal_summable {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hr : 0 < radius)
    (P : CapPiece a d radius inner room spread cap) (jQ jq : ℕ)
    {ζ : Fin 5 → ℂ} (hζ : ζ ∈ Metric.ball 0 radius) {w : ComplexSpace a} (hw : w ∈ room) :
    Summable (fun κ => P.formal jQ jq κ w * chargeMonomial ζ κ) := by
  obtain ⟨G, hG, hfb⟩ := P.formal_bound
  exact chargeSeries_summable
    (by positivity : 0 ≤ G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
    (by positivity : 0 < 2 * radius) (by linarith : radius < 2 * radius) hζ
    (fun κ => hfb jQ jq κ w hw)

lemma CapPiece.formal_tail_summable {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hr : 0 < radius)
    (P : CapPiece a d radius inner room spread cap) (jQ jq : ℕ) (α : Fin 2 → ℕ)
    {ζ' : Fin 3 → ℂ} (hζ' : ζ' ∈ Metric.ball 0 radius) {w : ComplexSpace a} (hw : w ∈ room) :
    Summable (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w * chargeMonomial ζ' κ') := by
  obtain ⟨G, hG, hfb⟩ := P.formal_bound
  let C : ℝ := G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
    (2 * radius) ^ (α 0 + α 1)
  have hC : 0 ≤ C := by positivity
  refine chargeSeries_summable (C := C) hC (by positivity : 0 < 2 * radius)
    (by linarith : radius < 2 * radius) hζ' fun κ' => ?_
  have hb := hfb jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w hw
  rw [sum_embedTail, pow_add (2 * radius), ← div_div] at hb
  exact hb

def CapPiece.add {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hr : 0 < radius) (hsp : 0 < spread)
    (P₁ P₂ : CapPiece a d radius inner room spread cap) :
    CapPiece a d radius inner room spread cap where
  fringe j R q ζ w := P₁.fringe j R q ζ w + P₂.fringe j R q ζ w
  formal jQ jq κ w := P₁.formal jQ jq κ w + P₂.formal jQ jq κ w
  infinite jQ α q ζ' w := P₁.infinite jQ α q ζ' w + P₂.infinite jQ α q ζ' w
  fringe_analytic j R := (P₁.fringe_analytic j R).add (P₂.fringe_analytic j R)
  fringe_gevrey := by
    obtain ⟨G₁, hG₁, hb₁⟩ := P₁.fringe_gevrey
    obtain ⟨G₂, hG₂, hb₂⟩ := P₂.fringe_gevrey
    let M := max G₁ G₂
    have hM : 0 < M := lt_max_of_lt_left hG₁
    refine ⟨2 * M, by positivity, fun j R q ζ w hq hqR hζ hw hcap => ?_⟩
    have h1 := hb₁ j R q ζ w hq hqR hζ hw hcap
    have h2 := hb₂ j R q ζ w hq hqR hζ hw hcap
    have hG₁M : G₁ ^ (j + 1) ≤ M ^ (j + 1) := pow_le_pow_left₀ hG₁.le (le_max_left _ _) _
    have hG₂M : G₂ ^ (j + 1) ≤ M ^ (j + 1) := pow_le_pow_left₀ hG₂.le (le_max_right _ _) _
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      rw [pow_succ]; have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith
    calc ‖P₁.fringe j R q ζ w + P₂.fringe j R q ζ w‖
        ≤ ‖P₁.fringe j R q ζ w‖ + ‖P₂.fringe j R q ζ w‖ := norm_add_le _ _
      _ ≤ (G₁ ^ (j + 1) + G₂ ^ (j + 1)) * (j.factorial : ℝ) := by linarith
      _ ≤ (2 * M ^ (j + 1)) * (j.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ ((2 : ℝ) ^ (j + 1) * M ^ (j + 1)) * (j.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2pow (by positivity))
            (Nat.cast_nonneg _)
      _ = (2 * M) ^ (j + 1) * (j.factorial : ℝ) := by rw [mul_pow]
  formal_analytic jQ jq κ := (P₁.formal_analytic jQ jq κ).add (P₂.formal_analytic jQ jq κ)
  formal_bound := by
    obtain ⟨G₁, hG₁, hb₁⟩ := P₁.formal_bound
    obtain ⟨G₂, hG₂, hb₂⟩ := P₂.formal_bound
    let M := max G₁ G₂
    have hM : 0 < M := lt_max_of_lt_left hG₁
    refine ⟨2 * M, by positivity, fun jQ jq κ w hw => ?_⟩
    have h1 := hb₁ jQ jq κ w hw
    have h2 := hb₂ jQ jq κ w hw
    have hG₁M : G₁ ^ (jQ + jq + 1) ≤ M ^ (jQ + jq + 1) :=
      pow_le_pow_left₀ hG₁.le (le_max_left _ _) _
    have hG₂M : G₂ ^ (jQ + jq + 1) ≤ M ^ (jQ + jq + 1) :=
      pow_le_pow_left₀ hG₂.le (le_max_right _ _) _
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (jQ + jq + 1) := by
      rw [pow_succ]; have : (1 : ℝ) ≤ (2 : ℝ) ^ (jQ + jq) := one_le_pow₀ (by norm_num); linarith
    have hfac_nn : 0 ≤ (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i) := by
      positivity
    calc ‖P₁.formal jQ jq κ w + P₂.formal jQ jq κ w‖
        ≤ ‖P₁.formal jQ jq κ w‖ + ‖P₂.formal jQ jq κ w‖ := norm_add_le _ _
      _ ≤ (G₁ ^ (jQ + jq + 1) + G₂ ^ (jQ + jq + 1)) *
            ((jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i)) := by
          have : G₁ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
                (2 * radius) ^ (∑ i, κ i) +
              G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
                (2 * radius) ^ (∑ i, κ i) =
              (G₁ ^ (jQ + jq + 1) + G₂ ^ (jQ + jq + 1)) *
                ((jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i)) := by ring
          linarith
      _ ≤ (2 * M) ^ (jQ + jq + 1) *
            ((jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i)) := by
          refine mul_le_mul_of_nonneg_right ?_ hfac_nn
          calc G₁ ^ (jQ + jq + 1) + G₂ ^ (jQ + jq + 1)
              ≤ 2 * M ^ (jQ + jq + 1) := by linarith
            _ ≤ (2 : ℝ) ^ (jQ + jq + 1) * M ^ (jQ + jq + 1) :=
                mul_le_mul_of_nonneg_right h2pow (by positivity)
            _ = (2 * M) ^ (jQ + jq + 1) := (mul_pow _ _ _).symm
      _ = (2 * M) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i) := by ring
  inner_formal := by
    obtain ⟨G₁, p₀₁, hG₁, hp₀₁, hif₁⟩ := P₁.inner_formal
    obtain ⟨G₂, p₀₂, hG₂, hp₀₂, hif₂⟩ := P₂.inner_formal
    refine ⟨max G₁ G₂, min p₀₁ p₀₂, lt_max_of_lt_left hG₁, lt_min hp₀₁ hp₀₂,
      fun p hp hp_le => ?_⟩
    obtain ⟨d₁, C₁, hd₁, hC₁, hb₁⟩ := hif₁ p hp (hp_le.trans (min_le_left _ _))
    obtain ⟨d₂, C₂, hd₂, hC₂, hb₂⟩ := hif₂ p hp (hp_le.trans (min_le_right _ _))
    let d := min d₁ d₂
    let G := max G₁ G₂
    refine ⟨d, C₁ + C₂, lt_min hd₁ hd₂, add_pos hC₁ hC₂,
      fun jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2 => ?_⟩
    have hsum_eq : (∑ jq ∈ Finset.range J,
          chargeSeries (fun κ => P₁.formal jQ jq κ w + P₂.formal jQ jq κ w) ζ * q⁻¹ ^ jq) =
        (∑ jq ∈ Finset.range J, chargeSeries (fun κ => P₁.formal jQ jq κ w) ζ * q⁻¹ ^ jq) +
        (∑ jq ∈ Finset.range J, chargeSeries (fun κ => P₂.formal jQ jq κ w) ζ * q⁻¹ ^ jq) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun jq _ => ?_
      rw [chargeSeries_add (P₁.formal_summable hr jQ jq hζ hw) (P₂.formal_summable hr jQ jq hζ hw),
        add_mul]
    have hsplit : (P₁.fringe jQ R q ζ w + P₂.fringe jQ R q ζ w) -
          (∑ jq ∈ Finset.range J,
            chargeSeries (fun κ => P₁.formal jQ jq κ w + P₂.formal jQ jq κ w) ζ * q⁻¹ ^ jq) =
        (P₁.fringe jQ R q ζ w -
          ∑ jq ∈ Finset.range J, chargeSeries (fun κ => P₁.formal jQ jq κ w) ζ * q⁻¹ ^ jq) +
        (P₂.fringe jQ R q ζ w -
          ∑ jq ∈ Finset.range J, chargeSeries (fun κ => P₂.formal jQ jq κ w) ζ * q⁻¹ ^ jq) := by
      rw [hsum_eq]; ring
    rw [hsplit]
    have h1 := hb₁ jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2
    have h2 := hb₂ jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2
    have hexp₁ : Real.exp (-(d₁ * ‖q‖)) ≤ Real.exp (-(d * ‖q‖)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)))
    have hexp₂ : Real.exp (-(d₂ * ‖q‖)) ≤ Real.exp (-(d * ‖q‖)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg q)))
    have hG₁G : G₁ ^ (jQ + 1) ≤ G ^ (jQ + 1) := pow_le_pow_left₀ hG₁.le (le_max_left _ _) _
    have hG₂G : G₂ ^ (jQ + 1) ≤ G ^ (jQ + 1) := pow_le_pow_left₀ hG₂.le (le_max_right _ _) _
    have term₁ : C₁ * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d₁ * ‖q‖)) ≤
        C₁ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
      refine mul_le_mul ?_ hexp₁ (Real.exp_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₁G hC₁.le) (Nat.cast_nonneg _)
    have term₂ : C₂ * G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d₂ * ‖q‖)) ≤
        C₂ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
      refine mul_le_mul ?_ hexp₂ (Real.exp_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₂G hC₂.le) (Nat.cast_nonneg _)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (C₁ + C₂) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
          have : C₁ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) +
              C₂ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) =
              (C₁ + C₂) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring
          linarith
  infinite_analytic jQ α := (P₁.infinite_analytic jQ α).add (P₂.infinite_analytic jQ α)
  infinite_anchor := by
    obtain ⟨G₁, hG₁, ha₁⟩ := P₁.infinite_anchor
    obtain ⟨G₂, hG₂, ha₂⟩ := P₂.infinite_anchor
    let G := max G₁ G₂
    refine ⟨G, lt_max_of_lt_left hG₁, fun N => ?_⟩
    obtain ⟨C₁, hC₁, hb₁⟩ := ha₁ N
    obtain ⟨C₂, hC₂, hb₂⟩ := ha₂ N
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun jQ R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
    have hprof : chargeProfileSum N (fun α q' ζ' w' =>
          P₁.infinite jQ α q' ζ' w' + P₂.infinite jQ α q' ζ' w') q ζ w =
        chargeProfileSum N (P₁.infinite jQ) q ζ w +
        chargeProfileSum N (P₂.infinite jQ) q ζ w := by
      unfold chargeProfileSum
      simp only [add_mul, Finset.sum_add_distrib]
    have hsplit : (P₁.fringe jQ R q ζ w + P₂.fringe jQ R q ζ w) -
          chargeProfileSum N (fun α q' ζ' w' =>
            P₁.infinite jQ α q' ζ' w' + P₂.infinite jQ α q' ζ' w') q ζ w =
        (P₁.fringe jQ R q ζ w - chargeProfileSum N (P₁.infinite jQ) q ζ w) +
        (P₂.fringe jQ R q ζ w - chargeProfileSum N (P₂.infinite jQ) q ζ w) := by
      rw [hprof]; ring
    rw [hsplit]
    have h1 := hb₁ jQ R q ζ w hq hqR hζ hw hcap
    have h2 := hb₂ jQ R q ζ w hq hqR hζ hw hcap
    have htail_nn : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N := by positivity
    have hG₁G : G₁ ^ (jQ + 1) ≤ G ^ (jQ + 1) := pow_le_pow_left₀ hG₁.le (le_max_left _ _) _
    have hG₂G : G₂ ^ (jQ + 1) ≤ G ^ (jQ + 1) := pow_le_pow_left₀ hG₂.le (le_max_right _ _) _
    have term₁ : C₁ * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) ≤
        C₁ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
      refine mul_le_mul_of_nonneg_right ?_ htail_nn
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₁G hC₁.le) (Nat.cast_nonneg _)
    have term₂ : C₂ * G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) ≤
        C₂ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
      refine mul_le_mul_of_nonneg_right ?_ htail_nn
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₂G hC₂.le) (Nat.cast_nonneg _)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (C₁ + C₂) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
          have : C₁ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) +
              C₂ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) =
              (C₁ + C₂) * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
                (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by ring
          linarith
  infinite_formal α := by
    obtain ⟨G₁, p₀₁, hG₁, hp₀₁, hif₁⟩ := P₁.infinite_formal α
    obtain ⟨G₂, p₀₂, hG₂, hp₀₂, hif₂⟩ := P₂.infinite_formal α
    refine ⟨max G₁ G₂, min p₀₁ p₀₂, lt_max_of_lt_left hG₁, lt_min hp₀₁ hp₀₂,
      fun p hp hp_le => ?_⟩
    obtain ⟨d₁, C₁, hd₁, hC₁, hb₁⟩ := hif₁ p hp (hp_le.trans (min_le_left _ _))
    obtain ⟨d₂, C₂, hd₂, hC₂, hb₂⟩ := hif₂ p hp (hp_le.trans (min_le_right _ _))
    let d := min d₁ d₂
    let G := max G₁ G₂
    refine ⟨d, C₁ + C₂, lt_min hd₁ hd₂, add_pos hC₁ hC₂,
      fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
    have hsum_eq : (∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' =>
            P₁.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w +
            P₂.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) =
        (∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' => P₁.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) +
        (∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' => P₂.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun jq _ => ?_
      rw [chargeSeries_add (P₁.formal_tail_summable hr jQ jq α hζ' hw)
        (P₂.formal_tail_summable hr jQ jq α hζ' hw), add_mul]
    have hsplit : (P₁.infinite jQ α q ζ' w + P₂.infinite jQ α q ζ' w) -
          (∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' =>
              P₁.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w +
              P₂.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) =
        (P₁.infinite jQ α q ζ' w -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' => P₁.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) +
        (P₂.infinite jQ α q ζ' w -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' => P₂.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) := by
      rw [hsum_eq]; ring
    rw [hsplit]
    have h1 := hb₁ jQ q ζ' w hq hζ' hw J hJ1 hJ2
    have h2 := hb₂ jQ q ζ' w hq hζ' hw J hJ1 hJ2
    have hexp₁ : Real.exp (-(d₁ * ‖q‖)) ≤ Real.exp (-(d * ‖q‖)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)))
    have hexp₂ : Real.exp (-(d₂ * ‖q‖)) ≤ Real.exp (-(d * ‖q‖)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg q)))
    have hG₁G : G₁ ^ (jQ + 1) ≤ G ^ (jQ + 1) := pow_le_pow_left₀ hG₁.le (le_max_left _ _) _
    have hG₂G : G₂ ^ (jQ + 1) ≤ G ^ (jQ + 1) := pow_le_pow_left₀ hG₂.le (le_max_right _ _) _
    have term₁ : C₁ * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d₁ * ‖q‖)) ≤
        C₁ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
      refine mul_le_mul ?_ hexp₁ (Real.exp_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₁G hC₁.le) (Nat.cast_nonneg _)
    have term₂ : C₂ * G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d₂ * ‖q‖)) ≤
        C₂ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
      refine mul_le_mul ?_ hexp₂ (Real.exp_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₂G hC₂.le) (Nat.cast_nonneg _)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (C₁ + C₂) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
          have : C₁ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) +
              C₂ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) =
              (C₁ + C₂) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring
          linarith

def CapPiece.listSum {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hr : 0 < radius) (hsp : 0 < spread) :
    List (CapPiece a d radius inner room spread cap) → CapPiece a d radius inner room spread cap
  | [] => CapPiece.zero hr hsp
  | P :: rest => CapPiece.add hr hsp P (CapPiece.listSum hr hsp rest)

lemma CapPiece.listSum_fringe {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hr : 0 < radius) (hsp : 0 < spread)
    (L : List (CapPiece a d radius inner room spread cap))
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (CapPiece.listSum hr hsp L).fringe j R q ζ w =
      (L.map (fun P => P.fringe j R q ζ w)).sum := by
  induction L with
  | nil => rfl
  | cons P rest ih =>
    simp only [CapPiece.listSum, List.map_cons, List.sum_cons, ← ih]
    rfl

def CapPiece.mono {a d : ℕ} {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' cap cap' : ℝ}
    (hr' : 0 < radius') (hr_le : radius' ≤ radius)
    (hin : inner' ⊆ inner) (hrm : room' ⊆ room)
    (hsp' : 0 < spread') (hsp_le : spread' ≤ spread) (hcap_le : cap' ≤ cap)
    (P : CapPiece a d radius inner room spread cap) :
    CapPiece a d radius' inner' room' spread' cap' where
  fringe := P.fringe
  formal := P.formal
  infinite := P.infinite
  fringe_analytic j R := (P.fringe_analytic j R).mono fun p hp => by
    have hR : 0 < R := pos_of_norm_lt_mul hsp' hp.2.1
    exact ⟨hin hp.1, hp.2.1.trans_le (mul_le_mul_of_nonneg_right hsp_le hR.le),
      Metric.ball_subset_ball hr_le hp.2.2.1, hrm hp.2.2.2.1,
      hp.2.2.2.2.trans_le (mul_le_mul_of_nonneg_right hcap_le (norm_nonneg _))⟩
  fringe_gevrey := by
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    refine ⟨G, hG, fun j R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp' hqR
    exact hb j R q ζ w (hin hq) (hqR.trans_le (mul_le_mul_of_nonneg_right hsp_le hR.le))
      (Metric.ball_subset_ball hr_le hζ) (hrm hw)
      (hcap.trans_le (mul_le_mul_of_nonneg_right hcap_le (norm_nonneg _)))
  formal_analytic jQ jq κ := (P.formal_analytic jQ jq κ).mono hrm
  formal_bound := by
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    refine ⟨G, hG, fun jQ jq κ w hw => (hb jQ jq κ w (hrm hw)).trans ?_⟩
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  inner_formal := by
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.inner_formal
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, C, hd, hC, fun jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2 => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp' hqR
    exact hb jQ R q ζ w (hin hq) (hqR.trans_le (mul_le_mul_of_nonneg_right hsp_le hR.le))
      (Metric.ball_subset_ball hr_le hζ) (hrm hw)
      (hcap.trans_le (mul_le_mul_of_nonneg_right hcap_le (norm_nonneg _))) J hJ1 hJ2
  infinite_analytic jQ α := (P.infinite_analytic jQ α).mono
    (Set.prod_mono hin (Set.prod_mono (Metric.ball_subset_ball hr_le) hrm))
  infinite_anchor := by
    obtain ⟨G, hG, ha⟩ := P.infinite_anchor
    refine ⟨G, hG, fun N => ?_⟩
    obtain ⟨C, hC, hb⟩ := ha N
    refine ⟨C, hC, fun jQ R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp' hqR
    exact hb jQ R q ζ w (hin hq) (hqR.trans_le (mul_le_mul_of_nonneg_right hsp_le hR.le))
      (Metric.ball_subset_ball (by linarith) hζ) (hrm hw)
      (hcap.trans_le (mul_le_mul_of_nonneg_right hcap_le (norm_nonneg _)))
  infinite_formal α := by
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.infinite_formal α
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, C, hd, hC, fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
    exact hb jQ q ζ' w (hin hq) (Metric.ball_subset_ball hr_le hζ') (hrm hw) J hJ1 hJ2

def CapPiece.scale {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hsp : 0 < spread) (c₀ c₁ : ℂ)
    (P : CapPiece a d radius inner room spread cap) :
    CapPiece a d radius inner room spread cap where
  fringe j R q ζ w := (c₀ + c₁ * (j : ℂ)) * P.fringe j R q ζ w
  formal jQ jq κ w := (c₀ + c₁ * (jQ : ℂ)) * P.formal jQ jq κ w
  infinite jQ α q ζ' w := (c₀ + c₁ * (jQ : ℂ)) * P.infinite jQ α q ζ' w
  fringe_analytic j R := analyticOnNhd_const.mul (P.fringe_analytic j R)
  fringe_gevrey := by
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    let M : ℝ := 1 + ‖c₀‖ + ‖c₁‖
    have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg c₀, norm_nonneg c₁]
    refine ⟨2 * M * G, by positivity, fun j R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hsc : ‖c₀ + c₁ * (j : ℂ)‖ ≤ (2 * M) ^ (j + 1) := by
      calc ‖c₀ + c₁ * (j : ℂ)‖
          ≤ ‖c₀‖ + ‖c₁‖ * (j : ℝ) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, Complex.norm_natCast]
        _ ≤ M * ((j + 1 : ℕ) : ℝ) := by
            push_cast; dsimp [M]
            nlinarith [norm_nonneg c₀, norm_nonneg c₁, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        _ ≤ M ^ (j + 1) * (2 : ℝ) ^ (j + 1) := by
            refine mul_le_mul ?_ (nat_le_two_pow (j + 1)) (Nat.cast_nonneg _) (by positivity)
            exact le_self_pow₀ hM1 (Nat.succ_ne_zero j)
        _ = (2 * M) ^ (j + 1) := (mul_pow M 2 (j + 1)).symm.trans (by rw [mul_comm M 2])
    rw [norm_mul]
    calc ‖c₀ + c₁ * (j : ℂ)‖ * ‖P.fringe j R q ζ w‖
        ≤ (2 * M) ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) :=
          mul_le_mul hsc (hb j R q ζ w hq hqR hζ hw hcap) (norm_nonneg _) (by positivity)
      _ = ((2 * M) ^ (j + 1) * G ^ (j + 1)) * (j.factorial : ℝ) := by ring
      _ = (2 * M * G) ^ (j + 1) * (j.factorial : ℝ) := by rw [← mul_pow]
  formal_analytic jQ jq κ := analyticOnNhd_const.mul (P.formal_analytic jQ jq κ)
  formal_bound := by
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    let M : ℝ := 1 + ‖c₀‖ + ‖c₁‖
    have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg c₀, norm_nonneg c₁]
    have h2M1 : 1 ≤ 2 * M := by linarith
    refine ⟨2 * M * G, by positivity, fun jQ jq κ w hw => ?_⟩
    have hsc : ‖c₀ + c₁ * (jQ : ℂ)‖ ≤ (2 * M) ^ (jQ + jq + 1) := by
      calc ‖c₀ + c₁ * (jQ : ℂ)‖
          ≤ ‖c₀‖ + ‖c₁‖ * (jQ : ℝ) := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast]
        _ ≤ M * ((jQ + 1 : ℕ) : ℝ) := by
            push_cast; dsimp [M]
            nlinarith [norm_nonneg c₀, norm_nonneg c₁, (Nat.cast_nonneg jQ : (0 : ℝ) ≤ jQ)]
        _ ≤ M ^ (jQ + 1) * (2 : ℝ) ^ (jQ + 1) := by
            refine mul_le_mul (le_self_pow₀ hM1 (Nat.succ_ne_zero jQ))
              (nat_le_two_pow (jQ + 1)) (Nat.cast_nonneg _) (by positivity)
        _ = (2 * M) ^ (jQ + 1) := (mul_pow M 2 (jQ + 1)).symm.trans (by rw [mul_comm M 2])
        _ ≤ (2 * M) ^ (jQ + jq + 1) := pow_le_pow_right₀ h2M1 (by omega)
    rw [norm_mul]
    calc ‖c₀ + c₁ * (jQ : ℂ)‖ * ‖P.formal jQ jq κ w‖
        ≤ (2 * M) ^ (jQ + jq + 1) *
            (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
              (2 * radius) ^ (∑ i, κ i)) :=
          mul_le_mul hsc (hb jQ jq κ w hw) (norm_nonneg _) (by positivity)
      _ = ((2 * M) ^ (jQ + jq + 1) * G ^ (jQ + jq + 1)) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i) := by ring
      _ = (2 * M * G) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i) := by rw [← mul_pow]
  inner_formal := by
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.inner_formal
    let M : ℝ := 1 + ‖c₀‖ + ‖c₁‖
    refine ⟨2 * G, p₀, by positivity, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M * C, hd, by dsimp [M]; positivity, fun jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2 => ?_⟩
    have hfactor : (c₀ + c₁ * (jQ : ℂ)) * P.fringe jQ R q ζ w -
          (∑ jq ∈ Finset.range J,
            chargeSeries (fun κ => (c₀ + c₁ * (jQ : ℂ)) * P.formal jQ jq κ w) ζ * q⁻¹ ^ jq) =
        (c₀ + c₁ * (jQ : ℂ)) * (P.fringe jQ R q ζ w -
          ∑ jq ∈ Finset.range J, chargeSeries (fun κ => P.formal jQ jq κ w) ζ * q⁻¹ ^ jq) := by
      simp_rw [← chargeSeries_const_mul, mul_assoc, ← Finset.mul_sum, mul_sub]
    rw [hfactor, norm_mul]
    have hsc : ‖c₀ + c₁ * (jQ : ℂ)‖ ≤ M * (2 : ℝ) ^ (jQ + 1) := by
      calc ‖c₀ + c₁ * (jQ : ℂ)‖
          ≤ ‖c₀‖ + ‖c₁‖ * (jQ : ℝ) := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast]
        _ ≤ M * ((jQ + 1 : ℕ) : ℝ) := by
            push_cast; dsimp [M]
            nlinarith [norm_nonneg c₀, norm_nonneg c₁, (Nat.cast_nonneg jQ : (0 : ℝ) ≤ jQ)]
        _ ≤ M * (2 : ℝ) ^ (jQ + 1) :=
            mul_le_mul_of_nonneg_left (nat_le_two_pow (jQ + 1)) (by dsimp [M]; positivity)
    calc ‖c₀ + c₁ * (jQ : ℂ)‖ * ‖_‖
        ≤ (M * (2 : ℝ) ^ (jQ + 1)) *
            (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) :=
          mul_le_mul hsc (hb jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2) (norm_nonneg _) (by positivity)
      _ = (M * C) * (2 * G) ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
          rw [mul_pow]; ring
  infinite_analytic jQ α := analyticOnNhd_const.mul (P.infinite_analytic jQ α)
  infinite_anchor := by
    obtain ⟨G, hG, ha⟩ := P.infinite_anchor
    let M : ℝ := 1 + ‖c₀‖ + ‖c₁‖
    refine ⟨2 * G, by positivity, fun N => ?_⟩
    obtain ⟨C, hC, hb⟩ := ha N
    refine ⟨M * C, by dsimp [M]; positivity, fun jQ R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
    have hfactor : (c₀ + c₁ * (jQ : ℂ)) * P.fringe jQ R q ζ w -
          chargeProfileSum N (fun α q' ζ' w' =>
            (c₀ + c₁ * (jQ : ℂ)) * P.infinite jQ α q' ζ' w') q ζ w =
        (c₀ + c₁ * (jQ : ℂ)) *
          (P.fringe jQ R q ζ w - chargeProfileSum N (P.infinite jQ) q ζ w) := by
      unfold chargeProfileSum
      simp_rw [mul_assoc, ← Finset.mul_sum, mul_sub]
    rw [hfactor, norm_mul]
    have hsc : ‖c₀ + c₁ * (jQ : ℂ)‖ ≤ M * (2 : ℝ) ^ (jQ + 1) := by
      calc ‖c₀ + c₁ * (jQ : ℂ)‖
          ≤ ‖c₀‖ + ‖c₁‖ * (jQ : ℝ) := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast]
        _ ≤ M * ((jQ + 1 : ℕ) : ℝ) := by
            push_cast; dsimp [M]
            nlinarith [norm_nonneg c₀, norm_nonneg c₁, (Nat.cast_nonneg jQ : (0 : ℝ) ≤ jQ)]
        _ ≤ M * (2 : ℝ) ^ (jQ + 1) :=
            mul_le_mul_of_nonneg_left (nat_le_two_pow (jQ + 1)) (by dsimp [M]; positivity)
    calc ‖c₀ + c₁ * (jQ : ℂ)‖ * ‖_‖
        ≤ (M * (2 : ℝ) ^ (jQ + 1)) *
            (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) :=
          mul_le_mul hsc (hb jQ R q ζ w hq hqR hζ hw hcap) (norm_nonneg _) (by positivity)
      _ = (M * C) * (2 * G) ^ (jQ + 1) * (jQ.factorial : ℝ) *
            (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by rw [mul_pow]; ring
  infinite_formal α := by
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.infinite_formal α
    let M : ℝ := 1 + ‖c₀‖ + ‖c₁‖
    refine ⟨2 * G, p₀, by positivity, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M * C, hd, by dsimp [M]; positivity, fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
    have hfactor : (c₀ + c₁ * (jQ : ℂ)) * P.infinite jQ α q ζ' w -
          (∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' =>
              (c₀ + c₁ * (jQ : ℂ)) * P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
              ζ' * q⁻¹ ^ jq) =
        (c₀ + c₁ * (jQ : ℂ)) * (P.infinite jQ α q ζ' w -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
              ζ' * q⁻¹ ^ jq) := by
      simp_rw [← chargeSeries_const_mul, mul_assoc, ← Finset.mul_sum, mul_sub]
    rw [hfactor, norm_mul]
    have hsc : ‖c₀ + c₁ * (jQ : ℂ)‖ ≤ M * (2 : ℝ) ^ (jQ + 1) := by
      calc ‖c₀ + c₁ * (jQ : ℂ)‖
          ≤ ‖c₀‖ + ‖c₁‖ * (jQ : ℝ) := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast]
        _ ≤ M * ((jQ + 1 : ℕ) : ℝ) := by
            push_cast; dsimp [M]
            nlinarith [norm_nonneg c₀, norm_nonneg c₁, (Nat.cast_nonneg jQ : (0 : ℝ) ≤ jQ)]
        _ ≤ M * (2 : ℝ) ^ (jQ + 1) :=
            mul_le_mul_of_nonneg_left (nat_le_two_pow (jQ + 1)) (by dsimp [M]; positivity)
    calc ‖c₀ + c₁ * (jQ : ℂ)‖ * ‖_‖
        ≤ (M * (2 : ℝ) ^ (jQ + 1)) *
            (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) :=
          mul_le_mul hsc (hb jQ q ζ' w hq hζ' hw J hJ1 hJ2) (norm_nonneg _) (by positivity)
      _ = (M * C) * (2 * G) ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
          rw [mul_pow]; ring


end WordJets

end Hilbert16.AdditiveB
