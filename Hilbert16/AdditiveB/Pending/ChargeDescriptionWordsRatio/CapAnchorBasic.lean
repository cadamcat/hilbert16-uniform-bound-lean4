import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ChargeDescriptionDeriv
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapEmit
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapPiece
import Hilbert16.Blueprint.Controls
/-! # Neighbouring anchors of capped kernel pieces

The anchor stability of a capped kernel piece: its fringe coefficients at anchors
`R ≤ R' ≤ 2 R` differ by `e^{-c R}`, with Gevrey growth in the `Q⁻¹`-degree and a fixed polynomial
loss, read where the cap holds at the larger anchor `R'` (so at both). For the pieces of a
description it is the description's `FringeAnchorStable`. Sums, restriction and scaling.
Source: `06-additive.tex:780–781,970–976,1077–1078,1197–1208`. -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom)

namespace WordJets

open Hilbert16.AdditiveA
open scoped BigOperators

/-- Neighbouring finite anchors of a capped kernel piece. -/
def CapPiece.AnchorStable {a d : ℕ} {radius : ℝ} {inner : Set ℂ} {room : Set (ComplexSpace a)}
    {spread cap : ℝ} (X : CapPiece a d radius inner room spread cap) : Prop :=
  ∃ G c A P : ℝ, 0 < G ∧ 0 < c ∧ 0 < A ∧ 0 < P ∧
    ∀ (j : ℕ) (R R' : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      1 ≤ R → R ≤ R' → R' ≤ 2 * R →
      q ∈ inner → ‖q‖ < spread * R →
      ζ ∈ Metric.ball 0 radius → w ∈ room → ‖ζ 0‖ ^ d * R' < cap * ‖q‖ →
      ‖X.fringe j R q ζ w - X.fringe j R' q ζ w‖ ≤
        A * G ^ (j + 1) * (j.factorial : ℝ) *
          (1 + R) ^ P * Real.exp (-c * R)

/-- The pieces of a description stable under neighbouring anchors are stable. -/
theorem CapPiece.AnchorStable.ofBase {a d : ℕ} {radius spread cap : ℝ}
    {clocks : Bool → Set (ℂ × ℂ)} {inner : Bool → Set ℂ} {room : Set (ComplexSpace a)}
    {F : ℂ → ℂ → ComplexSpace a → ℂ}
    {B : AdditiveChargeDescription d radius clocks inner room spread cap F}
    (hB : B.FringeAnchorStable) (upper : Bool) (n : ℕ) (π : ℤ × ℤ × ℕ × ℕ) :
    (CapPiece.ofBase B upper n π).AnchorStable :=
  hB upper n π

/-- The cap at the larger anchor gives the cap at the smaller one. -/
lemma capR_of_capR' {d : ℕ} {x : ℂ} {R R' cap : ℝ} {q : ℂ} (hRR' : R ≤ R')
    (h : ‖x‖ ^ d * R' < cap * ‖q‖) : ‖x‖ ^ d * R < cap * ‖q‖ :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRR' (pow_nonneg (norm_nonneg _) _)) h

/- Proof sketch. `(CapPiece.add hr hsp X₁ X₂).fringe = X₁.fringe + X₂.fringe` (rfl); triangle inequality; take `G := max G₁ G₂`,
`c := min c₁ c₂`, `P := max P₁ P₂`, `A := A₁ + A₂` (`(1 + R)^P` monotone in `P` as `1 ≤ 1 + R`, `exp (-c R)` antitone in `c`). -/
/-- A sum of two kernel pieces stable under neighbouring anchors is stable. Source: `06-additive.tex:780–781`. -/
theorem CapPiece.AnchorStable.add {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hr : 0 < radius) (hsp : 0 < spread)
    {X₁ X₂ : CapPiece a d radius inner room spread cap} (h₁ : X₁.AnchorStable) (h₂ : X₂.AnchorStable) :
    (CapPiece.add hr hsp X₁ X₂).AnchorStable := by
  obtain ⟨G₁, c₁, A₁, P₁, hG₁, hc₁, hA₁, hP₁, hbound₁⟩ := h₁
  obtain ⟨G₂, c₂, A₂, P₂, hG₂, hc₂, hA₂, hP₂, hbound₂⟩ := h₂
  let G := max G₁ G₂
  let c := min c₁ c₂
  let A := A₁ + A₂
  let P := max P₁ P₂
  have hGpos : 0 < G := lt_max_of_lt_left hG₁
  have hcpos : 0 < c := lt_min_iff.mpr ⟨hc₁, hc₂⟩
  have hApos : 0 < A := add_pos hA₁ hA₂
  have hPpos : 0 < P := lt_max_of_lt_left hP₁
  refine ⟨G, c, A, P, hGpos, hcpos, hApos, hPpos, ?_⟩
  intro j R R' q ζ w hR hRR hR' hq hqR hζ hw hcap
  have hG₁le : G₁ ≤ G := le_max_left _ _
  have hG₂le : G₂ ≤ G := le_max_right _ _
  have hc₁le : c ≤ c₁ := min_le_left _ _
  have hc₂le : c ≤ c₂ := min_le_right _ _
  have hP₁le : P₁ ≤ P := le_max_left _ _
  have hP₂le : P₂ ≤ P := le_max_right _ _
  have hbase : 1 ≤ 1 + R := by linarith
  have hGpow₁ : G₁ ^ (j + 1) ≤ G ^ (j + 1) :=
    pow_le_pow_left₀ hG₁.le hG₁le _
  have hGpow₂ : G₂ ^ (j + 1) ≤ G ^ (j + 1) :=
    pow_le_pow_left₀ hG₂.le hG₂le _
  have hpoly₁ : (1 + R) ^ P₁ ≤ (1 + R) ^ P :=
    Real.rpow_le_rpow_of_exponent_le hbase hP₁le
  have hpoly₂ : (1 + R) ^ P₂ ≤ (1 + R) ^ P :=
    Real.rpow_le_rpow_of_exponent_le hbase hP₂le
  have hdecay₁ : Real.exp (-c₁ * R) ≤ Real.exp (-c * R) := by
    apply Real.exp_le_exp.mpr
    have hdiff : 0 ≤ (c₁ - c) * R :=
      mul_nonneg (sub_nonneg.mpr hc₁le) (by linarith)
    nlinarith
  have hdecay₂ : Real.exp (-c₂ * R) ≤ Real.exp (-c * R) := by
    apply Real.exp_le_exp.mpr
    have hdiff : 0 ≤ (c₂ - c) * R :=
      mul_nonneg (sub_nonneg.mpr hc₂le) (by linarith)
    nlinarith
  have hshape₁ :
      G₁ ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P₁ * Real.exp (-c₁ * R) ≤
        G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R) := by
    gcongr
  have hshape₂ :
      G₂ ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P₂ * Real.exp (-c₂ * R) ≤
        G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R) := by
    gcongr
  have hbound₁' :
      ‖X₁.fringe j R q ζ w - X₁.fringe j R' q ζ w‖ ≤
        A₁ * (G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R)) := by
    calc
      _ ≤ A₁ * G₁ ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P₁ *
          Real.exp (-c₁ * R) :=
        hbound₁ j R R' q ζ w hR hRR hR' hq hqR hζ hw hcap
      _ = A₁ * (G₁ ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P₁ *
          Real.exp (-c₁ * R)) := by ring
      _ ≤ A₁ * (G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P *
          Real.exp (-c * R)) := mul_le_mul_of_nonneg_left hshape₁ hA₁.le
  have hbound₂' :
      ‖X₂.fringe j R q ζ w - X₂.fringe j R' q ζ w‖ ≤
        A₂ * (G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R)) := by
    calc
      _ ≤ A₂ * G₂ ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P₂ *
          Real.exp (-c₂ * R) :=
        hbound₂ j R R' q ζ w hR hRR hR' hq hqR hζ hw hcap
      _ = A₂ * (G₂ ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P₂ *
          Real.exp (-c₂ * R)) := by ring
      _ ≤ A₂ * (G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P *
          Real.exp (-c * R)) := mul_le_mul_of_nonneg_left hshape₂ hA₂.le
  calc
    ‖(X₁.fringe j R q ζ w + X₂.fringe j R q ζ w) -
        (X₁.fringe j R' q ζ w + X₂.fringe j R' q ζ w)‖ ≤
      ‖X₁.fringe j R q ζ w - X₁.fringe j R' q ζ w‖ +
        ‖X₂.fringe j R q ζ w - X₂.fringe j R' q ζ w‖ := by
      rw [show (X₁.fringe j R q ζ w + X₂.fringe j R q ζ w) -
          (X₁.fringe j R' q ζ w + X₂.fringe j R' q ζ w) =
          (X₁.fringe j R q ζ w - X₁.fringe j R' q ζ w) +
            (X₂.fringe j R q ζ w - X₂.fringe j R' q ζ w) by ring]
      exact norm_add_le _ _
    _ ≤ A₁ * (G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R)) +
        A₂ * (G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R)) :=
      add_le_add hbound₁' hbound₂'
    _ = A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R) := by
      dsimp [A]
      ring


/- Proof sketch. Induction on `L` (`CapPiece.listSum` is `zero` on `[]` and `add` on a cons): `zero` is stable with
`G = c = A = P = 1` (difference `0`, right side `≥ 0`). On a cons, combine the two bounds by taking maxima for `G` and `P`, the minimum for `c`, and the sum for `A`. -/
/- A sum of two pieces combines the bounds by the triangle inequality. -/
theorem CapPiece.AnchorStable.addDirect {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hr : 0 < radius) (hsp : 0 < spread)
    {X₁ X₂ : CapPiece a d radius inner room spread cap}
    (h₁ : X₁.AnchorStable) (h₂ : X₂.AnchorStable) :
    (CapPiece.add hr hsp X₁ X₂).AnchorStable := by
  obtain ⟨G₁, c₁, A₁, P₁, hG₁, hc₁, hA₁, hP₁, hb₁⟩ := h₁
  obtain ⟨G₂, c₂, A₂, P₂, hG₂, hc₂, hA₂, hP₂, hb₂⟩ := h₂
  let G := max G₁ G₂
  let c := min c₁ c₂
  let P := max P₁ P₂
  have hG : 0 < G := by dsimp [G]; exact lt_max_of_lt_left hG₁
  have hc : 0 < c := by dsimp [c]; exact lt_min_iff.mpr ⟨hc₁, hc₂⟩
  have hP : 0 < P := by dsimp [P]; exact lt_max_of_lt_left hP₁
  refine ⟨G, c, A₁ + A₂, P, hG, hc, by positivity, hP, ?_⟩
  intro j R R' q ζ w hR hRR' hR' hq hqR hζ hw hcap
  have hR0 : 0 ≤ R := by linarith
  have hbase : 1 ≤ 1 + R := by linarith
  have hb₁ := hb₁ j R R' q ζ w hR hRR' hR' hq hqR hζ hw hcap
  have hb₂ := hb₂ j R R' q ζ w hR hRR' hR' hq hqR hζ hw hcap
  have hG₁pow : G₁ ^ (j + 1) ≤ G ^ (j + 1) := by
    dsimp [G]
    exact pow_le_pow_left₀ hG₁.le (le_max_left _ _) _
  have hG₂pow : G₂ ^ (j + 1) ≤ G ^ (j + 1) := by
    dsimp [G]
    exact pow_le_pow_left₀ hG₂.le (le_max_right _ _) _
  have hP₁pow : (1 + R) ^ P₁ ≤ (1 + R) ^ P := by
    dsimp [P]
    exact Real.rpow_le_rpow_of_exponent_le hbase (le_max_left _ _)
  have hP₂pow : (1 + R) ^ P₂ ≤ (1 + R) ^ P := by
    dsimp [P]
    exact Real.rpow_le_rpow_of_exponent_le hbase (le_max_right _ _)
  have hexp₁ : Real.exp (-c₁ * R) ≤ Real.exp (-c * R) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right
      (min_le_left c₁ c₂) hR0
    calc
      -c₁ * R = -(c₁ * R) := by ring
      _ ≤ -(c * R) := neg_le_neg hmul
      _ = -c * R := by ring
  have hexp₂ : Real.exp (-c₂ * R) ≤ Real.exp (-c * R) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right
      (min_le_right c₁ c₂) hR0
    calc
      -c₂ * R = -(c₂ * R) := by ring
      _ ≤ -(c * R) := neg_le_neg hmul
      _ = -c * R := by ring
  have hcoeff₁ : A₁ * G₁ ^ (j + 1) * (j.factorial : ℝ) ≤
      A₁ * G ^ (j + 1) * (j.factorial : ℝ) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG₁pow hA₁.le) (by positivity)
  have hcoeff₂ : A₂ * G₂ ^ (j + 1) * (j.factorial : ℝ) ≤
      A₂ * G ^ (j + 1) * (j.factorial : ℝ) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG₂pow hA₂.le) (by positivity)
  have hpoly₁ : A₁ * G₁ ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P₁ ≤
      A₁ * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P := by
    calc
      _ ≤ (A₁ * G ^ (j + 1) * (j.factorial : ℝ)) * (1 + R) ^ P₁ :=
        mul_le_mul_of_nonneg_right hcoeff₁ (Real.rpow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hP₁pow (by positivity)
  have hpoly₂ : A₂ * G₂ ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P₂ ≤
      A₂ * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P := by
    calc
      _ ≤ (A₂ * G ^ (j + 1) * (j.factorial : ℝ)) * (1 + R) ^ P₂ :=
        mul_le_mul_of_nonneg_right hcoeff₂ (Real.rpow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hP₂pow (by positivity)
  have hterm₁ : A₁ * G₁ ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P₁ *
      Real.exp (-c₁ * R) ≤
      A₁ * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R) := by
    calc
      _ ≤ (A₁ * G₁ ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P₁) *
          Real.exp (-c₁ * R) := by exact le_of_eq rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hpoly₁ (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp₁ (by positivity)
  have hterm₂ : A₂ * G₂ ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P₂ *
      Real.exp (-c₂ * R) ≤
      A₂ * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R) := by
    calc
      _ ≤ (A₂ * G₂ ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P₂) *
          Real.exp (-c₂ * R) := by exact le_of_eq rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hpoly₂ (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp₂ (by positivity)
  change ‖(X₁.fringe j R q ζ w + X₂.fringe j R q ζ w) -
      (X₁.fringe j R' q ζ w + X₂.fringe j R' q ζ w)‖ ≤
    (A₁ + A₂) * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P *
      Real.exp (-c * R)
  have hdiff :
      (X₁.fringe j R q ζ w + X₂.fringe j R q ζ w) -
        (X₁.fringe j R' q ζ w + X₂.fringe j R' q ζ w) =
        (X₁.fringe j R q ζ w - X₁.fringe j R' q ζ w) +
        (X₂.fringe j R q ζ w - X₂.fringe j R' q ζ w) := by ring
  calc
    _ = ‖(X₁.fringe j R q ζ w - X₁.fringe j R' q ζ w) +
        (X₂.fringe j R q ζ w - X₂.fringe j R' q ζ w)‖ := by rw [hdiff]
    _ ≤ ‖X₁.fringe j R q ζ w - X₁.fringe j R' q ζ w‖ +
        ‖X₂.fringe j R q ζ w - X₂.fringe j R' q ζ w‖ := norm_add_le _ _
    _ ≤ (A₁ + A₂) * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P *
        Real.exp (-c * R) := by
          have hleft := hb₁.trans hterm₁
          have hright := hb₂.trans hterm₂
          calc
            _ ≤ A₁ * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P *
                Real.exp (-c * R) +
              A₂ * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P *
                Real.exp (-c * R) := add_le_add hleft hright
            _ = _ := by ring

/-- A finite sum of kernel pieces stable under neighbouring anchors is stable. Source: `06-additive.tex:780–781`. -/
theorem CapPiece.AnchorStable.listSum {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hr : 0 < radius) (hsp : 0 < spread)
    (L : List (CapPiece a d radius inner room spread cap)) (hL : ∀ X ∈ L, X.AnchorStable) :
    (CapPiece.listSum hr hsp L).AnchorStable := by
  induction L with
  | nil =>
      refine ⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      intro j R R' q ζ w hR hRR' hR' hq hqR hζ hw hcap
      simp only [CapPiece.listSum, CapPiece.zero, sub_self, norm_zero]
      positivity
  | cons X rest ih =>
      apply CapPiece.AnchorStable.addDirect hr hsp
      · exact hL X (by simp)
      · apply ih
        intro Y hY
        exact hL Y (by simp [hY])


/- Proof sketch. The fringe is unchanged (`CapPiece.mono_fringe`); the rooms shrink: `inner' ⊆ inner`, `room' ⊆ room`,
`ball 0 radius' ⊆ ball 0 radius`, and `‖q‖ < spread' R ≤ spread R` (`0 ≤ R`); same constants. -/
/-- Restricting a kernel piece keeps its anchor stability. Source: `06-additive.tex:780–781`. -/
theorem CapPiece.AnchorStable.mono {a d : ℕ} {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' cap cap' : ℝ}
    (hr' : 0 < radius') (hr_le : radius' ≤ radius)
    (hin : inner' ⊆ inner) (hrm : room' ⊆ room)
    (hsp' : 0 < spread') (hsp_le : spread' ≤ spread) (hcap_le : cap' ≤ cap)
    {X : CapPiece a d radius inner room spread cap} (hX : X.AnchorStable) :
    (CapPiece.mono hr' hr_le hin hrm hsp' hsp_le hcap_le X).AnchorStable := by
  rcases hX with ⟨G, c, A, P, hG, hc, hA, hP, hbound⟩
  refine ⟨G, c, A, P, hG, hc, hA, hP, ?_⟩
  intro j R R' q ζ w hR hRR' hR' hq hqR hζ hw hcap
  have hRpos : 0 < R := pos_of_norm_lt_mul hsp' hqR
  have hqR_old : ‖q‖ < spread * R :=
    lt_of_lt_of_le hqR (mul_le_mul_of_nonneg_right hsp_le hRpos.le)
  rw [CapPiece.mono_fringe hr' hr_le hin hrm hsp' hsp_le hcap_le X]
  exact hbound j R R' q ζ w hR hRR' hR' (hin hq) hqR_old
    (Metric.ball_subset_ball hr_le hζ) (hrm hw)
    (hcap.trans_le (mul_le_mul_of_nonneg_right hcap_le (norm_nonneg _)))


/- Proof sketch. `(CapPiece.scale hsp c₀ c₁ X).fringe j R q ζ w = (c₀ + c₁ j) * X.fringe j R q ζ w` (`CapPiece.scale_fringe`, rfl),
so the difference is `(c₀ + c₁ j)` times that of `X`; `‖c₀ + c₁ j‖ ≤ (‖c₀‖ + ‖c₁‖ + 1) (j + 1) ≤ (‖c₀‖ + ‖c₁‖ + 1) 2^{j+1}`;
take `G' := 2 G`, `A' := (‖c₀‖ + ‖c₁‖ + 1) A`. -/
/-- Scaling a kernel piece by `c₀ + c₁ j` keeps its anchor stability. Source: `06-additive.tex:780–781,1197–1208`. -/
theorem CapPiece.AnchorStable.scale {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hsp : 0 < spread) (c₀ c₁ : ℂ)
    {X : CapPiece a d radius inner room spread cap} (hX : X.AnchorStable) :
    (CapPiece.scale hsp c₀ c₁ X).AnchorStable := by
  obtain ⟨G, c, A, P, hG, hc, hA, hP, hb⟩ := hX
  refine ⟨2 * G, c, (1 + ‖c₀‖ + ‖c₁‖) * A, P, by positivity, hc, by positivity, hP, ?_⟩
  intro j R R' q ζ w hR1 hRR' hR'R hq hqR hζ hw hcap
  have hdiff := hb j R R' q ζ w hR1 hRR' hR'R hq hqR hζ hw hcap
  have hsc : ‖c₀ + c₁ * (j : ℂ)‖ ≤ (1 + ‖c₀‖ + ‖c₁‖) * 2 ^ (j + 1) := by
    calc ‖c₀ + c₁ * (j : ℂ)‖
        ≤ ‖c₀‖ + ‖c₁‖ * (j : ℝ) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_natCast]
      _ ≤ (1 + ‖c₀‖ + ‖c₁‖) * ((j + 1 : ℕ) : ℝ) := by
          push_cast
          nlinarith [norm_nonneg c₀, norm_nonneg c₁, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      _ ≤ (1 + ‖c₀‖ + ‖c₁‖) * 2 ^ (j + 1) :=
          mul_le_mul_of_nonneg_left (nat_le_two_pow (j + 1)) (by positivity)
  simp only [CapPiece.scale_fringe]
  rw [← mul_sub, norm_mul]
  calc ‖c₀ + c₁ * (j : ℂ)‖ * ‖X.fringe j R q ζ w - X.fringe j R' q ζ w‖
      ≤ (1 + ‖c₀‖ + ‖c₁‖) * 2 ^ (j + 1) *
          (A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R)) :=
        mul_le_mul hsc hdiff (norm_nonneg _) (by positivity)
    _ = (1 + ‖c₀‖ + ‖c₁‖) * A * (2 * G) ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P *
          Real.exp (-c * R) := by
        rw [mul_pow]; ring


end WordJets

end Hilbert16.AdditiveB
