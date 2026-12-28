import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ChargeDescriptionDeriv
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapAnchorBasic
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivInner
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivTail
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivW
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapEmit
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapPiece
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapProfileEuler
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapProfileShear
import Hilbert16.Blueprint.Controls
/-! # Neighbouring anchors of the derivatives of capped kernel pieces

Each derivative of a capped kernel piece keeps its anchor stability: the derived fringe at `R` and
`R'` is the same Cauchy derivative of the base fringe at `R` and `R'`, so the difference is that
derivative of the base difference, on discs that keep the cap at `R'`.
Source: `06-additive.tex:780–781,1077–1078,1197–1208`. -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom)

namespace WordJets

open Hilbert16.AdditiveA
open scoped BigOperators

/- Proof sketch. `CapPiece.derivW_fringe` (rfl): `fderiv` in `w` along `v_w`. The difference of the fringes at `R`, `R'` is analytic in
`w` on `ball w δ_w ⊆ room` (`hroom`, `X.fringe_analytic`) and bounded there by `hX`; Cauchy on the complex line
`t ↦ w + t v_w` (radius `δ_w / (2 (‖v_w‖ + 1))`) gives the factor `2 (‖v_w‖ + 1) / δ_w`; `A' := A (2 (‖v_w‖ + 1) / δ_w)`, same
`G c P`. Pattern: the `fringe_gevrey` proof of `CapPiece.derivW`. -/
/-- The bounded-argument derivative of a kernel piece keeps its anchor stability. Source: `06-additive.tex:780–781,1197–1208`. -/
theorem CapPiece.AnchorStable.derivW {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread cap δ_w : ℝ}
    (hr : 0 < radius) (hsp : 0 < spread) (hδ_w : 0 < δ_w)
    (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_w : ComplexSpace a) {X : CapPiece a d radius inner room spread cap} (hX : X.AnchorStable) :
    (CapPiece.derivW hr hsp hδ_w hroom v_w X).AnchorStable := by
  obtain ⟨G, c, A, P, hG, hc, hA, hP, hstable⟩ := hX
  let η : ℝ := δ_w / (2 * (‖v_w‖ + 1))
  have hη : 0 < η := by
    dsimp [η]
    positivity
  refine ⟨G, c, A / η, P, hG, hc, div_pos hA hη, hP, ?_⟩
  intro j R R' q ζ w hR1 hRR' hR'2 hq hqR hζ hw hcap
  rw [CapPiece.derivW_fringe hr hsp hδ_w hroom v_w X j R q ζ w,
    CapPiece.derivW_fringe hr hsp hδ_w hroom v_w X j R' q ζ w]
  let p : ℂ × (Fin 5 → ℂ) × ComplexSpace a := (q, ζ, w)
  let v : ℂ × (Fin 5 → ℂ) × ComplexSpace a := (0, 0, v_w)
  let g : (ℂ × (Fin 5 → ℂ) × ComplexSpace a) → ℂ := fun z =>
    X.fringe j R z.1 z.2.1 z.2.2 - X.fringe j R' z.1 z.2.1 z.2.2
  let B : ℝ := A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R)
  have hqR' : ‖q‖ < spread * R' := by
    calc ‖q‖ < spread * R := hqR
      _ ≤ spread * R' := mul_le_mul_of_nonneg_left hRR' hsp.le
  have hline : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η), w + t • v_w ∈ room := by
    intro t ht
    apply hroom w hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have ht' : ‖t‖ < 2 * η := by
      simpa [Metric.mem_ball, dist_zero_right] using ht
    have hv : 0 < ‖v_w‖ + 1 := by positivity
    calc ‖t • v_w‖ = ‖t‖ * ‖v_w‖ := norm_smul _ _
      _ ≤ ‖t‖ * (‖v_w‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
      _ < (2 * η) * (‖v_w‖ + 1) := mul_lt_mul_of_pos_right ht' hv
      _ = δ_w := by
        dsimp [η]
        field_simp [hv.ne']
  have hw_room : w ∈ room := hroom w hw (Metric.mem_ball_self hδ_w)
  have hdiff : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      DifferentiableAt ℂ g (p + t • v) := by
    intro t ht
    have hdomR : (p + t • v).1 ∈ inner ∧
        ‖(p + t • v).1‖ < spread * R ∧
        (p + t • v).2.1 ∈ Metric.ball 0 radius ∧
        (p + t • v).2.2 ∈ room ∧ ‖(p + t • v).2.1 0‖ ^ d * R < cap * ‖(p + t • v).1‖ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [p, v] using hq
      · simpa [p, v] using hqR
      · simpa [p, v, Metric.mem_ball, dist_zero_right] using hζ
      · simpa [p, v] using hline t ht
      · simpa [p, v] using capR_of_capR' hRR' hcap
    have hdomR' : (p + t • v).1 ∈ inner ∧
        ‖(p + t • v).1‖ < spread * R' ∧
        (p + t • v).2.1 ∈ Metric.ball 0 radius ∧
        (p + t • v).2.2 ∈ room ∧ ‖(p + t • v).2.1 0‖ ^ d * R' < cap * ‖(p + t • v).1‖ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [p, v] using hq
      · simpa [p, v] using hqR'
      · simpa [p, v, Metric.mem_ball, dist_zero_right] using hζ
      · simpa [p, v] using hline t ht
      · simpa [p, v] using hcap
    have hR := (X.fringe_analytic j R (p + t • v) hdomR).differentiableAt
    have hR' := (X.fringe_analytic j R' (p + t • v) hdomR').differentiableAt
    exact hR.sub hR'
  have hbound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η), ‖g (p + t • v)‖ ≤ B := by
    intro t ht
    simpa [g, p, v, B] using
      hstable j R R' q ζ (w + t • v_w) hR1 hRR' hR'2 hq hqR hζ (hline t ht) hcap
  have hfd := norm_fderiv_apply_le_of_ball (G := g) (p := p) (v := v) hη hdiff hbound
  have hdom0 : p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧
      p.2.1 ∈ Metric.ball 0 radius ∧ p.2.2 ∈ room ∧ ‖p.2.1 0‖ ^ d * R < cap * ‖p.1‖ := by
    change q ∈ inner ∧ ‖q‖ < spread * R ∧ ζ ∈ Metric.ball 0 radius ∧ w ∈ room ∧
      ‖ζ 0‖ ^ d * R < cap * ‖q‖
    exact ⟨hq, hqR, hζ, hw_room, capR_of_capR' hRR' hcap⟩
  have hdom0' : p.1 ∈ inner ∧ ‖p.1‖ < spread * R' ∧
      p.2.1 ∈ Metric.ball 0 radius ∧ p.2.2 ∈ room ∧ ‖p.2.1 0‖ ^ d * R' < cap * ‖p.1‖ := by
    change q ∈ inner ∧ ‖q‖ < spread * R' ∧ ζ ∈ Metric.ball 0 radius ∧ w ∈ room ∧
      ‖ζ 0‖ ^ d * R' < cap * ‖q‖
    exact ⟨hq, hqR', hζ, hw_room, hcap⟩
  have hRdiff := (X.fringe_analytic j R p hdom0).differentiableAt
  have hR'diff := (X.fringe_analytic j R' p hdom0').differentiableAt
  calc
    ‖(fderiv ℂ (fun z => X.fringe j R z.1 z.2.1 z.2.2) p -
        fderiv ℂ (fun z => X.fringe j R' z.1 z.2.1 z.2.2) p) v‖ =
        ‖fderiv ℂ g p v‖ := by
      congr 1
      rw [← fderiv_sub hRdiff hR'diff]
      have hfun : (fun z => X.fringe j R z.1 z.2.1 z.2.2) -
          (fun z => X.fringe j R' z.1 z.2.1 z.2.2) = g := by
        funext z
        rfl
      rw [hfun]
    _ ≤ B / η := hfd
    _ = (A / η) * G ^ (j + 1) * (j.factorial : ℝ) *
        (1 + R) ^ P * Real.exp (-c * R) := by
      dsimp [B]
      ring


/- Proof sketch. `CapPiece.derivInner_fringe` (rfl): the fringe is `fderiv` in `q` along `v_q` of `X.fringe j R` at `(q, ζ, w)`. For
`1 ≤ R ≤ R' ≤ 2 R`, `q ∈ inner'`, `‖q‖ < spread' R`: `g z := X.fringe j R z ζ w - X.fringe j R' z ζ w` is analytic on the ball
of radius `δ := min δ_in (spread - spread')` about `q` (inside `inner` by `hin_ball`, and `‖z‖ < spread' R + (spread - spread') ≤
spread R ≤ spread R'` as `1 ≤ R`; `X.fringe_analytic j R`, `j R'` restricted to the `q`-slice), bounded there by `hX`'s bound
at `(j, R, R')`; the derivative of the difference is the difference of the derivatives (both differentiable), and Cauchy
(`norm_deriv_le_of_doubled_ball` or `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` on radius `δ/2`) gives the factor
`2 ‖v_q‖ / δ`, so `A' := A (2 ‖v_q‖ / δ + 1)`, same `G c P`. Pattern: the `fringe_gevrey` proof of `CapPiece.derivInner`. -/
/-- The inner-clock derivative of a kernel piece keeps its anchor stability. Source: `06-additive.tex:780–781,1197–1208`. -/
theorem CapPiece.AnchorStable.derivInner {a d : ℕ} {radius : ℝ} {inner inner' : Set ℂ}
    {room : Set (ComplexSpace a)} {spread spread' δ_in cap cap' : ℝ}
    (hr : 0 < radius) (hsp' : 0 < spread') (hsp_lt : spread' < spread) (hδ_in : 0 < δ_in)
    (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖) (hcap_pos : 0 < cap) (hδ_cap : δ_in ≤ 1 - cap' / cap)
    (v_q : ℂ) {X : CapPiece a d radius inner room spread cap} (hX : X.AnchorStable) :
    (CapPiece.derivInner hr hsp' hsp_lt hδ_in hin_ball hin_gt hcap_pos hδ_cap v_q X).AnchorStable := by
  obtain ⟨G, c, A, P, hG, hc, hA, hP, hstab⟩ := hX
  let η : ℝ := derivInnerEta spread spread' δ_in v_q
  have hη : 0 < η := derivInnerEta_pos hsp' hsp_lt hδ_in v_q
  let K : ℝ := max 1 (1 / η)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKη : 1 / η ≤ K := le_max_right _ _
  refine ⟨K * G, c, A, P, mul_pos (by positivity) hG, hc, hA, hP, ?_⟩
  intro j R R' q ζ w hR hRR' hR' hq hqR hζ hw hcap
  let g : ℂ → ℂ := fun t =>
    X.fringe j R (q + t * v_q) ζ w - X.fringe j R' (q + t * v_q) ζ w
  have hzero : (0 : ℂ) ∈ Metric.ball 0 (2 * η) := Metric.mem_ball_self (by positivity)
  have hshift : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      q + t * v_q ∈ inner ∧ ‖q + t * v_q‖ < spread * R ∧
        ‖q + t * v_q‖ < spread * R' := by
    intro t ht
    have hmem := derivInner_mem hsp' hsp_lt hδ_in hin_ball hin_gt v_q hq ht
    have hRmem := derivInner_R_mem hsp' hsp_lt hδ_in hin_gt v_q hq hqR ht
    have hqR' : ‖q‖ < spread' * R' := by
      exact hqR.trans_le (mul_le_mul_of_nonneg_left hRR' hsp'.le)
    have hR'mem := derivInner_R_mem hsp' hsp_lt hδ_in hin_gt v_q hq hqR' ht
    exact ⟨hmem.1, hRmem, hR'mem⟩
  have hfr_hd (S : ℝ) (hS : S = R ∨ S = R') (t : ℂ)
      (ht : t ∈ Metric.ball (0 : ℂ) (2 * η)) :
      HasDerivAt (fun u : ℂ => X.fringe j S (q + u * v_q) ζ w)
        (fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
          X.fringe j S p.1 p.2.1 p.2.2) (q + t * v_q, ζ, w) (v_q, 0, 0)) t := by
    have hqS : ‖q‖ < spread' * S := by
      rcases hS with rfl | rfl
      · exact hqR
      · exact hqR.trans_le (mul_le_mul_of_nonneg_left hRR' hsp'.le)
    have hmove := derivInner_R_mem hsp' hsp_lt hδ_in hin_gt v_q hq hqS ht
    have hcS : ‖ζ 0‖ ^ d * S < cap' * ‖q‖ := by
      rcases hS with rfl | rfl
      · exact capR_of_capR' hRR' hcap
      · exact hcap
    have hpoint := X.fringe_analytic j S (q + t * v_q, ζ, w)
      ⟨(hshift t ht).1, hmove, hζ, hw, capShift_inner hcap_pos hδ_in hδ_cap hin_gt v_q hq hcS ht⟩
    have hd_fr : DifferentiableAt ℂ
        (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => X.fringe j S p.1 p.2.1 p.2.2)
        (q + t * v_q, ζ, w) := hpoint.differentiableAt
    have hqline : HasDerivAt (fun u : ℂ => q + u * v_q) v_q t := by
      simpa using ((hasDerivAt_id t).mul_const v_q).const_add q
    have hline : HasDerivAt (fun u : ℂ => (q + u * v_q, ζ, w)) (v_q, 0, 0) t := by
      simpa using hasDerivAt_prodMk hqline
        (hasDerivAt_prodMk (hasDerivAt_const t ζ) (hasDerivAt_const t w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hline rfl
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (2 * η)) := by
    intro t ht
    dsimp [g]
    exact ((hfr_hd R (Or.inl rfl) t ht).differentiableAt.sub
      (hfr_hd R' (Or.inr rfl) t ht).differentiableAt).differentiableWithinAt
  have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      ‖g t‖ ≤ A * G ^ (j + 1) * (j.factorial : ℝ) *
        (1 + R) ^ P * Real.exp (-c * R) := by
    intro t ht
    dsimp [g]
    exact hstab j R R' (q + t * v_q) ζ w hR hRR' hR' (hshift t ht).1
      (hshift t ht).2.1 hζ hw (capShift_inner hcap_pos hδ_in hδ_cap hin_gt v_q hq hcap ht)
  have hderiv0 : deriv g 0 =
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        X.fringe j R p.1 p.2.1 p.2.2) (q, ζ, w) (v_q, 0, 0) -
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        X.fringe j R' p.1 p.2.1 p.2.2) (q, ζ, w) (v_q, 0, 0) := by
    have h1 := hfr_hd R (Or.inl rfl) 0 hzero
    have h2 := hfr_hd R' (Or.inr rfl) 0 hzero
    have hsub := (h1.sub h2).deriv
    have hfun : (fun t : ℂ => X.fringe j R (q + t * v_q) ζ w) -
        (fun t : ℂ => X.fringe j R' (q + t * v_q) ζ w) = g := by
      funext t
      rfl
    rw [hfun] at hsub
    simpa using hsub
  rw [CapPiece.derivInner_fringe hr hsp' hsp_lt hδ_in hin_ball hin_gt hcap_pos hδ_cap v_q X j R q ζ w,
    CapPiece.derivInner_fringe hr hsp' hsp_lt hδ_in hin_ball hin_gt hcap_pos hδ_cap v_q X j R' q ζ w,
    ← hderiv0]
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff hg_bound
    (Metric.mem_ball_self hη)
  calc
    ‖deriv g 0‖ ≤
        (A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P *
          Real.exp (-c * R)) / η := hcauchy
    _ = (1 / η) *
        (A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P *
          Real.exp (-c * R)) := by ring
    _ ≤ K *
        (A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P *
          Real.exp (-c * R)) :=
        mul_le_mul_of_nonneg_right hKη (by positivity)
    _ ≤ K ^ (j + 1) *
        (A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P *
          Real.exp (-c * R)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_self_pow₀ hK1 (Nat.succ_ne_zero j)
    _ = A * (K * G) ^ (j + 1) * (j.factorial : ℝ) *
        (1 + R) ^ P * Real.exp (-c * R) := by
        rw [mul_pow]
        ring


lemma capNorm_fderiv_fringe_anchorDiff_zeta_le {a d : ℕ} {radius radius' : ℝ}
    {inner : Set ℂ} {room : Set (ComplexSpace a)} {spread cap : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (X : CapPiece a d radius inner room spread cap) (idx : Fin 5) (hidx : idx ≠ 0) {B : ℝ}
    (j : ℕ) (R R' : ℝ) {q : ℂ} {ζ : Fin 5 → ℂ} {w : ComplexSpace a}
    (hq : q ∈ inner) (hqR : ‖q‖ < spread * R) (hRR' : R ≤ R')
    (hζ : ζ ∈ Metric.ball 0 radius') (hw : w ∈ room) (hcap : ‖ζ 0‖ ^ d * R' < cap * ‖q‖)
    (hb : ∀ ζ' ∈ Metric.ball (0 : Fin 5 → ℂ) radius, ‖ζ' 0‖ ^ d * R' < cap * ‖q‖ →
      ‖X.fringe j R q ζ' w - X.fringe j R' q ζ' w‖ ≤ B) :
    ‖fderiv ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        X.fringe j R p.1 p.2.1 p.2.2 - X.fringe j R' p.1 p.2.1 p.2.2)
      (q, ζ, w) (0, Pi.single idx 1, 0)‖ ≤ B / ((radius - radius') / 8) := by
  let η : ℝ := (radius - radius') / 8
  have hη : 0 < η := by dsimp [η]; linarith
  have hqR' : ‖q‖ < spread * R' := by
    have hmul : spread * R ≤ spread * R' := mul_le_mul_of_nonneg_left hRR' hsp.le
    exact hqR.trans_le hmul
  have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
    Metric.ball_subset_ball (by linarith)
  let G_R : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
    fun p => X.fringe j R p.1 p.2.1 p.2.2
  let G_R' : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
    fun p => X.fringe j R' p.1 p.2.1 p.2.2
  let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ := fun p => G_R p - G_R' p
  let g : ℂ → ℂ := fun t => G_fr (q, ζ + t • Pi.single idx 1, w)
  have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt g (fderiv ℂ G_fr (q, ζ + t • Pi.single idx 1, w)
        (0, Pi.single idx 1, 0)) t := by
    intro t ht
    have hζt : ζ + t • Pi.single idx 1 ∈ Metric.ball 0 radius :=
      zeta_shift_mem_ball hr' hr_lt idx hζ (hsub_2_4 ht)
    have hdR : DifferentiableAt ℂ G_R (q, ζ + t • Pi.single idx 1, w) :=
      (X.fringe_analytic j R (q, ζ + t • Pi.single idx 1, w)
        ⟨hq, hqR, hζt, hw, capShift_zeta hidx t (capR_of_capR' hRR' hcap)⟩).differentiableAt
    have hdR' : DifferentiableAt ℂ G_R' (q, ζ + t • Pi.single idx 1, w) :=
      (X.fringe_analytic j R' (q, ζ + t • Pi.single idx 1, w)
        ⟨hq, hqR', hζt, hw, capShift_zeta hidx t hcap⟩).differentiableAt
    have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single idx 1, w) := hdR.sub hdR'
    have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single idx 1, w))
        (0, Pi.single idx 1, 0) t :=
      hasDerivAt_prodMk (hasDerivAt_const t q)
        (hasDerivAt_prodMk
          (by simpa using ((hasDerivAt_id t).smul_const (Pi.single idx (1 : ℂ))).const_add ζ)
          (hasDerivAt_const t w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) :=
    fun t ht => (hfr_hd t ht).differentiableAt.differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have hg0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) := by
    have hd0 : HasDerivAt g (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0)) 0 := by
      simpa using hfr_hd 0 h0_2
    exact hd0.deriv
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
    (fun t ht => hb (ζ + t • Pi.single idx 1)
      (zeta_shift_mem_ball hr' hr_lt idx hζ (hsub_2_4 ht)) (capShift_zeta hidx t hcap))
    (Metric.mem_ball_self hη)
  rwa [hg0] at hcauchy

/- Proof sketch. `CapPiece.derivTailLinear_fringe` (rfl): `(c₀ + c₁ ζ_{tailIdx m}) * ∂_{ζ_{tailIdx m}} X.fringe j R`. On `ζ ∈ ball 0 radius'`
the ball of radius `radius - radius'` about `ζ` lies in `ball 0 radius`; the difference at `R`, `R'` is analytic there and
bounded by `hX`; Cauchy in the coordinate `tailIdx m` gives `1 / (radius - radius')`; `‖c₀ + c₁ ζ_m‖ ≤ ‖c₀‖ + ‖c₁‖ radius`;
same `G c P`. Pattern: the `fringe_gevrey` proof of `CapPiece.derivTailLinear`. -/
/-- A tail small-argument derivative of a kernel piece keeps its anchor stability. Source: `06-additive.tex:780–781,1197–1208`. -/
theorem CapPiece.AnchorStable.derivTailLinear {a d : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (m : Fin 3) (c₀ c₁ : ℂ) {X : CapPiece a d radius inner room spread cap} (hX : X.AnchorStable) :
    (CapPiece.derivTailLinear hr' hr_lt hsp m c₀ c₁ X).AnchorStable := by
  obtain ⟨G, c, A, P, hG, hc, hA, hP, hbound⟩ := hX
  let η : ℝ := (radius - radius') / 8
  let M : ℝ := ‖c₀‖ + ‖c₁‖ * radius + 1
  let A' : ℝ := A * (M / η)
  have hη : 0 < η := by dsimp [η]; linarith
  have hr : 0 < radius := hr'.trans hr_lt
  have hM : 0 < M := by dsimp [M]; positivity
  have hA' : 0 < A' := by dsimp [A']; positivity
  let idx : Fin 5 := tailIdx m
  refine ⟨G, c, A', P, hG, hc, hA', hP, fun j R R' q ζ w hR hRR' hR2 hq hqR hζ hw hcap => ?_⟩
  have hζnorm : ‖ζ‖ < radius' := by
    simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hζidx : ‖ζ idx‖ ≤ radius :=
    (norm_le_pi_norm ζ idx).trans (hζnorm.le.trans hr_lt.le)
  have hcoef : ‖c₀ + c₁ * ζ idx‖ ≤ M := by
    calc
      ‖c₀ + c₁ * ζ idx‖ ≤ ‖c₀‖ + ‖c₁‖ * ‖ζ idx‖ := by
        calc
          ‖c₀ + c₁ * ζ idx‖ ≤ ‖c₀‖ + ‖c₁ * ζ idx‖ := norm_add_le _ _
          _ = ‖c₀‖ + ‖c₁‖ * ‖ζ idx‖ := by rw [norm_mul]
      _ ≤ ‖c₀‖ + ‖c₁‖ * radius :=
        by
          simpa [add_comm] using
            add_le_add_right (mul_le_mul_of_nonneg_left hζidx (norm_nonneg c₁)) (‖c₀‖)
      _ ≤ M := by dsimp [M]; linarith
  have hqR' : ‖q‖ < spread * R' := by
    have hmul : spread * R ≤ spread * R' := mul_le_mul_of_nonneg_left hRR' hsp.le
    exact hqR.trans_le hmul
  let D : ℝ := A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R)
  have hfd := capNorm_fderiv_fringe_anchorDiff_zeta_le hr' hr_lt hsp X idx (tailIdx_ne_zero m) (B := D)
    j R R' hq hqR hRR' hζ hw hcap (by
      intro ζ' hζ' hc'
      exact hbound j R R' q ζ' w hR hRR' hR2 hq hqR hζ' hw hc')
  have hRdiff : DifferentiableAt ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => X.fringe j R p.1 p.2.1 p.2.2)
      (q, ζ, w) :=
    (X.fringe_analytic j R (q, ζ, w)
      ⟨hq, hqR, Metric.ball_subset_ball hr_lt.le hζ, hw, capR_of_capR' hRR' hcap⟩).differentiableAt
  have hR'diff : DifferentiableAt ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => X.fringe j R' p.1 p.2.1 p.2.2)
      (q, ζ, w) :=
    (X.fringe_analytic j R' (q, ζ, w) ⟨hq, hqR', Metric.ball_subset_ball hr_lt.le hζ, hw, hcap⟩).differentiableAt
  have hderiv_eq :
      fderiv ℂ
        (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
          X.fringe j R p.1 p.2.1 p.2.2 - X.fringe j R' p.1 p.2.1 p.2.2)
        (q, ζ, w) (0, Pi.single idx 1, 0) =
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        X.fringe j R p.1 p.2.1 p.2.2) (q, ζ, w) (0, Pi.single idx 1, 0) -
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        X.fringe j R' p.1 p.2.1 p.2.2) (q, ζ, w) (0, Pi.single idx 1, 0) := by
    change fderiv ℂ
      ((fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => X.fringe j R p.1 p.2.1 p.2.2) -
        (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => X.fringe j R' p.1 p.2.1 p.2.2))
      (q, ζ, w) (0, Pi.single idx 1, 0) = _
    rw [fderiv_sub hRdiff hR'diff]
    simp
  rw [CapPiece.derivTailLinear_fringe, CapPiece.derivTailLinear_fringe]
  rw [← mul_sub, ← hderiv_eq, norm_mul]
  have hD_nonneg : 0 ≤ D := by dsimp [D]; positivity
  calc
    ‖c₀ + c₁ * ζ idx‖ *
        ‖fderiv ℂ
          (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
            X.fringe j R p.1 p.2.1 p.2.2 - X.fringe j R' p.1 p.2.1 p.2.2)
          (q, ζ, w) (0, Pi.single idx 1, 0)‖ ≤ M * (D / η) :=
      mul_le_mul hcoef hfd (norm_nonneg _) (by positivity)
    _ = A' * G ^ (j + 1) * (j.factorial : ℝ) *
          (1 + R) ^ P * Real.exp (-c * R) := by
        dsimp [A', D, M, η]
        ring


/- Proof sketch. `CapPiece.profileShear_fringe` (rfl): `c ζ₀ ∂_{ζ₁} X.fringe j R`; Cauchy in `ζ₁` on radius `radius - radius'`,
`‖c ζ₀‖ ≤ ‖c‖ radius`; same `G c P`. Pattern: the `fringe_gevrey` proof of `CapPiece.profileShear`. -/
/-- The profile shear of a kernel piece keeps its anchor stability. Source: `06-additive.tex:780–781,1197–1208`. -/
theorem CapPiece.AnchorStable.profileShear {a d : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (c : ℂ) {X : CapPiece a d radius inner room spread cap} (hX : X.AnchorStable) :
    (CapPiece.profileShear hr' hr_lt hsp c X).AnchorStable := by
  obtain ⟨G, decay, A, power, hG, hdecay, hA, hpower, hanchor⟩ := hX
  have hr : 0 < radius := hr'.trans hr_lt
  let η : ℝ := (radius - radius') / 8
  have hη : 0 < η := by dsimp [η]; linarith
  have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
    Metric.ball_subset_ball (by linarith)
  let K : ℝ := ‖c‖ * radius / η + 1
  let A' : ℝ := A * K
  have hK_nonneg : 0 ≤ ‖c‖ * radius / η :=
    div_nonneg (mul_nonneg (norm_nonneg c) hr.le) hη.le
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hA' : 0 < A' := by
    dsimp [A']
    exact mul_pos hA (lt_of_lt_of_le zero_lt_one hK1)
  refine ⟨G, decay, A', power, hG, hdecay, hA', hpower, ?_⟩
  intro j R R' q ζ w hR hRR' hR'2 hq hqR hζ hw hcap
  let E := ℂ × (Fin 5 → ℂ) × ComplexSpace a
  let p : E := (q, ζ, w)
  let v : E := (0, Pi.single (1 : Fin 5) (1 : ℂ), 0)
  let fR : E → ℂ := fun x => X.fringe j R x.1 x.2.1 x.2.2
  let fR' : E → ℂ := fun x => X.fringe j R' x.1 x.2.1 x.2.2
  let Δ : E → ℂ := fR - fR'
  let B : ℝ := A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ power *
    Real.exp (-decay * R)
  have hζlt : ‖ζ‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hζbig : ζ ∈ Metric.ball 0 radius :=
    Metric.ball_subset_ball hr_lt.le hζ
  have hqR' : ‖q‖ < spread * R' := by
    exact lt_of_lt_of_le hqR (mul_le_mul_of_nonneg_left hRR' hsp.le)
  have hζ0 : ‖ζ 0‖ ≤ radius := by
    calc
      ‖ζ 0‖ ≤ ‖ζ‖ := norm_le_pi_norm ζ 0
      _ ≤ radius' := hζlt.le
      _ ≤ radius := hr_lt.le
  have hfactor : ‖c‖ * ‖ζ 0‖ ≤ ‖c‖ * radius :=
    mul_le_mul_of_nonneg_left hζ0 (norm_nonneg c)
  have hRdiff : DifferentiableAt ℂ fR p := by
    simpa [fR, p] using
      (X.fringe_analytic j R p ⟨hq, hqR, hζbig, hw, capR_of_capR' hRR' hcap⟩).differentiableAt
  have hR'diff : DifferentiableAt ℂ fR' p := by
    simpa [fR', p] using
      (X.fringe_analytic j R' p ⟨hq, hqR', hζbig, hw, hcap⟩).differentiableAt
  have hΔderiv : fderiv ℂ Δ p v = fderiv ℂ fR p v - fderiv ℂ fR' p v := by
    change (fderiv ℂ (fR - fR') p) v = _
    rw [fderiv_sub hRdiff hR'diff]
    simp
  have hmulderiv :
      c * ζ 0 * fderiv ℂ fR p v - c * ζ 0 * fderiv ℂ fR' p v =
        c * ζ 0 * fderiv ℂ Δ p v := by
    rw [hΔderiv]
    ring
  have hshift : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      ζ + t • Pi.single (1 : Fin 5) (1 : ℂ) ∈ Metric.ball 0 radius := by
    intro t ht
    exact zeta_shift_mem_ball hr' hr_lt 1 hζ (hsub_2_4 ht)
  have hpoint (t : ℂ) :
      p + t • v = (q, ζ + t • Pi.single (1 : Fin 5) (1 : ℂ), w) := by
    change (q, ζ, w) + t • (0, Pi.single (1 : Fin 5) (1 : ℂ), 0) =
      (q, ζ + t • Pi.single (1 : Fin 5) (1 : ℂ), w)
    apply Prod.ext
    · simp
    · apply Prod.ext
      · rfl
      · simp
  have hdom : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      (p + t • v).1 ∈ inner ∧ ‖(p + t • v).1‖ < spread * R ∧
        (p + t • v).2.1 ∈ Metric.ball 0 radius ∧ (p + t • v).2.2 ∈ room ∧
        ‖(p + t • v).2.1 0‖ ^ d * R < cap * ‖(p + t • v).1‖ := by
    intro t ht
    rw [hpoint t]
    exact ⟨hq, hqR, hshift t ht, hw, capShift_zeta fin5_one_ne_zero t (capR_of_capR' hRR' hcap)⟩
  have hdom' : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      (p + t • v).1 ∈ inner ∧ ‖(p + t • v).1‖ < spread * R' ∧
        (p + t • v).2.1 ∈ Metric.ball 0 radius ∧ (p + t • v).2.2 ∈ room ∧
        ‖(p + t • v).2.1 0‖ ^ d * R' < cap * ‖(p + t • v).1‖ := by
    intro t ht
    rw [hpoint t]
    exact ⟨hq, hqR', hshift t ht, hw, capShift_zeta fin5_one_ne_zero t hcap⟩
  have hdiff : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      DifferentiableAt ℂ Δ (p + t • v) := by
    intro t ht
    have h₁ : DifferentiableAt ℂ fR (p + t • v) := by
      simpa [fR] using (X.fringe_analytic j R (p + t • v) (hdom t ht)).differentiableAt
    have h₂ : DifferentiableAt ℂ fR' (p + t • v) := by
      simpa [fR'] using (X.fringe_analytic j R' (p + t • v) (hdom' t ht)).differentiableAt
    simpa [Δ] using h₁.sub h₂
  have hbound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      ‖Δ (p + t • v)‖ ≤ B := by
    intro t ht
    let ζt : Fin 5 → ℂ := ζ + t • Pi.single (1 : Fin 5) (1 : ℂ)
    have hζt : ζt ∈ Metric.ball 0 radius := by simpa [ζt] using hshift t ht
    have hb : ‖X.fringe j R q ζt w - X.fringe j R' q ζt w‖ ≤
        A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ power *
          Real.exp (-decay * R) := by
      exact hanchor j R R' q ζt w hR hRR' hR'2 hq hqR hζt hw
        (capShift_zeta fin5_one_ne_zero t hcap)
    rw [hpoint t]
    change ‖X.fringe j R q ζt w - X.fringe j R' q ζt w‖ ≤
      A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ power *
        Real.exp (-decay * R)
    exact hb
  have hfd := norm_fderiv_apply_le_of_ball (G := Δ) (p := p) (v := v) hη hdiff hbound
  rw [CapPiece.profileShear_fringe hr' hr_lt hsp c X j R q ζ w,
      CapPiece.profileShear_fringe hr' hr_lt hsp c X j R' q ζ w]
  rw [hmulderiv]
  rw [norm_mul, norm_mul]
  calc
    ‖c‖ * ‖ζ 0‖ * ‖fderiv ℂ Δ p v‖ ≤ (‖c‖ * radius) * (B / η) :=
      mul_le_mul hfactor hfd (norm_nonneg _) (by positivity)
    _ = (‖c‖ * radius / η) * B := by ring
    _ ≤ K * B := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [B]; positivity)
      dsimp [K]
      linarith
    _ = A' * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ power *
          Real.exp (-decay * R) := by
      dsimp [A', B]
      ring


/-- A profile Euler operator of a capped kernel piece keeps its anchor stability: Cauchy on the
multiplicative disc of radius `2 κ ‖ζ_b‖`, which keeps the cap at `R'`; the factor `ζ_b` cancels the
radius. Source: `06-additive.tex:780–781,1077–1078,1197–1208`. -/
theorem CapPiece.AnchorStable.profileEuler {a d : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (b : Fin 2) (c : ℂ) {X : CapPiece a d radius inner room spread cap} (hX : X.AnchorStable) :
    (CapPiece.profileEuler hr' hr_lt hsp hcap' hcap_lt b c X).AnchorStable := by
  rcases hX with ⟨G, c₀, A, P, hG, hc₀, hA, hP, hstable⟩
  have hκ : 0 < eulerKappa d radius radius' cap cap' := eulerKappa_pos hr' hr_lt hcap' hcap_lt
  let A' : ℝ := A * (‖c‖ + 1) / eulerKappa d radius radius' cap cap'
  have hA' : 0 < A' := by positivity
  refine ⟨G, c₀, A', P, hG, hc₀, hA', hP, ?_⟩
  intro j R R' q ζ w hR hRR' hR' hq hqR hζ hw hcap
  have hR'0 : 0 ≤ R' := by linarith
  have hqR' : ‖q‖ < spread * R' := lt_of_lt_of_le hqR (mul_le_mul_of_nonneg_left hRR' hsp.le)
  let F_R : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ := fun p => X.fringe j R p.1 p.2.1 p.2.2
  let F_R' : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ := fun p => X.fringe j R' p.1 p.2.1 p.2.2
  let v : ℂ × (Fin 5 → ℂ) × ComplexSpace a := (0, Pi.single (headIdx b) 1, 0)
  let B : ℝ := A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c₀ * R)
  have hB : 0 ≤ B := by positivity
  have hfactor :
      c * ζ (headIdx b) * fderiv ℂ F_R (q, ζ, w) v -
        c * ζ (headIdx b) * fderiv ℂ F_R' (q, ζ, w) v =
      c * (ζ (headIdx b) * (fderiv ℂ F_R (q, ζ, w) v - fderiv ℂ F_R' (q, ζ, w) v)) := by ring
  rw [CapPiece.profileEuler_fringe, CapPiece.profileEuler_fringe, hfactor, norm_mul, norm_mul]
  by_cases h0 : ζ (headIdx b) = 0
  · rw [h0, norm_zero, zero_mul, mul_zero]
    positivity
  have hpos : 0 < ‖ζ (headIdx b)‖ := norm_pos_iff.mpr h0
  have hη : 0 < eulerKappa d radius radius' cap cap' * ‖ζ (headIdx b)‖ := mul_pos hκ hpos
  have hshift : ∀ t ∈ Metric.ball (0 : ℂ)
      (2 * (eulerKappa d radius radius' cap cap' * ‖ζ (headIdx b)‖)),
      ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ) ∈ Metric.ball 0 radius ∧
        ‖(ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ)) 0‖ ^ d * R' < cap * ‖q‖ := by
    intro t ht
    obtain ⟨h1, h2⟩ := eulerShift_mem hr' hr_lt hcap' hcap_lt b le_rfl hζ hR'0 hcap ht
    exact ⟨Metric.ball_subset_ball (by linarith) h1, h2⟩
  have hpt : ∀ t : ℂ, ((q, ζ, w) : ℂ × (Fin 5 → ℂ) × ComplexSpace a) + t • v =
      (q, ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ), w) := by
    intro t
    change (q, ζ, w) + t • ((0 : ℂ), (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ),
      (0 : ComplexSpace a)) = (q, ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ), w)
    apply Prod.ext
    · simp
    · apply Prod.ext
      · rfl
      · simp
  let g : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ := fun z => F_R z - F_R' z
  have hdiff : ∀ t ∈ Metric.ball (0 : ℂ)
      (2 * (eulerKappa d radius radius' cap cap' * ‖ζ (headIdx b)‖)),
      DifferentiableAt ℂ g ((q, ζ, w) + t • v) := by
    intro t ht
    rw [hpt t]
    have h1 := (X.fringe_analytic j R (q, ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ), w)
      ⟨hq, hqR, (hshift t ht).1, hw, capR_of_capR' hRR' (hshift t ht).2⟩).differentiableAt
    have h2 := (X.fringe_analytic j R' (q, ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ), w)
      ⟨hq, hqR', (hshift t ht).1, hw, (hshift t ht).2⟩).differentiableAt
    exact h1.sub h2
  have hbound : ∀ t ∈ Metric.ball (0 : ℂ)
      (2 * (eulerKappa d radius radius' cap cap' * ‖ζ (headIdx b)‖)),
      ‖g ((q, ζ, w) + t • v)‖ ≤ B := by
    intro t ht
    rw [hpt t]
    exact hstable j R R' q _ w hR hRR' hR' hq hqR (hshift t ht).1 hw (hshift t ht).2
  have hfd := norm_fderiv_apply_le_of_ball (G := g) (p := (q, ζ, w)) (v := v) hη hdiff hbound
  have hζbig : ζ ∈ Metric.ball 0 radius := Metric.ball_subset_ball hr_lt.le hζ
  have hcapζ : ‖ζ 0‖ ^ d * R' < cap * ‖q‖ :=
    hcap.trans_le (mul_le_mul_of_nonneg_right hcap_lt.le (norm_nonneg _))
  have hdR : DifferentiableAt ℂ F_R (q, ζ, w) :=
    (X.fringe_analytic j R (q, ζ, w) ⟨hq, hqR, hζbig, hw, capR_of_capR' hRR' hcapζ⟩).differentiableAt
  have hdR' : DifferentiableAt ℂ F_R' (q, ζ, w) :=
    (X.fringe_analytic j R' (q, ζ, w) ⟨hq, hqR', hζbig, hw, hcapζ⟩).differentiableAt
  have hsplit : fderiv ℂ g (q, ζ, w) v = fderiv ℂ F_R (q, ζ, w) v - fderiv ℂ F_R' (q, ζ, w) v := by
    have hg : g = F_R - F_R' := rfl
    rw [hg, fderiv_sub hdR hdR']
    rfl
  rw [← hsplit]
  calc ‖c‖ * (‖ζ (headIdx b)‖ * ‖fderiv ℂ g (q, ζ, w) v‖)
      ≤ (‖c‖ + 1) * (‖ζ (headIdx b)‖ *
          (B / (eulerKappa d radius radius' cap cap' * ‖ζ (headIdx b)‖))) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hfd (norm_nonneg _))
          (by positivity) (by positivity)
    _ = A' * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c₀ * R) := by
        dsimp only [A', B]
        field_simp

end WordJets

end Hilbert16.AdditiveB
