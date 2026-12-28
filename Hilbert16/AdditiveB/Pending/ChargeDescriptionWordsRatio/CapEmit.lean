import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ChargeDescriptionDeriv
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivInner
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivTail
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivW
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapPiece
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapProfileEuler
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapProfileShear
import Hilbert16.Blueprint.Controls
/-! # The derived capped kernel pieces of one derivative step

The kernel pieces of the derivative of a charge description along one direction, term by term
(the charge factor, the prefactor shifts, the `Q⁻¹` degree, the inner clock, the bounded
arguments and the chain rule through the small arguments), with the cap lowered from `cap` to
`cap'` by the inner-clock and Euler pieces, and the derivative of the charge sums. At the actual
small arguments the cap reads `R < cap * ‖Q‖`.
Source: `06-additive.tex:1077–1078,1197–1208`. -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom)

namespace WordJets

open Hilbert16.AdditiveA
open scoped BigOperators

/-- At the actual small arguments, `‖ζ 0‖ ^ d = ‖q‖ / ‖Q‖`, so the cap holds once `R < cap ‖Q‖`. -/
lemma capArg_lt {d : ℕ} (hd : 0 < d) {q Q : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0) {R cap : ℝ}
    (hR : R < cap * ‖Q‖) :
    ‖chargeArguments d q Q 0‖ ^ d * R < cap * ‖q‖ := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hQpos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ
  have h0 : chargeArguments d q Q 0 = chargePower d 1 q * chargePower d (-1) Q := by
    simp [chargeArguments]
  have hpow : ‖chargeArguments d q Q 0‖ ^ d = ‖q‖ * ‖Q‖⁻¹ := by
    rw [h0, norm_mul, norm_chargePower, norm_chargePower, mul_pow,
      ← Real.rpow_mul_natCast (norm_nonneg _), ← Real.rpow_mul_natCast (norm_nonneg _)]
    have e1 : ((((1 : ℤ) : ℝ) / d) * d : ℝ) = 1 := by push_cast; field_simp
    have e2 : ((((-1 : ℤ) : ℝ) / d) * d : ℝ) = -1 := by push_cast; field_simp
    rw [e1, e2, Real.rpow_one, Real.rpow_neg_one]
  rw [hpow]
  have h1 : R / ‖Q‖ < cap := (div_lt_iff₀ hQpos).mpr hR
  calc ‖q‖ * ‖Q‖⁻¹ * R = ‖q‖ * (R / ‖Q‖) := by ring
    _ < ‖q‖ * cap := mul_lt_mul_of_pos_left h1 hqpos
    _ = cap * ‖q‖ := mul_comm _ _

lemma capInnerDelta_pos {δ_in cap cap' : ℝ} (hδ_in : 0 < δ_in) (hcap' : 0 < cap')
    (hcap_lt : cap' < cap) : 0 < min δ_in (1 - cap' / cap) := by
  have : cap' / cap < 1 := (div_lt_one (hcap'.trans hcap_lt)).mpr hcap_lt
  exact lt_min hδ_in (by linarith)

lemma capInnerBall {inner inner' : Set ℂ} {δ_in δ : ℝ}
    (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner) :
    ∀ q ∈ inner', Metric.ball q (min δ_in δ) ⊆ inner :=
  fun q hq => (Metric.ball_subset_ball (min_le_left _ _)).trans (hin_ball q hq)

/-- The derived pieces of one prefactor of one charge, with their prefactors. -/
@[irreducible] def capDerivFringeEmit {a : ℕ} (d n : ℕ) {radius radius' : ℝ}
    {inner inner' : Set ℂ} {room room' : Set (ComplexSpace a)}
    {spread spread' δ_in δ_w cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (basePiece : ℤ × ℤ × ℕ × ℕ → CapPiece a d radius inner room spread cap)
    (π : ℤ × ℤ × ℕ × ℕ) :
    List ((ℤ × ℤ × ℕ × ℕ) × CapPiece a d radius' inner' room' spread' cap') :=
  let P := basePiece π
  let P_mono := CapPiece.mono hr' hr_lt.le
    (subset_of_ball_subset hδ_in hin_ball) (subset_of_ball_subset hδ_w hroom)
    hsp' hsp_lt.le hcap_lt.le P
  let P_in := CapPiece.mono (cap' := cap) hr' hr_lt.le Subset.rfl
    (subset_of_ball_subset hδ_w hroom) (hsp'.trans hsp_lt) (le_refl spread) le_rfl P
  let P_w := CapPiece.mono hr' hr_lt.le
    (subset_of_ball_subset hδ_in hin_ball) Subset.rfl hsp' hsp_lt.le hcap_lt.le P
  let P_rad := CapPiece.mono (cap' := cap) (hr'.trans hr_lt) (le_refl radius)
    (subset_of_ball_subset hδ_in hin_ball) (subset_of_ball_subset hδ_w hroom)
    hsp' hsp_lt.le le_rfl P
  let P_radc := CapPiece.mono (hr'.trans hr_lt) (le_refl radius)
    (subset_of_ball_subset hδ_in hin_ball) (subset_of_ball_subset hδ_w hroom)
    hsp' hsp_lt.le hcap_lt.le P
  [ (π, CapPiece.scale hsp' ((n : ℂ) * (v_q - v_Q)) 0 P_mono),
    ((π.1 - d, π.2.1, π.2.2.1, π.2.2.2),
      CapPiece.scale hsp' (((π.1 : ℂ) / (d : ℂ)) * v_q) 0 P_mono),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2),
      CapPiece.scale hsp' (((π.2.1 : ℂ) / (d : ℂ)) * v_Q) (-v_Q) P_mono),
    ((π.1 - d, π.2.1, π.2.2.1 - 1, π.2.2.2),
      CapPiece.scale hsp' ((π.2.2.1 : ℂ) * v_q) 0 P_mono),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2 - 1),
      CapPiece.scale hsp' ((π.2.2.2 : ℂ) * v_Q) 0 P_mono),
    (π, CapPiece.derivInner hr' hsp' hsp_lt (capInnerDelta_pos hδ_in hcap' hcap_lt)
      (capInnerBall hin_ball) hin_gt (hcap'.trans hcap_lt) (min_le_right _ _) v_q P_in),
    (π, CapPiece.derivW hr' hsp' hδ_w hroom v_w P_w),
    ((π.1 - d, π.2.1, π.2.2.1, π.2.2.2),
      CapPiece.profileEuler hr' hr_lt hsp' hcap' hcap_lt 0 (v_q / (d : ℂ)) P_rad),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2),
      CapPiece.profileEuler hr' hr_lt hsp' hcap' hcap_lt 0 (-v_Q / (d : ℂ)) P_rad),
    ((π.1 - d, π.2.1, π.2.2.1, π.2.2.2),
      CapPiece.profileEuler hr' hr_lt hsp' hcap' hcap_lt 1 (v_q / (d : ℂ)) P_rad),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2),
      CapPiece.profileEuler hr' hr_lt hsp' hcap' hcap_lt 1 (-v_Q / (d : ℂ)) P_rad),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2),
      CapPiece.profileShear hr' hr_lt hsp' v_Q P_radc),
    ((π.1 - d, π.2.1, π.2.2.1, π.2.2.2),
      CapPiece.profileShear hr' hr_lt hsp' (-v_q) P_radc),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2),
      CapPiece.derivTailLinear hr' hr_lt hsp' 0 0 (-v_Q / (d : ℂ)) P_radc),
    ((π.1, π.2.1 - d - 1, π.2.2.1, π.2.2.2),
      CapPiece.derivTailLinear hr' hr_lt hsp' 0 v_Q 0 P_radc),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2),
      CapPiece.derivTailLinear hr' hr_lt hsp' 1 0 (-v_Q / (d : ℂ)) P_radc),
    ((π.1 - d, π.2.1 - 1, π.2.2.1, π.2.2.2),
      CapPiece.derivTailLinear hr' hr_lt hsp' 1 v_q 0 P_radc),
    ((π.1 - d, π.2.1, π.2.2.1, π.2.2.2),
      CapPiece.derivTailLinear hr' hr_lt hsp' 2 0 (-v_q / (d : ℂ)) P_radc),
    ((π.1 - d - 1, π.2.1, π.2.2.1, π.2.2.2),
      CapPiece.derivTailLinear hr' hr_lt hsp' 2 v_q 0 P_radc) ]

/-- The prefactors of the derived pieces of one charge. -/
def capDerivPrefactors {a : ℕ} (d n : ℕ) {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (S : Finset (ℤ × ℤ × ℕ × ℕ))
    (basePiece : ℤ × ℤ × ℕ × ℕ → CapPiece a d radius inner room spread cap) :
    Finset (ℤ × ℤ × ℕ × ℕ) :=
  (((S.toList.flatMap
    (capDerivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt
      v_q v_Q v_w basePiece)).map Prod.fst)).toFinset

/-- The derived piece of one charge at one prefactor: the sum of the emitted pieces. -/
def capDerivKernelPiece {a : ℕ} (d n : ℕ) {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (S : Finset (ℤ × ℤ × ℕ × ℕ))
    (basePiece : ℤ × ℤ × ℕ × ℕ → CapPiece a d radius inner room spread cap)
    (π' : ℤ × ℤ × ℕ × ℕ) :
    CapPiece a d radius' inner' room' spread' cap' :=
  CapPiece.listSum hr' hsp'
    (filterSnd
      (S.toList.flatMap
        (capDerivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt
          v_q v_Q v_w basePiece))
      π')

lemma CapPiece.mono_fringe {a d : ℕ} {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' cap cap' : ℝ}
    (hr' : 0 < radius') (hr_le : radius' ≤ radius)
    (hin : inner' ⊆ inner) (hrm : room' ⊆ room)
    (hsp' : 0 < spread') (hsp_le : spread' ≤ spread) (hcap_le : cap' ≤ cap)
    (P : CapPiece a d radius inner room spread cap) :
    (CapPiece.mono hr' hr_le hin hrm hsp' hsp_le hcap_le P).fringe = P.fringe := rfl

lemma CapPiece.scale_fringe {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hsp : 0 < spread) (c₀ c₁ : ℂ)
    (P : CapPiece a d radius inner room spread cap)
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (CapPiece.scale hsp c₀ c₁ P).fringe j R q ζ w =
      (c₀ + c₁ * (j : ℂ)) * P.fringe j R q ζ w := rfl

lemma CapPiece.derivInner_fringe {a d : ℕ} {radius : ℝ} {inner inner' : Set ℂ}
    {room : Set (ComplexSpace a)} {spread spread' δ_in cap cap' : ℝ}
    (hr : 0 < radius) (hsp' : 0 < spread') (hsp_lt : spread' < spread) (hδ_in : 0 < δ_in)
    (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖) (hcap_pos : 0 < cap) (hδ_cap : δ_in ≤ 1 - cap' / cap)
    (v_q : ℂ) (P : CapPiece a d radius inner room spread cap)
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (CapPiece.derivInner hr hsp' hsp_lt hδ_in hin_ball hin_gt hcap_pos hδ_cap v_q P).fringe
        j R q ζ w =
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
        (q, ζ, w) (v_q, 0, 0) := rfl

lemma CapPiece.derivW_fringe {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread cap δ_w : ℝ}
    (hr : 0 < radius) (hsp : 0 < spread) (hδ_w : 0 < δ_w)
    (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_w : ComplexSpace a) (P : CapPiece a d radius inner room spread cap)
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (CapPiece.derivW hr hsp hδ_w hroom v_w P).fringe j R q ζ w =
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
        (q, ζ, w) (0, 0, v_w) := rfl

lemma CapPiece.profileEuler_fringe {a d : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (b : Fin 2) (c : ℂ) (P : CapPiece a d radius inner room spread cap)
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (CapPiece.profileEuler hr' hr_lt hsp hcap' hcap_lt b c P).fringe j R q ζ w =
      c * ζ (headIdx b) *
        fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
          (q, ζ, w) (0, Pi.single (headIdx b) 1, 0) := rfl

lemma CapPiece.profileShear_fringe {a d : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (c : ℂ) (P : CapPiece a d radius inner room spread cap)
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (CapPiece.profileShear hr' hr_lt hsp c P).fringe j R q ζ w =
      c * ζ 0 *
        fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
          (q, ζ, w) (0, Pi.single 1 1, 0) := rfl

lemma CapPiece.derivTailLinear_fringe {a d : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (m : Fin 3) (c₀ c₁ : ℂ) (P : CapPiece a d radius inner room spread cap)
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (CapPiece.derivTailLinear hr' hr_lt hsp m c₀ c₁ P).fringe j R q ζ w =
      (c₀ + c₁ * ζ (tailIdx m)) *
        fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
          (q, ζ, w) (0, Pi.single (tailIdx m) 1, 0) := rfl

lemma capDerivFringeEmit_sum_eq {a d : ℕ} (hd : 0 < d) (n J : ℕ)
    {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (basePiece : ℤ × ℤ × ℕ × ℕ → CapPiece a d radius inner room spread cap)
    (π : ℤ × ℤ × ℕ × ℕ) (R : ℝ) {q Q : ℂ} (hq_ne : q ≠ 0) (hQ_ne : Q ≠ 0)
    (w : ComplexSpace a) :
    let ζ := chargeArguments d q Q
    let dζ := chargeArgumentsDeriv d q Q v_q v_Q
    (n : ℂ) * (v_q - v_Q) *
        (chargePrefactor d π q Q *
          ∑ j ∈ Finset.range J, (basePiece π).fringe j R q ζ w * Q⁻¹ ^ j) +
      ((((π.1 : ℂ) / (d : ℂ) * v_q * chargePrefactor d (π.1 - d, π.2.1, π.2.2.1, π.2.2.2) q Q +
          (π.2.1 : ℂ) / (d : ℂ) * v_Q * chargePrefactor d (π.1, π.2.1 - d, π.2.2.1, π.2.2.2) q Q +
          (π.2.2.1 : ℂ) * v_q * chargePrefactor d (π.1 - d, π.2.1, π.2.2.1 - 1, π.2.2.2) q Q +
          (π.2.2.2 : ℂ) * v_Q * chargePrefactor d (π.1, π.2.1 - d, π.2.2.1, π.2.2.2 - 1) q Q) *
        ∑ j ∈ Finset.range J, (basePiece π).fringe j R q ζ w * Q⁻¹ ^ j) +
      chargePrefactor d π q Q *
        ∑ j ∈ Finset.range J,
          ((fderiv ℂ
                (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                  (basePiece π).fringe j R p.1 p.2.1 p.2.2)
                (q, ζ, w) (v_q, 0, 0) +
              (∑ i : Fin 5, dζ i *
                fderiv ℂ
                  (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                    (basePiece π).fringe j R p.1 p.2.1 p.2.2)
                  (q, ζ, w) (0, Pi.single i 1, 0)) +
              fderiv ℂ
                (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                  (basePiece π).fringe j R p.1 p.2.1 p.2.2)
                (q, ζ, w) (0, 0, v_w)) * Q⁻¹ ^ j +
            (basePiece π).fringe j R q ζ w * (-(j : ℂ) * v_Q * Q⁻¹ ^ (j + 1)))) =
      (((capDerivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt
          v_q v_Q v_w basePiece π).map (fun e =>
        chargePrefactor d e.1 q Q *
          ∑ j ∈ Finset.range J, e.2.fringe j R q ζ w * Q⁻¹ ^ j)).sum) := by
  intro ζ dζ
  unfold capDerivFringeEmit
  dsimp only
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  dsimp only [CapPiece.scale_fringe, CapPiece.derivInner_fringe, CapPiece.derivW_fringe,
    CapPiece.profileEuler_fringe, CapPiece.profileShear_fringe,
    CapPiece.derivTailLinear_fringe, CapPiece.mono_fringe]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_five]
  have hdζ0 : dζ 0 = (v_q / (d : ℂ)) * q⁻¹ * ζ 0 + (-v_Q / (d : ℂ)) * Q⁻¹ * ζ 0 := rfl
  have hdζ1 : dζ 1 = (v_q / (d : ℂ)) * q⁻¹ * ζ 1 + (-v_Q / (d : ℂ)) * Q⁻¹ * ζ 1 +
      v_Q * Q⁻¹ * ζ 0 + (-v_q) * q⁻¹ * ζ 0 := rfl
  have hdζ2 : dζ 2 = (-v_Q / (d : ℂ)) * Q⁻¹ * ζ 2 + v_Q * Q⁻¹ * chargePower d (-1) Q := rfl
  have hdζ3 : dζ 3 = (-v_Q / (d : ℂ)) * Q⁻¹ * ζ 3 + v_q * q⁻¹ * chargePower d (-1) Q := rfl
  have hdζ4 : dζ 4 = (-v_q / (d : ℂ)) * q⁻¹ * ζ 4 + v_q * q⁻¹ * chargePower d (-1) q := rfl
  have hh0 : headIdx 0 = (0 : Fin 5) := rfl
  have hh1 : headIdx 1 = (1 : Fin 5) := rfl
  have ht0 : tailIdx 0 = (2 : Fin 5) := rfl
  have ht1 : tailIdx 1 = (3 : Fin 5) := rfl
  have ht2 : tailIdx 2 = (4 : Fin 5) := rfl
  have hp_q : chargePrefactor d (π.1 - d, π.2.1, π.2.2.1, π.2.2.2) q Q =
      chargePrefactor d π q Q * q⁻¹ := (chargePrefactor_mul_inv_q hd π hq_ne Q).symm
  have hp_Q : chargePrefactor d (π.1, π.2.1 - d, π.2.2.1, π.2.2.2) q Q =
      chargePrefactor d π q Q * Q⁻¹ := (chargePrefactor_mul_inv_Q hd π q hQ_ne).symm
  have hp_QQ : chargePrefactor d (π.1, π.2.1 - d - 1, π.2.2.1, π.2.2.2) q Q =
      chargePrefactor d π q Q * Q⁻¹ * chargePower d (-1) Q := by
    rw [← chargePrefactor_mul_Q_neg_one hd (π.1, π.2.1 - d, π.2.2.1, π.2.2.2) q hQ_ne, hp_Q]
  have hp_qQ : chargePrefactor d (π.1 - d, π.2.1 - 1, π.2.2.1, π.2.2.2) q Q =
      chargePrefactor d π q Q * q⁻¹ * chargePower d (-1) Q := by
    rw [← chargePrefactor_mul_Q_neg_one hd (π.1 - d, π.2.1, π.2.2.1, π.2.2.2) q hQ_ne, hp_q]
  have hp_qq : chargePrefactor d (π.1 - d - 1, π.2.1, π.2.2.1, π.2.2.2) q Q =
      chargePrefactor d π q Q * q⁻¹ * chargePower d (-1) q := by
    rw [← chargePrefactor_mul_q_neg_one hd (π.1 - d, π.2.1, π.2.2.1, π.2.2.2) hq_ne Q, hp_q]
  rw [hdζ0, hdζ1, hdζ2, hdζ3, hdζ4, hh0, hh1, ht0, ht1, ht2,
    hp_QQ, hp_qQ, hp_qq, hp_q, hp_Q, pow_succ]
  ring

lemma capHasDerivAt_chargeFringeSummand_exp_slice {a d : ℕ} (hd : 0 < d) (n J : ℕ)
    {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (basePiece : ℤ × ℤ × ℕ × ℕ → CapPiece a d radius inner room spread cap)
    (π : ℤ × ℤ × ℕ × ℕ)
    {R : ℝ} {q Q : ℂ} {w : ComplexSpace a}
    (hq : q ∈ inner') (hqR : ‖q‖ < spread * R)
    (hq_slit : q ∈ Complex.slitPlane) (hQ_slit : Q ∈ Complex.slitPlane)
    (hζ : chargeArguments d q Q ∈ Metric.ball 0 radius) (hw : w ∈ room')
    (hcapq : ‖chargeArguments d q Q 0‖ ^ d * R < cap * ‖q‖) :
    HasDerivAt
      (fun t : ℂ =>
        Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
          (chargePrefactor d π (q + t * v_q) (Q + t * v_Q) *
            ∑ j ∈ Finset.range J,
              (basePiece π).fringe j R (q + t * v_q)
                (chargeArguments d (q + t * v_q) (Q + t * v_Q)) (w + t • v_w) *
                (Q + t * v_Q)⁻¹ ^ j))
      (((capDerivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt
          v_q v_Q v_w basePiece π).map (fun e =>
        chargePrefactor d e.1 q Q *
          ∑ j ∈ Finset.range J,
            e.2.fringe j R q (chargeArguments d q Q) w * Q⁻¹ ^ j)).sum) 0 := by
  have hq_ne : q ≠ 0 := Complex.slitPlane_ne_zero hq_slit
  have hQ_ne : Q ≠ 0 := Complex.slitPlane_ne_zero hQ_slit
  have hq_in : q ∈ inner := hin_ball q hq (Metric.mem_ball_self hδ_in)
  have hw_rm : w ∈ room := hroom w hw (Metric.mem_ball_self hδ_w)
  let ζ := chargeArguments d q Q
  let dζ := chargeArgumentsDeriv d q Q v_q v_Q
  have he_t : HasDerivAt (fun t : ℂ => Complex.exp ((n : ℂ) * (v_q - v_Q) * t))
      ((n : ℂ) * (v_q - v_Q)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((n : ℂ) * (v_q - v_Q))).cexp
  have hpref := hasDerivAt_chargePrefactor_slice hd π hq_slit hQ_slit v_q v_Q
  have hsum_j : HasDerivAt
      (fun t : ℂ => ∑ j ∈ Finset.range J,
        (basePiece π).fringe j R (q + t * v_q)
          (chargeArguments d (q + t * v_q) (Q + t * v_Q)) (w + t • v_w) *
          (Q + t * v_Q)⁻¹ ^ j)
      (∑ j ∈ Finset.range J,
        ((fderiv ℂ
              (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                (basePiece π).fringe j R p.1 p.2.1 p.2.2)
              (q, ζ, w) (v_q, 0, 0) +
            (∑ i : Fin 5, dζ i *
              fderiv ℂ
                (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                  (basePiece π).fringe j R p.1 p.2.1 p.2.2)
                (q, ζ, w) (0, Pi.single i 1, 0)) +
            fderiv ℂ
              (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                (basePiece π).fringe j R p.1 p.2.1 p.2.2)
              (q, ζ, w) (0, 0, v_w)) * Q⁻¹ ^ j +
          (basePiece π).fringe j R q ζ w * (-(j : ℂ) * v_Q * Q⁻¹ ^ (j + 1)))) 0 := by
    refine hasDerivAt_finset_sum _ _ _ 0 fun j _ => ?_
    have hd_fr : DifferentiableAt ℂ
        (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => (basePiece π).fringe j R p.1 p.2.1 p.2.2)
        (q, ζ, w) :=
      ((basePiece π).fringe_analytic j R (q, ζ, w) ⟨hq_in, hqR, hζ, hw_rm, hcapq⟩).differentiableAt
    have hcomp : HasDerivAt
        (fun t : ℂ => (basePiece π).fringe j R (q + t * v_q)
          (chargeArguments d (q + t * v_q) (Q + t * v_Q)) (w + t • v_w))
        (fderiv ℂ
            (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
              (basePiece π).fringe j R p.1 p.2.1 p.2.2)
            (q, ζ, w) (v_q, 0, 0) +
          (∑ i : Fin 5, dζ i *
            fderiv ℂ
              (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                (basePiece π).fringe j R p.1 p.2.1 p.2.2)
              (q, ζ, w) (0, Pi.single i 1, 0)) +
          fderiv ℂ
            (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
              (basePiece π).fringe j R p.1 p.2.1 p.2.2)
            (q, ζ, w) (0, 0, v_w)) 0 :=
      hasDerivAt_fringe_comp
        (G := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
          (basePiece π).fringe j R p.1 p.2.1 p.2.2)
        (q_c := fun t => q + t * v_q)
        (ζ_c := fun t => chargeArguments d (q + t * v_q) (Q + t * v_Q))
        (dζ := dζ)
        hd_fr (by simp)
        (by simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v_q).const_add q)
        (by simp [ζ])
        (fun i => hasDerivAt_chargeArguments_slice hd hq_slit hQ_slit v_q v_Q i) v_w
    have hinv := hasDerivAt_inv_pow_slice hQ_ne v_Q j
    refine (hcomp.mul hinv).congr_deriv ?_
    simp only [zero_mul, zero_smul, add_zero]
    rfl
  have hprod_hd := he_t.mul (hpref.mul hsum_j)
  refine hprod_hd.congr_deriv ?_
  simp only [Pi.mul_apply, mul_zero, Complex.exp_zero, one_mul, zero_mul, zero_smul, add_zero]
  exact capDerivFringeEmit_sum_eq hd n J hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt
    v_q v_Q v_w basePiece π R hq_ne hQ_ne w

lemma capHasDerivAt_chargeFringeTerm_exp_slice {a d : ℕ} (hd : 0 < d) (n J : ℕ)
    {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (S : Finset (ℤ × ℤ × ℕ × ℕ))
    (basePiece : ℤ × ℤ × ℕ × ℕ → CapPiece a d radius inner room spread cap)
    {R : ℝ} {q Q : ℂ} {w : ComplexSpace a}
    (hq : q ∈ inner') (hqR : ‖q‖ < spread * R)
    (hq_slit : q ∈ Complex.slitPlane) (hQ_slit : Q ∈ Complex.slitPlane)
    (hζ : chargeArguments d q Q ∈ Metric.ball 0 radius) (hw : w ∈ room')
    (hcapq : ‖chargeArguments d q Q 0‖ ^ d * R < cap * ‖q‖) :
    HasDerivAt
      (fun t : ℂ =>
        Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
          chargeFringeTerm d S (fun π => (basePiece π).fringe) J R
            (q + t * v_q) (Q + t * v_Q) (w + t • v_w))
      (chargeFringeTerm d
        (capDerivPrefactors d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt
          v_q v_Q v_w S basePiece)
        (fun π' => (capDerivKernelPiece d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt
          v_q v_Q v_w S basePiece π').fringe)
        J R q Q w) 0 := by
  have hsum_all := hasDerivAt_finset_sum S _ _ 0
    (fun π _ => capHasDerivAt_chargeFringeSummand_exp_slice hd n J hr' hr_lt hsp' hsp_lt
      hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt v_q v_Q v_w basePiece π hq hqR hq_slit hQ_slit hζ hw hcapq)
  have hfun_eq :
      (fun t : ℂ => ∑ π ∈ S, Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
        (chargePrefactor d π (q + t * v_q) (Q + t * v_Q) *
          ∑ j ∈ Finset.range J,
            (basePiece π).fringe j R (q + t * v_q)
              (chargeArguments d (q + t * v_q) (Q + t * v_Q)) (w + t • v_w) *
              (Q + t * v_Q)⁻¹ ^ j)) =
      (fun t : ℂ => Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
        chargeFringeTerm d S (fun π => (basePiece π).fringe) J R
          (q + t * v_q) (Q + t * v_Q) (w + t • v_w)) := by
    funext t
    unfold chargeFringeTerm
    rw [Finset.mul_sum]
  rw [hfun_eq] at hsum_all
  refine hsum_all.congr_deriv ?_
  unfold chargeFringeTerm capDerivPrefactors capDerivKernelPiece
  rw [← sum_filterSnd_flatMap S
    (capDerivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt
      v_q v_Q v_w basePiece)
    (fun π' => chargePrefactor d π' q Q)
    (fun P => ∑ j ∈ Finset.range J, P.fringe j R q (chargeArguments d q Q) w * Q⁻¹ ^ j)]
  refine Finset.sum_congr rfl fun π' _ => ?_
  congr 1
  let M := filterSnd (S.toList.flatMap
    (capDerivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt
      v_q v_Q v_w basePiece)) π'
  have hswap :
      (∑ j ∈ Finset.range J,
        (CapPiece.listSum hr' hsp' M).fringe j R q (chargeArguments d q Q) w * Q⁻¹ ^ j) =
      (M.map (fun P => ∑ j ∈ Finset.range J,
        P.fringe j R q (chargeArguments d q Q) w * Q⁻¹ ^ j)).sum := by
    simp_rw [CapPiece.listSum_fringe, list_sum_mul_const, finset_sum_list_map_sum]
  exact hswap.symm

lemma capHasDerivAt_chargeFringeSum_slice {a d : ℕ} (hd : 0 < d) (K J : ℕ)
    {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (S : ℕ → Finset (ℤ × ℤ × ℕ × ℕ))
    (basePiece : ℕ → ℤ × ℤ × ℕ × ℕ → CapPiece a d radius inner room spread cap)
    {R : ℝ} {q Q : ℂ} {w : ComplexSpace a}
    (hq : q ∈ inner') (hqR : ‖q‖ < spread * R)
    (hq_slit : q ∈ Complex.slitPlane) (hQ_slit : Q ∈ Complex.slitPlane)
    (hζ : chargeArguments d q Q ∈ Metric.ball 0 radius) (hw : w ∈ room')
    (hcapq : ‖chargeArguments d q Q 0‖ ^ d * R < cap * ‖q‖) :
    HasDerivAt
      (fun t : ℂ =>
        chargeFringeSum d S (fun n π => (basePiece n π).fringe) K J R
          (q + t * v_q) (Q + t * v_Q) (w + t • v_w))
      (chargeFringeSum d
        (fun n => capDerivPrefactors d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt
          v_q v_Q v_w (S n) (basePiece n))
        (fun n π' => (capDerivKernelPiece d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt
          v_q v_Q v_w (S n) (basePiece n) π').fringe)
        K J R q Q w) 0 := by
  unfold chargeFringeSum
  refine hasDerivAt_finset_sum _ _ _ 0 fun n _ => ?_
  have hterm := capHasDerivAt_chargeFringeTerm_exp_slice hd n J hr' hr_lt hsp' hsp_lt
    hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt v_q v_Q v_w (S n) (basePiece n)
    hq hqR hq_slit hQ_slit hζ hw hcapq
  have hmul := hterm.const_mul (Complex.exp (-(n : ℂ) * (Q - q)))
  have hfun_eq :
      (fun t : ℂ => Complex.exp (-(n : ℂ) * (Q - q)) *
        (Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
          chargeFringeTerm d (S n) (fun π => (basePiece n π).fringe) J R
            (q + t * v_q) (Q + t * v_Q) (w + t • v_w))) =
      (fun t : ℂ => Complex.exp (-(n : ℂ) * ((Q + t * v_Q) - (q + t * v_q))) *
        chargeFringeTerm d (S n) (fun π => (basePiece n π).fringe) J R
          (q + t * v_q) (Q + t * v_Q) (w + t • v_w)) := by
    funext t
    rw [← mul_assoc, ← Complex.exp_add]
    congr 1
    congr 1
    ring
  rwa [hfun_eq] at hmul


end WordJets

end Hilbert16.AdditiveB
