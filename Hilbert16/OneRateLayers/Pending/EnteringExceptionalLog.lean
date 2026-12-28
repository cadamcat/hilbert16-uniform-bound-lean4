import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Entering-exceptional constants are logarithmic in the preceding reference logarithm -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

/-- Numerical form of the entering-exceptional logarithm: the constant of one positive band is at
most an affine function of the logarithm of the preceding reference logarithm, with the affine
constant fixed by a common geometry bound, a common start floor and a common polylogarithmic
power. -/
private lemma enteringExceptional_le_log_bound {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (G : AngularGeometry P) (B L S : ℝ) (pB : ℕ)
    (hB : 0 < B) (hL : Real.log B ≤ L) (hL0 : 0 ≤ L)
    (hcB : G.constant ≤ B) (hpB : G.polylogPower ≤ pB)
    (hfloor : ∀ (sign : Bool) (j : Fin m), 0 < j.val →
      P.anchor - S ≤ (G.room sign j).start)
    (j : Fin m) (hj : 0 < j.val) (u : ℝ) (hcs : G.commonStart < u) :
    P.enteringExceptional j ≤ (B + 2 * L + |S| + 1 + (pB : ℝ)) +
      (B + 2 * L + |S| + 1 + (pB : ℝ)) *
        Real.log (P.referenceLog ⟨j.val - 1, by omega⟩ u) := by
  set idx : Fin m := ⟨j.val - 1, by omega⟩ with hidx
  have hroom : (G.room true j).start < u := by
    rw [G.common_start true j]
    exact hcs
  have hf1 : 1 < P.referenceLog idx u :=
    G.reference_positive true j idx u hroom
  have hflog : 0 < Real.log (P.referenceLog idx u) := Real.log_pos hf1
  have hfpos : 0 < P.referenceLog idx u := by linarith
  by_cases hcase : G.constant < P.enteringExceptional j
  · -- large entering-exceptional constant: the entering speed forces the logarithm
    have hES := G.exceptional_large_speed true j hj u hroom hcase
    have hRU := (G.real_rate_bounds true j idx u hroom).2
    have hchain : Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / G.constant ≤
        G.constant * P.referenceLog idx u *
          (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower :=
      hES.trans hRU
    have hstep1 : Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) ≤
        (G.constant * P.referenceLog idx u *
          (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower) * G.constant := by
      have h := mul_le_mul_of_nonneg_right hchain G.constant_positive.le
      rwa [div_mul_cancel₀ _ (ne_of_gt G.constant_positive)] at h
    have hanchor : -S ≤ u - P.anchor := by
      have h := hfloor true j hj
      rw [G.common_start true j] at h
      linarith
    have hstep2 : Real.exp (P.enteringExceptional j) * Real.exp (-S) ≤
        Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hanchor) (Real.exp_pos _).le
    have hstep3 : Real.exp (P.enteringExceptional j) ≤
        (G.constant * P.referenceLog idx u *
          (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower) *
          G.constant * Real.exp S := by
      have h := mul_le_mul_of_nonneg_right (hstep2.trans hstep1) (Real.exp_pos S).le
      have hcancel : Real.exp (P.enteringExceptional j) * Real.exp (-S) * Real.exp S =
          Real.exp (P.enteringExceptional j) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rwa [hcancel] at h
    have hPpos : 0 < G.constant * P.referenceLog idx u *
        (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower :=
      mul_pos (mul_pos G.constant_positive hfpos) (pow_pos (by linarith) _)
    have hRpos : 0 < (G.constant * P.referenceLog idx u *
          (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower) *
          G.constant * Real.exp S :=
      mul_pos (mul_pos hPpos G.constant_positive) (Real.exp_pos S)
    have hlog_le := Real.log_le_log (Real.exp_pos (P.enteringExceptional j)) hstep3
    rw [Real.log_exp] at hlog_le
    have hlogR : Real.log ((G.constant * P.referenceLog idx u *
          (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower) *
          G.constant * Real.exp S) =
        Real.log G.constant + Real.log (P.referenceLog idx u) +
          (G.polylogPower : ℝ) * Real.log (1 + Real.log (P.referenceLog idx u)) +
          Real.log G.constant + S := by
      have hc : G.constant ≠ 0 := ne_of_gt G.constant_positive
      have hf : P.referenceLog idx u ≠ 0 := ne_of_gt hfpos
      have hp : (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower ≠ 0 :=
        ne_of_gt (pow_pos (by linarith) _)
      rw [Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hf) hp) hc) (Real.exp_ne_zero S),
        Real.log_exp, Real.log_mul (mul_ne_zero (mul_ne_zero hc hf) hp) hc,
        Real.log_mul (mul_ne_zero hc hf) hp, Real.log_mul hc hf, Real.log_pow]
    rw [hlogR] at hlog_le
    have hlogc : Real.log G.constant ≤ L := (Real.log_le_log G.constant_positive hcB).trans hL
    have hlog1 : Real.log (1 + Real.log (P.referenceLog idx u)) ≤ Real.log (P.referenceLog idx u) := by
      refine Real.log_le_log (by linarith) ?_
      linarith [Real.log_le_sub_one_of_pos hfpos]
    have hpc : (G.polylogPower : ℝ) ≤ (pB : ℝ) := by exact_mod_cast hpB
    have hterm : (G.polylogPower : ℝ) * Real.log (1 + Real.log (P.referenceLog idx u)) ≤
        (pB : ℝ) * Real.log (P.referenceLog idx u) := by
      have h1 : (G.polylogPower : ℝ) * Real.log (1 + Real.log (P.referenceLog idx u)) ≤
          (G.polylogPower : ℝ) * Real.log (P.referenceLog idx u) :=
        mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _)
      have h2 : (G.polylogPower : ℝ) * Real.log (P.referenceLog idx u) ≤
          (pB : ℝ) * Real.log (P.referenceLog idx u) :=
        mul_le_mul_of_nonneg_right hpc hflog.le
      linarith
    have hmid : P.enteringExceptional j ≤ 2 * L + |S| + (1 + (pB : ℝ)) *
        Real.log (P.referenceLog idx u) := by
      linarith [hlog_le, hlogc, hterm, le_abs_self S]
    have hK1 : 2 * L + |S| ≤ B + 2 * L + |S| + 1 + (pB : ℝ) := by
      have h : (0 : ℝ) ≤ (pB : ℝ) := Nat.cast_nonneg _
      linarith
    have hK2 : 1 + (pB : ℝ) ≤ B + 2 * L + |S| + 1 + (pB : ℝ) := by
      have h1 : 0 ≤ 2 * L := by linarith
      have h2 : 0 ≤ |S| := abs_nonneg _
      linarith
    have hcomb := add_le_add hK1 (mul_le_mul_of_nonneg_right hK2 hflog.le)
    linarith [hmid, hcomb]
  · -- small entering-exceptional constant: bounded directly by the common geometry bound
    have hcase' : P.enteringExceptional j ≤ G.constant := not_lt.mp hcase
    have hEB : P.enteringExceptional j ≤ B := hcase'.trans hcB
    have hBle : B ≤ B + 2 * L + |S| + 1 + (pB : ℝ) := by
      have h1 : 0 ≤ 2 * L := by linarith
      have h2 : 0 ≤ |S| := abs_nonneg _
      have h3 : (0 : ℝ) ≤ (pB : ℝ) := Nat.cast_nonneg _
      linarith
    have hnn : 0 ≤ (B + 2 * L + |S| + 1 + (pB : ℝ)) * Real.log (P.referenceLog idx u) :=
      mul_nonneg (by linarith) hflog.le
    linarith

/-- On a controlled family the entering-exceptional constant of every positive band is at most a
fixed affine function of the logarithm of the preceding reference logarithm, at every point after
the common start.
Source: `02-flags.tex:793–805,824–834`; `03-separation.tex:149–172`. -/
theorem controlled_enteringExceptional_le_log {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (j : Fin m) (hj : 0 < j.val) (u : ℝ),
      (T.test i).geometry.commonStart < u →
      (T.test i).path.enteringExceptional j ≤
        C + C * Real.log ((T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u) := by
  classical
  let C : ℝ := T.commonBound + 2 * max 0 (Real.log T.commonBound) + |T.startFloor| + 1 +
    (T.polylogBound : ℝ)
  have hCeq : C = T.commonBound + 2 * max 0 (Real.log T.commonBound) + |T.startFloor| + 1 +
      (T.polylogBound : ℝ) := rfl
  have hC0 : 0 ≤ C := by
    rw [hCeq]
    have h1 : 0 ≤ 2 * max 0 (Real.log T.commonBound) :=
      mul_nonneg (by norm_num) (le_max_left _ _)
    have h2 : 0 ≤ |T.startFloor| := abs_nonneg _
    have h3 : (0 : ℝ) ≤ (T.polylogBound : ℝ) := Nat.cast_nonneg _
    have h4 : 0 ≤ T.commonBound := T.commonBound_positive.le
    linarith
  refine ⟨C, hC0, ?_⟩
  intro i j hj u hcs
  have hbound := enteringExceptional_le_log_bound (T.test i).path (T.test i).geometry
    T.commonBound (max 0 (Real.log T.commonBound)) T.startFloor T.polylogBound
    T.commonBound_positive (le_max_right _ _) (le_max_left _ _)
    (T.geometry_bound i) (T.polylog_bound i)
    (fun sign j' hj' => T.start_floor i sign j' hj') j hj u hcs
  exact hbound

end Hilbert16.OneRateLayers
