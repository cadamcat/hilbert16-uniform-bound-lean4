import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Finite Taylor accuracy for angular margins -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- A fixed order of background agreement makes the resulting logarithm
error smaller than the prescribed powers of the reference logarithm and
the band speed. The speed factor pays the good-contour cosine margin.
The order and threshold serve every member and both signs. See
`02-flags.tex:581–592,735–774` and `04-calculus.tex:795–812`. -/
theorem angularLogPerturbation_le_polynomialMargin (A : ControlledPacketTests F b R ι)
    (band retained : Fin m) (retains : band ≤ retained) (loss margin speedMargin : ℕ) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (M ε : ℝ), 0 ≤ M → 0 < ε →
      ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ i sign z, z ∈ ((A.test i).geometry.room sign band).domain →
          far.Ready (A.test i).path z.re →
          M * (A.test i).path.rate retained z.re *
              (1 + Real.log (2 + (A.test i).path.rate retained z.re)) ^ loss * |z.im| ^ Q ≤
            ε / ((1 + (A.test i).path.referenceLog band z.re) ^ margin *
              ((A.test i).path.rate band z.re) ^ speedMargin) := by
  let Q := loss + margin + speedMargin + 2
  refine ⟨Q, by dsimp [Q]; omega, ?_⟩
  intro M ε hM hε
  let K := A.commonBound
  let budget := M * (3 : ℝ) ^ loss * K ^ Q * (2 * K) ^ margin
  let cut := max 1 (budget / ε)
  let far : RateThreshold m := ⟨[(.speed band, cut)]⟩
  have hK : 0 < K := A.commonBound_positive
  refine ⟨far, ?_, ?_⟩
  · intro e he
    have same : e = (.speed band, cut) := by simpa [far] using he
    subst e
    exact Or.inr (Or.inl ⟨band, rfl⟩)
  intro i sign z inside ready
  let T := A.test i
  let G := T.geometry
  let r := T.path.rate band z.re
  let s := T.path.rate retained z.re
  let f := T.path.referenceLog band z.re
  have hcut : cut ≤ r := ready _ List.mem_cons_self
  have rLarge : 1 ≤ r := (le_max_left _ _).trans hcut
  have rPos : 0 < r := zero_lt_one.trans_le rLarge
  have past : G.commonStart < z.re := (G.common_start sign band) ▸ inside.1
  have sPos : 0 < s := G.rates_positive sign retained z.re ((G.common_start sign retained).trans_lt past)
  have sLe : s ≤ r := by
    rcases lt_or_eq_of_le retains with earlier | same
    · exact (G.real_rate_order sign band band retained z.re inside.1 earlier).le
    · simp [r, s, same]
  have logNonneg : 0 ≤ 1 + Real.log (2 + s) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have logLe : 1 + Real.log (2 + s) ≤ 3 * r := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2 + s by positivity)]
  have fgt : 1 < f := G.reference_positive sign band band z.re inside.1
  have fBound : f ≤ K * r := by
    have rate := (G.real_rate_bounds sign band band z.re inside.1).1
    have rate' : f / G.constant ≤ r := rate
    calc
      _ ≤ G.constant * r := by simpa only [mul_comm] using (div_le_iff₀ G.constant_positive).mp rate'
      _ ≤ K * r := mul_le_mul_of_nonneg_right (A.geometry_bound i) rPos.le
  have fMargin : 1 + f ≤ 2 * K * r := by linarith
  have height : |z.im| ≤ K / r := (G.angular_width sign band z inside).trans
    (div_le_div_of_nonneg_right (A.geometry_bound i) rPos.le)
  have toRate : budget / ε ≤ r := (le_max_right 1 _).trans hcut
  have pay : budget / r ≤ ε := (div_le_iff₀ rPos).mpr
    (by simpa only [mul_comm] using (div_le_iff₀ hε).mp toRate)
  have fPos : 0 < 1 + f := by linarith
  apply (le_div_iff₀ (mul_pos (pow_pos fPos margin) (pow_pos rPos speedMargin))).mpr
  change M * s * (1 + Real.log (2 + s)) ^ loss * |z.im| ^ Q *
    ((1 + f) ^ margin * r ^ speedMargin) ≤ ε
  calc
    _ ≤ M * r * (3 * r) ^ loss * (K / r) ^ Q * ((2 * K * r) ^ margin * r ^ speedMargin) := by
      apply mul_le_mul _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ fPos.le fMargin _)
        (pow_nonneg rPos.le _)) (by positivity) (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ (abs_nonneg _) height _) (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left sLe hM)
        (pow_le_pow_left₀ logNonneg logLe _) (pow_nonneg logNonneg _) (mul_nonneg hM rPos.le)
    _ = budget / r := by
      dsimp only [budget, Q]
      simp only [mul_pow, div_pow, pow_add, pow_two]
      field_simp [rPos.ne'] <;> ring
    _ ≤ ε := pay

#print axioms angularLogPerturbation_le_polynomialMargin

end Hilbert16.CleanRoom
