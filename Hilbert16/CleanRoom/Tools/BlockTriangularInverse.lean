import Hilbert16.CleanRoom.Segment
/-! # The inverse of a map which keeps one block of coordinates

A linear map which keeps one block of coordinates, and on the other block
acts through an invertible map plus a term in the kept block, is invertible.
Its inverse is bounded by the inverse of the diagonal block and the size of
the coupling term. Source: `05-elimination.tex:84–98,495–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open ContinuousLinearMap

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The space splits by `read`, `place` and `keep`. The map keeps the block
of `keep` and reads the other block through `P` plus a coupling `Q` in the
kept block. Source: `05-elimination.tex:84–98,495–526`. -/
theorem split_triangular_inverse (T : V →L[ℝ] V) (read : V →L[ℝ] U) (place : U →L[ℝ] V)
    (keep : V →L[ℝ] V) (P : U →L[ℝ] U) (Q : V →L[ℝ] U) {q : ℝ}
    (read_place : ∀ u, read (place u) = u) (read_keep : ∀ v, read (keep v) = 0)
    (keep_place : ∀ u, keep (place u) = 0) (keep_keep : ∀ v, keep (keep v) = keep v)
    (split : ∀ v, place (read v) + keep v = v)
    (rows : ∀ v, read (T v) = P (read v) + Q (keep v)) (kept : ∀ v, keep (T v) = keep v)
    (hP : P.IsInvertible) (hq : 0 ≤ q) (hQ : ∀ v, ‖Q (keep v)‖ ≤ q * ‖v‖) :
    T.IsInvertible ∧ ‖T.inverse‖ ≤ ‖place‖ * ‖P.inverse‖ * (‖read‖ + q) + ‖keep‖ := by
  obtain ⟨e,he⟩ := hP
  have left : ∀ x, P (P.inverse x) = x := by
    intro x
    rw [← he,ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply x
  have right : ∀ x, P.inverse (P x) = x := by
    intro x
    rw [← he,ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply x
  let S : V →L[ℝ] V := place.comp (P.inverse.comp (read - Q.comp keep)) + keep
  have Sapply : ∀ u, S u = place (P.inverse (read u - Q (keep u))) + keep u := fun u => rfl
  have readS : ∀ u, read (S u) = P.inverse (read u - Q (keep u)) := by
    intro u
    rw [Sapply,map_add,read_place,read_keep,add_zero]
  have keepS : ∀ u, keep (S u) = keep u := by
    intro u
    rw [Sapply,map_add,keep_place,keep_keep,zero_add]
  have TS : ∀ u, T (S u) = u := by
    intro u
    rw [← split (T (S u)),rows,kept,readS,keepS,left,sub_add_cancel,split]
  have ST : ∀ v, S (T v) = v := by
    intro v
    rw [Sapply,rows,kept,add_sub_cancel_right,right,split]
  let f : V ≃L[ℝ] V := ContinuousLinearEquiv.equivOfInverse T S ST TS
  have hf : (f : V →L[ℝ] V) = T := rfl
  refine ⟨⟨f,hf⟩,?_⟩
  have inv : T.inverse = S := by
    rw [← hf,ContinuousLinearMap.inverse_equiv]
    rfl
  rw [inv]
  refine opNorm_le_bound _ (by positivity) fun u => ?_
  rw [Sapply]
  have inner : ‖read u - Q (keep u)‖ ≤ (‖read‖ + q) * ‖u‖ := by
    calc ‖read u - Q (keep u)‖ ≤ ‖read u‖ + ‖Q (keep u)‖ := norm_sub_le _ _
      _ ≤ ‖read‖ * ‖u‖ + q * ‖u‖ := add_le_add (read.le_opNorm u) (hQ u)
      _ = (‖read‖ + q) * ‖u‖ := by ring
  have first : ‖place (P.inverse (read u - Q (keep u)))‖ ≤
      ‖place‖ * ‖P.inverse‖ * (‖read‖ + q) * ‖u‖ := by
    calc ‖place (P.inverse (read u - Q (keep u)))‖
        ≤ ‖place‖ * ‖P.inverse (read u - Q (keep u))‖ := place.le_opNorm _
      _ ≤ ‖place‖ * (‖P.inverse‖ * ‖read u - Q (keep u)‖) :=
          mul_le_mul_of_nonneg_left (P.inverse.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖place‖ * (‖P.inverse‖ * ((‖read‖ + q) * ‖u‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inner (norm_nonneg _)) (norm_nonneg _)
      _ = ‖place‖ * ‖P.inverse‖ * (‖read‖ + q) * ‖u‖ := by ring
  calc ‖place (P.inverse (read u - Q (keep u))) + keep u‖
      ≤ ‖place (P.inverse (read u - Q (keep u)))‖ + ‖keep u‖ := norm_add_le _ _
    _ ≤ ‖place‖ * ‖P.inverse‖ * (‖read‖ + q) * ‖u‖ + ‖keep‖ * ‖u‖ :=
        add_le_add first (keep.le_opNorm u)
    _ = (‖place‖ * ‖P.inverse‖ * (‖read‖ + q) + ‖keep‖) * ‖u‖ := by ring

#print axioms split_triangular_inverse

end Hilbert16.CleanRoom
