import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.ExponentialWidth
/-! # The two nested dependent scales form a saturated flag

The only free node is the last one. Every pair belongs to the same
height block and the logarithm of the free input is negligible compared
with both dependent logarithms.
Source: `02-flags.tex:33–71,192–217`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ExponentialWidth

open Filter Set Real
open scoped Topology
open Hilbert16.Blueprint

def signature : FlagSignature 3 1 where
  freeNode := OrderEmbedding.ofStrictMono (fun _ => (2 : Fin 3)) (by intro i j h; omega)
  coefficient i j := if j.val = i.val + 1 then 1 else 0
  triangular i j h := ite_eq_right (by omega)
  leading := by
    intro i hi
    have ne : i ≠ 2 := fun e => hi ⟨0, e.symm⟩
    refine ⟨⟨i.val + 1, by omega⟩, Nat.lt_succ_self _, ?_, fun l h => ite_eq_right (Nat.ne_of_lt h)⟩
    simp

def levels (x : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then exp (exp x) else if i = 1 then exp x else x

theorem ratio {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun j => a j / exp (a j)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, pow_one, exp_neg, div_eq_mul_inv] using
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ha

theorem skip_ratio {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun j => a j / exp (exp (a j))) atTop (𝓝 0) := by
  have h := (ratio ha).mul (ratio (tendsto_exp_atTop.comp ha))
  rw [zero_mul] at h
  exact h.congr fun j => by
    simp only [Function.comp_apply]
    field_simp

def sequence (a : ℕ → ℝ) (pos : ∀ i, 0 < a i) (ha : Tendsto a atTop atTop) :
    FlagSequence signature where
  scale i := levels (a i)
  positive i j := by unfold levels; split_ifs <;> first | exact exp_pos _ | exact pos i
  diverges j := by
    fin_cases j
    · exact tendsto_exp_atTop.comp (tendsto_exp_atTop.comp ha)
    · exact tendsto_exp_atTop.comp ha
    · exact ha
  hierarchy := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at h
    · exact ratio (tendsto_exp_atTop.comp ha)
    · exact skip_ratio ha
    · exact ratio ha
  background _ := 0
  backgroundLimit := 0
  background_converges := tendsto_const_nhds
  exact_dependency := by
    intro i j hj
    have ne : j ≠ 2 := fun e => hj ⟨0, e.symm⟩
    fin_cases j
    · norm_num [levels, signature, Fin.sum_univ_succ]
    · norm_num [levels, signature, Fin.sum_univ_succ]
    · exact False.elim (ne rfl)

theorem saturated (a : ℕ → ℝ) (pos : ∀ i, 0 < a i) (ha : Tendsto a atTop atTop) :
    Saturated (sequence a pos ha) := by
  have grows (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]
  constructor
  · intro i j h
    left
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at h
    · exact ⟨⟨1, Eventually.of_forall fun _ => le_rfl⟩,
        ⟨0, Eventually.of_forall fun q => grows (exp (a q))⟩⟩
    · exact ⟨⟨2, Eventually.of_forall fun _ => le_rfl⟩,
        ⟨0, Eventually.of_forall fun q => (grows (a q)).trans (grows _)⟩⟩
    · exact ⟨⟨1, Eventually.of_forall fun _ => le_rfl⟩,
        ⟨0, Eventually.of_forall fun q => grows (a q)⟩⟩
  · rintro i _ hi ⟨j, rfl⟩ _
    have ne : i ≠ 2 := fun e => hi ⟨0, e.symm⟩
    have small : Tendsto (fun q => log (a q) / a q) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ha
    change i < 2 ∧ Tendsto (fun q => log (a q) / log (levels (a q) i)) atTop (𝓝 0)
    refine ⟨by omega, ?_⟩
    fin_cases i
    · have h := small.mul (ratio ha)
      rw [zero_mul] at h
      refine h.congr fun q => ?_
      change _ = log (a q) / log (exp (exp (a q)))
      rw [Real.log_exp]
      have := pos q
      field_simp
    · change Tendsto (fun q => log (a q) / log (exp (a q))) atTop (𝓝 0)
      simpa only [Real.log_exp] using small
    · exact False.elim (ne rfl)

#print axioms sequence
#print axioms saturated

end Hilbert16.CleanRoom.ExponentialWidth
