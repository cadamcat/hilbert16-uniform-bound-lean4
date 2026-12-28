import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.ExponentialFlag
import Hilbert16.CleanRoom.Tools.ExponentialWidth
/-! A vanishing correction of an inserted free coordinate need not
preserve the logarithmic size of an already realized width.
Source: `02-flags.tex:33–71,192–217`, `05-elimination.tex:383–400,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CorrectedReferenceWidth

open Filter Set Real Hilbert16.Blueprint
open scoped Topology

/-- The first two nodes are dependent, the next is a new free
residual, and the final one is an original free input. -/
def signature : FlagSignature 4 2 where
  freeNode := OrderEmbedding.ofStrictMono (fun j => ⟨j.val + 2, by omega⟩) (by intro i j h; change i.val + 2 < j.val + 2; exact Nat.add_lt_add_right h _)
  coefficient i j := if i.val < 2 ∧ j.val = i.val + 1 then 1 else 0
  triangular i j h := ite_eq_right (by omega)
  leading := by
    intro i hi
    have lt : i.val < 2 := by
      by_contra! h
      exact hi ⟨⟨i.val - 2, by omega⟩, Fin.ext (by change i.val - 2 + 2 = i.val; omega)⟩
    refine ⟨⟨i.val + 1, by omega⟩, Nat.lt_succ_self _, ?_, fun l h => ite_eq_right (by change l.val < i.val + 1 at h; omega)⟩
    simp [lt]

def levels (a v : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then exp (exp a) else if i = 1 then exp a else if i = 2 then a else v

private theorem free_iff (i : Fin 4) : i ∈ range signature.freeNode ↔ 2 ≤ i.val := by
  constructor
  · rintro ⟨j, rfl⟩
    change 2 ≤ j.val + 2
    omega
  · intro h
    exact ⟨⟨i.val - 2, by omega⟩, Fin.ext (by change i.val - 2 + 2 = i.val; omega)⟩

variable {a v : ℕ → ℝ} (apos : ∀ q, 0 < a q) (vpos : ∀ q, 0 < v q)
  (ha : Tendsto a atTop atTop) (hv : Tendsto v atTop atTop)
  (vratio : Tendsto (fun q => v q / a q) atTop (𝓝 0))

def sequence : FlagSequence signature where
  scale q := levels (a q) (v q)
  positive q i := by unfold levels; split_ifs <;> first | exact exp_pos _ | exact apos q | exact vpos q
  diverges i := by
    fin_cases i
    · exact tendsto_exp_atTop.comp (tendsto_exp_atTop.comp ha)
    · exact tendsto_exp_atTop.comp ha
    · exact ha
    · exact hv
  hierarchy := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at h
    · exact ExponentialWidth.ratio (tendsto_exp_atTop.comp ha)
    · exact ExponentialWidth.skip_ratio ha
    · have h := vratio.mul (ExponentialWidth.skip_ratio ha)
      rw [zero_mul] at h
      exact h.congr fun q => by
        norm_num [levels]
        field_simp [ne_of_gt (apos q)]
    · exact ExponentialWidth.ratio ha
    · have h := vratio.mul (ExponentialWidth.ratio ha)
      rw [zero_mul] at h
      exact h.congr fun q => by
        norm_num [levels]
        field_simp [ne_of_gt (apos q)]
    · exact vratio
  background _ := 0
  backgroundLimit := 0
  background_converges := tendsto_const_nhds
  exact_dependency := by
    intro q i none
    have lt : i.val < 2 := by rw [free_iff] at none; omega
    fin_cases i
    · norm_num [levels, signature, Fin.sum_univ_succ]
    · norm_num [levels, signature, Fin.sum_univ_succ]
    · exact (none ((free_iff _).mpr (by decide))).elim
    · exact (none ((free_iff _).mpr (by decide))).elim

private theorem le_exp (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]

theorem saturated (bounds : ∀ᶠ q in atTop, v q ≤ a q ∧ a q ≤ exp (exp (v q))) :
    Saturated (sequence apos vpos ha hv vratio) := by
  let S := sequence apos vpos ha hv vratio
  have interval : ∀ᶠ q in atTop, ∀ i, v q ≤ S.scale q i ∧ S.scale q i ≤ (exp^[4]) (v q) := by
    filter_upwards [bounds] with q h i
    change v q ≤ levels (a q) (v q) i ∧ levels (a q) (v q) i ≤ (exp^[4]) (v q)
    fin_cases i
    · exact ⟨h.1.trans ((le_exp _).trans (le_exp _)), exp_le_exp.mpr (exp_le_exp.mpr h.2)⟩
    · exact ⟨h.1.trans (le_exp _), (exp_le_exp.mpr h.2).trans (le_exp _)⟩
    · exact ⟨h.1, h.2.trans ((le_exp _).trans (le_exp _))⟩
    · exact ⟨le_rfl, (le_exp _).trans ((le_exp _).trans ((le_exp _).trans (le_exp _)))⟩
  constructor
  · intro i j lt
    left
    refine ⟨⟨4, ?_⟩, ⟨0, ?_⟩⟩
    · filter_upwards [interval] with q h
      exact (h i).2.trans (exp_le_exp.mpr (exp_le_exp.mpr (exp_le_exp.mpr (exp_le_exp.mpr (h j).1))))
    · filter_upwards [(S.hierarchy i j lt).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with q h
      exact (div_le_one (S.positive q i)).mp h
  · intro i j none free _
    rw [free_iff] at none free
    refine ⟨by omega, ?_⟩
    have little : Tendsto (fun q => log (a q) / a q) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ha
    have logsmall : Tendsto (fun q => log (v q) / a q) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds little
      · filter_upwards [hv.eventually_ge_atTop 1] with q h
        exact div_nonneg (log_nonneg h) (apos q).le
      · filter_upwards [bounds] with q h
        exact div_le_div_of_nonneg_right (log_le_log (vpos q) h.1) (apos q).le
    fin_cases i <;> fin_cases j <;> simp_all
    · change Tendsto (fun q => log (a q) / log (exp (exp (a q)))) atTop (𝓝 0)
      have h := little.mul (ExponentialWidth.ratio ha)
      rw [zero_mul] at h
      apply h.congr
      intro q
      rw [Real.log_exp]
      field_simp [ne_of_gt (apos q)]
    · change Tendsto (fun q => log (v q) / log (exp (exp (a q)))) atTop (𝓝 0)
      have h := logsmall.mul (ExponentialWidth.ratio ha)
      rw [zero_mul] at h
      apply h.congr
      intro q
      rw [Real.log_exp]
      field_simp [ne_of_gt (apos q)]
    · change Tendsto (fun q => log (a q) / log (exp (a q))) atTop (𝓝 0)
      simpa only [Real.log_exp] using little
    · change Tendsto (fun q => log (v q) / log (exp (a q))) atTop (𝓝 0)
      simpa only [Real.log_exp] using logsmall

end Hilbert16.CleanRoom.CorrectedReferenceWidth

namespace Hilbert16.CleanRoom.CorrectedReferenceWidth

open Filter Set Real Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

def rootFree (q : ℕ) : ℝ := (q : ℝ) + 1

def parameter (q : ℕ) : ℝ := exp (rootFree q) / 2

def before (q : ℕ) : ℝ := 2 * parameter q

def after (q : ℕ) : ℝ := before q + exp (-parameter q)

private theorem rootFree_pos (q : ℕ) : 0 < rootFree q := by unfold rootFree; positivity

private theorem rootFree_top : Tendsto rootFree atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private theorem parameter_top : Tendsto parameter atTop atTop := by
  apply ((tendsto_exp_atTop.comp rootFree_top).const_mul_atTop (by norm_num : 0 < (2 : ℝ)⁻¹)).congr
  intro q
  change (2 : ℝ)⁻¹ * exp (rootFree q) = exp (rootFree q) / 2
  ring

private theorem before_eq (q : ℕ) : before q = exp (rootFree q) := by unfold before parameter; ring

private theorem before_pos (q : ℕ) : 0 < before q := by rw [before_eq]; positivity

private theorem after_pos (q : ℕ) : 0 < after q := add_pos (before_pos q) (exp_pos _)

private theorem before_top : Tendsto before atTop atTop :=
  (tendsto_exp_atTop.comp rootFree_top).congr (fun q => (before_eq q).symm)

private theorem after_top : Tendsto after atTop atTop :=
  tendsto_atTop_mono (fun q => le_add_of_nonneg_right (exp_pos _).le) before_top

private theorem before_ratio : Tendsto (fun q => rootFree q / before q) atTop (𝓝 0) :=
  (ExponentialWidth.ratio rootFree_top).congr (fun q => by rw [before_eq])

private theorem after_ratio : Tendsto (fun q => rootFree q / after q) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds before_ratio
  · exact Eventually.of_forall fun q => div_nonneg (rootFree_pos q).le (after_pos q).le
  · exact Eventually.of_forall fun q => div_le_div_of_nonneg_left (rootFree_pos q).le (before_pos q)
      (le_add_of_nonneg_right (exp_pos _).le)

/-- The two actual reference sequences have the same fixed
triangular rows and the same original free input. -/
def oldFlag : FlagSequence signature := sequence before_pos rootFree_pos before_top rootFree_top before_ratio

def newFlag : FlagSequence signature := sequence after_pos rootFree_pos after_top rootFree_top after_ratio

theorem old_saturated : Saturated oldFlag := by
  apply saturated
  exact Eventually.of_forall fun q => by rw [before_eq]; exact ⟨le_exp _, le_exp _⟩

theorem new_saturated : Saturated newFlag := by
  apply saturated
  refine Eventually.of_forall fun q => ⟨?_, ?_⟩
  · exact (by rw [before_eq]; exact le_exp _ : rootFree q ≤ before q).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  · have one : exp (-parameter q) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold parameter; positivity))
    unfold after
    rw [before_eq]
    linarith [add_one_le_exp (exp (rootFree q))]

/-- The correction fixes the original free input exactly and has
vanishing absolute size in the earlier inserted free input. -/
theorem free_correction : (∀ q, newFlag.scale q 3 = oldFlag.scale q 3) ∧
    Tendsto (fun q => newFlag.scale q 2 - oldFlag.scale q 2) atTop (𝓝 0) := by
  refine ⟨fun _ => rfl, ?_⟩
  exact ExponentialWidth.displacement_small parameter_top

/-- The positive strict monomial of the largest dependent scale.
It is a numerical floor on either reference sequence. -/
def numerical (S : FlagSequence signature) : NumericalWidth where
  value q := exp (-S.scale q 0)
  positive _ := exp_pos _
  small q := exp_le_one_iff.mpr (neg_nonpos.mpr (S.positive q 0).le)
  tends_zero := tendsto_exp_neg_atTop_nhds_zero.comp (S.diverges 0)

/-- Logarithmic comparability with the former numerical floor cannot
survive the correction, even on a subsequence. Both flags are
saturated; the original free value and all backgrounds are fixed. -/
theorem corrected_reference_not_comparable :
    ¬ ∃ (s : ℕ → ℕ) (c K : ℝ), StrictMono s ∧ 0 < c ∧ 0 < K ∧
      ∀ᶠ q in atTop,
        c * |log ((numerical oldFlag).value (s q))| ≤ |log ((numerical newFlag).value (s q))| ∧
        |log ((numerical newFlag).value (s q))| ≤ K * |log ((numerical oldFlag).value (s q))| := by
  rintro ⟨s,c,K,hs,hc,hK,cmp⟩
  obtain ⟨p,hp⟩ := exists_nat_ge K
  obtain ⟨q,hq,large⟩ := (cmp.and ((parameter_top.comp hs.tendsto_atTop).eventually_gt_atTop (p : ℝ))).exists
  have h := ExponentialWidth.displaced_lt_power p large
  change ExponentialWidth.width (2 * parameter (s q) + exp (-parameter (s q))) <
    ExponentialWidth.width (2 * parameter (s q)) ^ p at h
  have oldEq : (numerical oldFlag).value (s q) = ExponentialWidth.width (2 * parameter (s q)) := rfl
  have newEq : (numerical newFlag).value (s q) =
      ExponentialWidth.width (2 * parameter (s q) + exp (-parameter (s q))) := rfl
  rw [← oldEq, ← newEq] at h
  have loglt := log_lt_log ((numerical newFlag).positive _) h
  rw [log_pow] at loglt
  have oldNeg : log ((numerical oldFlag).value (s q)) ≤ 0 :=
    log_nonpos ((numerical oldFlag).positive _).le ((numerical oldFlag).small _)
  have newNeg : log ((numerical newFlag).value (s q)) ≤ 0 :=
    log_nonpos ((numerical newFlag).positive _).le ((numerical newFlag).small _)
  rw [abs_of_nonpos oldNeg, abs_of_nonpos newNeg] at hq
  have le := mul_le_mul_of_nonneg_right hp (neg_nonneg.mpr oldNeg)
  linarith [hq.2]

#print axioms old_saturated
#print axioms new_saturated
#print axioms free_correction
#print axioms corrected_reference_not_comparable

end Hilbert16.CleanRoom.CorrectedReferenceWidth
