import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.CloseColumns
import Hilbert16.PackageProofs.PathEstimates.Construction.Blocks
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Propagation
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
/-! # Row bounds of a path with bounded real backgrounds

On a path whose real backgrounds are bounded, a dependent real logarithm is at least three quarters of the leading
term of its row, as soon as the gaps between the logarithms and the logarithms themselves exceed explicit levels of
the flag and of the bound. The row bounds of the triangular system follow.
Source: `02-flags.tex:288–336,409–505`; `03-separation.tex:114–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours Hilbert16.PackageProofs.UniformContours
open Hilbert16.PackageProofs.PathEstimates

variable {m k : ℕ} {F : FlagSignature m k}

/-- The gap between real logarithms beyond which the later terms of a row are small against its leading term. -/
def rowGap (F : FlagSignature m k) : ℝ := Real.log (6 * (∑ i, ∑ l, |F.coefficient i l|) * invLeadMass F + 1)

/-- The level of the real logarithms beyond which a real background of size `M` is small against the leading term
of a row. -/
def rowLevel (F : FlagSignature m k) (M : ℝ) : ℝ := Real.log (6 * M * invLeadMass F + 1)

theorem rowGap_nonneg (F : FlagSignature m k) : 0 ≤ rowGap F := by
  unfold rowGap
  have := invLeadMass_nonneg F
  have : 0 ≤ ∑ i, ∑ l, |F.coefficient i l| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  exact Real.log_nonneg (by nlinarith)

/-- A dependent real logarithm is at least three quarters of the leading term of its row.
Source: `02-flags.tex:288–336,409–505`. -/
theorem leading_le_of_bounded {P : FreePath F} {u M : ℝ} (past : P.start < u)
    (bounded : ∀ i, |P.referenceBackground u i| ≤ M)
    (gaps : ∀ i l : Fin m, i < l → rowGap F ≤ P.referenceLog i u - P.referenceLog l u)
    (levels : ∀ i, rowLevel F M ≤ P.referenceLog i u) (i : Fin m) (hi : i ∉ Set.range F.freeNode) :
    3 / 4 * F.coefficient i (leadingOf i hi) * Real.exp (P.referenceLog (leadingOf i hi) u) ≤
      P.referenceLog i u := by
  set ld := leadingOf i hi with hld
  have lc : LeadingChild F i ld := leadingChild_leadingOf hi
  have cpos : 0 < F.coefficient i ld := lc.2.2.1
  have inv : 4 / (3 * F.coefficient i ld) ≤ invLeadMass F := inv_lead_le F cpos
  have M0 : 0 ≤ M := (abs_nonneg _).trans (bounded i)
  set f := fun j => P.referenceLog j u with hf
  set X := Real.exp (f ld) with hX
  have X0 : 0 < X := Real.exp_pos _
  -- the later terms of the row
  have split : ∑ j, F.coefficient i j * Real.exp (f j) =
      F.coefficient i ld * X + ∑ j ∈ Finset.univ.erase ld, F.coefficient i j * Real.exp (f j) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ ld)).symm
  have term (j : Fin m) (hj : j ∈ Finset.univ.erase ld) :
      |F.coefficient i j * Real.exp (f j)| ≤ |F.coefficient i j| * (X * Real.exp (-rowGap F)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases zero : F.coefficient i j = 0
    · rw [zero, abs_zero, zero_mul, zero_mul]
    · have later : ld < j := by
        rcases lt_trichotomy j ld with h | h | h
        · exact absurd (lc.2.2.2 j h) zero
        · exact absurd h (Finset.ne_of_mem_erase hj)
        · exact h
      have gap := gaps ld j later
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [hX, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by simp only [hf]; linarith)
  have restBound : |∑ j ∈ Finset.univ.erase ld, F.coefficient i j * Real.exp (f j)| ≤
      (∑ j, |F.coefficient i j|) * (X * Real.exp (-rowGap F)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum term).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ => abs_nonneg _) (mul_nonneg X0.le (Real.exp_pos _).le)
  -- the size of the later terms
  have total : ∑ j, |F.coefficient i j| ≤ ∑ i', ∑ l, |F.coefficient i' l| := row_mass_le F i
  have rowMass0 : 0 ≤ ∑ j, |F.coefficient i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have expGap : Real.exp (rowGap F) = 6 * (∑ i', ∑ l, |F.coefficient i' l|) * invLeadMass F + 1 := by
    unfold rowGap
    rw [Real.exp_log (by have := invLeadMass_nonneg F; positivity)]
  have key' : 8 ≤ 6 * invLeadMass F * F.coefficient i ld := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * F.coefficient i ld)).mp inv
    linarith
  have SS0 : 0 ≤ ∑ i', ∑ l, |F.coefficient i' l| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have small : (∑ j, |F.coefficient i j|) * Real.exp (-rowGap F) ≤ F.coefficient i ld / 8 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), expGap]
    nlinarith [mul_nonneg (sub_nonneg.mpr key') SS0, invLeadMass_nonneg F]
  -- the size of the background
  have levelLd := levels ld
  have expLevel : 6 * M * invLeadMass F + 1 ≤ X := by
    have h := Real.exp_le_exp.mpr levelLd
    unfold rowLevel at h
    rwa [Real.exp_log (by have := invLeadMass_nonneg F; positivity)] at h
  have bg : M ≤ F.coefficient i ld / 8 * X := by
    have up := mul_le_mul_of_nonneg_left expLevel (by positivity : (0 : ℝ) ≤ F.coefficient i ld / 8)
    nlinarith [mul_nonneg (sub_nonneg.mpr key') M0, invLeadMass_nonneg F]
  have row := P.dependent_agreement i u past hi
  have bgi := abs_le.mp (bounded i)
  have restI := abs_le.mp restBound
  have prodSmall : (∑ j, |F.coefficient i j|) * (X * Real.exp (-rowGap F)) ≤ F.coefficient i ld / 8 * X := by
    calc (∑ j, |F.coefficient i j|) * (X * Real.exp (-rowGap F))
        = (∑ j, |F.coefficient i j|) * Real.exp (-rowGap F) * X := by ring
      _ ≤ F.coefficient i ld / 8 * X := mul_le_mul_of_nonneg_right small X0.le
  change 3 / 4 * F.coefficient i ld * X ≤ f i
  have rowF : f i = ∑ j, F.coefficient i j * Real.exp (f j) + P.referenceBackground u i := row
  rw [rowF, split]
  linarith [restI.1, bgi.1]

/-- Row bounds of a path with bounded real backgrounds, beyond explicit levels of its gaps and logarithms.
Source: `02-flags.tex:288–336,409–505`; `03-separation.tex:114–147`. -/
theorem exists_rowFloor (F : FlagSignature m k) : ∃ X : ℝ, ∀ (P : FreePath F) (u M : ℝ), P.start < u →
    (∀ i, |P.referenceBackground u i| ≤ M) →
    (∀ i l : Fin m, i < l → rowGap F ≤ P.referenceLog i u - P.referenceLog l u) →
    (∀ i, max X (rowLevel F M) ≤ P.referenceLog i u) →
    RowBounds F P (rowConst F) u := by
  have a0 : 0 < invLeadMass F + 1 := by linarith [invLeadMass_nonneg F]
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (eventually_wt_log_le (invLeadMass F + 1) (4 * rowConst F) a0)
  refine ⟨max X1 1, fun P u M past bounded gaps levels => ?_⟩
  have large (i : Fin m) : max X1 1 ≤ P.referenceLog i u := (le_max_left _ _).trans (levels i)
  have lead := leading_le_of_bounded past bounded gaps (fun i => (le_max_right _ _).trans (levels i))
  intro i hi l hcl
  set ld := leadingOf i hi with hld
  have hLC : LeadingChild F i ld := leadingChild_leadingOf hi
  have hcpos : 0 < F.coefficient i ld := hLC.2.2.1
  have hlel : ld ≤ l := by
    by_contra h
    exact hcl (hLC.2.2.2 l (lt_of_not_ge h))
  have hfl_le : P.referenceLog l u ≤ P.referenceLog ld u := by
    rcases hlel.lt_or_eq with h | h
    · have := gaps ld l h
      linarith [rowGap_nonneg F]
    · rw [h]
  have hfi1 : 1 ≤ P.referenceLog i u := (le_max_right _ _).trans (large i)
  have hfl1 : 1 ≤ P.referenceLog l u := (le_max_right _ _).trans (large l)
  have hli := lead i hi
  rw [← hld] at hli
  have hexpld : Real.exp (P.referenceLog ld u) ≤ 4 / (3 * F.coefficient i ld) * P.referenceLog i u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hinv := inv_lead_le F hcpos
  have hmass := row_mass_le F i
  have hmass0 : 0 ≤ ∑ l', |F.coefficient i l'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have rhs0 : 0 ≤ Real.exp 1 * (4 / (3 * F.coefficient i ld) * P.referenceLog i u) :=
    mul_nonneg (Real.exp_pos 1).le (mul_nonneg (by positivity) (by linarith))
  constructor
  · have h1 : Real.exp (P.referenceLog l u + 1) ≤
        Real.exp 1 * (4 / (3 * F.coefficient i ld) * P.referenceLog i u) := by
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 hfl_le).trans hexpld) (by positivity)
    unfold rowConst
    calc Real.exp (P.referenceLog l u + 1) * (∑ l', |F.coefficient i l'|)
        ≤ Real.exp 1 * (4 / (3 * F.coefficient i ld) * P.referenceLog i u) *
          (∑ i', ∑ l', |F.coefficient i' l'|) := mul_le_mul h1 hmass hmass0 rhs0
      _ ≤ Real.exp 1 * (invLeadMass F * P.referenceLog i u) * (∑ i', ∑ l', |F.coefficient i' l'|) := by
          apply mul_le_mul_of_nonneg_right _ (le_trans hmass0 hmass)
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          exact mul_le_mul_of_nonneg_right hinv (by linarith)
      _ = _ := by ring
  · apply hX1 _ ((le_max_left _ _).trans (large i)) _ hfl1
    calc P.referenceLog l u ≤ P.referenceLog ld u := hfl_le
      _ ≤ Real.log (4 / (3 * F.coefficient i ld) * P.referenceLog i u) := by
          rw [← Real.exp_le_exp, Real.exp_log (by positivity)]; exact hexpld
      _ ≤ Real.log ((invLeadMass F + 1) * P.referenceLog i u) := by
          apply Real.log_le_log (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          linarith

#print axioms leading_le_of_bounded
#print axioms exists_rowFloor

end Hilbert16.CleanRoom
