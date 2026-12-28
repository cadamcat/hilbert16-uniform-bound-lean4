import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimates.Construction.AffineSum
import Hilbert16.PackageProofs.PathEstimates.Construction.Blocks
import Hilbert16.PackageProofs.PathEstimates.Construction.RealGood
import Hilbert16.PackageProofs.PathEstimates.Construction.RealInduction
import Hilbert16.PackageProofs.PathEstimates.Construction.RealPaths
import Hilbert16.PackageProofs.PathEstimates.Construction.Tail
import Hilbert16.PackageProofs.PathEstimates.Construction.TowerCompare
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Propagation
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRegime
/-!
# Row bounds uniformly over a tail of anchors

The exponentials of the children of a dependent node are at most a fixed
multiple of its value, by the leading-term bounds of the explicit paths, and
the children are much smaller than their parent.
-/

noncomputable section

namespace Hilbert16.PackageProofs.UniformContours

open Hilbert16.PackageProofs.RetainedContours
open Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- A common bound for the inverse leading coefficients. -/
def invLeadMass (F : FlagSignature m k) : ℝ :=
  ∑ i, ∑ l, if F.coefficient i l = 0 then 0 else 4 / (3 * |F.coefficient i l|)

/-- The row constant. -/
def rowConst (F : FlagSignature m k) : ℝ :=
  Real.exp 1 * (∑ i, ∑ l, |F.coefficient i l|) * invLeadMass F

theorem invLeadMass_nonneg (F : FlagSignature m k) : 0 ≤ invLeadMass F :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => by split_ifs <;> positivity

theorem rowConst_nonneg (F : FlagSignature m k) : 0 ≤ rowConst F := by
  unfold rowConst
  have := invLeadMass_nonneg F
  have : 0 ≤ ∑ i, ∑ l, |F.coefficient i l| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  positivity

theorem inv_lead_le (F : FlagSignature m k) {i l : Fin m} (hc : 0 < F.coefficient i l) :
    4 / (3 * F.coefficient i l) ≤ invLeadMass F := by
  unfold invLeadMass
  have h1 : (if F.coefficient i l = 0 then 0 else 4 / (3 * |F.coefficient i l|)) =
      4 / (3 * F.coefficient i l) := by
    rw [if_neg hc.ne', abs_of_pos hc]
  have h2 := Finset.single_le_sum (f := fun l' => if F.coefficient i l' = 0 then (0 : ℝ) else
      4 / (3 * |F.coefficient i l'|)) (fun l' _ => by split_ifs <;> positivity)
    (Finset.mem_univ l)
  have h3 := Finset.single_le_sum (f := fun i' => ∑ l', if F.coefficient i' l' = 0 then (0 : ℝ)
      else 4 / (3 * |F.coefficient i' l'|))
    (fun i' _ => Finset.sum_nonneg fun l' _ => by split_ifs <;> positivity) (Finset.mem_univ i)
  rw [h1] at h2
  linarith

theorem row_mass_le (F : FlagSignature m k) (i : Fin m) :
    ∑ l, |F.coefficient i l| ≤ ∑ i', ∑ l, |F.coefficient i' l| :=
  Finset.single_le_sum (f := fun i' => ∑ l, |F.coefficient i' l|)
    (fun i' _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ i)

/-- `c · wt y ≤ √x` for `1 ≤ y ≤ log (a x)` and large `x`. -/
theorem eventually_wt_log_le (a c : ℝ) (ha : 0 < a) :
    ∀ᶠ x in atTop, ∀ y, 1 ≤ y → y ≤ Real.log (a * x) → c * wt y ≤ Real.sqrt x := by
  set c1 := 1 + |Real.log a| with hc1
  have hc10 : 1 ≤ c1 := by have := abs_nonneg (Real.log a); linarith
  have hp := Real.tendsto_log_atTop.eventually
    ((tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num)).eventually
      (Hilbert16.PackageProofs.PathEstimates.eventually_poly_le_exp (4 * |c| * c1 ^ 2) 2))
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with x hx hx1 y hy1 hyl
  simp only [Function.comp_def, id] at hx
  have hx0 : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hsx : Real.sqrt x = Real.exp (Real.log x / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]; ring_nf
  have hy2 : y ≤ c1 * (1 + Real.log x) := by
    refine hyl.trans ?_
    rw [Real.log_mul ha.ne' hx0.ne']
    have := le_abs_self (Real.log a)
    nlinarith
  have hwt : wt y ≤ y ^ 2 := by
    unfold wt
    have : Real.sqrt y ≤ y := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith
  have hy0 : 0 ≤ y := by linarith
  have hsq : y ^ 2 ≤ c1 ^ 2 * (1 + Real.log x) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hy0 hy2 2
  have h4 : (1 + Real.log x) ^ 2 ≤ 4 * (1 + Real.log x / 2) ^ 2 := by nlinarith
  have hc : c * wt y ≤ |c| * wt y :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (wt_nonneg hy0)
  have hwt0 := wt_nonneg hy0
  calc c * wt y ≤ |c| * wt y := hc
    _ ≤ |c| * (c1 ^ 2 * (1 + Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left (hwt.trans hsq) (abs_nonneg c)
    _ ≤ |c| * (c1 ^ 2 * (4 * (1 + Real.log x / 2) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 4 * |c| * c1 ^ 2 * (1 + Real.log x / 2) ^ 2 := by ring
    _ ≤ Real.exp (Real.log x / 2) := hx
    _ = Real.sqrt x := hsx.symm

end Hilbert16.PackageProofs.UniformContours

namespace Hilbert16.PackageProofs.UniformContours

open Hilbert16.PackageProofs.RetainedContours
open Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

/-- Row bounds hold uniformly on a tail of anchors. -/
theorem uniform_rows (hA : Saturated A) (hJ : 1 ≤ J) :
    Tail (startOf V) (fun q u => RowBounds F (V.path q) (rowConst F) u) := by
  have hall : ∀ i, Good V 1 i := good_all hA le_rfl hJ
  set a := invLeadMass F + 1 with ha
  have ha0 : 0 < a := by have := invLeadMass_nonneg F; linarith
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (eventually_wt_log_le a (4 * rowConst F) ha0)
  -- uniform facts
  have hlead : Tail (startOf V) (fun q u => ∀ i (hi : i ∉ Set.range F.freeNode),
      3 / 4 * F.coefficient i (leadingOf i hi) * Real.exp (pathLog V q (leadingOf i hi) u) ≤
        pathLog V q i u) := by
    apply Tail.all; intro i
    by_cases hi : i ∉ Set.range F.freeNode
    · exact ((hall i).leading hi).mono fun q u _ h hi' => h.1
    · exact Tail.of_forall fun q u _ hi' => absurd hi' hi
  have hgap : Tail (startOf V) (fun q u => ∀ p : Fin m × Fin m, p.1 < p.2 →
      0 ≤ gapFun V q p.1 p.2 u) := by
    apply Tail.all; intro p
    by_cases hp : p.1 < p.2
    · exact ((hall p.1).gap_large p.2 hp 0).mono fun q u _ h _ => h
    · exact Tail.of_forall fun q u _ h => absurd h hp
  have hexp : Tail (startOf V) (fun q u => ∀ i, Real.exp u ≤ pathLog V q i u) :=
    Tail.all fun i => (hall i).exp_le
  have hst := Tail.start_ge (tendsto_startOf V) (max X1 1)
  refine (((hlead.and hgap).and hexp).and hst).mono fun q u hu ⟨⟨⟨hl, hg⟩, he⟩, hs⟩ => ?_
  intro i hi l hcl
  set ld := leadingOf i hi with hld
  have hLC : LeadingChild F i ld := leadingChild_leadingOf hi
  have hcpos : 0 < F.coefficient i ld := hLC.2.2.1
  have hlel : ld ≤ l := by
    by_contra h
    exact hcl (hLC.2.2.2 l (lt_of_not_ge h))
  have hfl_le : (V.path q).referenceLog l u ≤ (V.path q).referenceLog ld u := by
    rcases hlel.lt_or_eq with h | h
    · have := hg (ld, l) h; simp only [gapFun, pathLog] at this; linarith
    · rw [h]
  have hfx : ∀ i', max X1 1 ≤ (V.path q).referenceLog i' u := by
    intro i'
    have h1 := he i'
    have h2 : max X1 1 ≤ Real.exp u := by
      have := Real.add_one_le_exp u; linarith
    exact h2.trans h1
  have hfi1 : 1 ≤ (V.path q).referenceLog i u := (le_max_right _ _).trans (hfx i)
  have hfl1 : 1 ≤ (V.path q).referenceLog l u := (le_max_right _ _).trans (hfx l)
  have hli := hl i hi
  simp only [pathLog] at hli
  rw [← hld] at hli
  -- `e^{f_ld} ≤ (4/(3c)) f_i`
  have hexpld : Real.exp ((V.path q).referenceLog ld u) ≤
      4 / (3 * F.coefficient i ld) * (V.path q).referenceLog i u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hinv := inv_lead_le F hcpos
  have hmass := row_mass_le F i
  have hmass0 : 0 ≤ ∑ l', |F.coefficient i l'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · -- `e^{f_l + 1} Σ|c| ≤ rowConst f_i`
    have h1 : Real.exp ((V.path q).referenceLog l u + 1) ≤
        Real.exp 1 * (4 / (3 * F.coefficient i ld) * (V.path q).referenceLog i u) := by
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 hfl_le).trans hexpld) (by positivity)
    unfold rowConst
    calc Real.exp ((V.path q).referenceLog l u + 1) * (∑ l', |F.coefficient i l'|)
        ≤ Real.exp 1 * (4 / (3 * F.coefficient i ld) * (V.path q).referenceLog i u) *
          (∑ i', ∑ l', |F.coefficient i' l'|) :=
          mul_le_mul h1 hmass hmass0 (by positivity)
      _ ≤ Real.exp 1 * (invLeadMass F * (V.path q).referenceLog i u) *
          (∑ i', ∑ l', |F.coefficient i' l'|) := by
          apply mul_le_mul_of_nonneg_right _ (le_trans hmass0 hmass)
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          exact mul_le_mul_of_nonneg_right hinv (by linarith)
      _ = _ := by ring
  · -- `4 rowConst wt(f_l) ≤ √f_i`
    apply hX1 _ ((le_max_left _ _).trans (hfx i)) _ hfl1
    calc (V.path q).referenceLog l u ≤ (V.path q).referenceLog ld u := hfl_le
      _ ≤ Real.log (4 / (3 * F.coefficient i ld) * (V.path q).referenceLog i u) := by
          rw [← Real.exp_le_exp, Real.exp_log (by positivity)]; exact hexpld
      _ ≤ Real.log (a * (V.path q).referenceLog i u) := by
          apply Real.log_le_log (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rw [ha]; linarith

end Hilbert16.PackageProofs.UniformContours
