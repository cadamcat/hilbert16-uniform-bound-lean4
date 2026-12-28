import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.LaterArgumentBounds
/-! # Extraction across a coordinate which the value does not read

A presentation may carry an argument with a nonzero exponent at a coordinate
although its value never reads that argument. The Taylor coefficients in such
an argument vanish. The extraction therefore passes the coordinate with the
exponent zero and without a change.
Source: `04-calculus.tex:245–268,1107–1137`, `08-mixed.tex:468–517`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint
open scoped BigOperators

section Translation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {g : X → Y} {v : X}

private theorem iteratedFDeriv_translate (h : ∀ y, g (y + v) = g y) (N : ℕ) (y : X) :
    iteratedFDeriv ℂ N g (y + v) = iteratedFDeriv ℂ N g y := by
  rw [← iteratedFDeriv_comp_add_right N v y]
  simp only [h]

private theorem fderiv_direction_zero {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {f : X → Z}
    (h : ∀ y (c : ℂ), f (y + c • v) = f y) (y : X) : fderiv ℂ f y v = 0 := by
  by_cases d : DifferentiableAt ℂ f y
  · have line := d.hasFDerivAt.hasLineDerivAt v
    have constant : HasLineDerivAt ℂ f 0 y v := by
      change HasDerivAt (fun c : ℂ => f (y + c • v)) 0 0
      simp only [h]
      exact hasDerivAt_const _ _
    exact line.lineDeriv.symm.trans constant.lineDeriv
  · simp [fderiv_zero_of_not_differentiableAt d]

/-- An iterated derivative vanishes on a direction along which the function
is constant. -/
private theorem iteratedFDeriv_direction_zero (h : ∀ y (c : ℂ), g (y + c • v) = g y) :
    ∀ (N : ℕ) (y : X) (w : Fin N → X) (r : Fin N), w r = v → iteratedFDeriv ℂ N g y w = 0 := by
  intro N
  induction N with
  | zero => exact fun _ _ r => r.elim0
  | succ N ih =>
    intro y w r read
    rw [iteratedFDeriv_succ_apply_left]
    induction r using Fin.cases with
    | zero =>
      rw [read, fderiv_direction_zero (fun y c => iteratedFDeriv_translate (fun y => h y c) N y) y]
      rfl
    | succ r =>
      have constant : ∀ y, iteratedFDeriv ℂ N g y (Fin.tail w) = 0 := fun y => ih y (Fin.tail w) r read
      by_cases d : DifferentiableAt ℂ (iteratedFDeriv ℂ N g) y
      · let ev := ContinuousMultilinearMap.apply ℂ (fun _ : Fin N => X) Y (Fin.tail w)
        have composed := ev.hasFDerivAt.comp y d.hasFDerivAt
        have zero : HasFDerivAt (fun z => iteratedFDeriv ℂ N g z (Fin.tail w)) (0 : X →L[ℂ] Y) y := by
          simp only [constant]
          exact hasFDerivAt_const _ _
        exact DFunLike.congr_fun (composed.unique zero) (w 0)
      · simp [fderiv_zero_of_not_differentiableAt d]

end Translation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- The value reads only arguments whose exponent vanishes at the coordinate.
Source: `04-calculus.tex:1109–1113`, `08-mixed.tex:468–517`. -/
def FlagPresentation.ValueUnusedAt (P : FlagPresentation E) (j : Fin m) : Prop :=
  ∀ y y' : (Fin P.count → ℂ) × ComplexSpace n, y.2 = y'.2 →
    (∀ t, P.exponent t j = 0 → y.1 t = y'.1 t) → P.value y = P.value y'

private theorem value_translate {P : FlagPresentation E} {j : Fin m} (unused : P.ValueUnusedAt j)
    (u : Fin P.count → ℂ) (live : ∀ t, P.exponent t j = 0 → u t = 0)
    (y : (Fin P.count → ℂ) × ComplexSpace n) : P.value (y + (u,0)) = P.value y :=
  unused _ _ (by simp) fun t zero => by simp [live t zero]

private theorem coefficient_same {P : FlagPresentation E} {j : Fin m} (unused : P.ValueUnusedAt j)
    {y y' : (Fin P.count → ℂ) × ComplexSpace n} (ordinary : y.2 = y'.2)
    (live : ∀ t, P.exponent t j = 0 → y.1 t = y'.1 t) (β : Fin P.count → ℕ) :
    smallTaylorCoeff P.value y β = smallTaylorCoeff P.value y' β := by
  have eq : y = y' + (y.1 - y'.1,0) := Prod.ext (by simp) (by simp [ordinary])
  unfold smallTaylorCoeff
  rw [eq, iteratedFDeriv_translate (value_translate unused _ fun t zero => by simp [live t zero])]

private theorem coefficient_zero {P : FlagPresentation E} {j : Fin m} (unused : P.ValueUnusedAt j)
    (y : (Fin P.count → ℂ) × ComplexSpace n) {β : Fin P.count → ℕ} {t : Fin P.count}
    (dead : P.exponent t j ≠ 0) (used : β t ≠ 0) : smallTaylorCoeff P.value y β = 0 := by
  have member : t ∈ multiIndexList β :=
    List.mem_flatMap.mpr ⟨t,List.mem_finRange t,List.mem_replicate.mpr ⟨used,rfl⟩⟩
  obtain ⟨r,read⟩ := List.get_of_mem member
  unfold smallTaylorCoeff
  rw [iteratedFDeriv_direction_zero (v := ((Pi.single t 1 : Fin P.count → ℂ),(0 : ComplexSpace n)))
    (fun y c => ?_) _ y _ r (by rw [read]), zero_div]
  have scaled : c • ((Pi.single t 1 : Fin P.count → ℂ),(0 : ComplexSpace n)) = (Pi.single t c,0) :=
    Prod.ext (by funext s; by_cases h : s = t <;> simp [h]) (by simp)
  rw [scaled]
  exact value_translate unused _ (fun s zero => Pi.single_eq_of_ne (fun h : s = t => dead (h ▸ zero)) _) y

/-- The extraction passes a coordinate which the value does not read.
Source: `04-calculus.tex:245–268,1107–1137`, `08-mixed.tex:468–517`. -/
theorem FlagPresentation.extract_snoc_zero_of_value (P : FlagPresentation E)
    (j : Fin m) (unused : P.ValueUnusedAt j) (a : Space j.val) :
    P.extract (j.val + 1) j.isLt (Fin.snoc a 0) = P.extract j.val j.isLt.le a := by
  classical
  have sameEarly (t : Fin P.count) (zero : P.exponent t j = 0) : P.Early (j.val + 1) t ↔ P.Early j.val t := by
    have noFirst : flagFirstIndex (P.exponent t) ≠ j.val := by
      intro eq
      have index : (⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ : Fin m) = j :=
        Fin.ext eq
      have positive := exponent_pos_at_flagFirstIndex (P.exponent_positive t)
      rw [index, zero] at positive
      exact (lt_irrefl (0 : ℝ)) positive
    simp only [FlagPresentation.Early]
    omega
  have sameShifted (x : ComplexSpace (n + k)) (t : Fin P.count) (zero : P.exponent t j = 0) :
      P.shifted (j.val + 1) t x = P.shifted j.val t x := by
    unfold FlagPresentation.shifted flagShiftFrom
    congr 3
    apply Finset.sum_congr rfl
    intro i _
    by_cases atNode : i = j
    · subst i
      simp [zero]
    · have value : i.val ≠ j.val := fun eq => atNode (Fin.ext eq)
      have later : j.val + 1 ≤ i.val ↔ j.val ≤ i.val := by omega
      simp only [later]
  funext x
  unfold FlagPresentation.extract
  refine finsum_congr fun β => ?_
  by_cases dead : ∃ t, P.exponent t j ≠ 0 ∧ β t ≠ 0
  · obtain ⟨t,exponent,used⟩ := dead
    simp only [coefficient_zero unused _ exponent used, zero_mul, ite_self]
  · have live (t : Fin P.count) (nonzero : P.exponent t j ≠ 0) : β t = 0 := by
      by_contra used
      exact dead ⟨t,nonzero,used⟩
    have sameMatches : P.Matches (j.val + 1) j.isLt (Fin.snoc a 0) β ↔ P.Matches j.val j.isLt.le a β := by
      constructor
      · intro h
        refine ⟨fun t notEarly => ?_, ?_⟩
        · by_cases zero : P.exponent t j = 0
          · exact h.1 t ((sameEarly t zero).not.mpr notEarly)
          · exact live t zero
        · intro l
          simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using h.2 l.castSucc
      · intro h
        refine ⟨fun t notEarly => ?_, ?_⟩
        · by_cases zero : P.exponent t j = 0
          · exact h.1 t ((sameEarly t zero).not.mp notEarly)
          · exact live t zero
        · intro l
          refine Fin.lastCases ?_ (fun u => ?_) l
          · simp only [Fin.snoc_last, Fin.val_last]
            refine Finset.sum_eq_zero fun t _ => ?_
            by_cases zero : P.exponent t j = 0
            · simp [zero]
            · simp [live t zero]
          · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using h.2 u
    have sameCoefficient : smallTaylorCoeff P.value (P.pointAt (j.val + 1) x) β =
        smallTaylorCoeff P.value (P.pointAt j.val x) β :=
      coefficient_same unused (y := P.pointAt (j.val + 1) x) (y' := P.pointAt j.val x) rfl
        (fun t zero => by simp only [FlagPresentation.pointAt, sameEarly t zero]) β
    have sameProduct : ∏ t, P.shifted (j.val + 1) t x ^ β t = ∏ t, P.shifted j.val t x ^ β t := by
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases zero : P.exponent t j = 0
      · rw [sameShifted x t zero]
      · simp [live t zero]
    simp only [sameMatches, sameCoefficient, sameProduct]

/-- A nonzero extraction has a matching multi-index. -/
theorem FlagPresentation.exists_match_of_extract_ne_zero (P : FlagPresentation E) {j : ℕ} {hj : j ≤ m}
    {a : Space j} {x : ComplexSpace (n + k)} (nonzero : P.extract j hj a x ≠ 0) :
    ∃ β, P.Matches j hj a β := by
  classical
  unfold FlagPresentation.extract at nonzero
  by_contra missing
  push Not at missing
  exact nonzero (by simp only [missing, ite_false, finsum_zero])

/-- A prefix with a nonzero exponent at a coordinate which the value does not
read has the extraction zero.
Source: `04-calculus.tex:245–268,1107–1137`, `08-mixed.tex:468–517`. -/
theorem FlagPresentation.extract_zero_of_value (P : FlagPresentation E) {d : ℕ} (bound : d ≤ m) (l : Fin d)
    (unused : P.ValueUnusedAt ⟨l.val,l.isLt.trans_le bound⟩) (a : Space d) (nonzero : a l ≠ 0)
    (x : ComplexSpace (n + k)) : P.extract d bound a x = 0 := by
  classical
  unfold FlagPresentation.extract
  refine (finsum_congr fun β => ?_).trans finsum_zero
  by_cases dead : ∃ t, P.exponent t ⟨l.val,l.isLt.trans_le bound⟩ ≠ 0 ∧ β t ≠ 0
  · obtain ⟨t,exponent,used⟩ := dead
    simp only [coefficient_zero unused _ exponent used, zero_mul, ite_self]
  · refine ite_eq_right fun matched => nonzero ?_
    rw [← matched.2 l]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases zero : P.exponent t ⟨l.val,l.isLt.trans_le bound⟩ = 0
    · rw [zero, mul_zero]
    · have live : β t = 0 := by
        by_contra used
        exact dead ⟨t,zero,used⟩
      rw [live, Nat.cast_zero, zero_mul]

#print axioms FlagPresentation.extract_snoc_zero_of_value
#print axioms FlagPresentation.extract_zero_of_value
#print axioms FlagPresentation.exists_match_of_extract_ne_zero

end Hilbert16.OneRateLayers
