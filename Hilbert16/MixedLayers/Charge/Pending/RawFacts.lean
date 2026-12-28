import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Independence of the prefix raw functions of a charge chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- At a free node the one-step map of the flag scales returns the free coordinate of that node. -/
private theorem rawFacts_step_free (B : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    (i : Fin m) (hi : i ∈ Set.range F.freeNode) :
    flagScaleStep F B X Z i = X (Classical.choose hi) := by
  simp [flagScaleStep, hi]

/-- At a dependent node the one-step map is the exponential of the triangular combination. -/
private theorem rawFacts_step_dep (B : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    (i : Fin m) (hi : i ∉ Set.range F.freeNode) :
    flagScaleStep F B X Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i) := by
  simp [flagScaleStep, hi]

/-- Iterates of the one-step map: the value at node `i` depends only on the free coordinates of
nodes at least `i`, since the coefficients of node `i` vanish up to `i`. -/
private theorem rawFacts_iterate_agree (B : ComplexSpace m) (t : ℕ) :
    ∀ (i : Fin m) (X X' : ComplexSpace k),
      (∀ l : Fin k, i.val ≤ (F.freeNode l).val → X l = X' l) →
      (flagScaleStep F B X)^[t] 0 i = (flagScaleStep F B X')^[t] 0 i := by
  induction t with
  | zero => intro i X X' _; rfl
  | succ t ih =>
    intro i X X' h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    by_cases hi : i ∈ Set.range F.freeNode
    · rw [rawFacts_step_free B X _ i hi, rawFacts_step_free B X' _ i hi]
      exact h (Classical.choose hi) (le_of_eq (congrArg Fin.val (Classical.choose_spec hi)).symm)
    · rw [rawFacts_step_dep B X _ i hi, rawFacts_step_dep B X' _ i hi]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      by_cases hc : F.coefficient i j = 0
      · simp [hc]
      · have hij : i < j := by
          by_contra hle
          exact hc (F.triangular i j (not_lt.mp hle))
        rw [ih j X X' (fun l hl => h l (by have := Fin.lt_def.mp hij; omega))]

/-- The flag scale vector at node `i` depends only on the free coordinates of nodes at least `i`. -/
private theorem rawFacts_vector_agree (B : ComplexSpace m) (i : Fin m) (X X' : ComplexSpace k)
    (h : ∀ l : Fin k, i.val ≤ (F.freeNode l).val → X l = X' l) :
    flagScaleVector F B X i = flagScaleVector F B X' i :=
  rawFacts_iterate_agree B m i X X' h

/-- The complex flag scale at node `i ≥ j` depends only on the ordinary part and on the free
coordinates of nodes at least `j`. -/
private theorem rawFacts_scales_agree {Cf : RealFlagCoordinates F n b} (E : FlagChartExtension Cf)
    (x x' : ComplexSpace (n + k)) (j : ℕ) (hord : complexOrdinaryPart x = complexOrdinaryPart x')
    (hfree : ∀ l : Fin k, j ≤ (F.freeNode l).val → x (Fin.natAdd n l) = x' (Fin.natAdd n l))
    (i : Fin m) (hi : j ≤ i.val) : flagScales E x i = flagScales E x' i := by
  unfold flagScales
  rw [hord]
  apply rawFacts_vector_agree
  intro l hl
  exact hfree l (le_trans hi hl)

/-- A nonzero entry at node `l` bounds the first index of an exponent from above. -/
private theorem rawFacts_firstIndex_le {ν : Space m} {l : ℕ} (hl : l < m) (hne : ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν ≤ l := by
  classical
  have h : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  unfold flagFirstIndex
  rw [dif_pos h]
  exact Nat.find_min' h ⟨hl, hne⟩

/-- An exponent whose first index is not before `j` vanishes at every node before `j`. -/
private theorem rawFacts_exponent_zero {ν : Space m} {j : ℕ} (hnot : ¬ flagFirstIndex ν < j)
    (l : Fin m) (hlj : l.val < j) : ν l = 0 := by
  by_contra hne
  exact hnot (lt_of_le_of_lt (rawFacts_firstIndex_le l.isLt hne) hlj)

/-- A flag shift depends only on the ordinary part and on the free coordinates of nodes at least
`j`, provided every node from `s` on is at least `j` or carries a zero exponent. -/
private theorem rawFacts_shift_agree {Cf : RealFlagCoordinates F n b} (E : FlagChartExtension Cf)
    (s j : ℕ) (ν : Space m) (x x' : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart x')
    (hfree : ∀ l : Fin k, j ≤ (F.freeNode l).val → x (Fin.natAdd n l) = x' (Fin.natAdd n l))
    (hcond : ∀ l : Fin m, s ≤ l.val → j ≤ l.val ∨ ν l = 0) :
    flagShiftFrom E s ν x = flagShiftFrom E s ν x' := by
  unfold flagShiftFrom
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  by_cases hs : s ≤ l.val
  · rcases hcond l hs with hj | hν0
    · rw [if_pos hs, if_pos hs, rawFacts_scales_agree E x x' j hord hfree l hj]
    · rw [if_pos hs, if_pos hs, hν0]
      simp
  · rw [if_neg hs, if_neg hs]

/-- The point of evaluation at band `j` depends only on the ordinary part and on the free
coordinates of nodes at least `j`. -/
private theorem rawFacts_pointAt_agree {Cf : RealFlagCoordinates F n b} {E : FlagChartExtension Cf}
    (P : FlagPresentation E) (j : ℕ) (x x' : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart x')
    (hfree : ∀ l : Fin k, j ≤ (F.freeNode l).val → x (Fin.natAdd n l) = x' (Fin.natAdd n l)) :
    P.pointAt j x = P.pointAt j x' := by
  have hargs : ∀ t, ¬ P.Early j t → P.argument t x = P.argument t x' := by
    intro t ht
    have ht' : ¬ flagFirstIndex (P.exponent t) < j := ht
    have hcond : ∀ l : Fin m, 0 ≤ l.val → j ≤ l.val ∨ P.exponent t l = 0 := by
      intro l _
      by_cases hj : j ≤ l.val
      · exact Or.inl hj
      · exact Or.inr (rawFacts_exponent_zero ht' l (not_le.mp hj))
    unfold FlagPresentation.argument
    rw [rawFacts_shift_agree E 0 j (P.exponent t) x x' hord hfree hcond, hord]
  unfold FlagPresentation.pointAt
  simp only [Prod.mk.injEq]
  refine ⟨funext fun t => ?_, hord⟩
  by_cases ht : P.Early j t
  · rw [if_pos ht, if_pos ht]
  · rw [if_neg ht, if_neg ht]
    exact hargs t ht

/-- The extracted power base at band `j` depends only on the free coordinates of nodes at least `j`. -/
private theorem rawFacts_shifted_agree {Cf : RealFlagCoordinates F n b} {E : FlagChartExtension Cf}
    (P : FlagPresentation E) (j : ℕ) (t : Fin P.count) (x x' : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart x')
    (hfree : ∀ l : Fin k, j ≤ (F.freeNode l).val → x (Fin.natAdd n l) = x' (Fin.natAdd n l)) :
    P.shifted j t x = P.shifted j t x' := by
  unfold FlagPresentation.shifted
  rw [rawFacts_shift_agree E j j (P.exponent t) x x' hord hfree (fun l hl => Or.inl hl), hord]

/-- A prefix extraction at band `j` depends only on the ordinary part and on the free coordinates
of nodes at least `j`. -/
private theorem rawFacts_extract_agree {Cf : RealFlagCoordinates F n b} {E : FlagChartExtension Cf}
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j) (x x' : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart x')
    (hfree : ∀ l : Fin k, j ≤ (F.freeNode l).val → x (Fin.natAdd n l) = x' (Fin.natAdd n l)) :
    P.extract j hj α x = P.extract j hj α x' := by
  unfold FlagPresentation.extract
  apply finsum_congr
  intro β
  split_ifs with hM
  · have hs : ∀ t, P.shifted j t x = P.shifted j t x' :=
      fun t => rawFacts_shifted_agree P j t x x' hord hfree
    rw [rawFacts_pointAt_agree P j x x' hord hfree]
    simp only [hs]
  · rfl

/-- The complex passage point of chart data depends only on the ordinary part and on the free
coordinates of nodes at least `j`, when `j` is not beyond the leading node: the clock
coefficients vanish before the leading node. -/
private theorem rawFacts_point_agree (X : MixedChargeChart G c₀ word A) (j : ℕ)
    (hj : j ≤ (mixedLeadNode A).val) (x x' : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart x')
    (hfree : ∀ l : Fin k, j ≤ (F.freeNode l).val → x (Fin.natAdd n l) = x' (Fin.natAdd n l)) :
    X.data.point x = X.data.point x' := by
  have hclock : ∀ i : Fin 2,
      flagComplexClock X.extension (A.clockExpression i) (X.data.clock i) x =
        flagComplexClock X.extension (A.clockExpression i) (X.data.clock i) x' := by
    intro i
    unfold flagComplexClock
    rw [hord]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l < mixedLeadNode A
    · rw [X.clock_lead i l hl]
      simp
    · have hle : j ≤ l.val := by
        have : ¬ l.val < (mixedLeadNode A).val := fun h => hl (Fin.lt_def.mpr h)
        omega
      rw [rawFacts_scales_agree X.extension x x' j hord hfree l hle]
  unfold MixedChartData.point
  rw [hord, hclock 0, hclock 1]

/-- The central function is independent of the free coordinates before any band up to the
leading node. -/
private theorem rawFacts_central_indep (X : MixedChargeChart G c₀ word A) (j : ℕ)
    (hj : j ≤ (mixedLeadNode A).val) :
    (mixedCentral X.passage X.data word).IndependentBefore (fun l => (F.freeNode l).val) j := by
  intro r x y _ _ hord hfree
  have ho : complexOrdinaryPart x = complexOrdinaryPart y := funext fun t => hord t
  show mixedComplexJet X.passage C word (X.data.point x) = mixedComplexJet X.passage C word (X.data.point y)
  rw [rawFacts_point_agree X j hj x y ho hfree]

/-- A holomorphic lift of a prefix extraction is independent of the free coordinates before its band. -/
private theorem rawFacts_extract_indep {Cf : RealFlagCoordinates F n b} {E : FlagChartExtension Cf}
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j) (U : Set (ComplexSpace (n + k)))
    (hU : IsOpen U) (hA : AnalyticOnNhd ℂ (P.extract j hj α) U) :
    (ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k) U (P.extract j hj α) hU hA).IndependentBefore
      (fun l => (F.freeNode l).val) j := by
  intro r x y _ _ hord hfree
  have ho : complexOrdinaryPart x = complexOrdinaryPart y := funext fun t => hord t
  exact rawFacts_extract_agree P j hj α x y ho hfree

/- Proof sketch. The central function is
independent before band `0` (`mixedCentral_independent`); the extraction at band `j` reads the free inputs only through the
flag scales of nodes `≥ j` (shift monomials from node `j` on) and the ordinary part (`FlagPresentation.extract`, `pointAt`). -/
theorem MixedChargeChart.prefixRaw_independent (X : MixedChargeChart G c₀ word A) (sign : Bool) (α : PacketLabel m) :
    (X.prefixRaw sign α).IndependentBefore (fun l => (F.freeNode l).val) α.1.val := by
  unfold MixedChargeChart.prefixRaw
  by_cases hc : α.1.val ≤ (mixedLeadNode A).val
  · rw [if_pos hc]
    exact rawFacts_central_indep X α.1.val hc
  · rw [if_neg hc]
    by_cases hν : 0 ≤ mixedLeadCharge A α.2
    · rw [dif_pos hν]
      exact rawFacts_extract_indep (X.rawPres _ hν) α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2 _ _ _
    · rw [dif_neg hν]
      intro r x y _ _ _ _
      rfl

end Hilbert16.MixedLayers
