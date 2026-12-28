import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.CentralIndependent
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Independence of the weighted raw functions
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private lemma flagScaleVector_eq_of_free_eq {m k : ℕ} (F : FlagSignature m k) (B : ComplexSpace m)
    (X Y : ComplexSpace k) (depth : ℕ)
    (hfree : ∀ j : Fin k, depth ≤ (F.freeNode j).val → X j = Y j) :
    ∀ l : Fin m, depth ≤ l.val → flagScaleVector F B X l = flagScaleVector F B Y l := by
  classical
  have hiterate : ∀ r (l : Fin m), m ≤ r + l.val → depth ≤ l.val →
      ((flagScaleStep F B X)^[r] 0) l = ((flagScaleStep F B Y)^[r] 0) l := by
    intro r
    induction r with
    | zero =>
        intro l hl _
        omega
    | succ r ih =>
        intro l hl hd
        rw [Function.iterate_succ_apply' (flagScaleStep F B X) r 0,
            Function.iterate_succ_apply' (flagScaleStep F B Y) r 0]
        change (if h : l ∈ Set.range F.freeNode then X (Classical.choose h)
                else Complex.exp (∑ j, (F.coefficient l j : ℂ) * ((flagScaleStep F B X)^[r] 0) j + B l)) =
               (if h : l ∈ Set.range F.freeNode then Y (Classical.choose h)
                else Complex.exp (∑ j, (F.coefficient l j : ℂ) * ((flagScaleStep F B Y)^[r] 0) j + B l))
        by_cases hfree_node : l ∈ Set.range F.freeNode
        · rw [dif_pos hfree_node, dif_pos hfree_node]
          apply hfree
          rw [Classical.choose_spec (Set.mem_range.mp hfree_node)]
          exact hd
        · rw [dif_neg hfree_node, dif_neg hfree_node]
          apply congrArg Complex.exp
          apply congrArg (· + B l)
          apply Finset.sum_congr rfl
          intro j _
          by_cases hzero : F.coefficient l j = 0
          · rw [hzero, Complex.ofReal_zero, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
          · have hlt : l < j := by
              by_contra hle
              exact hzero (F.triangular l j (le_of_not_gt hle))
            have hmj : m ≤ r + j.val := by omega
            have hdj : depth ≤ j.val := by omega
            rw [ih j hmj hdj]
  intro l hl
  exact hiterate m l (by omega) hl

private lemma flagScales_eq_of_independent {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (E : FlagChartExtension D)
    (x y : ComplexSpace (n + k)) (depth : ℕ)
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hfree : ∀ j : Fin k, depth ≤ (F.freeNode j).val → complexFreePart x j = complexFreePart y j) :
    ∀ l : Fin m, depth ≤ l.val → flagScales E x l = flagScales E y l := by
  intro l hl
  unfold flagScales
  rw [hord]
  exact flagScaleVector_eq_of_free_eq F (E.background (complexOrdinaryPart y))
    (complexFreePart x) (complexFreePart y) depth hfree l hl

private lemma flagFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, dif_pos hex]
  rw [hfind] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private lemma flagShiftFrom_eq_of_scales_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (E : FlagChartExtension D)
    (j : ℕ) (ν : Space m) (x y : ComplexSpace (n + k))
    (hscales : ∀ l : Fin m, j ≤ l.val → flagScales E x l = flagScales E y l) :
    flagShiftFrom E j ν x = flagShiftFrom E j ν y := by
  unfold flagShiftFrom
  apply congrArg Complex.exp
  apply congrArg (-·)
  apply Finset.sum_congr rfl
  intro l _
  by_cases hj : j ≤ l.val
  · simp only [if_pos hj]
    rw [hscales l hj]
  · simp only [if_neg hj]

private lemma flagShiftFrom_zero_eq_of_not_early {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E : FlagChartExtension D}
    (P : FlagPresentation E) {j : ℕ} {t : Fin P.count} (ht : ¬ P.Early j t)
    (x y : ComplexSpace (n + k))
    (hscales : ∀ l : Fin m, j ≤ l.val → flagScales E x l = flagScales E y l) :
    flagShiftFrom E 0 (P.exponent t) x = flagShiftFrom E 0 (P.exponent t) y := by
  unfold flagShiftFrom
  apply congrArg Complex.exp
  apply congrArg (-·)
  apply Finset.sum_congr rfl
  intro l _
  have h0 : 0 ≤ l.val := Nat.zero_le _
  rw [if_pos h0, if_pos h0]
  by_cases hj : j ≤ l.val
  · rw [hscales l hj]
  · have hlt : l.val < j := not_le.mp hj
    have hjearly : j ≤ flagFirstIndex (P.exponent t) := not_lt.mp ht
    have hlt' : l.val < flagFirstIndex (P.exponent t) := lt_of_lt_of_le hlt hjearly
    have hz : P.exponent t l = 0 := flagFirstIndex_zero_of_lt l.isLt hlt'
    rw [hz, Complex.ofReal_zero, MulZeroClass.zero_mul, MulZeroClass.zero_mul]

private lemma shifted_eq_of_scales_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (t : Fin P.count)
    (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hscales : ∀ l : Fin m, j ≤ l.val → flagScales E x l = flagScales E y l) :
    P.shifted j t x = P.shifted j t y := by
  unfold FlagPresentation.shifted
  rw [hord]
  rw [flagShiftFrom_eq_of_scales_eq E j (P.exponent t) x y hscales]

private lemma argument_eq_of_not_early {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (t : Fin P.count) (ht : ¬ P.Early j t)
    (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hscales : ∀ l : Fin m, j ≤ l.val → flagScales E x l = flagScales E y l) :
    P.argument t x = P.argument t y := by
  unfold FlagPresentation.argument
  rw [hord]
  rw [flagShiftFrom_zero_eq_of_not_early P ht x y hscales]

private lemma pointAt_eq_of_not_early {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ)
    (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hscales : ∀ l : Fin m, j ≤ l.val → flagScales E x l = flagScales E y l) :
    P.pointAt j x = P.pointAt j y := by
  unfold FlagPresentation.pointAt
  refine Prod.ext ?_ hord
  funext t
  dsimp only
  by_cases hearly : P.Early j t
  · rw [if_pos hearly, if_pos hearly]
  · rw [if_neg hearly, if_neg hearly]
    exact argument_eq_of_not_early P j t hearly x y hord hscales

private lemma extract_eq_of_scales_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hscales : ∀ l : Fin m, j ≤ l.val → flagScales E x l = flagScales E y l) :
    P.extract j hj α x = P.extract j hj α y := by
  unfold FlagPresentation.extract
  apply finsum_congr
  intro β
  by_cases hmatch : P.Matches j hj α β
  · rw [if_pos hmatch, if_pos hmatch]
    have hpt : P.pointAt j x = P.pointAt j y :=
      pointAt_eq_of_not_early P j x y hord hscales
    rw [hpt]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    rw [shifted_eq_of_scales_eq P j t x y hord hscales]
  · rw [if_neg hmatch, if_neg hmatch]

private lemma weightedValue_eq_of_scales_eq (X : MixedWeightedChart word A)
    (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hscales : ∀ l : Fin m, j ≤ l.val → flagScales X.extension x l = flagScales X.extension y l)
    (hmod : binModulus X.extension X.binNode x = binModulus X.extension X.binNode y) :
    X.weightedValue ν hν s j hj α x = X.weightedValue ν hν s j hj α y := by
  unfold MixedWeightedChart.weightedValue
  apply finsum_congr
  intro p
  have hw : X.weight p x = X.weight p y := by
    unfold MixedWeightedChart.weight
    rw [hmod]
  rw [hw]
  exact congrArg (fun z : ℂ => (X.weight p y : ℂ) * z)
    (extract_eq_of_scales_eq (X.rawPres ν hν s p) j hj α x y hord hscales)

/- Proof sketch. As `MixedChargeChart.prefixRaw_independent` (Charge/Pending/RawFacts.lean), branch by branch (`prefixRaw`), at depth `j := α.1.val`. Central branch
(`j ≤ lead`): use `X.central_independent`, which explicitly records the clock dependence of the central function. Weighted branch (`lead < j < binLimit`): on the weighted
domain the value is `∑_p ψ_p(binModulus x) · extract_j(pres p)(x)`; each extraction reads the free inputs only through the
flag scales of nodes `≥ j` (`FlagPresentation.extract`, `pointAt`, `shifted`, `argument`: shift monomials from node `j`
on and late arguments `exp (-ν·Z)` whose exponent vanishes before `j` once early arguments are set to `0`), and the bin
modulus only through free nodes `≥ binLimit - 1 ≥ j` (`X.bin_independent`). Final branch (`binLimit ≤ j`): one extraction.
Zero branch: constant. -/
/-- Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem MixedWeightedChart.prefixRaw_independent (X : MixedWeightedChart word A) (sign : Bool) (α : PacketLabel m) :
    (X.prefixRaw sign α).IndependentBefore (fun l => (F.freeNode l).val) α.1.val := by
  unfold MixedWeightedChart.prefixRaw
  by_cases hlead : α.1.val ≤ X.lead.val
  · rw [if_pos hlead]
    intro r x y hx hy hord hfree
    have hord' : complexOrdinaryPart x = complexOrdinaryPart y := funext hord
    have hjval : α.1.val < m := lt_of_le_of_lt hlead X.lead.isLt
    let j : Fin m := ⟨α.1.val, hjval⟩
    change x ∈ X.centralDomain at hx
    change y ∈ X.centralDomain at hy
    change X.centralValue x = X.centralValue y
    apply X.central_independent j (Fin.le_iff_val_le_val.mpr hlead) x hx y hy hord'
    intro s hs
    exact hfree s hs
  · rw [if_neg hlead]
    by_cases hcharge : 0 ≤ X.charge α.2
    · rw [dif_pos hcharge]
      by_cases hbin : α.1.val < X.binLimit
      · rw [if_pos hbin]
        intro r x y hx hy hord hfree
        have hord' : complexOrdinaryPart x = complexOrdinaryPart y := funext hord
        have hscales : ∀ l : Fin m, α.1.val ≤ l.val →
            flagScales X.extension x l = flagScales X.extension y l :=
          flagScales_eq_of_independent X.extension x y α.1.val hord' (by
            intro s hs
            exact hfree s hs)
        have hmod : binModulus X.extension X.binNode x = binModulus X.extension X.binNode y :=
          X.bin_independent x y hord' (by
            intro s hs
            exact hfree s (Nat.lt_succ_iff.mp (lt_of_lt_of_le hbin hs)))
        change X.weightedValue (X.charge α.2) hcharge
          (bandStage X.binNode α.1.val) α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2 x =
          X.weightedValue (X.charge α.2) hcharge
          (bandStage X.binNode α.1.val) α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2 y
        exact weightedValue_eq_of_scales_eq X (X.charge α.2) hcharge
          (bandStage X.binNode α.1.val) α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2
          x y hord' hscales hmod
      · rw [if_neg hbin]
        intro r x y hx hy hord hfree
        have hord' : complexOrdinaryPart x = complexOrdinaryPart y := funext hord
        have hscales : ∀ l : Fin m, α.1.val ≤ l.val →
            flagScales X.extension x l = flagScales X.extension y l :=
          flagScales_eq_of_independent X.extension x y α.1.val hord' (by
            intro s hs
            exact hfree s hs)
        change (X.rawPres _ hcharge true (X.finalBin α.2)).extract α.1.val
            (Nat.lt_succ_iff.mp α.1.isLt) α.2 x =
          (X.rawPres _ hcharge true (X.finalBin α.2)).extract α.1.val
            (Nat.lt_succ_iff.mp α.1.isLt) α.2 y
        exact extract_eq_of_scales_eq (X.rawPres _ hcharge true (X.finalBin α.2))
          α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2 x y hord' hscales
    · rw [dif_neg hcharge]
      intro r x y hx hy hord hfree
      change (0 : ℂ) = 0
      rfl

end Hilbert16.MixedLayers
