import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.LayerPrefixIndependent
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixDomainOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCentralAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCentralOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The stable prefix functions do not depend on discarded free inputs

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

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

private lemma flagScaleVector_step {m k : ℕ} (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  classical
  have hiterate : ∀ r (i : Fin m), m ≤ r + i.val →
      ((flagScaleStep F B X)^[r + 1] 0) i = ((flagScaleStep F B X)^[r] 0) i := by
    intro r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        conv_lhs => rw [Function.iterate_succ_apply' (flagScaleStep F B X) (r + 1) 0]
        conv_rhs => rw [Function.iterate_succ_apply' (flagScaleStep F B X) r 0]
        change (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
                else Complex.exp (∑ j, (F.coefficient i j : ℂ) * ((flagScaleStep F B X)^[r + 1] 0) j + B i)) =
               (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
                else Complex.exp (∑ j, (F.coefficient i j : ℂ) * ((flagScaleStep F B X)^[r] 0) j + B i))
        by_cases hfree_node : i ∈ Set.range F.freeNode
        · rw [dif_pos hfree_node, dif_pos hfree_node]
        · rw [dif_neg hfree_node, dif_neg hfree_node]
          apply congrArg Complex.exp
          apply congrArg (· + B i)
          apply Finset.sum_congr rfl
          intro j _
          by_cases hzero : F.coefficient i j = 0
          · rw [hzero, Complex.ofReal_zero, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
          · have hlt : i < j := by
              by_contra hle
              exact hzero (F.triangular i j (le_of_not_gt hle))
            have hmj : m ≤ r + j.val := by omega
            rw [ih j hmj]
  funext i
  have hstep : flagScaleStep F B X (flagScaleVector F B X) = (flagScaleStep F B X)^[m + 1] 0 :=
    (Function.iterate_succ_apply' (flagScaleStep F B X) m 0).symm
  rw [congrFun hstep i]
  exact hiterate m i (by omega)

private lemma flagFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, dif_pos hex]
  rw [hfind] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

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

private lemma flagScales_lead_eq_of_inverse_le {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : StableSpec} {a : ℕ} {K : ScalarKernel a}
    {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) (E : FlagChartExtension D)
    (j : ℕ) (hjinv : j ≤ stableInverseIndex A)
    (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hscales : ∀ l : Fin m, j ≤ l.val → flagScales E x l = flagScales E y l) :
    flagScales E x (stableLeadNode A) = flagScales E y (stableLeadNode A) := by
  let i := stableLeadNode A
  have hpos : 0 < (stablePrimary A).coefficient i := (stablePrimary A).positive_leading.choose_spec.1
  have hnot_free : i ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs i (ne_of_gt hpos)
  unfold flagScales
  have hB : E.background (complexOrdinaryPart x) = E.background (complexOrdinaryPart y) := by rw [hord]
  rw [hB]
  let B := E.background (complexOrdinaryPart y)
  let X_free := complexFreePart x
  let Y_free := complexFreePart y
  have hstepX : flagScaleVector F B X_free i =
      Complex.exp (∑ l, (F.coefficient i l : ℂ) * flagScaleVector F B X_free l + B i) := by
    have hfix := congrFun (flagScaleVector_step F B X_free) i
    rw [← hfix]
    change (if h : i ∈ Set.range F.freeNode then X_free (Classical.choose h)
            else Complex.exp (∑ l, (F.coefficient i l : ℂ) * flagScaleVector F B X_free l + B i)) = _
    rw [dif_neg hnot_free]
  have hstepY : flagScaleVector F B Y_free i =
      Complex.exp (∑ l, (F.coefficient i l : ℂ) * flagScaleVector F B Y_free l + B i) := by
    have hfix := congrFun (flagScaleVector_step F B Y_free) i
    rw [← hfix]
    change (if h : i ∈ Set.range F.freeNode then Y_free (Classical.choose h)
            else Complex.exp (∑ l, (F.coefficient i l : ℂ) * flagScaleVector F B Y_free l + B i)) = _
    rw [dif_neg hnot_free]
  rw [hstepX, hstepY]
  apply congrArg Complex.exp
  apply congrArg (· + B i)
  apply Finset.sum_congr rfl
  intro l _
  by_cases hzero : F.coefficient i l = 0
  · rw [hzero, Complex.ofReal_zero, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
  · have hge : stableInverseIndex A ≤ l.val := by
      by_contra hlt
      have hlt' : l.val < stableInverseIndex A := not_le.mp hlt
      unfold stableInverseIndex at hlt'
      exact hzero (flagFirstIndex_zero_of_lt l.isLt hlt')
    have hjl : j ≤ l.val := le_trans hjinv hge
    have hsc := hscales l hjl
    unfold flagScales at hsc
    rw [hB] at hsc
    rw [hsc]

private lemma stableBandWeight_eq_of_scales_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : StableSpec}     {N : StableFormalNormalization S} {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) (E : FlagChartExtension D)
    (j κ d : ℕ) (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hscales : ∀ l : Fin m, j ≤ l.val → flagScales E x l = flagScales E y l) :
    stableBandWeight X C word A E j κ d x = stableBandWeight X C word A E j κ d y := by
  unfold stableBandWeight
  by_cases hj : j ≤ stableInverseIndex A
  · rw [if_pos hj, if_pos hj]
    unfold stableTruncationWeight
    have hlead := flagScales_lead_eq_of_inverse_le A E j hj x y hord hscales
    unfold stableLeadModulus
    rw [hlead]
  · rw [if_neg hj, if_neg hj]

private lemma stablePrefixValue_eq_of_scales_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : StableSpec}     {N : StableFormalNormalization S} {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hscales : ∀ l : Fin m, j ≤ l.val → flagScales E x l = flagScales E y l) :
    stablePrefixValue X C word Y j hj α x = stablePrefixValue X C word Y j hj α y := by
  unfold stablePrefixValue
  apply tsum_congr
  intro d
  have hw := stableBandWeight_eq_of_scales_eq X word A E j (stableCharge A α) d x y hord hscales
  have he := extract_eq_of_scales_eq (stablePresentation X C word Y (stableCharge A α) d) j hj α x y hord hscales
  rw [hw, he]

private lemma stableCentral_eq_of_scales_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : StableSpec}     {N : StableFormalNormalization S} {B : StableLibrarySize N} (Φ : StableComplexPassage B)
    {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) (word : List (Fin a))
    (j : ℕ) (hjlead : j ≤ (stableLeadNode A).val)
    (r : FlagLift F) (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hscales : ∀ l : Fin m, j ≤ l.val → flagScales E x l = flagScales E y l) :
    (stableCentral Φ Y word).value r x = (stableCentral Φ Y word).value r y := by
  unfold stableCentral
  unfold ExactZeroCharts.holomorphicLiftedFunction
  dsimp only
  have hpoint : Y.point x = Y.point y := by
    unfold StableChartData.point
    apply Prod.ext
    · unfold flagComplexClock
      rw [hord]
      apply congrArg (· + Y.clock.value (complexOrdinaryPart y))
      have hprimary : clockCoefficients (A.clockExpression 0) = (stablePrimary A).coefficient := by
        have h := (stable_clock_primary A).choose_spec
        conv_lhs => rw [h]
        rfl
      rw [hprimary]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hzero : (stablePrimary A).coefficient l = 0
      · rw [hzero, Complex.ofReal_zero, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
      · have hge : stableLeadNode A ≤ l := by
          by_contra hlt
          have hlt' : l < stableLeadNode A := not_le.mp hlt
          have hspec := (stablePrimary A).positive_leading.choose_spec.2 l hlt'
          exact hzero hspec
        have hjl : j ≤ l.val := le_trans hjlead hge
        rw [hscales l hjl]
    · rw [hord]
  rw [hpoint]

/- Proof sketch. Key fact (prove first, by induction on the `m`-fold iterate in `flagScaleVector`): for
every node `l`, `flagScales E x l` depends only on `complexOrdinaryPart x` and the free coordinates
`x (Fin.natAdd n j)` with `l ≤ F.freeNode j` (a free node is its own coordinate; a dependent node `l` is
`exp (∑_j F_lj Z_j + B_l)` with `F_lj = 0` for `j ≤ l`, `F.triangular`). Case `α.1 ≤ i`
(`stableCentral`): the central value is `stableComplexJet Φ C word (Y.point x)`; `Y.point x` uses the
ordinary part and `flagComplexClock`, i.e. `flagScales E x l` with clock coefficient `c_l ≠ 0`, hence
`i ≤ l` (`positive_leading.choose_spec.2`), so `α.1 ≤ l`. Case `i < α.1 = j`: the value is
`∑' d, weight * extract`. Every `shifted j t x` and every late argument `argument t x` (first index
`≥ j`, so exponent entries vanish before `j` and `0 * Z = 0`) uses `flagScales E x l` only for `j ≤ l`;
factors use the ordinary part; the weight (only when `j ≤ σ(i)`) uses `‖Z_i‖` with
`Z_i = exp (∑_l F_il Z_l + B_i)` and `F_il ≠ 0 ⇒ σ(i) ≤ l`, so `j ≤ l`. Rewrite each factor with the
key fact (`Finset.sum_congr`, `tsum_congr`, `finsum_congr`). -/
/-- After each first-index extraction the dispersal's formulas use only the retained free inputs and
the ordinary variables. Source: `07-regular.tex:478–497,641–642`. -/
theorem stablePrefixRaw_independent (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (E : FlagChartExtension D) (Y : StableChartData A E) (hsm : StablePrefixSmooth X C word Y) (sign : Bool)
    (α : PacketLabel m) :
    (stablePrefixRaw X C hC A word E Y hsm sign α).IndependentBefore
      (fun l => (F.freeNode l).val) α.1.val := by
  by_cases hlead : α.1.val ≤ (stableLeadNode A).val
  · have heq : stablePrefixRaw X C hC A word E Y hsm sign α = stableCentral Φ Y word := by
      unfold stablePrefixRaw
      exact dif_pos hlead
    rw [heq]
    intro r x y _ _ hord hfree
    have hord_eq : complexOrdinaryPart x = complexOrdinaryPart y := funext hord
    have hscales : ∀ l : Fin m, α.1.val ≤ l.val → flagScales E x l = flagScales E y l :=
      flagScales_eq_of_independent E x y α.1.val hord_eq hfree
    exact stableCentral_eq_of_scales_eq Φ Y word α.1.val hlead r x y hord_eq hscales
  · have heq : stablePrefixRaw X C hC A word E Y hsm sign α =
        { Representative := FlagLift F
          tag := id
          domain := fun _ => stablePrefixDomain X C word Y α.1.val
          domain_open := fun _ => isOpen_stablePrefixDomain X C word Y α.1.val
          value := fun _ => stablePrefixValue X C word Y α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2
          smooth := fun _ => (hsm α.1.val _ α.2 (by omega)).of_le le_top
          overlap := fun _ _ _ _ _ => rfl } := by
      unfold stablePrefixRaw
      exact dif_neg hlead
    rw [heq]
    intro r x y _ _ hord hfree
    have hord_eq : complexOrdinaryPart x = complexOrdinaryPart y := funext hord
    have hscales : ∀ l : Fin m, α.1.val ≤ l.val → flagScales E x l = flagScales E y l :=
      flagScales_eq_of_independent E x y α.1.val hord_eq hfree
    dsimp only
    exact stablePrefixValue_eq_of_scales_eq X word Y α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2
      x y hord_eq hscales

end Hilbert16.OneRateLayers
