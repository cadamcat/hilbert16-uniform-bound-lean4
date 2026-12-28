import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.LateralDefs
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.BlockPowerRatio
import Hilbert16.AdditiveB.Pending.CompositionConvolution
import Hilbert16.AdditiveB.Pending.FormalArgumentsRoom
import Hilbert16.AdditiveB.Pending.FormalDefectBound
import Hilbert16.AdditiveB.Pending.InterpolatedMajorant
import Hilbert16.AdditiveB.Pending.LinearGrowth
import Hilbert16.AdditiveB.Pending.PartialComposition
import Hilbert16.AdditiveB.Pending.PartialDefect
import Hilbert16.AdditiveB.Pending.SquareDifference
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The actual coefficients against the optimal formal truncation -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def partialComparisonFormalMajorant {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (kind : Bool) (d j : ℕ) :
    AdditiveFastIndex S → ℝ := fun μ =>
  match r with
  | .left m =>
      if residualLeftPart μ ≤ m then
        F.formalMajorant kind (.left (residualLeftPart μ)) d j (residualRightPart μ) else 0
  | .right n =>
      if residualRightPart μ ≤ n then
        F.formalMajorant kind (.right (residualRightPart μ)) d j (residualLeftPart μ) else 0

private lemma partialComparison_leftPart_append {S : AdditiveBSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    residualLeftPart (Fin.append m n) = m := by
  funext i
  rw [residualLeftPart, Fin.append_left]

private lemma partialComparison_rightPart_append {S : AdditiveBSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    residualRightPart (Fin.append m n) = n := by
  funext i
  rw [residualRightPart, Fin.append_right]

private lemma partialComparison_degree_append {S : AdditiveBSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    additiveFastDegree (Fin.append m n) = additiveFastDegree m + additiveFastDegree n := by
  simp [additiveFastDegree, Fin.sum_univ_add]

private lemma partialComparisonFormalMajorant_nonneg {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (kind : Bool) (d j : ℕ)
    (μ : AdditiveFastIndex S) :
    0 ≤ partialComparisonFormalMajorant F r kind d j μ := by
  cases r with
  | left m =>
      simp only [partialComparisonFormalMajorant]
      split_ifs
      · exact F.formalMajorant_nonnegative kind (.left _) d j _
      · exact le_rfl
  | right n =>
      simp only [partialComparisonFormalMajorant]
      split_ifs
      · exact F.formalMajorant_nonnegative kind (.right _) d j _
      · exact le_rfl

private lemma partialComparisonFormalMajorant_summable {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (kind : Bool) (d j : ℕ) :
    Summable (fun μ : AdditiveFastIndex S =>
      partialComparisonFormalMajorant F r kind d j μ *
        F.fastRadius ^ additiveFastDegree μ) := by
  classical
  cases r with
  | left m =>
      let g : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
        if p.1 ≤ m then
          F.formalMajorant kind (.left p.1) d j p.2 *
            F.fastRadius ^ (additiveFastDegree p.1 + additiveFastDegree p.2)
        else 0
      have hg_nonneg (p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)) : 0 ≤ g p := by
        simp only [g]
        split_ifs
        · exact mul_nonneg (F.formalMajorant_nonnegative kind (.left p.1) d j p.2)
            (pow_nonneg F.fastRadius_positive.le _)
        · exact le_rfl
      have hg : Summable g := by
        rw [summable_prod_of_nonneg hg_nonneg]
        constructor
        · intro l
          by_cases hl : l ≤ m
          · have hrow := (F.formal_summable kind (.left l) d j).mul_left
              (F.fastRadius ^ additiveFastDegree l)
            apply hrow.congr
            intro n
            simp only [g, if_pos hl]
            rw [pow_add]
            ring_nf
            rfl
          · have hzero : (fun n : Fin S.right.count → ℕ => g (l, n)) = 0 := by
              funext n
              simp [g, hl]
            rw [hzero]
            exact summable_zero
        · let bounded : Set (Fin S.left.count → ℕ) := {l | l ≤ m}
          have hbounded : bounded.Finite :=
            Set.Finite.pi' fun i => Set.finite_le_nat (m i)
          apply summable_of_ne_finset_zero (s := hbounded.toFinset)
          intro l hl
          have hnot : ¬ l ≤ m := by
            intro hle
            apply hl
            exact hbounded.mem_toFinset.mpr (Pi.le_def.mp hle)
          simp [g, hnot]
      let H : AdditiveFastIndex S → ℝ := fun μ =>
        partialComparisonFormalMajorant F (.left m) kind d j μ *
          F.fastRadius ^ additiveFastDegree μ
      have hpair : Summable (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
          H (Fin.append p.1 p.2)) := by
        have hEq : (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
            H (Fin.append p.1 p.2)) = g := by
          funext p
          have hleft := partialComparison_leftPart_append p.1 p.2
          have hright := partialComparison_rightPart_append p.1 p.2
          dsimp only [H, g, partialComparisonFormalMajorant]
          rw [hleft, hright, partialComparison_degree_append]
          by_cases hp : p.1 ≤ m <;> simp [hp]
        rw [hEq]
        exact hg
      exact ((Fin.appendEquiv S.left.count S.right.count).summable_iff (f := H)).mp hpair
  | right n =>
      let g : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) → ℝ := fun p =>
        if p.1 ≤ n then
          F.formalMajorant kind (.right p.1) d j p.2 *
            F.fastRadius ^ (additiveFastDegree p.2 + additiveFastDegree p.1)
        else 0
      have hg_nonneg (p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ)) : 0 ≤ g p := by
        simp only [g]
        split_ifs
        · exact mul_nonneg (F.formalMajorant_nonnegative kind (.right p.1) d j p.2)
            (pow_nonneg F.fastRadius_positive.le _)
        · exact le_rfl
      have hg : Summable g := by
        rw [summable_prod_of_nonneg hg_nonneg]
        constructor
        · intro n'
          by_cases hn : n' ≤ n
          · have hcol := (F.formal_summable kind (.right n') d j).mul_left
              (F.fastRadius ^ additiveFastDegree n')
            apply hcol.congr
            intro l
            simp only [g, if_pos hn]
            rw [pow_add]
            ring_nf
            rfl
          · have hzero : (fun l : Fin S.left.count → ℕ => g (n', l)) = 0 := by
              funext l
              simp [g, hn]
            rw [hzero]
            exact summable_zero
        · let bounded : Set (Fin S.right.count → ℕ) := {n' | n' ≤ n}
          have hbounded : bounded.Finite :=
            Set.Finite.pi' fun j => Set.finite_le_nat (n j)
          apply summable_of_ne_finset_zero (s := hbounded.toFinset)
          intro n' hn'
          have hnot : ¬ n' ≤ n := by
            intro hle
            apply hn'
            exact hbounded.mem_toFinset.mpr (Pi.le_def.mp hle)
          simp [g, hnot]
      let H : AdditiveFastIndex S → ℝ := fun μ =>
        partialComparisonFormalMajorant F (.right n) kind d j μ *
          F.fastRadius ^ additiveFastDegree μ
      have hpair : Summable (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
          H (Fin.append p.1 p.2)) := by
        have hswap : Summable (fun p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) =>
            H (Fin.append p.2 p.1)) := by
          have hEq : (fun p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) =>
              H (Fin.append p.2 p.1)) = g := by
            funext p
            have hleft := partialComparison_leftPart_append p.2 p.1
            have hright := partialComparison_rightPart_append p.2 p.1
            dsimp only [H, g, partialComparisonFormalMajorant]
            rw [hleft, hright, partialComparison_degree_append]
            by_cases hp : p.1 ≤ n <;> simp [hp]
          rw [hEq]
          exact hg
        exact (Equiv.prodComm (Fin S.left.count → ℕ) (Fin S.right.count → ℕ)).summable_iff
          (f := fun p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) =>
            H (Fin.append p.2 p.1)) |>.mpr hswap
      exact ((Fin.appendEquiv S.left.count S.right.count).summable_iff (f := H)).mp hpair

private lemma partialComparisonLeftBlockFinite {S : AdditiveBSpec}
    (m : Fin S.left.count → ℕ) : {l : Fin S.left.count → ℕ | l ≤ m}.Finite :=
  Set.Finite.pi' fun i => Set.finite_le_nat (m i)

private lemma partialComparisonRightBlockFinite {S : AdditiveBSpec}
    (n : Fin S.right.count → ℕ) : {n' : Fin S.right.count → ℕ | n' ≤ n}.Finite :=
  Set.Finite.pi' fun j => Set.finite_le_nat (n j)

private noncomputable def partialComparisonLeftBlockFinset {S : AdditiveBSpec}
    (m : Fin S.left.count → ℕ) : Finset (Fin S.left.count → ℕ) :=
  (partialComparisonLeftBlockFinite m).toFinset

private noncomputable def partialComparisonRightBlockFinset {S : AdditiveBSpec}
    (n : Fin S.right.count → ℕ) : Finset (Fin S.right.count → ℕ) :=
  (partialComparisonRightBlockFinite n).toFinset

private noncomputable def partialComparisonBlockTailConstant {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (kind : Bool) (d : ℕ) : ℝ :=
  match r with
  | .left m =>
      1 + ∑ l ∈ partialComparisonLeftBlockFinset m,
        F.tailConstant kind (.left l) d
  | .right n =>
      1 + ∑ n' ∈ partialComparisonRightBlockFinset n,
        F.tailConstant kind (.right n') d

private lemma partialComparisonBlockTailConstant_ge_one {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (kind : Bool) (d : ℕ) :
    1 ≤ partialComparisonBlockTailConstant F r kind d := by
  cases r with
  | left m =>
      simp only [partialComparisonBlockTailConstant]
      have hnonneg : 0 ≤ ∑ l ∈ partialComparisonLeftBlockFinset m,
          F.tailConstant kind (.left l) d :=
        Finset.sum_nonneg fun l _ => (F.tailConstant_positive kind (.left l) d).le
      linarith
  | right n =>
      simp only [partialComparisonBlockTailConstant]
      have hnonneg : 0 ≤ ∑ n' ∈ partialComparisonRightBlockFinset n,
          F.tailConstant kind (.right n') d :=
        Finset.sum_nonneg fun n' _ => (F.tailConstant_positive kind (.right n') d).le
      linarith

private lemma partialComparisonBlockTailConstant_le_left {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (m l : Fin S.left.count → ℕ) (kind : Bool) (d : ℕ)
    (hl : l ≤ m) :
    F.tailConstant kind (.left l) d ≤
      partialComparisonBlockTailConstant F (.left m) kind d := by
  classical
  dsimp [partialComparisonBlockTailConstant]
  have hmem : l ∈ partialComparisonLeftBlockFinset m :=
    (partialComparisonLeftBlockFinite m).mem_toFinset.mpr (Pi.le_def.mp hl)
  have hsum := Finset.single_le_sum
    (fun x _ => (F.tailConstant_positive kind (.left x) d).le) hmem
  linarith

private lemma partialComparisonBlockTailConstant_le_right {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (n n' : Fin S.right.count → ℕ) (kind : Bool) (d : ℕ)
    (hn : n' ≤ n) :
    F.tailConstant kind (.right n') d ≤
      partialComparisonBlockTailConstant F (.right n) kind d := by
  classical
  dsimp [partialComparisonBlockTailConstant]
  have hmem : n' ∈ partialComparisonRightBlockFinset n :=
    (partialComparisonRightBlockFinite n).mem_toFinset.mpr (Pi.le_def.mp hn)
  have hsum := Finset.single_le_sum
    (fun x _ => (F.tailConstant_positive kind (.right x) d).le) hmem
  linarith

private noncomputable def partialComparisonCommonTailConstant {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) : ℝ :=
  partialComparisonBlockTailConstant F r true 0 +
    partialComparisonBlockTailConstant F r false 0 +
    partialComparisonBlockTailConstant F r true 1

private lemma partialComparisonBlockTailConstant_le_common {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) :
    partialComparisonBlockTailConstant F r true 0 ≤ partialComparisonCommonTailConstant F r ∧
    partialComparisonBlockTailConstant F r false 0 ≤ partialComparisonCommonTailConstant F r ∧
    partialComparisonBlockTailConstant F r true 1 ≤ partialComparisonCommonTailConstant F r := by
  have ht := partialComparisonBlockTailConstant_ge_one F r true 0
  have hd := partialComparisonBlockTailConstant_ge_one F r false 0
  have hdt := partialComparisonBlockTailConstant_ge_one F r true 1
  constructor
  · dsimp [partialComparisonCommonTailConstant]
    linarith
  constructor
  · dsimp [partialComparisonCommonTailConstant]
    linarith
  · dsimp [partialComparisonCommonTailConstant]
    linarith

private def partialComparisonFixedDegree {S : AdditiveBSpec} :
    AdditiveBTailRequest S → ℕ
  | .left m => additiveFastDegree m
  | .right n => additiveFastDegree n

private def partialComparisonFixedPartDegree {S : AdditiveBSpec} :
    AdditiveBTailRequest S → AdditiveFastIndex S → ℕ
  | .left _, μ => additiveFastDegree (residualLeftPart μ)
  | .right _, μ => additiveFastDegree (residualRightPart μ)

private lemma partialComparison_degree_parts {S : AdditiveBSpec} (μ : AdditiveFastIndex S) :
    additiveFastDegree μ = additiveFastDegree (residualLeftPart μ) +
      additiveFastDegree (residualRightPart μ) := by
  have hparts : Fin.append (residualLeftPart μ) (residualRightPart μ) = μ := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [residualLeftPart]
    · simp [residualRightPart]
  calc
    additiveFastDegree μ = additiveFastDegree
        (Fin.append (residualLeftPart μ) (residualRightPart μ)) := by rw [hparts]
    _ = additiveFastDegree (residualLeftPart μ) + additiveFastDegree (residualRightPart μ) :=
      partialComparison_degree_append _ _

private lemma partialComparison_fixedDegree_le_block {S : AdditiveBSpec}
    (r : AdditiveBTailRequest S) (μ : AdditiveFastIndex S)
    (hμ : μ ∈ residualRequestBlock r) :
    partialComparisonFixedPartDegree r μ ≤ partialComparisonFixedDegree r := by
  cases r with
  | left m =>
      change residualLeftPart μ ≤ m at hμ
      dsimp [partialComparisonFixedPartDegree, partialComparisonFixedDegree,
        additiveFastDegree]
      exact Finset.sum_le_sum fun i _ => hμ i
  | right n =>
      change residualRightPart μ ≤ n at hμ
      dsimp [partialComparisonFixedPartDegree, partialComparisonFixedDegree,
        additiveFastDegree]
      exact Finset.sum_le_sum fun j _ => hμ j

private lemma partialComparison_fastPower_le_scale {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (μ : AdditiveFastIndex S)
    (hμ : μ ∈ residualRequestBlock r) :
    F.fastRadius ^ partialComparisonFixedPartDegree r μ ≤
      max 1 (F.fastRadius ^ partialComparisonFixedDegree r) := by
  have hdeg := partialComparison_fixedDegree_le_block r μ hμ
  by_cases hf : F.fastRadius ≤ 1
  · exact (pow_le_one₀ F.fastRadius_positive.le hf).trans (le_max_left _ _)
  · have hf1 : 1 ≤ F.fastRadius := le_of_not_ge hf
    exact (pow_le_pow_right₀ hf1 hdeg).trans (le_max_right _ _)

private lemma partialComparisonFormalMajorant_mul_radius_le {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (kind : Bool) (d j : ℕ)
    (μ : AdditiveFastIndex S) (hμ : μ ∈ residualRequestBlock r) :
    partialComparisonFormalMajorant F r kind d j μ *
        F.fastRadius ^ additiveFastDegree μ ≤
      partialComparisonBlockTailConstant F r kind d ^ (j + 1) * (j.factorial : ℝ) *
        max 1 (F.fastRadius ^ partialComparisonFixedDegree r) := by
  classical
  cases r with
  | left m =>
      change residualLeftPart μ ≤ m at hμ
      let l := residualLeftPart μ
      let ν := residualRightPart μ
      have hl : l ≤ m := hμ
      have hmajorantTerm :
          F.formalMajorant kind (.left l) d j ν * F.fastRadius ^ additiveFastDegree ν ≤
            F.tailConstant kind (.left l) d ^ (j + 1) * (j.factorial : ℝ) := by
        have hs := F.formal_summable kind (.left l) d j
        have hnonneg : ∀ x, 0 ≤ F.formalMajorant kind (.left l) d j x *
            F.fastRadius ^ additiveFastDegree x := by
          intro x
          exact mul_nonneg (F.formalMajorant_nonnegative kind (.left l) d j x)
            (pow_nonneg F.fastRadius_positive.le _)
        have hterm : F.formalMajorant kind (.left l) d j ν *
            F.fastRadius ^ additiveFastDegree ν ≤
            ∑' x, F.formalMajorant kind (.left l) d j x * F.fastRadius ^ additiveFastDegree x := by
          exact hs.le_tsum ν (fun x _ => hnonneg x)
        exact hterm.trans (F.formal_tail_gevrey kind (.left l) d j)
      have hscale := partialComparison_fastPower_le_scale F (.left m) μ (by
        show residualLeftPart μ ≤ m
        exact hμ)
      have hconstant := partialComparisonBlockTailConstant_le_left F m l kind d hl
      have hpow := pow_le_pow_left₀ (F.tailConstant_positive kind (.left l) d).le
        hconstant (j + 1)
      have hfac : 0 ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
      have hKone := partialComparisonBlockTailConstant_ge_one F (.left m) kind d
      have hpowfac : F.tailConstant kind (.left l) d ^ (j + 1) * (j.factorial : ℝ) ≤
          partialComparisonBlockTailConstant F (.left m) kind d ^ (j + 1) *
            (j.factorial : ℝ) := mul_le_mul_of_nonneg_right hpow hfac
      have htermScale :
          (F.formalMajorant kind (.left l) d j ν * F.fastRadius ^ additiveFastDegree ν) *
              F.fastRadius ^ additiveFastDegree l ≤
            (partialComparisonBlockTailConstant F (.left m) kind d ^ (j + 1) *
              (j.factorial : ℝ)) * max 1 (F.fastRadius ^ partialComparisonFixedDegree (.left m)) := by
        calc
          _ ≤ (F.tailConstant kind (.left l) d ^ (j + 1) * (j.factorial : ℝ)) *
              F.fastRadius ^ additiveFastDegree l :=
            mul_le_mul_of_nonneg_right hmajorantTerm (pow_nonneg F.fastRadius_positive.le _)
          _ ≤ (partialComparisonBlockTailConstant F (.left m) kind d ^ (j + 1) *
                (j.factorial : ℝ)) * max 1 (F.fastRadius ^ partialComparisonFixedDegree (.left m)) :=
            mul_le_mul hpowfac hscale (pow_nonneg F.fastRadius_positive.le _)
              (mul_nonneg (pow_nonneg (le_trans (by norm_num) hKone) _) hfac)
      rw [partialComparisonFormalMajorant, if_pos hμ, partialComparison_degree_parts]
      simpa [l, ν, partialComparisonFixedDegree, partialComparisonFixedPartDegree,
        pow_add, mul_assoc, mul_left_comm, mul_comm] using htermScale
  | right n =>
      change residualRightPart μ ≤ n at hμ
      let l := residualLeftPart μ
      let ν := residualRightPart μ
      have hn : ν ≤ n := hμ
      have hmajorantTerm :
          F.formalMajorant kind (.right ν) d j l * F.fastRadius ^ additiveFastDegree l ≤
            F.tailConstant kind (.right ν) d ^ (j + 1) * (j.factorial : ℝ) := by
        have hs := F.formal_summable kind (.right ν) d j
        have hnonneg : ∀ x, 0 ≤ F.formalMajorant kind (.right ν) d j x *
            F.fastRadius ^ additiveFastDegree x := by
          intro x
          exact mul_nonneg (F.formalMajorant_nonnegative kind (.right ν) d j x)
            (pow_nonneg F.fastRadius_positive.le _)
        have hterm : F.formalMajorant kind (.right ν) d j l *
            F.fastRadius ^ additiveFastDegree l ≤
            ∑' x, F.formalMajorant kind (.right ν) d j x * F.fastRadius ^ additiveFastDegree x := by
          exact hs.le_tsum l (fun x _ => hnonneg x)
        exact hterm.trans (F.formal_tail_gevrey kind (.right ν) d j)
      have hscale := partialComparison_fastPower_le_scale F (.right n) μ (by
        show residualRightPart μ ≤ n
        exact hμ)
      have hconstant := partialComparisonBlockTailConstant_le_right F n ν kind d hn
      have hpow := pow_le_pow_left₀ (F.tailConstant_positive kind (.right ν) d).le
        hconstant (j + 1)
      have hfac : 0 ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
      have hKone := partialComparisonBlockTailConstant_ge_one F (.right n) kind d
      have hpowfac : F.tailConstant kind (.right ν) d ^ (j + 1) * (j.factorial : ℝ) ≤
          partialComparisonBlockTailConstant F (.right n) kind d ^ (j + 1) *
            (j.factorial : ℝ) := mul_le_mul_of_nonneg_right hpow hfac
      have htermScale :
          (F.formalMajorant kind (.right ν) d j l * F.fastRadius ^ additiveFastDegree l) *
              F.fastRadius ^ additiveFastDegree ν ≤
            (partialComparisonBlockTailConstant F (.right n) kind d ^ (j + 1) *
              (j.factorial : ℝ)) * max 1 (F.fastRadius ^ partialComparisonFixedDegree (.right n)) := by
        calc
          _ ≤ (F.tailConstant kind (.right ν) d ^ (j + 1) * (j.factorial : ℝ)) *
              F.fastRadius ^ additiveFastDegree ν :=
            mul_le_mul_of_nonneg_right hmajorantTerm (pow_nonneg F.fastRadius_positive.le _)
          _ ≤ (partialComparisonBlockTailConstant F (.right n) kind d ^ (j + 1) *
                (j.factorial : ℝ)) * max 1 (F.fastRadius ^ partialComparisonFixedDegree (.right n)) :=
            mul_le_mul hpowfac hscale (pow_nonneg F.fastRadius_positive.le _)
              (mul_nonneg (pow_nonneg (le_trans (by norm_num) hKone) _) hfac)
      rw [partialComparisonFormalMajorant, if_pos hμ, partialComparison_degree_parts]
      simpa [l, ν, partialComparisonFixedDegree, partialComparisonFixedPartDegree,
        pow_add, mul_assoc, mul_left_comm, mul_comm] using htermScale

private def partialComparisonOrderWeight (W : ℝ) (j : ℕ) : ℝ :=
  (2 / (W * (j + 1 : ℝ))) ^ j

private lemma partialComparison_weightedGevrey_summable {K W : ℝ}
    (hK : 0 < K) (hW : 4 * K ≤ W) :
    Summable (fun j : ℕ => partialComparisonOrderWeight W j *
      K ^ (j + 1) * (j.factorial : ℝ)) := by
  have hWpos : 0 < W := by linarith
  have hratio0 : 0 ≤ 2 * K / W := by positivity
  have hratio1 : 2 * K / W ≤ 1 / 2 := by
    apply (div_le_iff₀ hWpos).2
    nlinarith
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) := by
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hfac (j : ℕ) : (j.factorial : ℝ) ≤ (j + 1 : ℝ) ^ j := by
    have hnat : j.factorial ≤ (j + 1) ^ j := by
      exact (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left (Nat.le_succ j) j)
    exact_mod_cast hnat
  have hweight_nonneg (j : ℕ) : 0 ≤ partialComparisonOrderWeight W j := by
    unfold partialComparisonOrderWeight
    exact pow_nonneg (div_nonneg (by norm_num) (mul_nonneg hWpos.le (by positivity))) _
  have hterm_nonneg (j : ℕ) :
      0 ≤ partialComparisonOrderWeight W j * K ^ (j + 1) * (j.factorial : ℝ) :=
    mul_nonneg (mul_nonneg (hweight_nonneg j) (pow_nonneg hK.le _)) (Nat.cast_nonneg _)
  have hterm (j : ℕ) :
      partialComparisonOrderWeight W j * K ^ (j + 1) * (j.factorial : ℝ) ≤
        K * (1 / 2 : ℝ) ^ j := by
    have hweight : partialComparisonOrderWeight W j * (j + 1 : ℝ) ^ j = (2 / W) ^ j := by
      dsimp [partialComparisonOrderWeight]
      calc
        (2 / (W * (j + 1 : ℝ))) ^ j * (j + 1 : ℝ) ^ j =
            ((2 / (W * (j + 1 : ℝ))) * (j + 1 : ℝ)) ^ j := (mul_pow _ _ _).symm
        _ = (2 / W) ^ j := by
          congr 1
          field_simp [ne_of_gt hWpos]
    have hcombine : partialComparisonOrderWeight W j * K ^ (j + 1) *
        (j + 1 : ℝ) ^ j = K * (2 * K / W) ^ j := by
      rw [pow_succ]
      calc
        partialComparisonOrderWeight W j * (K ^ j * K) * (j + 1 : ℝ) ^ j =
            K * (K ^ j * (partialComparisonOrderWeight W j * (j + 1 : ℝ) ^ j)) := by ring
        _ = K * (K ^ j * (2 / W) ^ j) := by rw [hweight]
        _ = K * (2 * K / W) ^ j := by
          congr 2
          calc
            K ^ j * (2 / W) ^ j = (K * (2 / W)) ^ j := (mul_pow _ _ _).symm
            _ = (2 * K / W) ^ j := by congr 1 <;> field_simp [ne_of_gt hWpos] <;> ring
    calc
      partialComparisonOrderWeight W j * K ^ (j + 1) * (j.factorial : ℝ) ≤
          partialComparisonOrderWeight W j * K ^ (j + 1) * (j + 1 : ℝ) ^ j := by
            apply mul_le_mul_of_nonneg_left (hfac j)
            exact mul_nonneg (hweight_nonneg j) (pow_nonneg hK.le _)
      _ = K * (2 * K / W) ^ j := hcombine
      _ ≤ K * (1 / 2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio0 hratio1 j) hK.le
  apply Summable.of_nonneg_of_le
    hterm_nonneg hterm (hgeom.mul_left K)

private lemma partialComparisonRequestTailConstants_le_common {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) :
    F.tailConstant true r 0 ≤ partialComparisonCommonTailConstant F r ∧
    F.tailConstant false r 0 ≤ partialComparisonCommonTailConstant F r ∧
    F.tailConstant true r 1 ≤ partialComparisonCommonTailConstant F r := by
  cases r with
  | left m =>
      have hcommon := partialComparisonBlockTailConstant_le_common F (.left m)
      exact ⟨(partialComparisonBlockTailConstant_le_left F m m true 0 le_rfl).trans hcommon.1,
        (partialComparisonBlockTailConstant_le_left F m m false 0 le_rfl).trans hcommon.2.1,
        (partialComparisonBlockTailConstant_le_left F m m true 1 le_rfl).trans hcommon.2.2⟩
  | right n =>
      have hcommon := partialComparisonBlockTailConstant_le_common F (.right n)
      exact ⟨(partialComparisonBlockTailConstant_le_right F n n true 0 le_rfl).trans hcommon.1,
        (partialComparisonBlockTailConstant_le_right F n n false 0 le_rfl).trans hcommon.2.1,
        (partialComparisonBlockTailConstant_le_right F n n true 1 le_rfl).trans hcommon.2.2⟩

private def partialComparisonFormalModeMajorant {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (j : ℕ)
    (ν : Fin r.dimension → ℕ) : ℝ :=
  (F.formalMajorant true r 0 j ν + F.formalMajorant false r 0 j ν) +
    F.formalMajorant true r 1 j ν

private lemma partialComparisonFormalModeMajorant_nonneg {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (j : ℕ)
    (ν : Fin r.dimension → ℕ) :
    0 ≤ partialComparisonFormalModeMajorant F r j ν := by
  unfold partialComparisonFormalModeMajorant
  exact add_nonneg
    (add_nonneg (F.formalMajorant_nonnegative true r 0 j ν)
      (F.formalMajorant_nonnegative false r 0 j ν))
    (F.formalMajorant_nonnegative true r 1 j ν)

private noncomputable def partialComparisonWeightedFormalMajorant {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (W : ℝ)
    (ν : Fin r.dimension → ℕ) : ℝ :=
  ∑' j : ℕ, partialComparisonOrderWeight W j * partialComparisonFormalModeMajorant F r j ν

private lemma partialComparisonWeightedFormalMajorant_summable {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (W : ℝ)
    (hW : 4 * partialComparisonCommonTailConstant F r ≤ W) :
    Summable (fun ν : Fin r.dimension → ℕ =>
      partialComparisonWeightedFormalMajorant F r W ν *
        F.fastRadius ^ additiveFastDegree ν) := by
  classical
  let K : ℝ := partialComparisonCommonTailConstant F r
  have hK : 0 < K := by
    dsimp [K, partialComparisonCommonTailConstant]
    have h0 := partialComparisonBlockTailConstant_ge_one F r true 0
    have h1 := partialComparisonBlockTailConstant_ge_one F r false 0
    have h2 := partialComparisonBlockTailConstant_ge_one F r true 1
    linarith
  have hW' : 4 * K ≤ W := by simpa [K] using hW
  have hWpos : 0 < W := by linarith
  let q : ℕ × (Fin r.dimension → ℕ) → ℝ := fun p =>
    partialComparisonOrderWeight W p.1 * partialComparisonFormalModeMajorant F r p.1 p.2 *
      F.fastRadius ^ additiveFastDegree p.2
  have hq_nonneg (p : ℕ × (Fin r.dimension → ℕ)) : 0 ≤ q p := by
    dsimp [q]
    exact mul_nonneg (mul_nonneg (by
      unfold partialComparisonOrderWeight
      exact pow_nonneg (div_nonneg (by norm_num) (mul_nonneg hWpos.le (by positivity))) _)
      (partialComparisonFormalModeMajorant_nonneg F r p.1 p.2))
      (pow_nonneg F.fastRadius_positive.le _)
  have hrow (j : ℕ) : Summable (fun ν : Fin r.dimension → ℕ => q (j, ν)) := by
    have h0 := F.formal_summable true r 0 j
    have h1 := F.formal_summable false r 0 j
    have h2 := F.formal_summable true r 1 j
    have hmode : Summable (fun ν : Fin r.dimension → ℕ =>
        partialComparisonFormalModeMajorant F r j ν * F.fastRadius ^ additiveFastDegree ν) := by
      have hsum := (h0.add h1).add h2
      have heq : (fun ν : Fin r.dimension → ℕ =>
          partialComparisonFormalModeMajorant F r j ν * F.fastRadius ^ additiveFastDegree ν) =
        fun ν => (F.formalMajorant true r 0 j ν * F.fastRadius ^ additiveFastDegree ν +
          F.formalMajorant false r 0 j ν * F.fastRadius ^ additiveFastDegree ν) +
          F.formalMajorant true r 1 j ν * F.fastRadius ^ additiveFastDegree ν := by
        funext ν
        simp [partialComparisonFormalModeMajorant, add_mul, add_assoc]
      exact hsum.congr (fun ν => congrFun heq.symm ν)
    have heq : (fun ν : Fin r.dimension → ℕ => q (j, ν)) = fun ν =>
        partialComparisonOrderWeight W j *
          (partialComparisonFormalModeMajorant F r j ν * F.fastRadius ^ additiveFastDegree ν) := by
      funext ν
      simp [q, mul_assoc]
    rw [heq]
    exact hmode.mul_left (partialComparisonOrderWeight W j)
  have htailConstants := partialComparisonRequestTailConstants_le_common F r
  have htail0 : ∀ j, (∑' ν : Fin r.dimension → ℕ,
      F.formalMajorant true r 0 j ν * F.fastRadius ^ additiveFastDegree ν) ≤
        K ^ (j + 1) * (j.factorial : ℝ) := by
    intro j
    calc
      _ ≤ F.tailConstant true r 0 ^ (j + 1) * (j.factorial : ℝ) :=
        F.formal_tail_gevrey true r 0 j
      _ ≤ K ^ (j + 1) * (j.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (F.tailConstant_positive true r 0).le htailConstants.1 (j + 1))
          (Nat.cast_nonneg _)
  have htail1 : ∀ j, (∑' ν : Fin r.dimension → ℕ,
      F.formalMajorant false r 0 j ν * F.fastRadius ^ additiveFastDegree ν) ≤
        K ^ (j + 1) * (j.factorial : ℝ) := by
    intro j
    calc
      _ ≤ F.tailConstant false r 0 ^ (j + 1) * (j.factorial : ℝ) :=
        F.formal_tail_gevrey false r 0 j
      _ ≤ K ^ (j + 1) * (j.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (F.tailConstant_positive false r 0).le htailConstants.2.1 (j + 1))
          (Nat.cast_nonneg _)
  have htail2 : ∀ j, (∑' ν : Fin r.dimension → ℕ,
      F.formalMajorant true r 1 j ν * F.fastRadius ^ additiveFastDegree ν) ≤
        K ^ (j + 1) * (j.factorial : ℝ) := by
    intro j
    calc
      _ ≤ F.tailConstant true r 1 ^ (j + 1) * (j.factorial : ℝ) :=
        F.formal_tail_gevrey true r 1 j
      _ ≤ K ^ (j + 1) * (j.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (F.tailConstant_positive true r 1).le htailConstants.2.2 (j + 1))
          (Nat.cast_nonneg _)
  have hsumMode (j : ℕ) :
      (∑' ν : Fin r.dimension → ℕ,
        partialComparisonFormalModeMajorant F r j ν * F.fastRadius ^ additiveFastDegree ν) ≤
        3 * (K ^ (j + 1) * (j.factorial : ℝ)) := by
    have h0 := F.formal_summable true r 0 j
    have h1 := F.formal_summable false r 0 j
    have h2 := F.formal_summable true r 1 j
    have heq : (fun ν : Fin r.dimension → ℕ =>
        partialComparisonFormalModeMajorant F r j ν * F.fastRadius ^ additiveFastDegree ν) =
      fun ν => (F.formalMajorant true r 0 j ν * F.fastRadius ^ additiveFastDegree ν +
        F.formalMajorant false r 0 j ν * F.fastRadius ^ additiveFastDegree ν) +
        F.formalMajorant true r 1 j ν * F.fastRadius ^ additiveFastDegree ν := by
      funext ν
      simp [partialComparisonFormalModeMajorant, add_mul, add_assoc]
    have hhas0 := h0.hasSum
    have hhas1 := h1.hasSum
    have hhas2 := h2.hasSum
    rw [heq]
    rw [(HasSum.add (HasSum.add hhas0 hhas1) hhas2).tsum_eq]
    linarith [htail0 j, htail1 j, htail2 j]
  have hweight_nonneg (j : ℕ) : 0 ≤ partialComparisonOrderWeight W j := by
    unfold partialComparisonOrderWeight
    exact pow_nonneg (div_nonneg (by norm_num) (mul_nonneg hWpos.le (by positivity))) _
  have hrowBound (j : ℕ) : (∑' ν : Fin r.dimension → ℕ, q (j, ν)) ≤
      3 * (partialComparisonOrderWeight W j * (K ^ (j + 1) * (j.factorial : ℝ))) := by
    have hsum : (∑' ν : Fin r.dimension → ℕ, q (j, ν)) =
        partialComparisonOrderWeight W j *
          (∑' ν : Fin r.dimension → ℕ,
            partialComparisonFormalModeMajorant F r j ν * F.fastRadius ^ additiveFastDegree ν) := by
      have heq : (fun ν : Fin r.dimension → ℕ => q (j, ν)) = fun ν =>
          partialComparisonOrderWeight W j *
            (partialComparisonFormalModeMajorant F r j ν * F.fastRadius ^ additiveFastDegree ν) := by
        funext ν
        simp [q, mul_assoc]
      rw [heq, tsum_mul_left]
    rw [hsum]
    calc
      partialComparisonOrderWeight W j *
          (∑' ν : Fin r.dimension → ℕ,
            partialComparisonFormalModeMajorant F r j ν * F.fastRadius ^ additiveFastDegree ν) ≤
        partialComparisonOrderWeight W j * (3 * (K ^ (j + 1) * (j.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (hsumMode j) (hweight_nonneg j)
      _ = 3 * (partialComparisonOrderWeight W j * (K ^ (j + 1) * (j.factorial : ℝ))) := by ring
  have houter : Summable (fun j : ℕ => ∑' ν : Fin r.dimension → ℕ, q (j, ν)) := by
    apply Summable.of_nonneg_of_le
      (fun j => tsum_nonneg (fun ν => hq_nonneg (j, ν))) hrowBound
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (partialComparison_weightedGevrey_summable hK hW').mul_left 3
  have hprod : Summable q :=
    (summable_prod_of_nonneg hq_nonneg).2 ⟨hrow, houter⟩
  let qSwap : (Fin r.dimension → ℕ) × ℕ → ℝ := fun p => q (p.2, p.1)
  have hqSwap_nonneg (p : (Fin r.dimension → ℕ) × ℕ) : 0 ≤ qSwap p :=
    hq_nonneg (p.2, p.1)
  have hqSwap : Summable qSwap :=
    (Equiv.prodComm (Fin r.dimension → ℕ) ℕ).summable_iff (f := q) |>.mpr hprod
  have hdecomp := (summable_prod_of_nonneg hqSwap_nonneg).mp hqSwap
  have hsumEq (ν : Fin r.dimension → ℕ) :
      (∑' j : ℕ, qSwap (ν, j)) =
        partialComparisonWeightedFormalMajorant F r W ν *
          F.fastRadius ^ additiveFastDegree ν := by
    let c : ℝ := F.fastRadius ^ additiveFastDegree ν
    have hc : 0 < c := by dsimp [c]; exact pow_pos F.fastRadius_positive _
    have hcoef : Summable (fun j : ℕ =>
        partialComparisonOrderWeight W j * partialComparisonFormalModeMajorant F r j ν) := by
      have hscaled := (hdecomp.1 ν).mul_left c⁻¹
      have heq : (fun j : ℕ => c⁻¹ * qSwap (ν, j)) =
          fun j => partialComparisonOrderWeight W j * partialComparisonFormalModeMajorant F r j ν := by
        funext j
        calc
          c⁻¹ * qSwap (ν, j) =
              c⁻¹ * (partialComparisonOrderWeight W j *
                partialComparisonFormalModeMajorant F r j ν * c) := by
                  simp [qSwap, q, c, mul_assoc]
          _ = partialComparisonOrderWeight W j * partialComparisonFormalModeMajorant F r j ν := by
                field_simp [ne_of_gt hc] <;> ring
      exact hscaled.congr (fun j => congrFun heq j)
    calc
      (∑' j : ℕ, qSwap (ν, j)) =
          ∑' j : ℕ, (partialComparisonOrderWeight W j *
            partialComparisonFormalModeMajorant F r j ν) * c := by
        apply tsum_congr
        intro j
        simp [qSwap, q, c, mul_assoc]
      _ = (∑' j : ℕ, partialComparisonOrderWeight W j *
          partialComparisonFormalModeMajorant F r j ν) * c := hcoef.tsum_mul_right c
      _ = partialComparisonWeightedFormalMajorant F r W ν *
          F.fastRadius ^ additiveFastDegree ν := by rfl
  have hsumOuter : Summable (fun ν : Fin r.dimension → ℕ =>
      partialComparisonWeightedFormalMajorant F r W ν *
        F.fastRadius ^ additiveFastDegree ν) := by
    apply hdecomp.2.congr
    intro ν
    exact hsumEq ν
  exact hsumOuter

private lemma partialComparison_weightedEntryMajorant_bound {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (W : ℝ)
    (kind : Bool) (d : ℕ) (μ : AdditiveFastIndex S)
    (hμ : μ ∈ residualRequestBlock r)
    (hC : partialComparisonBlockTailConstant F r kind d ≤
      partialComparisonCommonTailConstant F r) (hW :
      4 * partialComparisonCommonTailConstant F r ≤ W) :
    Summable (fun j : ℕ => partialComparisonOrderWeight W j *
        partialComparisonFormalMajorant F r kind d j μ) ∧
      (∑' j : ℕ, partialComparisonOrderWeight W j *
        partialComparisonFormalMajorant F r kind d j μ) ≤
        (max 1 (F.fastRadius ^ partialComparisonFixedDegree r) /
          F.fastRadius ^ additiveFastDegree μ) *
          (∑' j : ℕ, partialComparisonOrderWeight W j *
            partialComparisonCommonTailConstant F r ^ (j + 1) * (j.factorial : ℝ)) := by
  classical
  let K : ℝ := partialComparisonCommonTailConstant F r
  let scale : ℝ := max 1 (F.fastRadius ^ partialComparisonFixedDegree r)
  let degree : ℕ := additiveFastDegree μ
  let radiusPow : ℝ := F.fastRadius ^ degree
  let β : ℕ → ℝ := fun j => partialComparisonFormalMajorant F r kind d j μ
  have hK : 0 < K := by
    dsimp [K, partialComparisonCommonTailConstant]
    have h0 := partialComparisonBlockTailConstant_ge_one F r true 0
    have h1 := partialComparisonBlockTailConstant_ge_one F r false 0
    have h2 := partialComparisonBlockTailConstant_ge_one F r true 1
    linarith
  have hW' : 4 * K ≤ W := by simpa [K] using hW
  have hGeom := partialComparison_weightedGevrey_summable hK hW'
  have hradius : 0 < radiusPow := by
    dsimp [radiusPow, degree]
    exact pow_pos F.fastRadius_positive _
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hβ_nonneg (j : ℕ) : 0 ≤ β j := by
    dsimp [β]
    exact partialComparisonFormalMajorant_nonneg F r kind d j μ
  have hβmul (j : ℕ) : β j * radiusPow ≤
      K ^ (j + 1) * (j.factorial : ℝ) * scale := by
    have hraw := partialComparisonFormalMajorant_mul_radius_le F r kind d j μ hμ
    have hpow : partialComparisonBlockTailConstant F r kind d ^ (j + 1) ≤ K ^ (j + 1) := by
      dsimp [K]
      have hbase : 0 ≤ partialComparisonBlockTailConstant F r kind d :=
        le_trans (by norm_num) (partialComparisonBlockTailConstant_ge_one F r kind d)
      exact pow_le_pow_left₀ hbase hC _
    have hpowfac : partialComparisonBlockTailConstant F r kind d ^ (j + 1) *
        (j.factorial : ℝ) ≤ K ^ (j + 1) * (j.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
    dsimp [β, radiusPow, degree, scale, K]
    calc
      _ ≤ partialComparisonBlockTailConstant F r kind d ^ (j + 1) *
          (j.factorial : ℝ) * max 1 (F.fastRadius ^ partialComparisonFixedDegree r) := hraw
      _ ≤ (K ^ (j + 1) * (j.factorial : ℝ)) *
          max 1 (F.fastRadius ^ partialComparisonFixedDegree r) :=
        mul_le_mul_of_nonneg_right hpowfac hscale
  have hweight_nonneg (j : ℕ) : 0 ≤ partialComparisonOrderWeight W j := by
    unfold partialComparisonOrderWeight
    have hWpos : 0 < W := by linarith [hK, hW']
    exact pow_nonneg (div_nonneg (by norm_num) (mul_nonneg hWpos.le (by positivity))) _
  have hpoint (j : ℕ) :
      partialComparisonOrderWeight W j * β j ≤
        (scale / radiusPow) *
          (partialComparisonOrderWeight W j * (K ^ (j + 1) * (j.factorial : ℝ))) := by
    have hdiv : β j ≤ (K ^ (j + 1) * (j.factorial : ℝ) * scale) / radiusPow :=
      (le_div_iff₀ hradius).2 (by simpa [mul_assoc] using hβmul j)
    calc
      partialComparisonOrderWeight W j * β j ≤
          partialComparisonOrderWeight W j *
            ((K ^ (j + 1) * (j.factorial : ℝ) * scale) / radiusPow) :=
        mul_le_mul_of_nonneg_left hdiv (hweight_nonneg j)
      _ = (scale / radiusPow) *
          (partialComparisonOrderWeight W j * (K ^ (j + 1) * (j.factorial : ℝ))) := by ring
  have hmajor : Summable (fun j : ℕ => (scale / radiusPow) *
      (partialComparisonOrderWeight W j * (K ^ (j + 1) * (j.factorial : ℝ)))) := by
    have hleft := hGeom.mul_left (scale / radiusPow)
    exact hleft.congr (fun j => by ring)
  have hβsummable := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (hweight_nonneg j) (hβ_nonneg j)) hpoint hmajor
  refine ⟨hβsummable, ?_⟩
  calc
    ∑' j, partialComparisonOrderWeight W j * β j ≤
        ∑' j, (scale / radiusPow) *
          (partialComparisonOrderWeight W j * (K ^ (j + 1) * (j.factorial : ℝ))) :=
      hβsummable.tsum_le_tsum hpoint hmajor
    _ = (scale / radiusPow) *
        ∑' j, partialComparisonOrderWeight W j * (K ^ (j + 1) * (j.factorial : ℝ)) :=
      tsum_mul_left
    _ = _ := by simp [K, scale, radiusPow, degree, mul_assoc]

private theorem partialComparison_summable_geometric_index {n : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun μ : Fin n → ℕ => t ^ (∑ i, μ i)) := by
  classical
  induction n with
  | zero =>
      exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ n ih =>
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
      let f : (Fin (n + 1) → ℕ) → ℝ := fun μ => t ^ (∑ i, μ i)
      let g : ℕ × (Fin n → ℕ) → ℝ := fun p => t ^ (p.1 + ∑ i, p.2 i)
      have heq : f ∘ e = g := by
        funext p
        simp [f, g, e, Fin.sum_univ_succ]
      have hpair : Summable g := by
        apply (summable_prod_of_nonneg (fun p : ℕ × (Fin n → ℕ) =>
          pow_nonneg ht0 (p.1 + ∑ i, p.2 i))).2
        constructor
        · intro k
          have hk : (fun μ : Fin n → ℕ => t ^ (k + ∑ i, μ i)) =
              fun μ => t ^ k * t ^ (∑ i, μ i) := by
            funext μ
            rw [pow_add]
          rw [hk]
          exact ih.mul_left _
        · have hgeom : Summable (fun k : ℕ => t ^ k) :=
            summable_geometric_of_lt_one ht0 ht1
          have hout : Summable (fun k : ℕ =>
              ∑' μ : Fin n → ℕ, t ^ (k + ∑ i, μ i)) := by
            have hts : ∀ k, (∑' μ : Fin n → ℕ, t ^ (k + ∑ i, μ i)) =
                t ^ k * ∑' μ : Fin n → ℕ, t ^ (∑ i, μ i) := by
              intro k
              have hk : (fun μ : Fin n → ℕ => t ^ (k + ∑ i, μ i)) =
                  fun μ => t ^ k * t ^ (∑ i, μ i) := by
                funext μ
                rw [pow_add]
              rw [hk, tsum_mul_left]
            convert hgeom.mul_right (∑' μ : Fin n → ℕ, t ^ (∑ i, μ i)) using 1
            ext k
            exact hts k
          simpa [g] using hout
      have hcomp : Summable (f ∘ e) := by rw [heq]; exact hpair
      exact (e.summable_iff (f := f)).1 hcomp

private noncomputable def partialComparisonFastEnvelope {S : AdditiveBSpec}
    (C f : ℝ) (μ : AdditiveFastIndex S) : ℝ :=
  if μ = 0 then 0 else C / f ^ additiveFastDegree μ

private lemma partialComparisonFastEnvelope_summable {S : AdditiveBSpec}
    {C f : ℝ} (hC : 0 ≤ C) (hf : 0 < f) :
    Summable (fun μ : AdditiveFastIndex S =>
      partialComparisonFastEnvelope C f μ * (f / 2) ^ additiveFastDegree μ) := by
  classical
  have hgeom := partialComparison_summable_geometric_index
    (n := S.left.count + S.right.count) (t := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  apply Summable.of_nonneg_of_le
    (fun μ => mul_nonneg (by
      unfold partialComparisonFastEnvelope
      split_ifs
      · exact le_rfl
      · exact div_nonneg hC (pow_nonneg hf.le _)) (pow_nonneg (by positivity) _))
    (fun μ => by
      by_cases hzero : μ = 0
      · simp [partialComparisonFastEnvelope, hzero]
        exact hC
      · have hpow : (f / 2) ^ additiveFastDegree μ =
            f ^ additiveFastDegree μ * (1 / 2 : ℝ) ^ additiveFastDegree μ := by
          rw [div_pow]
          have htwo : (2 : ℝ) ^ additiveFastDegree μ ≠ 0 := pow_ne_zero _ (by norm_num)
          rw [show (1 / 2 : ℝ) ^ additiveFastDegree μ =
            1 / (2 : ℝ) ^ additiveFastDegree μ by rw [div_pow]; norm_num]
          field_simp [htwo]
        rw [partialComparisonFastEnvelope, if_neg hzero, hpow]
        have hfpow : f ^ additiveFastDegree μ ≠ 0 := pow_ne_zero _ (ne_of_gt hf)
        field_simp [hfpow]
        simp [additiveFastDegree])
    (hgeom.mul_left C)

private noncomputable def partialComparisonEnvelopeConstant {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (W : ℝ) : ℝ :=
  max 1 (F.fastRadius ^ partialComparisonFixedDegree r) *
    ∑' j : ℕ, partialComparisonOrderWeight W j *
      partialComparisonCommonTailConstant F r ^ (j + 1) * (j.factorial : ℝ)

private noncomputable def partialComparisonTruncationEnvelope {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (W : ℝ)
    (μ : AdditiveFastIndex S) : ℝ :=
  partialComparisonFastEnvelope (partialComparisonEnvelopeConstant F r W) F.fastRadius μ

private lemma partialComparisonEnvelopeConstant_nonneg {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (W : ℝ)
    (hW : 4 * partialComparisonCommonTailConstant F r ≤ W) :
    0 ≤ partialComparisonEnvelopeConstant F r W := by
  apply mul_nonneg (by positivity)
  have hK0 : 0 ≤ partialComparisonCommonTailConstant F r :=
    le_trans (by norm_num : (0 : ℝ) ≤ 1)
      ((partialComparisonBlockTailConstant_ge_one F r true 0).trans
        (partialComparisonBlockTailConstant_le_common F r).1)
  apply tsum_nonneg
  intro j
  have hK : 0 < partialComparisonCommonTailConstant F r := by
    dsimp [partialComparisonCommonTailConstant]
    have h0 := partialComparisonBlockTailConstant_ge_one F r true 0
    have h1 := partialComparisonBlockTailConstant_ge_one F r false 0
    have h2 := partialComparisonBlockTailConstant_ge_one F r true 1
    linarith
  have hWpos : 0 < W := by linarith [hK, hW]
  have hjpos : 0 < (j + 1 : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hweight0 : 0 ≤ partialComparisonOrderWeight W j := by
    unfold partialComparisonOrderWeight
    exact pow_nonneg (div_nonneg (by norm_num) (mul_nonneg hWpos.le hjpos.le)) _
  apply mul_nonneg
  · exact mul_nonneg hweight0 (pow_nonneg hK0 _)
  · exact Nat.cast_nonneg _

private lemma partialComparisonTruncationEnvelope_summable {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (W : ℝ)
    (hW : 4 * partialComparisonCommonTailConstant F r ≤ W) :
    Summable (fun μ : AdditiveFastIndex S =>
      partialComparisonTruncationEnvelope F r W μ * (F.fastRadius / 2) ^ additiveFastDegree μ) := by
  exact partialComparisonFastEnvelope_summable
    (partialComparisonEnvelopeConstant_nonneg F r W hW) F.fastRadius_positive

private lemma partialComparison_geom_sum_le_two {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / 2) (N : ℕ) :
    ∑ j ∈ Finset.range N, t ^ j ≤ 2 := by
  have hlt : t < 1 := lt_of_le_of_lt ht1 (by norm_num)
  have hsum := (summable_geometric_of_lt_one ht0 hlt).sum_le_tsum (Finset.range N)
    (fun j _ => pow_nonneg ht0 j)
  rw [tsum_geometric_of_lt_one ht0 hlt] at hsum
  have hinv : (1 - t)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
    (inv_le_inv₀ (by linarith) (by norm_num)).2 (by linarith)
  have htwo : (1 - t)⁻¹ ≤ 2 := by simpa using hinv
  exact hsum.trans htwo

private lemma partialComparison_norm_sub_le_twoP {w σ : ℂ} {P : ℝ}
    (hσ : σ ∈ residualSquare w P) : ‖σ - w‖ ≤ 2 * P := by
  change |(σ - w).re| ≤ P ∧ |(σ - w).im| ≤ P at hσ
  have hdecomp : σ - w = ((σ - w).re : ℂ) + ((σ - w).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  calc
    ‖σ - w‖ = ‖((σ - w).re : ℂ) + ((σ - w).im : ℂ) * Complex.I‖ := congrArg norm hdecomp
    _ ≤ ‖((σ - w).re : ℂ)‖ + ‖((σ - w).im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |(σ - w).re| + |(σ - w).im| := by
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
    _ ≤ P + P := add_le_add hσ.1 hσ.2
    _ = 2 * P := by ring

private lemma partialComparison_square_mem_ball {w σ : ℂ} {P radius : ℝ}
    (hσ : σ ∈ residualSquare w P) (hP : 2 * P < radius) :
    σ ∈ Metric.ball w radius := by
  apply Metric.mem_ball.mpr
  rw [dist_eq_norm]
  exact (partialComparison_norm_sub_le_twoP hσ).trans_lt hP

private lemma partialComparison_norm_square_lower {w σ : ℂ} {P : ℝ}
    (hσ : σ ∈ residualSquare w P) : ‖w‖ ≤ ‖σ‖ + 2 * P := by
  have hdecomp : w = σ + (w - σ) := by ring
  have hrev : w - σ = -(σ - w) := by ring
  calc
    ‖w‖ = ‖σ + (w - σ)‖ := congrArg norm hdecomp
    _ ≤ ‖σ‖ + ‖w - σ‖ := norm_add_le _ _
    _ = ‖σ‖ + ‖σ - w‖ := by rw [hrev, norm_neg]
    _ ≤ ‖σ‖ + 2 * P := add_le_add (le_refl _) (partialComparison_norm_sub_le_twoP hσ)

private lemma partialComparison_parameterDomain_of_polygon {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) {upper : Bool} {q R ρa ηa ro : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    (hρaT : ρa ≤ T.profileRadius) (hηaT : ηa ≤ T.parameterRadius)
    (hroT : ro ≤ T.stateRadius) {z σ u : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ T.geometry.innerRoom upper q R)
    (hσ : σ ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt q R upper)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρa ηa R)
    (hu : ‖u - (S.stateCenter : ℂ)‖ < ro) :
    ((z, σ, a), u) ∈ additiveBParameterDomain T.geometry S T.profileRadius
      T.parameterRadius T.stateRadius upper q R := by
  have ha_box :
      ‖fun i : Fin (S.slow.count + 1) =>
        a (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < ρa ∧
      ‖(fun i : Fin S.ordinaryDimension =>
        a (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < ηa := by
    simpa only [radialProfileBox, Set.mem_setOf_eq] using ha
  have haT : a ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R := by
    change
      ‖fun i : Fin (S.slow.count + 1) =>
        a (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < T.profileRadius ∧
      ‖(fun i : Fin S.ordinaryDimension =>
        a (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < T.parameterRadius
    exact ⟨lt_of_lt_of_le ha_box.1 hρaT, lt_of_lt_of_le ha_box.2 hηaT⟩
  have hσdom : σ ∈ T.geometry.domain upper q R := by
    unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
    exact Or.inl (Or.inl hσ)
  have huT : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := hu.trans_le hroT
  simpa only [additiveBParameterDomain, Set.mem_setOf_eq] using
    (show z ∈ T.geometry.innerRoom upper q R ∧ σ ∈ T.geometry.domain upper q R ∧
      a ∈ radialProfileBox S.slow (complexify S.parameterCenter) T.profileRadius
        T.parameterRadius R ∧ ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius from
          ⟨hz, hσdom, haT, huT⟩)

private lemma partialComparison_norm_truncatedSeries_le {J : ℕ} (h : ℂ)
    (c : ℕ → ℂ) (β wt : ℕ → ℝ) (M : ℝ)
    (hβ : ∀ j, 0 ≤ β j) (hwt : ∀ j, 0 ≤ wt j)
    (hcoeff : ∀ j ∈ Finset.range J, ‖c j‖ ≤ β j)
    (hpow : ∀ j ∈ Finset.range J, ‖h ^ j‖ ≤ wt j)
    (hsum : Summable (fun j => wt j * β j))
    (hbound : (∑' j, wt j * β j) ≤ M) :
    ‖∑ j ∈ Finset.range J, h ^ j * c j‖ ≤ M := by
  calc
    ‖∑ j ∈ Finset.range J, h ^ j * c j‖ ≤
        ∑ j ∈ Finset.range J, ‖h ^ j * c j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range J, wt j * β j := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        ‖h ^ j * c j‖ = ‖h ^ j‖ * ‖c j‖ := norm_mul _ _
        _ ≤ wt j * β j := mul_le_mul (hpow j hj) (hcoeff j hj)
            (norm_nonneg _) (hwt j)
    _ ≤ ∑' j, wt j * β j :=
      hsum.sum_le_tsum (Finset.range J) (fun j _ => mul_nonneg (hwt j) (hβ j))
    _ ≤ M := hbound

private lemma partialComparison_truncation_eval_eq_sum (c : ℕ → ℂ) (J : ℕ) (h : ℂ) :
    (residualTruncation c J).eval h = ∑ j ∈ Finset.range J, h ^ j * c j := by
  rw [residualTruncation, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  exact mul_comm _ _

private lemma partialComparison_truncatedFormalSeries_bound {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (W : ℝ)
    (kind : Bool) (d J : ℕ) (μ : AdditiveFastIndex S)
    (hμ : μ ∈ residualRequestBlock r)
    (hC : partialComparisonBlockTailConstant F r kind d ≤
      partialComparisonCommonTailConstant F r)
    (hW : 4 * partialComparisonCommonTailConstant F r ≤ W) (hJ : 1 ≤ J)
    {h : ℂ} (hh : ‖h‖ ≤ 2 / (W * (J : ℝ)))
    (c : ℕ → ℂ)
    (hcoeff : ∀ j ∈ Finset.range J,
      ‖c j‖ ≤ partialComparisonFormalMajorant F r kind d j μ) :
    ‖∑ j ∈ Finset.range J, h ^ j * c j‖ ≤
      (max 1 (F.fastRadius ^ partialComparisonFixedDegree r) /
        F.fastRadius ^ additiveFastDegree μ) *
        (∑' j : ℕ, partialComparisonOrderWeight W j *
          partialComparisonCommonTailConstant F r ^ (j + 1) * (j.factorial : ℝ)) := by
  have hweight := partialComparison_weightedEntryMajorant_bound F r W kind d μ hμ hC hW
  have hweight0 (j : ℕ) : 0 ≤ partialComparisonOrderWeight W j := by
    unfold partialComparisonOrderWeight
    have hK : 0 < partialComparisonCommonTailConstant F r := by
      dsimp [partialComparisonCommonTailConstant]
      have h0 := partialComparisonBlockTailConstant_ge_one F r true 0
      have h1 := partialComparisonBlockTailConstant_ge_one F r false 0
      have h2 := partialComparisonBlockTailConstant_ge_one F r true 1
      linarith
    have hWpos : 0 < W := by linarith [hK, hW]
    exact pow_nonneg (div_nonneg (by norm_num) (mul_nonneg hWpos.le (by positivity))) _
  have hpow (j : ℕ) (hj : j ∈ Finset.range J) :
      ‖h ^ j‖ ≤ partialComparisonOrderWeight W j := by
    have hjnat : j + 1 ≤ J := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hjreal : (j + 1 : ℝ) ≤ J := by exact_mod_cast hjnat
    have hWpos : 0 < W := by
      have hK : 0 < partialComparisonCommonTailConstant F r := by
        dsimp [partialComparisonCommonTailConstant]
        have h0 := partialComparisonBlockTailConstant_ge_one F r true 0
        have h1 := partialComparisonBlockTailConstant_ge_one F r false 0
        have h2 := partialComparisonBlockTailConstant_ge_one F r true 1
        linarith
      linarith [hW, hK]
    have hden : W * (j + 1 : ℝ) ≤ W * (J : ℝ) :=
      mul_le_mul_of_nonneg_left hjreal hWpos.le
    have hdenpos : 0 < W * (j + 1 : ℝ) := mul_pos hWpos (by positivity)
    have hinv : 1 / (W * (J : ℝ)) ≤ 1 / (W * (j + 1 : ℝ)) :=
      one_div_le_one_div_of_le hdenpos hden
    have hratio : 2 / (W * (J : ℝ)) ≤ 2 / (W * (j + 1 : ℝ)) := by
      simpa [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
    have hnormpow : ‖h ^ j‖ = ‖h‖ ^ j := norm_pow _ _
    rw [hnormpow]
    calc
      ‖h‖ ^ j ≤ (2 / (W * (j + 1 : ℝ))) ^ j :=
        pow_le_pow_left₀ (norm_nonneg h) (hh.trans hratio) _
      _ = partialComparisonOrderWeight W j := by rfl
  have hnonneg (j : ℕ) : 0 ≤ partialComparisonFormalMajorant F r kind d j μ :=
    partialComparisonFormalMajorant_nonneg F r kind d j μ
  exact partialComparison_norm_truncatedSeries_le (J := J) h c
    (fun j => partialComparisonFormalMajorant F r kind d j μ) (partialComparisonOrderWeight W)
    ((max 1 (F.fastRadius ^ partialComparisonFixedDegree r) /
      F.fastRadius ^ additiveFastDegree μ) *
      (∑' j : ℕ, partialComparisonOrderWeight W j *
        partialComparisonCommonTailConstant F r ^ (j + 1) * (j.factorial : ℝ)))
    hnonneg hweight0 (fun j hj => hcoeff j hj) hpow hweight.1 hweight.2

private lemma partialComparison_square_data {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (F : ResidualFormalSeries S)
    {upper : Bool} {q R : ℝ} (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    {ρa ηa ro : ℝ} (hρa : 0 < ρa) (hρaT : ρa ≤ T.profileRadius)
    (hρaF : ρa * min S.profileRadius (1 / 4) < 2 * F.profileRadius * T.profileRadius)
    (hηa : ηa ≤ T.parameterRadius) (hηaF : ηa ≤ F.ordinaryRadius)
    (hroT : ro ≤ T.stateRadius) (hroF : ro ≤ F.ordinaryRadius)
    {z w : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ T.geometry.innerRoom upper q R)
    (hball : Metric.ball w (min (T.geometry.padding / 2) (1 / 2) * ‖w‖) ⊆
      additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle T.geometry.tilt q R upper)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρa ηa R)
    (u : ℂ) (hu : ‖u - (S.stateCenter : ℂ)‖ < ro)
    {P : ℝ} (hP : 0 < P)
    (h2P : 2 * P < min (T.geometry.padding / 2) (1 / 2) * ‖w‖) :
    ∀ σ ∈ residualSquare w P,
      (((z, σ, a), u) ∈ additiveBParameterDomain T.geometry S T.profileRadius
        T.parameterRadius T.stateRadius upper q R ∧
       additiveBFormalArguments T.geometry S upper q R ((z, σ, a), u) ∈
        additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius)) := by
  intro σ hσ
  have hσball : σ ∈ Metric.ball w (min (T.geometry.padding / 2) (1 / 2) * ‖w‖) :=
    partialComparison_square_mem_ball hσ h2P
  have hσpoly := hball hσball
  have hdomain := partialComparison_parameterDomain_of_polygon T hq hR hρaT hηa
    hroT hz hσpoly ha hu
  have hbox2 := residual_formal_arguments_mem (T := T)
    (ϱ := 2 * F.profileRadius) (o := 2 * F.ordinaryRadius)
    hq hR hρa hρaT hηa hroT hρaF
    (le_trans hηaF (by linarith [F.ordinaryRadius_positive]))
    (le_trans hroF (by linarith [F.ordinaryRadius_positive])) hz (by
      unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
      exact Or.inl (Or.inl hσpoly)) ha hu
  rcases hbox2 with ⟨hp, ho⟩
  constructor
  · exact hdomain
  · exact ⟨hp.trans_le (by nlinarith [F.profileRadius_positive]),
      ho.trans_le (by nlinarith [F.ordinaryRadius_positive])⟩

private lemma partialComparisonOptimalOrder_spec {W : ℝ} {w : ℂ}
    (hW : 0 < W) (hlarge : W ≤ ‖w‖) :
    1 ≤ residualOptimalOrder W w ∧
      W * (residualOptimalOrder W w : ℝ) ≤ ‖w‖ ∧
      ‖w‖ / W < (residualOptimalOrder W w : ℝ) + 1 := by
  let x : ℝ := ‖w‖ / W
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : 1 ≤ x := by
    dsimp [x]
    exact (le_div_iff₀ hW).2 (by simpa using hlarge)
  have hfloorle : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
  have hfloorlt : x < (Nat.floor x : ℝ) + 1 := by
    have hn : Nat.floor x < Nat.floor x + 1 := Nat.lt_succ_self _
    simpa using (Nat.floor_lt' (Nat.succ_ne_zero _)).1 hn
  refine ⟨?_, ?_, ?_⟩
  · simpa [residualOptimalOrder, x] using (Nat.one_le_floor_iff x).2 hx1
  · have h := (le_div_iff₀ hW).1 hfloorle
    simpa [residualOptimalOrder, x, mul_comm] using h
  · simpa [residualOptimalOrder, x] using hfloorlt

private noncomputable def partialComparisonActualMajorantBlock {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (r : AdditiveBTailRequest S)
    (μ : AdditiveFastIndex S) : ℝ := by
  classical
  exact if μ ∈ residualRequestBlock r then
    T.majorant (residualLeftPart μ) (residualRightPart μ) else 0

private lemma partialComparisonActualMajorantBlock_nonneg {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (r : AdditiveBTailRequest S)
    (μ : AdditiveFastIndex S) : 0 ≤ partialComparisonActualMajorantBlock T r μ := by
  classical
  unfold partialComparisonActualMajorantBlock
  split_ifs
  · exact T.majorant_nonnegative _ _
  · exact le_rfl

private lemma partialComparisonActualMajorantBlock_summable {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (r : AdditiveBTailRequest S) :
    Summable (fun μ : AdditiveFastIndex S =>
      partialComparisonActualMajorantBlock T r μ * T.fastRadius ^ additiveFastDegree μ) := by
  classical
  cases r with
  | left m =>
      let g : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
        if p.1 ≤ m then
          T.majorant p.1 p.2 * T.fastRadius ^ (additiveFastDegree p.1 + additiveFastDegree p.2)
        else 0
      have hg_nonneg (p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)) : 0 ≤ g p := by
        simp only [g]
        split_ifs
        · exact mul_nonneg (T.majorant_nonnegative _ _) (pow_nonneg T.fastRadius_positive.le _)
        · exact le_rfl
      have hg : Summable g := by
        rw [summable_prod_of_nonneg hg_nonneg]
        constructor
        · intro l
          by_cases hl : l ≤ m
          · have hrow := (T.rows_summable l).mul_left (T.fastRadius ^ additiveFastDegree l)
            apply hrow.congr
            intro n
            simp only [g, if_pos hl]
            rw [pow_add]
            ring_nf
            rfl
          · have hzero : (fun n : Fin S.right.count → ℕ => g (l, n)) = 0 := by
              funext n
              simp [g, hl]
            rw [hzero]
            exact summable_zero
        · let bounded : Set (Fin S.left.count → ℕ) := {l | l ≤ m}
          have hbounded : bounded.Finite :=
            Set.Finite.pi' fun i => Set.finite_le_nat (m i)
          apply summable_of_ne_finset_zero (s := hbounded.toFinset)
          intro l hl
          have hnot : ¬ l ≤ m := by
            intro hle
            apply hl
            exact hbounded.mem_toFinset.mpr (Pi.le_def.mp hle)
          simp [g, hnot]
      let H : AdditiveFastIndex S → ℝ := fun μ =>
        partialComparisonActualMajorantBlock T (.left m) μ * T.fastRadius ^ additiveFastDegree μ
      have hpair : Summable (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
          H (Fin.append p.1 p.2)) := by
        have hEq : (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
            H (Fin.append p.1 p.2)) = g := by
          funext p
          have hleft := partialComparison_leftPart_append p.1 p.2
          have hright := partialComparison_rightPart_append p.1 p.2
          dsimp only [H, g, partialComparisonActualMajorantBlock, residualRequestBlock]
          simp only [Set.mem_setOf_eq, hleft, hright, partialComparison_degree_append]
          by_cases hp : p.1 ≤ m
          · simp only [if_pos hp]
          · simp only [if_neg hp, zero_mul]
        rw [hEq]
        exact hg
      exact ((Fin.appendEquiv S.left.count S.right.count).summable_iff (f := H)).mp hpair
  | right n =>
      let g : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) → ℝ := fun p =>
        if p.1 ≤ n then
          T.majorant p.2 p.1 * T.fastRadius ^ (additiveFastDegree p.2 + additiveFastDegree p.1)
        else 0
      have hg_nonneg (p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ)) : 0 ≤ g p := by
        simp only [g]
        split_ifs
        · exact mul_nonneg (T.majorant_nonnegative _ _) (pow_nonneg T.fastRadius_positive.le _)
        · exact le_rfl
      have hg : Summable g := by
        rw [summable_prod_of_nonneg hg_nonneg]
        constructor
        · intro n'
          by_cases hn : n' ≤ n
          · have hcol := (T.columns_summable n').mul_left (T.fastRadius ^ additiveFastDegree n')
            apply hcol.congr
            intro l
            simp only [g, if_pos hn]
            rw [pow_add]
            ring_nf
            rfl
          · have hzero : (fun l : Fin S.left.count → ℕ => g (n', l)) = 0 := by
              funext l
              simp [g, hn]
            rw [hzero]
            exact summable_zero
        · let bounded : Set (Fin S.right.count → ℕ) := {n' | n' ≤ n}
          have hbounded : bounded.Finite :=
            Set.Finite.pi' fun j => Set.finite_le_nat (n j)
          apply summable_of_ne_finset_zero (s := hbounded.toFinset)
          intro n' hn'
          have hnot : ¬ n' ≤ n := by
            intro hle
            apply hn'
            exact hbounded.mem_toFinset.mpr (Pi.le_def.mp hle)
          simp [g, hnot]
      let H : AdditiveFastIndex S → ℝ := fun μ =>
        partialComparisonActualMajorantBlock T (.right n) μ * T.fastRadius ^ additiveFastDegree μ
      have hpair : Summable (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
          H (Fin.append p.1 p.2)) := by
        have hswap : Summable (fun p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) =>
            H (Fin.append p.2 p.1)) := by
          have hEq : (fun p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) =>
              H (Fin.append p.2 p.1)) = g := by
            funext p
            have hleft := partialComparison_leftPart_append p.2 p.1
            have hright := partialComparison_rightPart_append p.2 p.1
            dsimp only [H, g, partialComparisonActualMajorantBlock, residualRequestBlock]
            simp only [Set.mem_setOf_eq, hleft, hright, partialComparison_degree_append, add_comm]
            by_cases hp : p.1 ≤ n
            · simp only [if_pos hp]
            · simp only [if_neg hp, zero_mul]
          rw [hEq]
          exact hg
        exact (Equiv.prodComm (Fin S.left.count → ℕ) (Fin S.right.count → ℕ)).summable_iff
          (f := fun p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) =>
            H (Fin.append p.2 p.1)) |>.mpr hswap
      exact ((Fin.appendEquiv S.left.count S.right.count).summable_iff (f := H)).mp hpair

private lemma partialComparison_formalArguments_slowState {S : AdditiveBSpec}
    (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S) (u : ℂ) :
    additiveBFormalArguments G S upper q R (x.1, u) =
      additiveBSlowState S (additiveBFormalArguments G S upper q R x) u := by
  simp [additiveBFormalArguments, additiveBSlowState]

private lemma partialComparison_partialFamily_stateDeriv {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (c : AdditiveBFormalArray S) (J : ℕ)
    (upper : Bool) (q R : ℝ) (μ : AdditiveFastIndex S) (x : AdditiveBPoint S)
    (hc : ∀ j < J, DifferentiableAt ℂ (c true μ j)
      (additiveBFormalArguments T.geometry S upper q R x)) :
    deriv (fun u => residualPartialFamily T c true J upper q R μ (x.1, u)) x.2 =
      (residualTruncation (fun j => formalStateDeriv S (c true μ j)
        (additiveBFormalArguments T.geometry S upper q R x)) J).eval
        (Complex.exp (-T.geometry.logarithm upper q R x.1.2.1)) := by
  classical
  let X := additiveBFormalArguments T.geometry S upper q R x
  let h := Complex.exp (-T.geometry.logarithm upper q R x.1.2.1)
  have hstate : formalState S X = x.2 := by
    simp [X, formalState, additiveBFormalArguments]
  have hslowAt : additiveBSlowState S X (formalState S X) = X := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [additiveBSlowState, formalState]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
        subst i
        simp [additiveBSlowState, formalState]
      · simp [additiveBSlowState, formalState]
  have hslowD : DifferentiableAt ℂ (fun u => additiveBSlowState S X u)
      (formalState S X) := by
    unfold additiveBSlowState
    rw [differentiableAt_pi]
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      fun_prop
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_right, Fin.append_left]
        fun_prop
      · simp only [Fin.append_right, Fin.append_right]
        fun_prop
  have hcoeffD (j : ℕ) (hj : j < J) :
      DifferentiableAt ℂ (fun u => c true μ j (additiveBSlowState S X u))
        (formalState S X) := by
    have hAt : DifferentiableAt ℂ (c true μ j)
        (additiveBSlowState S X (formalState S X)) := by
      simpa [hslowAt] using hc j hj
    have hcomp := DifferentiableAt.comp (formalState S X) hAt hslowD
    convert hcomp using 1 <;> rfl
  have htermD (j : ℕ) (hj : j < J) :
      DifferentiableAt ℂ (fun u => h ^ j * c true μ j (additiveBSlowState S X u))
        (formalState S X) := by
    have hfd := (hcoeffD j hj).hasFDerivAt
    exact (hfd.const_smul (h ^ j)).differentiableAt
  have htermF (j : ℕ) (hj : j < J) :
      fderiv ℂ (fun u => h ^ j * c true μ j (additiveBSlowState S X u))
        (formalState S X) =
      (h ^ j) • fderiv ℂ (fun u => c true μ j (additiveBSlowState S X u))
        (formalState S X) := by
    exact ((hcoeffD j hj).hasFDerivAt.const_smul (h ^ j)).fderiv
  have hterm1 (j : ℕ) (hj : j < J) :
      (fderiv ℂ (fun u => h ^ j * c true μ j (additiveBSlowState S X u))
        (formalState S X)) 1 = h ^ j * formalStateDeriv S (c true μ j) X := by
    rw [htermF j hj]
    change ((h ^ j) • fderiv ℂ (fun u => c true μ j (additiveBSlowState S X u))
        (formalState S X)) 1 = h ^ j *
      (fderiv ℂ (fun u => c true μ j (additiveBSlowState S X u))
        (formalState S X)) 1
    simp
  have hsumF :
      fderiv ℂ (fun u => ∑ j ∈ Finset.range J,
        h ^ j * c true μ j (additiveBSlowState S X u)) (formalState S X) =
      ∑ j ∈ Finset.range J,
        fderiv ℂ (fun u => h ^ j * c true μ j (additiveBSlowState S X u))
          (formalState S X) := by
    apply fderiv_fun_sum
    intro j hj
    exact htermD j (Finset.mem_range.mp hj)
  have hsumDeriv :
      deriv (fun u => ∑ j ∈ Finset.range J,
        h ^ j * c true μ j (additiveBSlowState S X u)) (formalState S X) =
      ∑ j ∈ Finset.range J, h ^ j * formalStateDeriv S (c true μ j) X := by
    have hsumOne := congrArg (fun D : ℂ →L[ℂ] ℂ => D 1) hsumF
    simp only [sum_apply] at hsumOne
    calc
      deriv (fun u => ∑ j ∈ Finset.range J,
          h ^ j * c true μ j (additiveBSlowState S X u)) (formalState S X) =
        ∑ j ∈ Finset.range J,
          (fderiv ℂ (fun u => h ^ j * c true μ j (additiveBSlowState S X u))
            (formalState S X)) 1 := hsumOne
      _ = ∑ j ∈ Finset.range J, h ^ j * formalStateDeriv S (c true μ j) X := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hterm1 j (Finset.mem_range.mp hj)
  have hfun :
      (fun u => residualPartialFamily T c true J upper q R μ (x.1, u)) =
      (fun u => ∑ j ∈ Finset.range J,
        h ^ j * c true μ j (additiveBSlowState S X u)) := by
    funext u
    change (∑ j ∈ Finset.range J, h ^ j * c true μ j
      (additiveBFormalArguments T.geometry S upper q R (x.1, u))) = _
    rw [partialComparison_formalArguments_slowState]
  rw [hfun, ← hstate, hsumDeriv]
  rw [residualTruncation, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  exact mul_comm _ _

private lemma partialComparisonFormalArguments_analyticAt {S : AdditiveBSpec}
    (G : AdditiveLateralGeometry) {upper : Bool} {q R : ℝ}
    (hq : G.threshold < q) (hR : 4 * q < R)
    {z σ u : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ G.domain upper q R) (hσ : σ ∈ G.domain upper q R) :
    AnalyticAt ℂ
      (fun y : ℂ × ℂ => additiveBFormalArguments G S upper q R ((z, y.1, a), y.2)) (σ, u) := by
  let prof : ℂ × ℂ → ComplexSpace (S.slow.count + 1) :=
    fun y => lateralSlowProfiles G S.slow upper q R (z, y.1, a)
  let args : ℂ × ℂ → AdditiveBSlowArguments S := fun y =>
    additiveBFormalArguments G S upper q R ((z, y.1, a), y.2)
  have hargs : args = fun y => Fin.append (prof y)
      (Fin.append (fun _ : Fin 1 => y.2)
        (fun i => a (Fin.natAdd (S.slow.count + 1) i))) := by
    funext y
    simp [args, prof, additiveBFormalArguments]
  change AnalyticAt ℂ args (σ, u)
  rw [hargs]
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    change AnalyticAt ℂ (fun y : ℂ × ℂ =>
      lateralSlowProfiles G S.slow upper q R (z, y.1, a) i) (σ, u)
    simp only [lateralSlowProfiles]
    let fst : ℂ × ℂ →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
    have hfst : AnalyticAt ℂ fst (σ, u) := fst.analyticAt _
    have hlog : AnalyticAt ℂ (fun y : ℂ × ℂ => G.logarithm upper q R y.1) (σ, u) := by
      have hAt : AnalyticAt ℂ (G.logarithm upper q R) σ :=
        (G.analytic upper q R hq hR σ hσ)
      exact AnalyticAt.comp hAt (f := fst) hfst
    have hlogArg : AnalyticAt ℂ (fun y : ℂ × ℂ =>
        if 0 < additiveSlowWeight S.slow i then G.logarithm upper q R y.1
        else G.logarithm upper q R y.1 - G.logarithm upper q R z) (σ, u) := by
      split_ifs
      · exact hlog
      · exact hlog.sub analyticAt_const
    have harg : AnalyticAt ℂ (fun y : ℂ × ℂ =>
        (additiveSlowWeight S.slow i : ℂ) *
          (if 0 < additiveSlowWeight S.slow i then G.logarithm upper q R y.1
           else G.logarithm upper q R y.1 - G.logarithm upper q R z)) (σ, u) :=
      analyticAt_const.mul hlogArg
    have hexp : AnalyticAt ℂ (fun y : ℂ × ℂ =>
        Complex.exp ((additiveSlowWeight S.slow i : ℂ) *
          (if 0 < additiveSlowWeight S.slow i then G.logarithm upper q R y.1
           else G.logarithm upper q R y.1 - G.logarithm upper q R z))) (σ, u) :=
      analyticAt_cexp.comp harg
    exact analyticAt_const.mul hexp
  · refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
      subst k
      simp only [Fin.append_right, Fin.append_left]
      exact (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (σ, u)
    · simp only [Fin.append_right]
      exact analyticAt_const

private lemma partialComparisonFormalCoefficient_analyticAt {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (kind : Bool) (μ : AdditiveFastIndex S) (j : ℕ) {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius)) :
    AnalyticAt ℂ (residualFormalCoeffs S kind μ j) x := by
  have he : additiveBFormalEntry F.coefficient ⟨kind, μ, 0⟩ j =
      F.coefficient kind μ j := by
    funext y
    have hslow : additiveBSlowState S y (formalState S y) = y := by
      ext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [additiveBSlowState]
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
          subst i
          simp [additiveBSlowState, formalState]
        · simp [additiveBSlowState]
    simp only [additiveBFormalEntry, iteratedDeriv_zero]
    change F.coefficient kind μ j (additiveBSlowState S y (formalState S y)) = _
    rw [hslow]
  rw [← hF, ← he]
  exact F.analytic ⟨kind, μ, 0⟩ j x hx

private lemma partialComparison_reassemble_parts {S : AdditiveBSpec} (μ : AdditiveFastIndex S) :
    Fin.append (residualLeftPart μ) (residualRightPart μ) = μ := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [residualLeftPart]
  · simp [residualRightPart]

private lemma partialComparisonFormalEntry_stateZero {S : AdditiveBSpec}
    (c : AdditiveBFormalArray S) (kind : Bool) (μ : AdditiveFastIndex S) (j : ℕ)
    (x : AdditiveBSlowArguments S) :
    additiveBFormalEntry c ⟨kind, μ, 0⟩ j x = c kind μ j x := by
  have hslow : additiveBSlowState S x (formalState S x) = x := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [additiveBSlowState]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
        subst i
        simp [additiveBSlowState, formalState]
      · simp [additiveBSlowState]
  simp only [additiveBFormalEntry, iteratedDeriv_zero]
  change c kind μ j (additiveBSlowState S x (formalState S x)) = c kind μ j x
  rw [hslow]

private lemma partialComparisonFormalEntry_stateOne {S : AdditiveBSpec}
    (c : AdditiveBFormalArray S) (μ : AdditiveFastIndex S) (j : ℕ)
    (x : AdditiveBSlowArguments S) :
    additiveBFormalEntry c ⟨true, μ, 1⟩ j x = formalStateDeriv S (c true μ j) x := by
  dsimp [additiveBFormalEntry, formalStateDeriv, formalState]
  rw [iteratedDeriv_succ, iteratedDeriv_zero]

private lemma partialComparisonFormalCoefficient_bound {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (r : AdditiveBTailRequest S) (kind : Bool) (j : ℕ) (μ : AdditiveFastIndex S)
    (x : AdditiveBSlowArguments S) (hμ : μ ∈ residualRequestBlock r)
    (hx : x ∈ additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius)) :
    ‖residualFormalCoeffs S kind μ j x‖ ≤ partialComparisonFormalMajorant F r kind 0 j μ := by
  cases r with
  | left m =>
      change residualLeftPart μ ≤ m at hμ
      let l := residualLeftPart μ
      let ν := residualRightPart μ
      have hidx : AdditiveBTailRequest.index (.left l) ν = μ := by
        simpa [AdditiveBTailRequest.index, l, ν] using partialComparison_reassemble_parts μ
      have h := F.formal_majorizes kind (.left l) 0 j ν x hx
      rw [partialComparisonFormalEntry_stateZero] at h
      rw [hidx, hF] at h
      simpa [partialComparisonFormalMajorant, l, ν, hμ] using h
  | right n =>
      change residualRightPart μ ≤ n at hμ
      let l := residualLeftPart μ
      let ν := residualRightPart μ
      have hidx : AdditiveBTailRequest.index (.right ν) l = μ := by
        simpa [AdditiveBTailRequest.index, l, ν] using partialComparison_reassemble_parts μ
      have h := F.formal_majorizes kind (.right ν) 0 j l x hx
      rw [partialComparisonFormalEntry_stateZero] at h
      rw [hidx, hF] at h
      simpa [partialComparisonFormalMajorant, l, ν, hμ] using h

private lemma partialComparisonFormalStateDerivative_bound {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (r : AdditiveBTailRequest S) (j : ℕ) (μ : AdditiveFastIndex S)
    (x : AdditiveBSlowArguments S) (hμ : μ ∈ residualRequestBlock r)
    (hx : x ∈ additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius)) :
    ‖formalStateDeriv S (residualFormalCoeffs S true μ j) x‖ ≤
      partialComparisonFormalMajorant F r true 1 j μ := by
  cases r with
  | left m =>
      change residualLeftPart μ ≤ m at hμ
      let l := residualLeftPart μ
      let ν := residualRightPart μ
      have hidx : AdditiveBTailRequest.index (.left l) ν = μ := by
        simpa [AdditiveBTailRequest.index, l, ν] using partialComparison_reassemble_parts μ
      have h := F.formal_majorizes true (.left l) 1 j ν x hx
      rw [partialComparisonFormalEntry_stateOne] at h
      rw [hidx, hF] at h
      simpa [partialComparisonFormalMajorant, l, ν, hμ] using h
  | right n =>
      change residualRightPart μ ≤ n at hμ
      let l := residualLeftPart μ
      let ν := residualRightPart μ
      have hidx : AdditiveBTailRequest.index (.right ν) l = μ := by
        simpa [AdditiveBTailRequest.index, l, ν] using partialComparison_reassemble_parts μ
      have h := F.formal_majorizes true (.right ν) 1 j l x hx
      rw [partialComparisonFormalEntry_stateOne] at h
      rw [hidx, hF] at h
      simpa [partialComparisonFormalMajorant, l, ν, hμ] using h

private lemma partialComparisonFormalCoeffs_zero {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (kind : Bool) (j : ℕ) (x : AdditiveBSlowArguments S) :
    residualFormalCoeffs S kind 0 j x = 0 := by
  rw [← hF]
  cases kind with
  | false =>
      apply F.drift_support (0 : AdditiveFastIndex S) j x
      left
      simp [additiveLeftCharge]
  | true =>
      apply F.transform_support (0 : AdditiveFastIndex S) j x
      simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]

private lemma partialComparisonPartialFamily_zero {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (F : ResidualFormalSeries S)
    (hF : F.coefficient = residualFormalCoeffs S) (kind : Bool) (J : ℕ)
    (upper : Bool) (q R : ℝ) :
    residualPartialFamily T (residualFormalCoeffs S) kind J upper q R
      (0 : AdditiveFastIndex S) = fun _ => 0 := by
  funext x
  simp only [residualPartialFamily]
  apply Finset.sum_eq_zero
  intro j hj
  rw [partialComparisonFormalCoeffs_zero F hF kind j]
  simp

private lemma partialComparisonPartialFamily_bounds {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (F : ResidualFormalSeries S)
    (hF : F.coefficient = residualFormalCoeffs S) (r : AdditiveBTailRequest S)
    (W : ℝ) (J : ℕ) (upper : Bool) (q R : ℝ)
    (z σ : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ)
    (μ : AdditiveFastIndex S) (hμ : μ ∈ residualRequestBlock r)
    (hX : additiveBFormalArguments T.geometry S upper q R ((z, σ, a), u) ∈
      additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius))
    (hW : 4 * partialComparisonCommonTailConstant F r ≤ W) (hJ : 1 ≤ J)
    (hh : ‖Complex.exp (-T.geometry.logarithm upper q R σ)‖ ≤ 2 / (W * (J : ℝ))) :
    ‖residualPartialFamily T (residualFormalCoeffs S) true J upper q R μ ((z, σ, a), u)‖ ≤
        partialComparisonTruncationEnvelope F r W μ ∧
      ‖residualPartialFamily T (residualFormalCoeffs S) false J upper q R μ ((z, σ, a), u)‖ ≤
        partialComparisonTruncationEnvelope F r W μ ∧
      ‖deriv (fun v => residualPartialFamily T (residualFormalCoeffs S) true J upper q R μ
        ((z, σ, a), v)) u‖ ≤ partialComparisonTruncationEnvelope F r W μ := by
  classical
  have hEnv : 0 ≤ partialComparisonTruncationEnvelope F r W μ := by
    unfold partialComparisonTruncationEnvelope partialComparisonFastEnvelope
    split_ifs
    · exact le_rfl
    · exact div_nonneg (partialComparisonEnvelopeConstant_nonneg F r W hW)
        (pow_nonneg F.fastRadius_positive.le _)
  by_cases hzero : μ = 0
  · subst μ
    have hzeroTrue := partialComparisonPartialFamily_zero T F hF true J upper q R
    have hzeroFalse := partialComparisonPartialFamily_zero T F hF false J upper q R
    have hvalTrue : residualPartialFamily T (residualFormalCoeffs S) true J upper q R
        (0 : AdditiveFastIndex S) ((z, σ, a), u) = 0 :=
      congrFun hzeroTrue ((z, σ, a), u)
    have hvalFalse : residualPartialFamily T (residualFormalCoeffs S) false J upper q R
        (0 : AdditiveFastIndex S) ((z, σ, a), u) = 0 :=
      congrFun hzeroFalse ((z, σ, a), u)
    have hderivFun :
        (fun v => residualPartialFamily T (residualFormalCoeffs S) true J upper q R
          (0 : AdditiveFastIndex S) ((z, σ, a), v)) = fun _ => 0 := by
      funext v
      exact congrFun hzeroTrue ((z, σ, a), v)
    have hderiv : deriv (fun v => residualPartialFamily T (residualFormalCoeffs S) true J
        upper q R (0 : AdditiveFastIndex S) ((z, σ, a), v)) u = 0 := by
      rw [hderivFun]
      simp
    have hzeroEnv : partialComparisonTruncationEnvelope F r W
        (0 : AdditiveFastIndex S) = 0 := by
      simp [partialComparisonTruncationEnvelope, partialComparisonFastEnvelope]
    rw [hvalTrue, hvalFalse, hderiv, hzeroEnv]
    simp
  · let x : AdditiveBPoint S := ((z, σ, a), u)
    let X := additiveBFormalArguments T.geometry S upper q R x
    let h := Complex.exp (-T.geometry.logarithm upper q R σ)
    let β : ℝ := partialComparisonEnvelopeConstant F r W
    let scale : ℝ := max 1 (F.fastRadius ^ partialComparisonFixedDegree r)
    let radiusPow : ℝ := F.fastRadius ^ additiveFastDegree μ
    let tsumGeom : ℝ := ∑' j : ℕ, partialComparisonOrderWeight W j *
      partialComparisonCommonTailConstant F r ^ (j + 1) * (j.factorial : ℝ)
    have henv : (scale / radiusPow) * tsumGeom =
        partialComparisonTruncationEnvelope F r W μ := by
      simp [β, scale, radiusPow, tsumGeom, x, X, h,
        partialComparisonTruncationEnvelope, partialComparisonFastEnvelope,
        partialComparisonEnvelopeConstant, hzero]
      ring
    have hcommon := partialComparisonBlockTailConstant_le_common F r
    have hCtrue : partialComparisonBlockTailConstant F r true 0 ≤
        partialComparisonCommonTailConstant F r := hcommon.1
    have hCfalse : partialComparisonBlockTailConstant F r false 0 ≤
        partialComparisonCommonTailConstant F r := hcommon.2.1
    have hCderiv : partialComparisonBlockTailConstant F r true 1 ≤
        partialComparisonCommonTailConstant F r := hcommon.2.2
    have hsumTrue := partialComparison_weightedEntryMajorant_bound F r W true 0 μ hμ hCtrue hW
    have hsumFalse := partialComparison_weightedEntryMajorant_bound F r W false 0 μ hμ hCfalse hW
    have hsumDeriv := partialComparison_weightedEntryMajorant_bound F r W true 1 μ hμ hCderiv hW
    have htrue :
        ‖residualPartialFamily T (residualFormalCoeffs S) true J upper q R μ x‖ ≤
          partialComparisonTruncationEnvelope F r W μ := by
      have hraw := partialComparison_truncatedFormalSeries_bound F r W true 0 J μ hμ
        hCtrue hW hJ hh (fun j => residualFormalCoeffs S true μ j X)
        (fun j hj => partialComparisonFormalCoefficient_bound F hF r true j μ X hμ (by simpa [X, x] using hX))
      calc
        _ = ‖∑ j ∈ Finset.range J, h ^ j * residualFormalCoeffs S true μ j X‖ := by
          simp [x, X, h, residualPartialFamily]
        _ ≤ (scale / radiusPow) * tsumGeom := hraw
        _ = partialComparisonTruncationEnvelope F r W μ := henv
    have hfalse :
        ‖residualPartialFamily T (residualFormalCoeffs S) false J upper q R μ x‖ ≤
          partialComparisonTruncationEnvelope F r W μ := by
      have hraw := partialComparison_truncatedFormalSeries_bound F r W false 0 J μ hμ
        hCfalse hW hJ hh (fun j => residualFormalCoeffs S false μ j X)
        (fun j hj => partialComparisonFormalCoefficient_bound F hF r false j μ X hμ (by simpa [X, x] using hX))
      calc
        _ = ‖∑ j ∈ Finset.range J, h ^ j * residualFormalCoeffs S false μ j X‖ := by
          simp [x, X, h, residualPartialFamily]
        _ ≤ (scale / radiusPow) * tsumGeom := hraw
        _ = partialComparisonTruncationEnvelope F r W μ := henv
    have hcDiff : ∀ j < J, DifferentiableAt ℂ (residualFormalCoeffs S true μ j) X := by
      intro j hj
      exact (partialComparisonFormalCoefficient_analyticAt F hF true μ j (x := X)
        (by simpa [X, x] using hX)).differentiableAt
    have hderivId := partialComparison_partialFamily_stateDeriv T (residualFormalCoeffs S) J
      upper q R μ x hcDiff
    have hderivEq :
        deriv (fun v => residualPartialFamily T (residualFormalCoeffs S) true J upper q R μ
          (x.1, v)) u =
        ∑ j ∈ Finset.range J, h ^ j * formalStateDeriv S (residualFormalCoeffs S true μ j) X := by
      calc
        _ = (residualTruncation (fun j => formalStateDeriv S
            (residualFormalCoeffs S true μ j) X) J).eval h := by
          simpa [x, h] using hderivId
        _ = ∑ j ∈ Finset.range J, h ^ j * formalStateDeriv S
            (residualFormalCoeffs S true μ j) X :=
          partialComparison_truncation_eval_eq_sum _ _ _
    have hderivative :
        ‖deriv (fun v => residualPartialFamily T (residualFormalCoeffs S) true J upper q R μ
          ((z, σ, a), v)) u‖ ≤ partialComparisonTruncationEnvelope F r W μ := by
      have hraw := partialComparison_truncatedFormalSeries_bound F r W true 1 J μ hμ
        hCderiv hW hJ hh (fun j => formalStateDeriv S (residualFormalCoeffs S true μ j) X)
        (fun j hj => partialComparisonFormalStateDerivative_bound F hF r j μ X hμ
          (by simpa [X, x] using hX))
      have hderivEq' : deriv (fun v => residualPartialFamily T (residualFormalCoeffs S) true
          J upper q R μ ((z, σ, a), v)) u =
          ∑ j ∈ Finset.range J, h ^ j * formalStateDeriv S (residualFormalCoeffs S true μ j) X := by
        simpa [x] using hderivEq
      rw [hderivEq']
      calc
        _ ≤ (scale / radiusPow) * tsumGeom := hraw
        _ = partialComparisonTruncationEnvelope F r W μ := henv
    exact ⟨by simpa [x] using htrue, by simpa [x] using hfalse, hderivative⟩

private lemma partialComparisonPartialFamily_analyticAt {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (F : ResidualFormalSeries S)
    (hF : F.coefficient = residualFormalCoeffs S)
    {upper : Bool} {q R : ℝ} (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    {z σ u : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ T.geometry.domain upper q R) (hσ : σ ∈ T.geometry.domain upper q R)
    (hbox : additiveBFormalArguments T.geometry S upper q R ((z, σ, a), u) ∈
      additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius))
    (kind : Bool) (J : ℕ) (μ : AdditiveFastIndex S) :
    AnalyticAt ℂ
      (fun y : ℂ × ℂ => residualPartialFamily T (residualFormalCoeffs S) kind J upper q R μ
        ((z, y.1, a), y.2)) (σ, u) := by
  let fst : ℂ × ℂ →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
  have hfst : AnalyticAt ℂ fst (σ, u) := fst.analyticAt _
  have hlog : AnalyticAt ℂ (fun y : ℂ × ℂ => T.geometry.logarithm upper q R y.1) (σ, u) := by
    have hAt : AnalyticAt ℂ (T.geometry.logarithm upper q R) σ :=
      T.geometry.analytic upper q R hq hR σ hσ
    exact AnalyticAt.comp hAt (f := fst) hfst
  have hexp : AnalyticAt ℂ (fun y : ℂ × ℂ =>
      Complex.exp (-T.geometry.logarithm upper q R y.1)) (σ, u) :=
    analyticAt_cexp.comp hlog.neg
  have hargs : AnalyticAt ℂ
      (fun y : ℂ × ℂ => additiveBFormalArguments T.geometry S upper q R
        ((z, y.1, a), y.2)) (σ, u) :=
    partialComparisonFormalArguments_analyticAt T.geometry hq hR hz hσ
  change AnalyticAt ℂ (fun y : ℂ × ℂ => ∑ j ∈ Finset.range J,
    Complex.exp (-T.geometry.logarithm upper q R y.1) ^ j *
      residualFormalCoeffs S kind μ j
        (additiveBFormalArguments T.geometry S upper q R ((z, y.1, a), y.2))) (σ, u)
  apply Finset.analyticAt_fun_sum
  intro j hj
  have hcoefAt : AnalyticAt ℂ
      (fun y : ℂ × ℂ => residualFormalCoeffs S kind μ j
        (additiveBFormalArguments T.geometry S upper q R ((z, y.1, a), y.2))) (σ, u) := by
    have hAt := partialComparisonFormalCoefficient_analyticAt F hF kind μ j hbox
    exact AnalyticAt.comp hAt (f := fun y : ℂ × ℂ =>
      additiveBFormalArguments T.geometry S upper q R ((z, y.1, a), y.2)) hargs
  exact (hexp.pow j).mul hcoefAt

private theorem partialComparison_realFastPolynomial_coeff {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℝ) (m : Fin n →₀ ℕ) :
    (realFastPolynomial N c).coeff m =
      if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let I : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ I,
      MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · simp only [hN, ↓reduceIte]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ I := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ hμ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · simp only [hN, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by simpa [I] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

private theorem partialComparison_coeff_mul_congr {σ : Type*} [DecidableEq σ]
    (P Q P' Q' : MvPolynomial σ ℝ) (m : σ →₀ ℕ)
    (hP : ∀ a, a ≤ m → P.coeff a = P'.coeff a)
    (hQ : ∀ a, a ≤ m → Q.coeff a = Q'.coeff a) :
    (P * Q).coeff m = (P' * Q').coeff m := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hadd : d.1 + d.2 = m := Finset.mem_antidiagonal.mp hd
  have hleft : d.1 ≤ m := Finsupp.le_def.mpr fun i => by
    have hi := congrArg (fun f : σ →₀ ℕ => f i) hadd
    simp only [Finsupp.add_apply] at hi
    omega
  have hright : d.2 ≤ m := Finsupp.le_def.mpr fun i => by
    have hi := congrArg (fun f : σ →₀ ℕ => f i) hadd
    simp only [Finsupp.add_apply] at hi
    omega
  rw [hP d.1 hleft, hQ d.2 hright]

private theorem partialComparison_coeff_pow_congr {σ : Type*} [DecidableEq σ]
    (P P' : MvPolynomial σ ℝ) (m : σ →₀ ℕ)
    (hP : ∀ a, a ≤ m → P.coeff a = P'.coeff a) :
    ∀ k a, a ≤ m → (P ^ k).coeff a = (P' ^ k).coeff a := by
  intro k
  induction k with
  | zero => intro a ha; simp
  | succ k ih =>
      intro a ha
      rw [pow_succ, pow_succ]
      exact partialComparison_coeff_mul_congr (P ^ k) P (P' ^ k) P' a
        (fun b hb => ih b (le_trans hb ha)) (fun b hb => hP b (le_trans hb ha))

private theorem partialComparison_coeff_prod_congr {σ ι : Type*} [DecidableEq σ]
    (s : Finset ι) (P P' : ι → MvPolynomial σ ℝ) (m : σ →₀ ℕ)
    (hP : ∀ i, i ∈ s → ∀ a, a ≤ m → (P i).coeff a = (P' i).coeff a) :
    (∏ i ∈ s, P i).coeff m = (∏ i ∈ s, P' i).coeff m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact partialComparison_coeff_mul_congr (P i) (∏ j ∈ s, P j) (P' i)
        (∏ j ∈ s, P' j) m
        (fun a ha => hP i (Finset.mem_insert_self i s) a ha)
        (fun a ha => ih a (fun j hj b hb =>
          hP j (Finset.mem_insert_of_mem hj) b (le_trans hb ha)))

private theorem partialComparison_coeff_eval₂Hom_sum {σ τ : Type*}
    (G : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ) (m : τ →₀ ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C G P).coeff m =
      ∑ u ∈ P.support, P.coeff u * (∏ i ∈ u.support, G i ^ u i).coeff m := by
  classical
  have h : MvPolynomial.eval₂Hom MvPolynomial.C G P =
      ∑ u ∈ P.support,
        MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.monomial u (P.coeff u)) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    exact map_sum _ _ _
  rw [h, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [MvPolynomial.eval₂Hom_monomial, MvPolynomial.coeff_C_mul, Finsupp.prod]

private theorem partialComparison_coeff_eval₂Hom_congr {σ τ : Type*} [DecidableEq τ]
    (G G' : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ) (m : τ →₀ ℕ)
    (hG : ∀ i a, a ≤ m → (G i).coeff a = (G' i).coeff a) :
    (MvPolynomial.eval₂Hom MvPolynomial.C G P).coeff m =
      (MvPolynomial.eval₂Hom MvPolynomial.C G' P).coeff m := by
  rw [partialComparison_coeff_eval₂Hom_sum, partialComparison_coeff_eval₂Hom_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hprod := partialComparison_coeff_prod_congr u.support
    (fun i => G i ^ u i) (fun i => G' i ^ u i) m (by
      intro i hi a ha
      exact partialComparison_coeff_pow_congr (G i) (G' i) m (hG i) (u i) a ha)
  change P.coeff u * (∏ i ∈ u.support, G i ^ u i).coeff m =
    P.coeff u * (∏ i ∈ u.support, G' i ^ u i).coeff m
  rw [hprod]

private theorem partialComparisonCompositionLinear_congr_of_le {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (β β' δ : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S)
    (hβ : ∀ ν, ν ≤ μ → β ν = β' ν) :
    residualCompositionLinear S F β δ μ = residualCompositionLinear S F β' δ μ := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let D := MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F)
  let G : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else realFastPolynomial N β
  let G' : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else realFastPolynomial N β'
  have hG : ∀ i a, a ≤ m → (G i).coeff a = (G' i).coeff a := by
    intro i a ha
    by_cases hi : i.val < n
    · simp [G, G', hi]
    · rw [Fin.eq_last_of_not_lt hi]
      have hlast : ¬ (Fin.last n).val < n := by simp
      simp only [G, G', hlast, ↓reduceDIte]
      rw [partialComparison_realFastPolynomial_coeff,
        partialComparison_realFastPolynomial_coeff]
      have hdegree : (∑ j, a j) ≤ N := by
        have ha' : ∀ j, a j ≤ m j := Finsupp.le_def.mp ha
        calc
          ∑ j, a j ≤ ∑ j, m j := Finset.sum_le_sum fun j _ => ha' j
          _ = ∑ j, μ j := by simp [m, n, Finsupp.equivFunOnFinite]
          _ = N := by rfl
      rw [if_pos hdegree, if_pos hdegree]
      apply hβ
      intro j
      have hj := Finsupp.le_def.mp ha j
      simpa [m, Finsupp.equivFunOnFinite] using hj
  have hcomp : ∀ a, a ≤ m →
      (MvPolynomial.eval₂Hom MvPolynomial.C G D).coeff a =
        (MvPolynomial.eval₂Hom MvPolynomial.C G' D).coeff a := by
    intro a ha
    apply partialComparison_coeff_eval₂Hom_congr
    intro i b hb
    exact hG i b (Finsupp.le_def.mpr fun j =>
      (Finsupp.le_def.mp hb j).trans (Finsupp.le_def.mp ha j))
  have hmul := partialComparison_coeff_mul_congr
    (MvPolynomial.eval₂Hom MvPolynomial.C G D) (realFastPolynomial N δ)
    (MvPolynomial.eval₂Hom MvPolynomial.C G' D) (realFastPolynomial N δ) m hcomp
    (fun _ _ => rfl)
  change (MvPolynomial.eval₂Hom MvPolynomial.C G D * realFastPolynomial N δ).coeff m =
    (MvPolynomial.eval₂Hom MvPolynomial.C G' D * realFastPolynomial N δ).coeff m
  exact hmul

private theorem partialComparisonDriftMajorant_le_convolution {S : AdditiveBSpec}
    (β δ : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S)
    (hβ : ∀ ν, 0 ≤ β ν) (hδ : ∀ ν, 0 ≤ δ ν) (hβ0 : β 0 = 0) :
    residualDriftMajorant S β δ μ ≤
      ∑ ν ∈ Finset.Iio μ, β (μ - ν) * δ ν := by
  classical
  let N := additiveFastDegree μ
  let P := realFastPolynomial N β
  let Q := realFastPolynomial N δ
  let m : Fin (S.left.count + S.right.count) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm μ
  let Dfin : Finset ((Fin (S.left.count + S.right.count) →₀ ℕ) ×
      (Fin (S.left.count + S.right.count) →₀ ℕ)) := Finset.antidiagonal m
  let idx : (Fin (S.left.count + S.right.count) →₀ ℕ) ×
      (Fin (S.left.count + S.right.count) →₀ ℕ) → AdditiveFastIndex S := fun d i => d.2 i
  let term : AdditiveFastIndex S → ℝ := fun ν => β (μ - ν) * δ ν
  have hpt : ∀ d ∈ Dfin, ∀ i : Fin (S.left.count + S.right.count),
      d.1 i + d.2 i = μ i := by
    intro d hd i
    have hadd := Finset.mem_antidiagonal.mp (by simpa [Dfin] using hd)
    have hi := congrArg (fun v : Fin (S.left.count + S.right.count) →₀ ℕ => v i) hadd
    simpa [m, Finsupp.equivFunOnFinite] using hi
  have hsum_degree (d : (Fin (S.left.count + S.right.count) →₀ ℕ) ×
      (Fin (S.left.count + S.right.count) →₀ ℕ)) (hd : d ∈ Dfin) :
      (∑ i, d.1 i) + ∑ i, d.2 i = N := by
    calc
      (∑ i, d.1 i) + ∑ i, d.2 i = ∑ i, (d.1 i + d.2 i) :=
        Finset.sum_add_distrib.symm
      _ = ∑ i, μ i := Finset.sum_congr rfl (fun i _ => hpt d hd i)
      _ = N := by rfl
  have hPcoeff : ∀ d ∈ Dfin, P.coeff d.1 = β (fun i => d.1 i) := by
    intro d hd
    have hdegree : (∑ i, d.1 i) ≤ N := by
      have hs := hsum_degree d hd
      have hN : N = ∑ i, μ i := rfl
      rw [hN] at hs
      change (∑ i, d.1 i) + ∑ i, d.2 i = ∑ i, μ i at hs
      omega
    dsimp [P]
    rw [partialComparison_realFastPolynomial_coeff, if_pos hdegree]
  have hQcoeff : ∀ d ∈ Dfin, Q.coeff d.2 = δ (idx d) := by
    intro d hd
    have hdegree : (∑ i, d.2 i) ≤ N := by
      have hs := hsum_degree d hd
      have hN : N = ∑ i, μ i := rfl
      rw [hN] at hs
      change (∑ i, d.1 i) + ∑ i, d.2 i = ∑ i, μ i at hs
      omega
    dsimp [Q, idx]
    rw [partialComparison_realFastPolynomial_coeff, if_pos hdegree]
  have hsub : ∀ d ∈ Dfin, μ - idx d = fun i => d.1 i := by
    intro d hd
    funext i
    simp only [Pi.sub_apply, idx]
    have hi := hpt d hd i
    omega
  have hcoeffsum :
      (∑ d ∈ Dfin, P.coeff d.1 * Q.coeff d.2) ≤
        ∑ d ∈ Dfin, term (idx d) := by
    apply Finset.sum_le_sum
    intro d hd
    rw [hPcoeff d hd, hQcoeff d hd]
    have hs := hsub d hd
    simp only [term]
    rw [← hs]
  have hinj : Set.InjOn idx (↑Dfin : Set ((Fin (S.left.count + S.right.count) →₀ ℕ) ×
      (Fin (S.left.count + S.right.count) →₀ ℕ))) := by
    intro d hd e he hde
    have hsecond : d.2 = e.2 := by
      ext i
      exact congrFun hde i
    have haddD := Finset.mem_antidiagonal.mp (by simpa [Dfin] using hd)
    have haddE := Finset.mem_antidiagonal.mp (by simpa [Dfin] using he)
    apply Prod.ext
    · ext i
      have hdpt := congrArg (fun v : Fin (S.left.count + S.right.count) →₀ ℕ => v i) haddD
      have hept := congrArg (fun v : Fin (S.left.count + S.right.count) →₀ ℕ => v i) haddE
      have hi : d.2 i = e.2 i := congrFun hde i
      simp only [Finsupp.add_apply] at hdpt hept
      omega
    · exact hsecond
  have himage : Dfin.image idx ⊆ Finset.Iic μ := by
    intro ν hν
    rcases Finset.mem_image.mp hν with ⟨d, hd, rfl⟩
    apply Finset.mem_Iic.mpr
    intro i
    have hi := hpt d hd i
    change d.2 i ≤ μ i
    omega
  have himageSum : (∑ d ∈ Dfin, term (idx d)) =
      ∑ ν ∈ Dfin.image idx, term ν := by
    symm
    exact Finset.sum_image hinj
  have hterm_nonneg (ν : AdditiveFastIndex S) : 0 ≤ term ν :=
    mul_nonneg (hβ _) (hδ _)
  have hsumIic : (∑ ν ∈ Dfin.image idx, term ν) ≤
      ∑ ν ∈ Finset.Iic μ, term ν :=
    Finset.sum_le_sum_of_subset_of_nonneg himage (fun ν _ _ => hterm_nonneg ν)
  have hterm_top : term μ = 0 := by
    have hsubμ : μ - μ = 0 := by ext i; simp
    simp [term, hsubμ, hβ0]
  have hmem_top : μ ∈ Finset.Iic μ := Finset.mem_Iic.mpr le_rfl
  have hsum_erase := Finset.sum_erase_add (Finset.Iic μ) term hmem_top
  have hIicIio : ∑ ν ∈ Finset.Iic μ, term ν = ∑ ν ∈ Finset.Iio μ, term ν := by
    calc
      ∑ ν ∈ Finset.Iic μ, term ν =
          (∑ ν ∈ (Finset.Iic μ).erase μ, term ν) + term μ := hsum_erase.symm
      _ = ∑ ν ∈ Finset.Iio μ, term ν := by simp [hterm_top]
  change (P * Q).coeff m ≤ ∑ ν ∈ Finset.Iio μ, term ν
  rw [MvPolynomial.coeff_mul]
  calc
    (∑ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        (realFastPolynomial (additiveFastDegree μ) β).coeff d.1 *
          (realFastPolynomial (additiveFastDegree μ) δ).coeff d.2) ≤
        ∑ d ∈ Dfin, term (idx d) := hcoeffsum
    _ = ∑ ν ∈ Dfin.image idx, term ν := himageSum
    _ ≤ ∑ ν ∈ Finset.Iic μ, term ν := hsumIic
    _ = ∑ ν ∈ Finset.Iio μ, term ν := hIicIio

private theorem partialComparison_realFastPolynomial_coeff_nonneg {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℝ) (hc : ∀ ν, 0 ≤ c ν) (m : Fin n →₀ ℕ) :
    0 ≤ (realFastPolynomial N c).coeff m := by
  rw [partialComparison_realFastPolynomial_coeff]
  split_ifs with h
  · exact hc _
  · exact le_rfl

private theorem partialComparison_coeff_mul_nonneg {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (hP : ∀ m, 0 ≤ P.coeff m) (hQ : ∀ m, 0 ≤ Q.coeff m) (m : Fin n →₀ ℕ) :
    0 ≤ (P * Q).coeff m := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (hP p.1) (hQ p.2)

private theorem partialComparison_coeff_pow_nonneg {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : ∀ m, 0 ≤ P.coeff m) (k : ℕ) (m : Fin n →₀ ℕ) :
    0 ≤ (P ^ k).coeff m := by
  induction k generalizing m with
  | zero =>
      rw [pow_zero, MvPolynomial.coeff_one]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  | succ k ih =>
      rw [pow_succ]
      exact partialComparison_coeff_mul_nonneg (P ^ k) P ih hP m

private theorem partialComparison_eval₂_last_monomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (ν : Fin (n + 1) →₀ ℕ) (c : ℝ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let f : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  have hcast (i : Fin n) : g (Fin.castSucc i) = MvPolynomial.X i := by
    dsimp [g]
    split_ifs with h
    · rfl
    · exact (h i.isLt).elim
  have hlast : g (Fin.last n) = P := by
    dsimp [g]
    split_ifs with h
    · exact (lt_irrefl n h).elim
    · rfl
  have hmon : MvPolynomial.monomial f c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [f, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_fintype ν (fun i k => g i ^ k) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hcast, hlast]
      ac_rfl
    _ = MvPolynomial.monomial f c * P ^ ν (Fin.last n) := by rw [← hmon]

private theorem partialComparison_eval₂_slots_coeff_nonneg {n : ℕ}
    (Q : MvPolynomial (Fin (n + 1)) ℝ) (hQ : ∀ m, 0 ≤ Q.coeff m)
    (N : ℕ) (β : (Fin n → ℕ) → ℝ) (hβ : ∀ ν, 0 ≤ β ν) (m : Fin n →₀ ℕ) :
    0 ≤ (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial N β) Q).coeff m := by
  classical
  rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_nonneg
  intro s _
  rw [partialComparison_eval₂_last_monomial (realFastPolynomial N β) s (Q.coeff s)]
  rw [MvPolynomial.coeff_monomial_mul']
  split_ifs with hle
  · exact mul_nonneg (hQ s)
      (partialComparison_coeff_pow_nonneg _
        (partialComparison_realFastPolynomial_coeff_nonneg N β hβ) _ _)
  · exact le_rfl

private theorem partialComparison_residualDriftMajorant_nonneg {S : AdditiveBSpec}
    (β δ : AdditiveFastIndex S → ℝ) (hβ : ∀ ν, 0 ≤ β ν) (hδ : ∀ ν, 0 ≤ δ ν)
    (μ : AdditiveFastIndex S) : 0 ≤ residualDriftMajorant S β δ μ := by
  exact partialComparison_coeff_mul_nonneg _ _
    (partialComparison_realFastPolynomial_coeff_nonneg _ β hβ)
    (partialComparison_realFastPolynomial_coeff_nonneg _ δ hδ) _

private theorem partialComparison_residualCompositionLinear_nonneg {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ) (hF : ∀ α, 0 ≤ F α)
    (β δ : AdditiveFastIndex S → ℝ) (hβ : ∀ ν, 0 ≤ β ν) (hδ : ∀ ν, 0 ≤ δ ν)
    (μ : AdditiveFastIndex S) : 0 ≤ residualCompositionLinear S F β δ μ := by
  dsimp [residualCompositionLinear]
  refine partialComparison_coeff_mul_nonneg _ _ ?_
    (partialComparison_realFastPolynomial_coeff_nonneg _ δ hδ) _
  intro m
  refine partialComparison_eval₂_slots_coeff_nonneg _ (fun m' => ?_) _ β hβ m
  rw [MvPolynomial.coeff_pderiv]
  exact mul_nonneg
    (partialComparison_realFastPolynomial_coeff_nonneg _ F hF _)
    (by positivity)

private theorem partialComparisonDriftMajorant_congr_of_le {S : AdditiveBSpec}
    (β β' δ δ' : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S)
    (hβ : ∀ ν, ν ≤ μ → β ν = β' ν) (hδ : ∀ ν, ν ≤ μ → δ ν = δ' ν) :
    residualDriftMajorant S β δ μ = residualDriftMajorant S β' δ' μ := by
  classical
  let N := additiveFastDegree μ
  let m : Fin (S.left.count + S.right.count) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm μ
  have hβcoeff : ∀ a, a ≤ m →
      (realFastPolynomial N β).coeff a = (realFastPolynomial N β').coeff a := by
    intro a ha
    rw [partialComparison_realFastPolynomial_coeff, partialComparison_realFastPolynomial_coeff]
    have hdegree : (∑ i, a i) ≤ N := by
      calc
        ∑ i, a i ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => Finsupp.le_def.mp ha i
        _ = N := by simp [m, N, additiveFastDegree, Finsupp.equivFunOnFinite]
    rw [if_pos hdegree, if_pos hdegree]
    apply hβ (fun i => a i)
    intro i
    simpa [m, Finsupp.equivFunOnFinite] using (Finsupp.le_def.mp ha i)
  have hδcoeff : ∀ a, a ≤ m →
      (realFastPolynomial N δ).coeff a = (realFastPolynomial N δ').coeff a := by
    intro a ha
    rw [partialComparison_realFastPolynomial_coeff, partialComparison_realFastPolynomial_coeff]
    have hdegree : (∑ i, a i) ≤ N := by
      calc
        ∑ i, a i ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => Finsupp.le_def.mp ha i
        _ = N := by simp [m, N, additiveFastDegree, Finsupp.equivFunOnFinite]
    rw [if_pos hdegree, if_pos hdegree]
    apply hδ (fun i => a i)
    intro i
    simpa [m, Finsupp.equivFunOnFinite] using (Finsupp.le_def.mp ha i)
  dsimp [residualDriftMajorant]
  exact partialComparison_coeff_mul_congr (realFastPolynomial N β)
    (realFastPolynomial N δ) (realFastPolynomial N β') (realFastPolynomial N δ')
    m hβcoeff hδcoeff

private theorem partialComparisonDriftMajorant_comm {S : AdditiveBSpec}
    (β δ : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S) :
    residualDriftMajorant S β δ μ = residualDriftMajorant S δ β μ := by
  unfold residualDriftMajorant
  exact congrArg (fun P : MvPolynomial (Fin (S.left.count + S.right.count)) ℝ =>
    P.coeff (Finsupp.equivFunOnFinite.symm μ)) (mul_comm _ _)

private theorem partialComparison_residualFieldMajorant_nonneg (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    0 ≤ residualFieldMajorant S α := by
  dsimp [residualFieldMajorant]
  split_ifs with h
  · exact le_rfl
  · have hb : 0 ≤ S.field.bound := S.field.bound_positive.le
    have hcc : 0 ≤ residualCauchyConstant S := by
      dsimp [residualCauchyConstant]
      positivity
    have hpr : 0 ≤ S.profileRadius := S.profileRadius_positive.le
    have hsr : 0 ≤ S.stateRadius := S.stateRadius_positive.le
    positivity

private theorem partialComparisonForcedDifferenceBound_nonneg {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ) (hF : ∀ α, 0 ≤ F α)
    (J cauchy B0 B0c β βc β' : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (hB0 : ∀ μ, 0 ≤ B0 μ)
    (hB0c : ∀ μ, 0 ≤ B0c μ) (hβ : ∀ μ, 0 ≤ β μ) (hβc : ∀ μ, 0 ≤ βc μ)
    (hβ' : ∀ μ, 0 ≤ β' μ) (μ : AdditiveFastIndex S) :
    0 ≤ (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' μ).1 ∧
      0 ≤ (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' μ).2 := by
  classical
  induction μ using (wellFounded_lt (α := AdditiveFastIndex S)).induction with
  | h μ ih =>
    have hδ : ∀ ν, 0 ≤ (if h : ν < μ then
        (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).1 else 0) := by
      intro ν
      split_ifs with h
      · exact (ih ν h).1
      · exact le_rfl
    have hδc : ∀ ν, 0 ≤ (if h : ν < μ then
        (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).2 else 0) := by
      intro ν
      split_ifs with h
      · exact (ih ν h).2
      · exact le_rfl
    have hcomp : 0 ≤ residualCompositionLinear S F β
        (fun ν => if h : ν < μ then
          (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).1 else 0) μ :=
      partialComparison_residualCompositionLinear_nonneg F hF β _ hβ hδ μ
    have hdrift : 0 ≤ cauchy μ * residualDriftMajorant S
        (fun ν => if h : ν < μ then
          (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).1 else 0) βc μ +
        residualDriftMajorant S β'
          (fun ν => if h : ν < μ then
            (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).2 else 0) μ :=
      add_nonneg (mul_nonneg (hc μ)
        (partialComparison_residualDriftMajorant_nonneg _ βc hδ hβc μ))
        (partialComparison_residualDriftMajorant_nonneg β' _ hβ' hδc μ)
    rw [residualForcedDifferenceBound, WellFounded.fix_eq]
    dsimp only
    constructor
    · split_ifs with h
      · exact mul_nonneg (hJ μ) (add_nonneg (add_nonneg (hB0 μ) hcomp) hdrift)
      · exact le_rfl
    · split_ifs with h
      · exact add_nonneg (hB0c μ) hcomp
      · exact le_rfl

open Classical in
private theorem partialComparisonForcedDifferenceBound_fst {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (J cauchy B0 B0c β βc β' : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S) :
    (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' μ).1 =
      if additiveImbalance S μ ≠ 0 then
        J μ * (B0 μ + residualCompositionLinear S F β
            (fun ν => if ν < μ then
              (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).1 else 0) μ +
          (cauchy μ * residualDriftMajorant S
            (fun ν => if ν < μ then
              (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).1 else 0) βc μ +
          residualDriftMajorant S β'
            (fun ν => if ν < μ then
              (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).2 else 0) μ))
      else 0 := by
  classical
  rw [residualForcedDifferenceBound, WellFounded.fix_eq]
  rfl

open Classical in
private theorem partialComparisonForcedDifferenceBound_snd {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (J cauchy B0 B0c β βc β' : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S) :
    (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' μ).2 =
      if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
        B0c μ + residualCompositionLinear S F β
          (fun ν => if ν < μ then
            (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).1 else 0) μ
      else 0 := by
  classical
  rw [residualForcedDifferenceBound, WellFounded.fix_eq]
  rfl

private def partialComparisonRequestSide {S : AdditiveBSpec} : AdditiveBTailRequest S → Bool
  | .left _ => true
  | .right _ => false

private theorem partialComparison_request_block_downward {S : AdditiveBSpec}
    (r : AdditiveBTailRequest S) :
    ∀ μ ν : AdditiveFastIndex S, ν ≤ μ → μ ∈ residualRequestBlock r →
      ν ∈ residualRequestBlock r := by
  intro μ ν hνμ hμ
  cases r with
  | left m =>
      change residualLeftPart μ ≤ m at hμ
      change residualLeftPart ν ≤ m
      intro i
      change ν (Fin.castAdd S.right.count i) ≤ m i
      exact ((Pi.le_def.mp hνμ) (Fin.castAdd S.right.count i)).trans (hμ i)
  | right n =>
      change residualRightPart μ ≤ n at hμ
      change residualRightPart ν ≤ n
      intro i
      change ν (Fin.natAdd S.left.count i) ≤ n i
      exact ((Pi.le_def.mp hνμ) (Fin.natAdd S.left.count i)).trans (hμ i)

set_option maxHeartbeats 1000000
private theorem partialComparison_total_kernel {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (r : AdditiveBTailRequest S)
    (cauchy : AdditiveFastIndex S → ℝ)
    (β βB : AdditiveFastIndex S → ℝ)
    (hβB : ∀ ν, 0 ≤ βB ν) (hβB0 : βB 0 = 0)
    (hβlocal : ∀ μ ∈ residualRequestBlock r, ∀ ν, ν ≤ μ → β ν = βB ν)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hβsum : Summable (fun ν => βB ν * ρ₀ ^ additiveFastDegree ν))
    (Cc : ℝ) (hCc : 0 ≤ Cc) :
    ∃ k : AdditiveFastIndex S → ℝ, (∀ α, 0 ≤ k α) ∧ k 0 = 0 ∧
      (∃ ρ, 0 < ρ ∧ Summable (fun α => k α * ρ ^ additiveFastDegree α)) ∧
      ∀ μ ∈ residualRequestBlock r, ∀ δ δc : AdditiveFastIndex S → ℝ,
        (∀ ν, 0 ≤ δ ν) → (∀ ν, 0 ≤ δc ν) →
        cauchy μ ≤ Cc →
        residualCompositionLinear S (residualFieldMajorant S) β δ μ +
          cauchy μ * residualDriftMajorant S δ β μ +
          residualDriftMajorant S β δc μ ≤
            ∑ ν ∈ Finset.Iio μ, k (μ - ν) * (δ ν + δc ν) := by
  classical
  let F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ :=
    residualFieldMajorant S
  let A : ℝ := residualCauchyConstant S / S.profileRadius
  let Cv : ℝ := residualCauchyConstant S / S.stateRadius
  have hF : ∀ α, 0 ≤ F α := fun α => partialComparison_residualFieldMajorant_nonneg S α
  have hpure : ∀ α, (∀ j, α (Fin.castSucc j) = 0) → F α = 0 := by
    intro α hα
    have hfast : ∀ j : Fin (S.left.count + S.right.count),
        α (Fin.castAdd 1 j) = 0 := by
      intro j
      have heq : Fin.castSucc j = Fin.castAdd 1 j := by
        apply Fin.ext
        rfl
      rw [← heq]
      exact hα j
    simp [F, residualFieldMajorant, hfast]
  have hFgeo : ∀ α, F α ≤ S.field.bound * A ^
      (∑ j, α (Fin.castSucc j)) * Cv ^ α (Fin.last (S.left.count + S.right.count)) := by
    intro α
    by_cases hfast : ∀ j : Fin (S.left.count + S.right.count),
        α (Fin.castAdd 1 j) = 0
    · have hcc : 0 < residualCauchyConstant S := by
        dsimp [residualCauchyConstant]
        positivity
      have hA : 0 ≤ A := by dsimp [A]; exact (div_pos hcc S.profileRadius_positive).le
      have hCv : 0 ≤ Cv := by dsimp [Cv]; exact (div_pos hcc S.stateRadius_positive).le
      unfold F residualFieldMajorant
      rw [if_pos hfast]
      exact mul_nonneg
        (mul_nonneg S.field.bound_positive.le (pow_nonneg hA _)) (pow_nonneg hCv _)
    · have hdegree : (∑ j, α (Fin.castAdd 1 j)) = ∑ j, α (Fin.castSucc j) := by
        apply Finset.sum_congr rfl
        intro j _
        have heq : Fin.castSucc j = Fin.castAdd 1 j := by
          apply Fin.ext
          rfl
        rw [← heq]
      simp only [F, residualFieldMajorant, hfast, ↓reduceIte, A, Cv]
      rw [hdegree]
  obtain ⟨a, ha, ha0, ⟨ρa, hρa, hasumA⟩, hconv⟩ :=
    residualCompositionLinear_le_convolution S F hF hpure S.field.bound A Cv hFgeo
      βB hβB hβB0 hρ₀ hβsum
  let ρ : ℝ := min ρ₀ ρa
  have hρ : 0 < ρ := by dsimp [ρ]; exact lt_min hρ₀ hρa
  have hβsumρ : Summable (fun α => βB α * ρ ^ additiveFastDegree α) :=
    Summable.of_nonneg_of_le
      (fun α => mul_nonneg (hβB α) (pow_nonneg hρ.le _))
      (fun α => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hρ.le (min_le_left _ _) _) (hβB α)) hβsum
  have hasumρ : Summable (fun α => a α * ρ ^ additiveFastDegree α) :=
    Summable.of_nonneg_of_le
      (fun α => mul_nonneg (ha α) (pow_nonneg hρ.le _))
      (fun α => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hρ.le (min_le_right _ _) _) (ha α)) hasumA
  let k : AdditiveFastIndex S → ℝ := fun α => a α + (Cc + 1) * βB α
  have hk : ∀ α, 0 ≤ k α := by
    intro α
    dsimp [k]
    exact add_nonneg (ha α) (mul_nonneg (by linarith) (hβB α))
  have hk0 : k 0 = 0 := by simp [k, ha0, hβB0]
  have hksum : Summable (fun α => k α * ρ ^ additiveFastDegree α) := by
    have hsum := hasumρ.add (hβsumρ.mul_left (Cc + 1))
    simpa [k, mul_add, add_mul, mul_assoc] using hsum
  refine ⟨k, hk, hk0, ⟨ρ, hρ, hksum⟩, ?_⟩
  intro μ hμ δ δc hδ hδc hcauchy
  have hlocal : ∀ ν, ν ≤ μ → β ν = βB ν := fun ν hν => hβlocal μ hμ ν hν
  have hcomp : residualCompositionLinear S F β δ μ ≤
      ∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν := by
    calc
      residualCompositionLinear S F β δ μ = residualCompositionLinear S F βB δ μ :=
        partialComparisonCompositionLinear_congr_of_le F β βB δ μ hlocal
      _ ≤ ∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν :=
        hconv βB δ (fun ν => ⟨hβB ν, le_rfl⟩) hδ μ
  have hdriftConv (η : AdditiveFastIndex S → ℝ) (hη : ∀ ν, 0 ≤ η ν) :
      residualDriftMajorant S βB η μ ≤
        ∑ ν ∈ Finset.Iio μ, βB (μ - ν) * η ν :=
    partialComparisonDriftMajorant_le_convolution βB η μ hβB hη hβB0
  have hdrift1 : residualDriftMajorant S δ β μ ≤
      ∑ ν ∈ Finset.Iio μ, βB (μ - ν) * δ ν := by
    calc
      residualDriftMajorant S δ β μ = residualDriftMajorant S β δ μ :=
        partialComparisonDriftMajorant_comm δ β μ
      _ = residualDriftMajorant S βB δ μ :=
        partialComparisonDriftMajorant_congr_of_le β βB δ δ μ hlocal (fun _ _ => rfl)
      _ ≤ ∑ ν ∈ Finset.Iio μ, βB (μ - ν) * δ ν := hdriftConv δ hδ
  have hdrift2 : residualDriftMajorant S β δc μ ≤
      ∑ ν ∈ Finset.Iio μ, βB (μ - ν) * δc ν := by
    calc
      residualDriftMajorant S β δc μ = residualDriftMajorant S βB δc μ :=
        partialComparisonDriftMajorant_congr_of_le β βB δc δc μ hlocal (fun _ _ => rfl)
      _ ≤ ∑ ν ∈ Finset.Iio μ, βB (μ - ν) * δc ν := hdriftConv δc hδc
  have hdrift1nonneg : 0 ≤ residualDriftMajorant S βB δ μ :=
    partialComparison_residualDriftMajorant_nonneg βB δ hβB hδ μ
  have hsum1nonneg : 0 ≤ ∑ ν ∈ Finset.Iio μ, βB (μ - ν) * δ ν :=
    Finset.sum_nonneg fun ν hν => mul_nonneg (hβB _) (hδ _)
  have hprod : cauchy μ *
          residualDriftMajorant S δ β μ ≤
      Cc * ∑ ν ∈ Finset.Iio μ, βB (μ - ν) * δ ν := by
    rw [partialComparisonDriftMajorant_comm δ β μ,
      partialComparisonDriftMajorant_congr_of_le β βB δ δ μ hlocal (fun _ _ => rfl)]
    exact mul_le_mul hcauchy (hdriftConv δ hδ) hdrift1nonneg hCc
  have hsum :
      (∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν) +
        Cc * (∑ ν ∈ Finset.Iio μ, βB (μ - ν) * δ ν) +
        ∑ ν ∈ Finset.Iio μ, βB (μ - ν) * δc ν ≤
      ∑ ν ∈ Finset.Iio μ, k (μ - ν) * (δ ν + δc ν) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ν hν
    dsimp [k]
    have haδc : 0 ≤ a (μ - ν) * δc ν := mul_nonneg (ha _) (hδc _)
    have hβδ : 0 ≤ βB (μ - ν) * δ ν := mul_nonneg (hβB _) (hδ _)
    have hCcβδc : 0 ≤ Cc * (βB (μ - ν) * δc ν) :=
      mul_nonneg hCc (mul_nonneg (hβB _) (hδc _))
    nlinarith [haδc, hβδ, hCcβδc]
  calc
    residualCompositionLinear S F β δ μ +
        cauchy μ *
          residualDriftMajorant S δ β μ + residualDriftMajorant S β δc μ ≤
      (∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν) +
        Cc * (∑ ν ∈ Finset.Iio μ, βB (μ - ν) * δ ν) +
        ∑ ν ∈ Finset.Iio μ, βB (μ - ν) * δc ν := by
      exact add_le_add (add_le_add hcomp hprod) hdrift2
    _ ≤ ∑ ν ∈ Finset.Iio μ, k (μ - ν) * (δ ν + δc ν) := hsum

set_option maxHeartbeats 1000000 in
private theorem partialComparison_forcedPair_geometric {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (r : AdditiveBTailRequest S)
    (J₀ : ℝ) (cauchy : AdditiveFastIndex S → ℝ)
    (β βB B0 B0c : AdditiveFastIndex S → ℝ)
    (hJ₀ : 0 ≤ J₀) (hcauchy : ∀ μ, 0 ≤ cauchy μ)
    (hB0 : ∀ μ, 0 ≤ B0 μ) (hB0c : ∀ μ, 0 ≤ B0c μ)
    (hβ : ∀ μ, 0 ≤ β μ)
    (hβB : ∀ μ, 0 ≤ βB μ) (hβB0 : βB 0 = 0)
    (hβlocal : ∀ μ ∈ residualRequestBlock r, ∀ ν, ν ≤ μ → β ν = βB ν)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hβsum : Summable (fun ν => βB ν * ρ₀ ^ additiveFastDegree ν))
    (Cc : ℝ) (hCc : 0 ≤ Cc)
    (scale C₁ Λ₁ : ℝ) (hscale : 0 < scale) (hC₁ : 0 ≤ C₁) (hΛ₁ : 0 < Λ₁)
    (hCauchy : ∀ μ ∈ residualRequestBlock r, cauchy μ ≤ Cc)
    (hB0geom : ∀ μ ∈ residualRequestBlock r,
      B0 μ ≤ scale * C₁ * Λ₁ ^ additiveFastDegree μ)
    (hB0cgeom : ∀ μ ∈ residualRequestBlock r,
      B0c μ ≤ scale * C₁ * Λ₁ ^ additiveFastDegree μ) :
    ∃ C Λ : ℝ, 0 < C ∧ 0 < Λ ∧
      ∀ μ ∈ residualRequestBlock r,
        (residualForcedDifferenceBound S (residualFieldMajorant S) (fun _ => J₀)
          cauchy B0 B0c β β β μ).1 +
        (residualForcedDifferenceBound S (residualFieldMajorant S) (fun _ => J₀)
          cauchy B0 B0c β β β μ).2 ≤
            scale * C * Λ ^ additiveFastDegree μ := by
  classical
  let F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ := residualFieldMajorant S
  let B : Set (AdditiveFastIndex S) := residualRequestBlock r
  let b : AdditiveFastIndex S → ℝ × ℝ :=
    residualForcedDifferenceBound S F (fun _ => J₀) cauchy B0 B0c β β β
  let δ : AdditiveFastIndex S → ℝ := fun μ =>
    if μ ∈ B then ((b μ).1 + (b μ).2) / scale else 0
  let φ : AdditiveFastIndex S → ℝ := fun μ =>
    if μ ∈ B then (B0 μ + B0c μ) / scale else 0
  have hF : ∀ α, 0 ≤ F α := fun α => partialComparison_residualFieldMajorant_nonneg S α
  have hbnn : ∀ μ, 0 ≤ (b μ).1 ∧ 0 ≤ (b μ).2 := by
    intro μ
    exact partialComparisonForcedDifferenceBound_nonneg F hF (fun _ => J₀) cauchy B0 B0c
      β β β (fun _ => hJ₀) hcauchy hB0 hB0c hβ hβ hβ μ
  have hδ : ∀ μ, 0 ≤ δ μ := by
    intro μ
    dsimp [δ]
    split_ifs with hμ
    · exact div_nonneg (add_nonneg (hbnn μ).1 (hbnn μ).2) hscale.le
    · exact le_rfl
  have hφ : ∀ μ, φ μ ≤ (2 * C₁) * Λ₁ ^ additiveFastDegree μ := by
    intro μ
    dsimp [φ]
    by_cases hμ : μ ∈ B
    · rw [if_pos hμ]
      have h1 := hB0geom μ hμ
      have h2 := hB0cgeom μ hμ
      rw [div_le_iff₀ hscale]
      nlinarith [h1, h2]
    · rw [if_neg hμ]
      exact mul_nonneg (by positivity) (pow_nonneg hΛ₁.le _)
  obtain ⟨k, hk, hk0, ⟨ρ, hρ, hksum⟩, hkernel⟩ :=
    partialComparison_total_kernel T r cauchy β βB hβB hβB0 hβlocal
      hρ₀ hβsum Cc hCc
  have hJrec : 0 ≤ J₀ + 1 := by linarith
  have hδrec : ∀ μ, δ μ ≤ (J₀ + 1) *
      (φ μ + ∑ ν ∈ Finset.Iio μ, k (μ - ν) * δ ν) := by
    intro μ
    by_cases hμ : μ ∈ B
    · let d : AdditiveFastIndex S → ℝ := fun ν =>
        if h : ν < μ then (b ν).1 else 0
      let dc : AdditiveFastIndex S → ℝ := fun ν =>
        if h : ν < μ then (b ν).2 else 0
      have hd : ∀ ν, 0 ≤ d ν := by
        intro ν
        dsimp [d]
        split_ifs with hν
        · exact (hbnn ν).1
        · exact le_rfl
      have hdc : ∀ ν, 0 ≤ dc ν := by
        intro ν
        dsimp [dc]
        split_ifs with hν
        · exact (hbnn ν).2
        · exact le_rfl
      let K : ℝ := ∑ ν ∈ Finset.Iio μ, k (μ - ν) * (d ν + dc ν)
      have hK : 0 ≤ K := by
        dsimp [K]
        apply Finset.sum_nonneg
        intro ν hν
        exact mul_nonneg (hk _) (add_nonneg (hd ν) (hdc ν))
      have hkernelμ := hkernel μ hμ d dc hd hdc (hCauchy μ hμ)
      let Cmp := residualCompositionLinear S F β d μ
      let D₁ := cauchy μ * residualDriftMajorant S d β μ
      let D₂ := residualDriftMajorant S β dc μ
      have hkernelBound :
          Cmp + D₁ + D₂ ≤ K := by
        simpa [Cmp, D₁, D₂, K] using hkernelμ
      have hCmp : 0 ≤ Cmp := by
        dsimp [Cmp]
        exact partialComparison_residualCompositionLinear_nonneg F hF β d hβ hd μ
      have hD₁ : 0 ≤ D₁ := by
        dsimp [D₁]
        exact mul_nonneg (hcauchy μ)
          (partialComparison_residualDriftMajorant_nonneg d β hd hβ μ)
      have hD₂ : 0 ≤ D₂ := by
        dsimp [D₂]
        exact partialComparison_residualDriftMajorant_nonneg β dc hβ hdc μ
      have hDsum : 0 ≤ D₁ + D₂ := add_nonneg hD₁ hD₂
      have hCmpLe : Cmp ≤ K := by
        nlinarith [hkernelBound, hDsum]
      have hbEq : b = residualForcedDifferenceBound S F (fun _ => J₀)
          cauchy B0 B0c β β β := rfl
      have hfst := partialComparisonForcedDifferenceBound_fst F (fun _ => J₀)
        cauchy B0 B0c β β β μ
      rw [← hbEq] at hfst
      have hfstLe : (b μ).1 ≤ J₀ * (B0 μ + K) := by
        rw [hfst]
        by_cases himbal : additiveImbalance S μ ≠ 0
        · rw [if_pos himbal]
          have hinner : B0 μ + Cmp + (D₁ + D₂) ≤ B0 μ + K := by
            nlinarith [hkernelBound]
          have hmul := mul_le_mul_of_nonneg_left hinner hJ₀
          simpa [Cmp, D₁, D₂, d, dc] using hmul
        · rw [if_neg himbal]
          have hnonneg : 0 ≤ J₀ * (B0 μ + K) :=
            mul_nonneg hJ₀ (add_nonneg (hB0 μ) hK)
          exact hnonneg
      have hsnd := partialComparisonForcedDifferenceBound_snd F (fun _ => J₀)
        cauchy B0 B0c β β β μ
      rw [← hbEq] at hsnd
      have hsndLe : (b μ).2 ≤ B0c μ + K := by
        rw [hsnd]
        by_cases hbal : additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ
        · rw [if_pos hbal]
          have hinner : B0c μ + Cmp ≤ B0c μ + K := by nlinarith [hCmpLe]
          simpa [Cmp, d] using hinner
        · rw [if_neg hbal]
          exact add_nonneg (hB0c μ) hK
      have hcomponent : (b μ).1 + (b μ).2 ≤
          (J₀ + 1) * (B0 μ + B0c μ + K) := by
        have hsum := add_le_add hfstLe hsndLe
        nlinarith [hB0 μ, hB0c μ, hJ₀, hK]
      have hdeltaDef : δ μ = ((b μ).1 + (b μ).2) / scale := by
        simp [δ, B, hμ]
      have hphiDef : φ μ = (B0 μ + B0c μ) / scale := by
        simp [φ, hμ]
      have hscaledKernel : K / scale =
          ∑ ν ∈ Finset.Iio μ, k (μ - ν) * δ ν := by
        have hpoint (ν : AdditiveFastIndex S) (hν : ν ∈ Finset.Iio μ) :
            d ν + dc ν = (b ν).1 + (b ν).2 := by
          have hνlt : ν < μ := Finset.mem_Iio.mp hν
          simp [d, dc, hνlt]
        calc
          K / scale = scale⁻¹ *
              (∑ ν ∈ Finset.Iio μ, k (μ - ν) * (d ν + dc ν)) := by
            simp [K, div_eq_mul_inv, mul_comm]
          _ = ∑ ν ∈ Finset.Iio μ,
                scale⁻¹ * (k (μ - ν) * (d ν + dc ν)) := by rw [Finset.mul_sum]
          _ = ∑ ν ∈ Finset.Iio μ, k (μ - ν) * δ ν := by
            apply Finset.sum_congr rfl
            intro ν hν
            rw [hpoint ν hν]
            have hδν : δ ν = ((b ν).1 + (b ν).2) / scale := by
              have hνB : ν ∈ B := by
                have h := partialComparison_request_block_downward r μ ν
                  (Finset.mem_Iio.mp hν).le hμ
                simpa [B] using h
              simp [δ, hνB]
            rw [hδν]
            field_simp [ne_of_gt hscale]
      have hnormalized : δ μ ≤ (J₀ + 1) *
          (φ μ + ∑ ν ∈ Finset.Iio μ, k (μ - ν) * δ ν) := by
        calc
          δ μ = ((b μ).1 + (b μ).2) / scale := hdeltaDef
          _ ≤ ((J₀ + 1) * (B0 μ + B0c μ + K)) / scale :=
            div_le_div_of_nonneg_right hcomponent hscale.le
          _ = (J₀ + 1) * ((B0 μ + B0c μ) / scale + K / scale) := by ring
          _ = (J₀ + 1) *
              (φ μ + ∑ ν ∈ Finset.Iio μ, k (μ - ν) * δ ν) := by
            rw [hphiDef, hscaledKernel]
      simpa [δ, hμ] using hnormalized
    · have hRHS : 0 ≤ (J₀ + 1) *
          (φ μ + ∑ ν ∈ Finset.Iio μ, k (μ - ν) * δ ν) := by
        apply mul_nonneg hJrec
        apply add_nonneg
        · simp [φ, hμ]
        · apply Finset.sum_nonneg
          intro ν hν
          exact mul_nonneg (hk _) (hδ _)
      simpa [δ, hμ] using hRHS
  obtain ⟨C, Λ, hC, hΛ, hgeom⟩ :=
    linear_recursion_geometric k hk hk0 hρ hksum (J₀ + 1) (2 * C₁) Λ₁
      hJrec hΛ₁ δ φ hφ hδ hδrec
  refine ⟨C, Λ, hC, hΛ, ?_⟩
  intro μ hμ
  have hscaled : δ μ ≤ C * Λ ^ additiveFastDegree μ := hgeom μ
  have hsum : ((b μ).1 + (b μ).2) / scale ≤ C * Λ ^ additiveFastDegree μ := by
    simpa [δ, B, hμ] using hscaled
  have hfinal := (div_le_iff₀ hscale).1 hsum
  simpa [b, mul_assoc, mul_comm, mul_left_comm] using hfinal

private noncomputable def partialComparisonZeroOriginMajorant {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) : AdditiveBResidualTransformation S := by
  classical
  let maj : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ := fun m n =>
    if m = 0 ∧ n = 0 then 0 else T.majorant m n
  have hmaj : ∀ m n, 0 ≤ maj m n := by
    intro m n
    dsimp [maj]
    split_ifs
    · exact le_rfl
    · exact T.majorant_nonnegative m n
  have hmajors : ∀ upper q R m n x, T.geometry.threshold < q → 4 * q < R →
      x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
        T.stateRadius upper q R →
      ‖T.transformCoefficient upper q R (Fin.append m n) x‖ +
        ‖T.driftCoefficient upper q R (Fin.append m n) x‖ ≤ maj m n := by
    intro upper q R m n x hq hR hx
    by_cases hzero : m = 0 ∧ n = 0
    · rcases hzero with ⟨rfl, rfl⟩
      have himbal : additiveImbalance S
          (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)) = 0 := by
        simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]
      have hleft : additiveLeftCharge S
          (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)) = 0 := by
        simp [additiveLeftCharge]
      rw [T.transform_balanced upper q R _ x himbal,
        T.drift_support upper q R _ x (Or.inl hleft)]
      simp [maj]
    · simpa [maj, hzero] using T.majorizes upper q R m n x hq hR hx
  have hrows : ∀ m, Summable (fun n => T.fastRadius ^ (∑ j, n j) * maj m n) := by
    intro m
    have hn (n : Fin S.right.count → ℕ) :
        0 ≤ T.fastRadius ^ (∑ j, n j) * maj m n :=
      mul_nonneg (pow_nonneg T.fastRadius_positive.le _) (hmaj m n)
    have hle (n : Fin S.right.count → ℕ) :
        T.fastRadius ^ (∑ j, n j) * maj m n ≤
          T.fastRadius ^ (∑ j, n j) * T.majorant m n := by
      by_cases hz : m = 0 ∧ n = 0
      · simp [maj, hz]
        exact T.majorant_nonnegative 0 0
      · simp [maj, hz]
    simpa [maj] using Summable.of_nonneg_of_le hn hle (T.rows_summable m)
  have hcols : ∀ n, Summable (fun m => T.fastRadius ^ (∑ i, m i) * maj m n) := by
    intro n
    have hn (m : Fin S.left.count → ℕ) :
        0 ≤ T.fastRadius ^ (∑ i, m i) * maj m n :=
      mul_nonneg (pow_nonneg T.fastRadius_positive.le _) (hmaj m n)
    have hle (m : Fin S.left.count → ℕ) :
        T.fastRadius ^ (∑ i, m i) * maj m n ≤
          T.fastRadius ^ (∑ i, m i) * T.majorant m n := by
      by_cases hz : m = 0 ∧ n = 0
      · simp [maj, hz]
        exact T.majorant_nonnegative 0 0
      · simp [maj, hz]
    simpa [maj] using Summable.of_nonneg_of_le hn hle (T.columns_summable n)
  exact { T with
    majorant := maj
    majorant_nonnegative := hmaj
    majorizes := hmajors
    rows_summable := hrows
    columns_summable := hcols }

private def partialComparisonRequestFixedDegree {S : AdditiveBSpec} :
    AdditiveBTailRequest S → ℕ
  | .left m => ∑ i, m i
  | .right n => ∑ j, n j

private lemma partialComparison_requestIndex_degree {S : AdditiveBSpec}
    (r : AdditiveBTailRequest S) (ν : Fin r.dimension → ℕ) :
    additiveFastDegree (r.index ν) =
      partialComparisonRequestFixedDegree r + ∑ i, ν i := by
  cases r with
  | left m =>
      change additiveFastDegree (Fin.append m ν) =
        additiveFastDegree m + additiveFastDegree ν
      exact partialComparison_degree_append m ν
  | right n =>
      change additiveFastDegree (Fin.append ν n) =
        additiveFastDegree n + additiveFastDegree ν
      calc
        additiveFastDegree (Fin.append ν n) = additiveFastDegree ν + additiveFastDegree n :=
          partialComparison_degree_append ν n
        _ = additiveFastDegree n + additiveFastDegree ν := Nat.add_comm _ _

private lemma partialComparison_reservoir_cauchy_bound {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (r : AdditiveBTailRequest S)
    {ρ : ℝ} (hρ : 0 < ρ)
    (μ : AdditiveFastIndex S) (hμ : μ ∈ residualRequestBlock r) :
    (2 : ℝ) ^ (residualSideDegree (partialComparisonRequestSide r) μ + 2) / ρ ≤
      (2 : ℝ) ^ (partialComparisonRequestFixedDegree r + 2) / ρ := by
  cases r with
  | left m =>
      have hdegree : residualSideDegree true μ ≤ ∑ i, m i := by
        change residualLeftPart μ ≤ m at hμ
        simp only [residualSideDegree, ↓reduceIte]
        exact Finset.sum_le_sum fun i _ => hμ i
      change (2 : ℝ) ^ (residualSideDegree true μ + 2) / ρ ≤
        (2 : ℝ) ^ ((∑ i, m i) + 2) / ρ
      apply div_le_div_of_nonneg_right _ hρ.le
      have hn : 2 ^ (residualSideDegree true μ + 2) ≤ 2 ^ ((∑ i, m i) + 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hdegree 2)
      exact_mod_cast hn
  | right n =>
      have hdegree : residualSideDegree false μ ≤ ∑ j, n j := by
        change residualRightPart μ ≤ n at hμ
        simp only [residualSideDegree, Bool.false_eq_true, ↓reduceIte]
        exact Finset.sum_le_sum fun j _ => hμ j
      change (2 : ℝ) ^ (residualSideDegree false μ + 2) / ρ ≤
        (2 : ℝ) ^ ((∑ j, n j) + 2) / ρ
      apply div_le_div_of_nonneg_right _ hρ.le
      have hn : 2 ^ (residualSideDegree false μ + 2) ≤ 2 ^ ((∑ j, n j) + 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hdegree 2)
      exact_mod_cast hn

private lemma partialComparisonPartialFamily_support {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (F : ResidualFormalSeries S)
    (hF : F.coefficient = residualFormalCoeffs S)
    (J : ℕ) (upper : Bool) (q R : ℝ) (μ : AdditiveFastIndex S)
    (x : AdditiveBPoint S) :
    (additiveImbalance S μ = 0 →
      residualPartialFamily T (residualFormalCoeffs S) true J upper q R μ x = 0) ∧
    (additiveLeftCharge S μ = 0 ∨ additiveImbalance S μ ≠ 0 →
      residualPartialFamily T (residualFormalCoeffs S) false J upper q R μ x = 0) := by
  constructor
  · intro himbal
    simp only [residualPartialFamily]
    apply Finset.sum_eq_zero
    intro j hj
    rw [← hF]
    rw [F.transform_support μ j (additiveBFormalArguments T.geometry S upper q R x) himbal]
    simp
  · intro hsupport
    simp only [residualPartialFamily]
    apply Finset.sum_eq_zero
    intro j hj
    rw [← hF]
    rw [F.drift_support μ j (additiveBFormalArguments T.geometry S upper q R x) hsupport]
    simp

private lemma partialComparison_requestFormalMajorant_eq {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (kind : Bool)
    (d j : ℕ) (ν : Fin r.dimension → ℕ) :
    partialComparisonFormalMajorant F r kind d j (r.index ν) =
      F.formalMajorant kind r d j ν := by
  cases r with
  | left m =>
      change Fin S.right.count → ℕ at ν
      change (if residualLeftPart (Fin.append m ν) ≤ m then
        F.formalMajorant kind (.left (residualLeftPart (Fin.append m ν))) d j
          (residualRightPart (Fin.append m ν)) else 0) = _
      rw [partialComparison_leftPart_append, partialComparison_rightPart_append]
      simp
  | right n =>
      change Fin S.left.count → ℕ at ν
      change (if residualRightPart (Fin.append ν n) ≤ n then
        F.formalMajorant kind (.right (residualRightPart (Fin.append ν n))) d j
          (residualLeftPart (Fin.append ν n)) else 0) = _
      rw [partialComparison_rightPart_append, partialComparison_leftPart_append]
      simp

private lemma partialComparisonPartialFamily_weighted_value_bound {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (F : ResidualFormalSeries S)
    (hF : F.coefficient = residualFormalCoeffs S) (r : AdditiveBTailRequest S)
    (W : ℝ) (J : ℕ) (upper : Bool) (q R : ℝ)
    (ν : Fin r.dimension → ℕ) (x : AdditiveBPoint S) (kind : Bool)
    (hX : additiveBFormalArguments T.geometry S upper q R x ∈
      additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius))
    (hW : 4 * partialComparisonCommonTailConstant F r ≤ W) (hJ : 1 ≤ J)
    (hh : ‖Complex.exp (-T.geometry.logarithm upper q R x.1.2.1)‖ ≤
      2 / (W * (J : ℝ))) :
    ‖residualPartialFamily T (residualFormalCoeffs S) kind J upper q R
      (r.index ν) x‖ ≤ partialComparisonWeightedFormalMajorant F r W ν := by
  classical
  let X := additiveBFormalArguments T.geometry S upper q R x
  let h := Complex.exp (-T.geometry.logarithm upper q R x.1.2.1)
  let β : ℕ → ℝ := fun j => F.formalMajorant kind r 0 j ν
  let wt : ℕ → ℝ := partialComparisonOrderWeight W
  let M : ℝ := partialComparisonWeightedFormalMajorant F r W ν
  obtain ⟨Kblock, hKblock, hpower, hdown, hindex⟩ := residual_block_power_ratio r
  have hK : 0 < partialComparisonCommonTailConstant F r := by
    dsimp [partialComparisonCommonTailConstant]
    have h0 := partialComparisonBlockTailConstant_ge_one F r true 0
    have h1 := partialComparisonBlockTailConstant_ge_one F r false 0
    have h2 := partialComparisonBlockTailConstant_ge_one F r true 1
    linarith
  have hWpos : 0 < W := by linarith [hW, hK]
  have hβ : ∀ j, 0 ≤ β j := by
    intro j
    exact F.formalMajorant_nonnegative kind r 0 j ν
  have hwt : ∀ j, 0 ≤ wt j := by
    intro j
    dsimp [wt, partialComparisonOrderWeight]
    exact pow_nonneg (div_nonneg (by norm_num) (mul_nonneg hWpos.le (by positivity))) _
  have hcoeff : ∀ j ∈ Finset.range J,
      ‖residualFormalCoeffs S kind (r.index ν) j X‖ ≤ β j := by
    intro j hj
    have hμ : r.index ν ∈ residualRequestBlock r := hindex ν
    have hraw := partialComparisonFormalCoefficient_bound F hF r kind j (r.index ν) X
      hμ (by simpa [X] using hX)
    have hmajorant : partialComparisonFormalMajorant F r kind 0 j (r.index ν) = β j :=
      partialComparison_requestFormalMajorant_eq F r kind 0 j ν
    rw [hmajorant] at hraw
    exact hraw
  have hpow : ∀ j ∈ Finset.range J, ‖h ^ j‖ ≤ wt j := by
    intro j hj
    have hjnat : j + 1 ≤ J := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hjreal : (j + 1 : ℝ) ≤ J := by exact_mod_cast hjnat
    have hden : W * (j + 1 : ℝ) ≤ W * (J : ℝ) :=
      mul_le_mul_of_nonneg_left hjreal hWpos.le
    have hdenpos : 0 < W * (j + 1 : ℝ) := mul_pos hWpos (by positivity)
    have hinv : 1 / (W * (J : ℝ)) ≤ 1 / (W * (j + 1 : ℝ)) :=
      one_div_le_one_div_of_le hdenpos hden
    have hratio : 2 / (W * (J : ℝ)) ≤ 2 / (W * (j + 1 : ℝ)) := by
      simpa [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
    rw [norm_pow]
    calc
      ‖h‖ ^ j ≤ (2 / (W * (j + 1 : ℝ))) ^ j :=
        pow_le_pow_left₀ (norm_nonneg h) (hh.trans hratio) _
      _ = wt j := by rfl
  have hcommon := partialComparisonBlockTailConstant_le_common F r
  have hC : partialComparisonBlockTailConstant F r kind 0 ≤
      partialComparisonCommonTailConstant F r := by
    cases kind with
    | false => exact hcommon.2.1
    | true => exact hcommon.1
  have hpm (j : ℕ) : partialComparisonFormalMajorant F r kind 0 j (r.index ν) = β j :=
    partialComparison_requestFormalMajorant_eq F r kind 0 j ν
  have hentrySummable := partialComparison_weightedEntryMajorant_bound F r W kind 0
    (r.index ν) (hindex ν) hC hW
  have hsumβ : Summable (fun j : ℕ => wt j * β j) := by
    have h := hentrySummable.1.congr fun j => by rw [hpm]
    simpa [wt] using h
  have hmode_nonneg (j : ℕ) :
      0 ≤ partialComparisonFormalModeMajorant F r j ν :=
    partialComparisonFormalModeMajorant_nonneg F r j ν
  have hmodeBound : ∀ j, β j ≤ partialComparisonFormalModeMajorant F r j ν := by
    intro j
    cases kind with
    | true =>
        dsimp [β, partialComparisonFormalModeMajorant]
        calc
          F.formalMajorant true r 0 j ν ≤
              F.formalMajorant true r 0 j ν + F.formalMajorant false r 0 j ν :=
            le_add_of_nonneg_right (F.formalMajorant_nonnegative false r 0 j ν)
          _ ≤ (F.formalMajorant true r 0 j ν + F.formalMajorant false r 0 j ν) +
              F.formalMajorant true r 1 j ν :=
            le_add_of_nonneg_right (F.formalMajorant_nonnegative true r 1 j ν)
    | false =>
        dsimp [β, partialComparisonFormalModeMajorant]
        calc
          F.formalMajorant false r 0 j ν ≤
              F.formalMajorant true r 0 j ν + F.formalMajorant false r 0 j ν :=
            le_add_of_nonneg_left (F.formalMajorant_nonnegative true r 0 j ν)
          _ ≤ (F.formalMajorant true r 0 j ν + F.formalMajorant false r 0 j ν) +
              F.formalMajorant true r 1 j ν :=
            le_add_of_nonneg_right (F.formalMajorant_nonnegative true r 1 j ν)
  have hsumMode : Summable (fun j : ℕ => wt j *
      partialComparisonFormalModeMajorant F r j ν) := by
    have htrue := partialComparison_weightedEntryMajorant_bound F r W true 0
      (r.index ν) (hindex ν) hcommon.1 hW
    have hfalse := partialComparison_weightedEntryMajorant_bound F r W false 0
      (r.index ν) (hindex ν) hcommon.2.1 hW
    have hderiv := partialComparison_weightedEntryMajorant_bound F r W true 1
      (r.index ν) (hindex ν) hcommon.2.2 hW
    have htrue' : Summable (fun j => wt j * F.formalMajorant true r 0 j ν) := by
      have hh := htrue.1.congr (fun j => by
        rw [partialComparison_requestFormalMajorant_eq])
      simpa [wt] using hh
    have hfalse' : Summable (fun j => wt j * F.formalMajorant false r 0 j ν) := by
      have hh := hfalse.1.congr (fun j => by
        rw [partialComparison_requestFormalMajorant_eq])
      simpa [wt] using hh
    have hderiv' : Summable (fun j => wt j * F.formalMajorant true r 1 j ν) := by
      have hh := hderiv.1.congr (fun j => by
        rw [partialComparison_requestFormalMajorant_eq])
      simpa [wt] using hh
    have hsum := (htrue'.add hfalse').add hderiv'
    simpa [wt, partialComparisonFormalModeMajorant, mul_add, add_mul, mul_assoc] using hsum
  have hsumBound : (∑' j : ℕ, wt j * β j) ≤ M := by
    dsimp [M, partialComparisonWeightedFormalMajorant, wt]
    exact hsumβ.tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_left (hmodeBound j) (hwt j)) hsumMode
  have hseries : residualPartialFamily T (residualFormalCoeffs S) kind J upper q R
      (r.index ν) x = ∑ j ∈ Finset.range J, h ^ j * residualFormalCoeffs S kind (r.index ν) j X := by
    simp [residualPartialFamily, X, h]
  rw [hseries]
  exact partialComparison_norm_truncatedSeries_le h
    (fun j => residualFormalCoeffs S kind (r.index ν) j X) β wt M hβ hwt hcoeff hpow
    hsumβ hsumBound

private lemma partialComparison_realFastPolynomial_scale {n : ℕ} (N : ℕ) (t : ℝ)
    (a : (Fin n → ℕ) → ℝ) :
    realFastPolynomial N (fun ν => t * a ν) = MvPolynomial.C t * realFastPolynomial N a := by
  dsimp [realFastPolynomial]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [MvPolynomial.C_mul_monomial]

private lemma partialComparisonCompositionLinear_scale {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (β δ : AdditiveFastIndex S → ℝ) (t : ℝ) (μ : AdditiveFastIndex S) :
    residualCompositionLinear S F β (fun ν => t * δ ν) μ =
      t * residualCompositionLinear S F β δ μ := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let A := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin (n + 1) =>
      if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else realFastPolynomial N β)
    (MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F))
  let D := realFastPolynomial N δ
  change (A * realFastPolynomial N (fun ν => t * δ ν)).coeff
      (Finsupp.equivFunOnFinite.symm μ) =
    t * (A * D).coeff (Finsupp.equivFunOnFinite.symm μ)
  rw [partialComparison_realFastPolynomial_scale N t δ]
  have hpoly : A * (MvPolynomial.C t * D) = MvPolynomial.C t * (A * D) := by ring
  rw [hpoly, MvPolynomial.coeff_C_mul]

private lemma partialComparisonDriftMajorant_scale_left {S : AdditiveBSpec}
    (β βc : AdditiveFastIndex S → ℝ) (t : ℝ) (μ : AdditiveFastIndex S) :
    residualDriftMajorant S (fun ν => t * β ν) βc μ =
      t * residualDriftMajorant S β βc μ := by
  let N := additiveFastDegree μ
  let A := realFastPolynomial N β
  let B := realFastPolynomial N βc
  change (realFastPolynomial N (fun ν => t * β ν) * B).coeff
      (Finsupp.equivFunOnFinite.symm μ) = t * (A * B).coeff
      (Finsupp.equivFunOnFinite.symm μ)
  rw [partialComparison_realFastPolynomial_scale N t β]
  have hpoly : (MvPolynomial.C t * A) * B = MvPolynomial.C t * (A * B) := by ring
  rw [hpoly, MvPolynomial.coeff_C_mul]

private lemma partialComparisonDriftMajorant_scale_right {S : AdditiveBSpec}
    (β βc : AdditiveFastIndex S → ℝ) (t : ℝ) (μ : AdditiveFastIndex S) :
    residualDriftMajorant S β (fun ν => t * βc ν) μ =
      t * residualDriftMajorant S β βc μ := by
  let N := additiveFastDegree μ
  let A := realFastPolynomial N β
  let B := realFastPolynomial N βc
  change (A * realFastPolynomial N (fun ν => t * βc ν)).coeff
      (Finsupp.equivFunOnFinite.symm μ) = t * (A * B).coeff
      (Finsupp.equivFunOnFinite.symm μ)
  rw [partialComparison_realFastPolynomial_scale N t βc]
  have hpoly : A * (MvPolynomial.C t * B) = MvPolynomial.C t * (A * B) := by ring
  rw [hpoly, MvPolynomial.coeff_C_mul]

private theorem partialComparisonForcedDifferenceBound_scale {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (J cauchy B0 B0c β βc β' : AdditiveFastIndex S → ℝ) (t : ℝ)
    (μ : AdditiveFastIndex S) :
    (residualForcedDifferenceBound S F J cauchy (fun ν => t * B0 ν)
      (fun ν => t * B0c ν) β βc β' μ).1 =
        t * (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' μ).1 ∧
    (residualForcedDifferenceBound S F J cauchy (fun ν => t * B0 ν)
      (fun ν => t * B0c ν) β βc β' μ).2 =
        t * (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' μ).2 := by
  classical
  induction μ using (wellFounded_lt (α := AdditiveFastIndex S)).induction with
  | h μ ih =>
      let b : AdditiveFastIndex S → ℝ × ℝ :=
        residualForcedDifferenceBound S F J cauchy B0 B0c β βc β'
      let bt : AdditiveFastIndex S → ℝ × ℝ :=
        residualForcedDifferenceBound S F J cauchy
          (fun ν => t * B0 ν) (fun ν => t * B0c ν) β βc β'
      let d : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (b ν).1 else 0
      let dc : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (b ν).2 else 0
      let dt : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (bt ν).1 else 0
      let dct : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (bt ν).2 else 0
      have hdt : dt = fun ν => t * d ν := by
        funext ν
        by_cases hν : ν < μ
        · simp [dt, d, hν, bt, b, ih ν hν]
        · simp [dt, d, hν]
      have hdct : dct = fun ν => t * dc ν := by
        funext ν
        by_cases hν : ν < μ
        · simp [dct, dc, hν, bt, b, ih ν hν]
        · simp [dct, dc, hν]
      have hbt := partialComparisonForcedDifferenceBound_fst F J cauchy
        (fun ν => t * B0 ν) (fun ν => t * B0c ν) β βc β' μ
      have hb := partialComparisonForcedDifferenceBound_fst F J cauchy
        B0 B0c β βc β' μ
      have hbtEq : bt = residualForcedDifferenceBound S F J cauchy
          (fun ν => t * B0 ν) (fun ν => t * B0c ν) β βc β' := rfl
      have hbEq : b = residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' := rfl
      rw [← hbtEq] at hbt
      rw [← hbEq] at hb
      change (bt μ).1 = if additiveImbalance S μ ≠ 0 then
        J μ * (t * B0 μ + residualCompositionLinear S F β dt μ +
          (cauchy μ * residualDriftMajorant S dt βc μ +
            residualDriftMajorant S β' dct μ)) else 0 at hbt
      change (b μ).1 = if additiveImbalance S μ ≠ 0 then
        J μ * (B0 μ + residualCompositionLinear S F β d μ +
          (cauchy μ * residualDriftMajorant S d βc μ +
            residualDriftMajorant S β' dc μ)) else 0 at hb
      rw [hdt, hdct, partialComparisonCompositionLinear_scale,
        partialComparisonDriftMajorant_scale_left,
        partialComparisonDriftMajorant_scale_right] at hbt
      have hfst : (bt μ).1 = t * (b μ).1 := by
        rw [hbt, hb]
        by_cases himbal : additiveImbalance S μ ≠ 0
        · simp only [if_pos himbal]
          ring
        · simp only [if_neg himbal]
          ring
      have hbtSnd := partialComparisonForcedDifferenceBound_snd F J cauchy
        (fun ν => t * B0 ν) (fun ν => t * B0c ν) β βc β' μ
      have hbSnd := partialComparisonForcedDifferenceBound_snd F J cauchy
        B0 B0c β βc β' μ
      rw [← hbtEq] at hbtSnd
      rw [← hbEq] at hbSnd
      change (bt μ).2 = if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
        t * B0c μ + residualCompositionLinear S F β dt μ else 0 at hbtSnd
      change (b μ).2 = if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
        B0c μ + residualCompositionLinear S F β d μ else 0 at hbSnd
      rw [hdt] at hbtSnd
      have hsnd : (bt μ).2 = t * (b μ).2 := by
        rw [hbtSnd, hbSnd]
        by_cases hbal : additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ
        · simp only [if_pos hbal]
          rw [partialComparisonCompositionLinear_scale]
          ring
        · simp only [if_neg hbal]
          ring
      exact ⟨hfst, hsnd⟩

private lemma partialComparison_summable_geometric_bound {n : ℕ}
    (A : (Fin n → ℕ) → ℝ) (hA : ∀ ν, 0 ≤ A ν)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hsum : Summable (fun ν => A ν * ρ ^ (∑ i, ν i))) :
    ∃ C Λ : ℝ, 0 ≤ C ∧ 0 < Λ ∧
      ∀ ν, A ν ≤ C * Λ ^ (∑ i, ν i) := by
  classical
  let C : ℝ := ∑' ν, A ν * ρ ^ (∑ i, ν i)
  have htermNonneg (ν : Fin n → ℕ) : 0 ≤ A ν * ρ ^ (∑ i, ν i) :=
    mul_nonneg (hA ν) (pow_nonneg hρ.le _)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact tsum_nonneg htermNonneg
  have hterm (ν : Fin n → ℕ) : A ν * ρ ^ (∑ i, ν i) ≤ C := by
    have h := hsum.sum_le_tsum ({ν} : Finset (Fin n → ℕ))
      (fun μ _ => htermNonneg μ)
    simpa [C] using h
  let Λ : ℝ := max (1 / ρ) 1
  have hΛ : 0 < Λ := by
    dsimp [Λ]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hInv : 1 / ρ ≤ Λ := by dsimp [Λ]; exact le_max_left _ _
  refine ⟨C, Λ, hC, hΛ, ?_⟩
  intro ν
  have hpowpos : 0 < ρ ^ (∑ i, ν i) := pow_pos hρ _
  have hdiv : A ν ≤ C / ρ ^ (∑ i, ν i) :=
    (le_div_iff₀ hpowpos).2 (by simpa [mul_comm] using hterm ν)
  have hpow : (1 / ρ) ^ (∑ i, ν i) ≤ Λ ^ (∑ i, ν i) :=
    pow_le_pow_left₀ (by positivity) hInv _
  calc
    A ν ≤ C / ρ ^ (∑ i, ν i) := hdiv
    _ = C * (1 / ρ) ^ (∑ i, ν i) := by
      rw [div_eq_mul_inv, ← inv_pow, one_div]
    _ ≤ C * Λ ^ (∑ i, ν i) :=
      mul_le_mul_of_nonneg_left hpow hC

private lemma partialComparison_halfPow_floor_bound {W x : ℝ} {J : ℕ}
    (hW : 0 < W) (hx : 0 ≤ x)
    (hfloor : x / W < (J : ℝ) + 1) :
    (1 / 2 : ℝ) ^ J ≤ 2 * Real.exp (-(Real.log 2 / W) * x) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    calc
      (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      _ = (Real.exp (Real.log 2))⁻¹ := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (-Real.log 2) := by rw [Real.exp_neg]
  have hpow : (1 / 2 : ℝ) ^ J = Real.exp (-(Real.log 2) * (J : ℝ)) := by
    rw [hhalf, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hscale : Real.log 2 * (x / W) = (Real.log 2 / W) * x := by
    field_simp [ne_of_gt hW]
  have harg : -(Real.log 2) * (J : ℝ) ≤ Real.log 2 -
      (Real.log 2 / W) * x := by
    have hmul := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add.mpr hfloor) hlog
    rw [mul_sub] at hmul
    nlinarith [hmul, hscale]
  have hexp : Real.exp (-(Real.log 2) * (J : ℝ)) ≤
      Real.exp (Real.log 2 - (Real.log 2 / W) * x) :=
    Real.exp_le_exp.mpr harg
  have hfactor : Real.exp (Real.log 2 - (Real.log 2 / W) * x) =
      2 * Real.exp (-(Real.log 2 / W) * x) := by
    calc
      Real.exp (Real.log 2 - (Real.log 2 / W) * x) =
          Real.exp (Real.log 2 + (-(Real.log 2 / W) * x)) := by congr 1 <;> ring
      _ = Real.exp (Real.log 2) * Real.exp (-(Real.log 2 / W) * x) :=
        Real.exp_add _ _
      _ = 2 * Real.exp (-(Real.log 2 / W) * x) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hpow]
  exact hexp.trans_eq hfactor

private lemma partialComparisonWeightedFormalMajorant_nonneg {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (r : AdditiveBTailRequest S) (W : ℝ)
    (hW : 4 * partialComparisonCommonTailConstant F r ≤ W)
    (ν : Fin r.dimension → ℕ) :
    0 ≤ partialComparisonWeightedFormalMajorant F r W ν := by
  have hK : 0 < partialComparisonCommonTailConstant F r := by
    dsimp [partialComparisonCommonTailConstant]
    have h0 := partialComparisonBlockTailConstant_ge_one F r true 0
    have h1 := partialComparisonBlockTailConstant_ge_one F r false 0
    have h2 := partialComparisonBlockTailConstant_ge_one F r true 1
    linarith
  have hWpos : 0 < W := by linarith
  unfold partialComparisonWeightedFormalMajorant
  apply tsum_nonneg
  intro j
  apply mul_nonneg
  · unfold partialComparisonOrderWeight
    exact pow_nonneg (div_nonneg (by norm_num) (mul_nonneg hWpos.le (by positivity))) _
  · exact partialComparisonFormalModeMajorant_nonneg F r j ν

private lemma partialComparison_requestMajorant_summable {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (r : AdditiveBTailRequest S)
    {f₀ : ℝ} (hf₀ : 0 < f₀) (hf₀T : f₀ ≤ T.fastRadius) :
    Summable (fun ν : Fin r.dimension → ℕ =>
      T.majorant (residualLeftPart (r.index ν)) (residualRightPart (r.index ν)) *
        f₀ ^ additiveFastDegree (r.index ν)) := by
  classical
  cases r with
  | left m =>
      change Summable (fun ν : Fin S.right.count → ℕ =>
        T.majorant (residualLeftPart (Fin.append m ν))
          (residualRightPart (Fin.append m ν)) * f₀ ^ additiveFastDegree (Fin.append m ν))
      let g : (Fin S.right.count → ℕ) → ℝ := fun ν =>
        f₀ ^ additiveFastDegree ν * T.majorant m ν
      have hg0 : ∀ ν, 0 ≤ g ν := by
        intro ν
        exact mul_nonneg (pow_nonneg hf₀.le _) (T.majorant_nonnegative m ν)
      have hgle : ∀ ν,
          g ν ≤ T.fastRadius ^ additiveFastDegree ν * T.majorant m ν := by
        intro ν
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hf₀.le hf₀T _) (T.majorant_nonnegative m ν)
      have hgsum : Summable g :=
        Summable.of_nonneg_of_le hg0 hgle (T.rows_summable m)
      have hscaled := hgsum.mul_left (f₀ ^ additiveFastDegree m)
      have hEq : (fun ν : Fin S.right.count → ℕ =>
          T.majorant (residualLeftPart (Fin.append m ν))
            (residualRightPart (Fin.append m ν)) * f₀ ^ additiveFastDegree (Fin.append m ν)) =
          fun ν => f₀ ^ additiveFastDegree m * g ν := by
        funext ν
        rw [partialComparison_leftPart_append, partialComparison_rightPart_append,
          partialComparison_degree_append]
        simp [g, pow_add, mul_assoc, mul_left_comm, mul_comm]
      exact hscaled.congr (fun ν => congrFun hEq.symm ν)
  | right n =>
      change Summable (fun ν : Fin S.left.count → ℕ =>
        T.majorant (residualLeftPart (Fin.append ν n))
          (residualRightPart (Fin.append ν n)) * f₀ ^ additiveFastDegree (Fin.append ν n))
      let g : (Fin S.left.count → ℕ) → ℝ := fun ν =>
        f₀ ^ additiveFastDegree ν * T.majorant ν n
      have hg0 : ∀ ν, 0 ≤ g ν := by
        intro ν
        exact mul_nonneg (pow_nonneg hf₀.le _) (T.majorant_nonnegative ν n)
      have hgle : ∀ ν,
          g ν ≤ T.fastRadius ^ additiveFastDegree ν * T.majorant ν n := by
        intro ν
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hf₀.le hf₀T _) (T.majorant_nonnegative ν n)
      have hgsum : Summable g :=
        Summable.of_nonneg_of_le hg0 hgle (T.columns_summable n)
      have hscaled := hgsum.mul_left (f₀ ^ additiveFastDegree n)
      have hEq : (fun ν : Fin S.left.count → ℕ =>
          T.majorant (residualLeftPart (Fin.append ν n))
            (residualRightPart (Fin.append ν n)) * f₀ ^ additiveFastDegree (Fin.append ν n)) =
          fun ν => f₀ ^ additiveFastDegree n * g ν := by
        funext ν
        rw [partialComparison_leftPart_append, partialComparison_rightPart_append,
          partialComparison_degree_append]
        simp [g, pow_add, add_comm, mul_assoc, mul_left_comm, mul_comm]
      exact hscaled.congr (fun ν => congrFun hEq.symm ν)

private lemma partialComparison_requestMajorant_summable_free {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (r : AdditiveBTailRequest S)
    {f₀ : ℝ} (hf₀ : 0 < f₀) (hf₀T : f₀ ≤ T.fastRadius) :
    Summable (fun ν : Fin r.dimension → ℕ =>
      T.majorant (residualLeftPart (r.index ν)) (residualRightPart (r.index ν)) *
        f₀ ^ additiveFastDegree ν) := by
  classical
  cases r with
  | left m =>
      change Summable (fun ν : Fin S.right.count → ℕ =>
        T.majorant (residualLeftPart (Fin.append m ν))
          (residualRightPart (Fin.append m ν)) * f₀ ^ additiveFastDegree ν)
      let g : (Fin S.right.count → ℕ) → ℝ := fun ν =>
        f₀ ^ additiveFastDegree ν * T.majorant m ν
      have hg0 : ∀ ν, 0 ≤ g ν := by
        intro ν
        exact mul_nonneg (pow_nonneg hf₀.le _) (T.majorant_nonnegative m ν)
      have hgle : ∀ ν,
          g ν ≤ T.fastRadius ^ additiveFastDegree ν * T.majorant m ν := by
        intro ν
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hf₀.le hf₀T _) (T.majorant_nonnegative m ν)
      have hsum : Summable g := Summable.of_nonneg_of_le hg0 hgle (T.rows_summable m)
      have hEq : (fun ν : Fin S.right.count → ℕ =>
          f₀ ^ additiveFastDegree ν * T.majorant m ν) =
          fun ν => T.majorant m ν * f₀ ^ additiveFastDegree ν := by
        funext ν
        ring
      have hsum' := hsum.congr (fun ν => congrFun hEq ν)
      have hEqParts : (fun ν : Fin S.right.count → ℕ =>
          T.majorant (residualLeftPart (Fin.append m ν))
            (residualRightPart (Fin.append m ν)) * f₀ ^ additiveFastDegree ν) =
          fun ν => T.majorant m ν * f₀ ^ additiveFastDegree ν := by
        funext ν
        simp [partialComparison_leftPart_append, partialComparison_rightPart_append]
      exact hsum'.congr (fun ν => congrFun hEqParts.symm ν)
  | right n =>
      change Summable (fun ν : Fin S.left.count → ℕ =>
        T.majorant (residualLeftPart (Fin.append ν n))
          (residualRightPart (Fin.append ν n)) * f₀ ^ additiveFastDegree ν)
      let g : (Fin S.left.count → ℕ) → ℝ := fun ν =>
        f₀ ^ additiveFastDegree ν * T.majorant ν n
      have hg0 : ∀ ν, 0 ≤ g ν := by
        intro ν
        exact mul_nonneg (pow_nonneg hf₀.le _) (T.majorant_nonnegative ν n)
      have hgle : ∀ ν,
          g ν ≤ T.fastRadius ^ additiveFastDegree ν * T.majorant ν n := by
        intro ν
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hf₀.le hf₀T _) (T.majorant_nonnegative ν n)
      have hsum : Summable g := Summable.of_nonneg_of_le hg0 hgle (T.columns_summable n)
      have hEq : (fun ν : Fin S.left.count → ℕ =>
          f₀ ^ additiveFastDegree ν * T.majorant ν n) =
          fun ν => T.majorant ν n * f₀ ^ additiveFastDegree ν := by
        funext ν
        ring
      have hsum' := hsum.congr (fun ν => congrFun hEq ν)
      have hEqParts : (fun ν : Fin S.left.count → ℕ =>
          T.majorant (residualLeftPart (Fin.append ν n))
            (residualRightPart (Fin.append ν n)) * f₀ ^ additiveFastDegree ν) =
          fun ν => T.majorant ν n * f₀ ^ additiveFastDegree ν := by
        funext ν
        simp [partialComparison_leftPart_append, partialComparison_rightPart_append]
      exact hsum'.congr (fun ν => congrFun hEqParts.symm ν)

/- Proof sketch (pattern of `residual_anchor_comparison`). `side := true` for `r = .left m`, `false`
for `.right n`; `B := residualRequestBlock r` and `K` from `residual_block_power_ratio r`;
`J₀` from `residual_square_difference T K`; `C Λ K₂` from `residual_partial_defect T F … r`.
Put `p' := min (T.geometry.padding / 2) (1 / 2)`, `P := p' / 2 * ‖w‖` (the closed square lies in
the ball of radius `p' ‖w‖`, `4 P ≤ ‖w‖`), `ro := min T.stateRadius F.ordinaryRadius`,
`W₁ := max Wlow (max (max 16 (16 K)) (4 K₂ + 4))` (also above what (2) needs), `J := residualOptimalOrder W₁ w ≥ 1`.
On the square `‖w‖ / 2 ≤ ‖σ‖`, so `K₂ J ≤ ‖σ‖` and `(K₂ J / ‖σ‖) ^ J ≤ 2^(-J) ≤ 2 exp (-(log 2 / W₁) ‖w‖)`.
(1) Inputs of `residual_square_difference` with `p, pc` the truncations of order `J`
(`residualPartialFamily T (residualFormalCoeffs S) true/false J`): parameter domain on the square
(`σ` in the polygon ⊆ domain, `a` in the box of `R` with radii `≤ T`'s, `u` within `ro`); lateral
arguments in the doubled formal box (`residual_formal_arguments_mem` with `ϱ := 2 F.profileRadius`,
`o := 2 F.ordinaryRadius`); analyticity of `p, pc` in `(σ, u)` (`F.analytic`, the analytic
logarithm); supports (`residualFormalCoeffs` vanishes at balanced transformation indices and at
drifts of zero charge or nonzero imbalance, `F.transform_support`, `F.drift_support`, `hF`);
bounds: `βp μ := Σ_{j} (2 / (W₁ (j+1)))^j β_j μ` with `β_j μ` the formal majorants of the block
(`F.formal_majorizes`, entries of state order `0`), and `β' μ` the same with the Cauchy factor
`1 / F.ordinaryRadius`; defects `Mres μ := 2 C Λ^|μ| exp (-(log 2 / W₁) ‖w‖)` from
`residual_partial_defect`.
(2) Geometric growth on the block, uniform in the point: `T.majorant` and `βp`, `β'` restricted to
the block are summable on `f₀ := min T.fastRadius F.fastRadius` (finitely many fixed-side parts;
`T.rows_summable` / `columns_summable`, `F.formal_tail_gevrey` with `Σ_j (2K/W₁)^j < ∞`), hence
`≤ C₁ Λ₁^|μ|`; `residualCompositionLinear_le_convolution` (field majorant geometric, `β 0 = 0`) and
the drift convolutions give a kernel `a'`, and `linear_recursion_geometric` bounds both forced
bounds (first: start values; second: `Mres`, which carries the factor `exp (-(log 2 / W₁) ‖w‖)`
linearly) by `C₂ Λ₂^|μ|` resp. `C₂ Λ₂^|μ| exp (-(log 2 / W₁) ‖w‖)`.
(3) At the centre the depth is `P`: the difference at `r.index ν` is
`≤ C₃ Λ₂^|ν| exp (-(a₀ ‖w‖))`, `a₀ := min (p' / 8) (log 2 / W₁)`, for `‖u - center‖ < ro / 4`
(inside every reservoir); it is also `≤ A ν := T.majorant + Σ_j (2/(W₁ (j+1)))^j β_j` (summable on
`f₀`, independent of the point). `exists_interpolated_majorant` gives `θ` and
`M ν := A ν ^ (1 - θ) (C₃ Λ₂^|ν|) ^ θ`, summable on `f₀ / 2`, `c := θ a₀`. -/
/-- For each kind and fixed-side request, the actual coefficients differ from the truncation of
the formal series at the optimal order `⌊‖w‖ / W₁⌋`, for some `W₁` above any prescribed `Wlow`, by summable majorants on half the smaller fast
radius times `exp (-(c ‖w‖))`, at points with `‖w‖ ≥ W₁` whose padded ball lies in the polygon,
for amplitudes in a formal fraction of the transformation's box and states within a quarter of the
smaller ordinary radius. Source: `06-additive.tex:562–694`. -/
theorem residual_partial_comparison {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (hFρ : 8 * F.profileRadius ≤ min S.profileRadius (1 / 2))
    (hFo : 8 * F.ordinaryRadius ≤ min S.parameterRadius S.stateRadius)
    (kind : Bool) (r : AdditiveBTailRequest S) {ρa ηa : ℝ} (hρa : 0 < ρa) (hρaT : ρa ≤ T.profileRadius)
    (hρaF : ρa * min S.profileRadius (1 / 4) < 2 * F.profileRadius * T.profileRadius)
    (hηa : 0 < ηa) (hηaT : ηa ≤ T.parameterRadius) (hηaF : ηa ≤ F.ordinaryRadius) (Wlow : ℝ) :
    ∃ (W₁ c : ℝ) (M : (Fin r.dimension → ℕ) → ℝ), 1 ≤ W₁ ∧ Wlow ≤ W₁ ∧ 0 < c ∧ (∀ ν, 0 ≤ M ν) ∧
      Summable (fun ν => M ν * (min T.fastRadius F.fastRadius / 2) ^ additiveFastDegree ν) ∧
      ∀ (upper : Bool) (q R : ℝ), T.geometry.threshold < q → 4 * q < R →
      ∀ (z w : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ),
      W₁ ≤ ‖w‖ → z ∈ T.geometry.innerRoom upper q R →
      Metric.ball w (min (T.geometry.padding / 2) (1 / 2) * ‖w‖) ⊆
        additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle T.geometry.tilt
          q R upper →
      a ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρa ηa R →
      ‖u - (S.stateCenter : ℂ)‖ < min T.stateRadius F.ordinaryRadius / 4 → ∀ ν,
        ‖residualCoefficientOf T kind upper q R (r.index ν) ((z, w, a), u) -
            residualPartialFamily T (residualFormalCoeffs S) kind (residualOptimalOrder W₁ w)
              upper q R (r.index ν) ((z, w, a), u)‖ ≤
          M ν * Real.exp (-(c * ‖w‖)) := by
  classical
  obtain ⟨K, hK, hpower, hdown, hindex⟩ := residual_block_power_ratio r
  let Tzero : AdditiveBResidualTransformation S := partialComparisonZeroOriginMajorant T
  obtain ⟨J₀, hJ₀, hSquareKernel⟩ := residual_square_difference Tzero K hK
  obtain ⟨Cdef, Λdef, K₂, hCdef, hΛdef, hK₂, hDefect⟩ :=
    residual_partial_defect Tzero F hF hFρ hFo r
  let Kformal : ℝ := partialComparisonCommonTailConstant F r
  have hKformal : 0 < Kformal := by
    dsimp [Kformal, partialComparisonCommonTailConstant]
    have h0 := partialComparisonBlockTailConstant_ge_one F r true 0
    have h1 := partialComparisonBlockTailConstant_ge_one F r false 0
    have h2 := partialComparisonBlockTailConstant_ge_one F r true 1
    linarith
  let W₁ : ℝ := max Wlow
    (max (max 16 (16 * K)) (max (4 * K₂ + 4) (4 * Kformal)))
  have hWlow : Wlow ≤ W₁ := by dsimp [W₁]; exact le_max_left _ _
  have hWouter : max (max 16 (16 * K)) (max (4 * K₂ + 4) (4 * Kformal)) ≤ W₁ := by
    dsimp [W₁]
    exact le_max_right Wlow _
  have hW16 : 16 ≤ W₁ := by
    calc
      16 ≤ max 16 (16 * K) := le_max_left _ _
      _ ≤ max (max 16 (16 * K)) (max (4 * K₂ + 4) (4 * Kformal)) := le_max_left _ _
      _ ≤ W₁ := hWouter
  have hW16K : 16 * K ≤ W₁ := by
    calc
      16 * K ≤ max 16 (16 * K) := le_max_right _ _
      _ ≤ max (max 16 (16 * K)) (max (4 * K₂ + 4) (4 * Kformal)) := le_max_left _ _
      _ ≤ W₁ := hWouter
  have hWK₂ : 4 * K₂ + 4 ≤ W₁ := by
    have h1 : 4 * K₂ + 4 ≤ max (4 * K₂ + 4) (4 * Kformal) := le_max_left _ _
    have h2 : max (4 * K₂ + 4) (4 * Kformal) ≤
        max (max 16 (16 * K)) (max (4 * K₂ + 4) (4 * Kformal)) :=
      le_max_right (max 16 (16 * K)) (max (4 * K₂ + 4) (4 * Kformal))
    exact h1.trans (h2.trans hWouter)
  have hWformal : 4 * Kformal ≤ W₁ := by
    have h1 : 4 * Kformal ≤ max (4 * K₂ + 4) (4 * Kformal) := le_max_right _ _
    have h2 : max (4 * K₂ + 4) (4 * Kformal) ≤
        max (max 16 (16 * K)) (max (4 * K₂ + 4) (4 * Kformal)) :=
      le_max_right (max 16 (16 * K)) (max (4 * K₂ + 4) (4 * Kformal))
    exact h1.trans (h2.trans hWouter)
  have hW₁ : 1 ≤ W₁ := by linarith [hW16]
  have hW₁pos : 0 < W₁ := lt_of_lt_of_le (by norm_num) hW₁
  have hTzero00 : Tzero.majorant 0 0 = 0 := by
    simp [Tzero, partialComparisonZeroOriginMajorant]
  let f₀ : ℝ := min T.fastRadius F.fastRadius
  have hf₀ : 0 < f₀ := by dsimp [f₀]; exact lt_min T.fastRadius_positive F.fastRadius_positive
  have hf₀T : f₀ ≤ T.fastRadius := by dsimp [f₀]; exact min_le_left _ _
  have hf₀F : f₀ ≤ F.fastRadius := by dsimp [f₀]; exact min_le_right _ _
  let ρβ : ℝ := min T.fastRadius (F.fastRadius / 2)
  have hρβ : 0 < ρβ := by
    dsimp [ρβ]
    exact lt_min T.fastRadius_positive (div_pos F.fastRadius_positive (by norm_num))
  have hρβT : ρβ ≤ T.fastRadius := by dsimp [ρβ]; exact min_le_left _ _
  have hρβF : ρβ ≤ F.fastRadius / 2 := by dsimp [ρβ]; exact min_le_right _ _
  let env : AdditiveFastIndex S → ℝ := partialComparisonTruncationEnvelope F r W₁
  have hEnv0 : ∀ μ, 0 ≤ env μ := by
    intro μ
    dsimp [env, partialComparisonTruncationEnvelope]
    unfold partialComparisonFastEnvelope
    split_ifs with hzero
    · exact le_rfl
    · exact div_nonneg (partialComparisonEnvelopeConstant_nonneg F r W₁ hWformal)
        (pow_nonneg F.fastRadius_positive.le _)
  have hEnvZero : env 0 = 0 := by
    simp [env, partialComparisonTruncationEnvelope, partialComparisonFastEnvelope]
  let B : Set (AdditiveFastIndex S) := residualRequestBlock r
  let β : AdditiveFastIndex S → ℝ := fun μ =>
    Tzero.majorant (residualLeftPart μ) (residualRightPart μ) + env μ
  let actualB : AdditiveFastIndex S → ℝ := fun μ =>
    if μ = 0 then 0 else partialComparisonActualMajorantBlock T r μ
  let envB : AdditiveFastIndex S → ℝ := fun μ => if μ ∈ B then env μ else 0
  let βB : AdditiveFastIndex S → ℝ := fun μ =>
    actualB μ + envB μ
  have hβ : ∀ μ, 0 ≤ β μ := by
    intro μ
    exact add_nonneg (Tzero.majorant_nonnegative _ _) (hEnv0 μ)
  have hEnvB : ∀ μ, 0 ≤ envB μ := by
    intro μ
    dsimp [envB]
    split_ifs with hμ
    · exact hEnv0 μ
    · exact le_rfl
  have hActualB : ∀ μ, 0 ≤ actualB μ := by
    intro μ
    dsimp [actualB]
    split_ifs with hμ
    · exact le_rfl
    · exact partialComparisonActualMajorantBlock_nonneg T r μ
  have hβB : ∀ μ, 0 ≤ βB μ := by
    intro μ
    exact add_nonneg (hActualB μ) (hEnvB μ)
  have h0B : (0 : AdditiveFastIndex S) ∈ B := by
    have hleft0 : residualLeftPart (0 : AdditiveFastIndex S) = 0 := by
      funext i
      rfl
    have hright0 : residualRightPart (0 : AdditiveFastIndex S) = 0 := by
      funext i
      rfl
    cases r with
    | left m =>
        change residualLeftPart (0 : AdditiveFastIndex S) ≤ m
        rw [hleft0]
        exact Pi.le_def.mpr fun i => Nat.zero_le (m i)
    | right n =>
        change residualRightPart (0 : AdditiveFastIndex S) ≤ n
        rw [hright0]
        exact Pi.le_def.mpr fun j => Nat.zero_le (n j)
  have hActualZero : actualB (0 : AdditiveFastIndex S) = 0 := by
    simp [actualB]
  have hβB0 : βB 0 = 0 := by
    change actualB 0 + envB 0 = 0
    rw [hActualZero]
    simp [envB, h0B, hEnvZero, B]
  have hβzero : β 0 = 0 := by
    have hleft0 : residualLeftPart (0 : AdditiveFastIndex S) = 0 := by
      funext i
      rfl
    have hright0 : residualRightPart (0 : AdditiveFastIndex S) = 0 := by
      funext i
      rfl
    change Tzero.majorant (residualLeftPart 0) (residualRightPart 0) + env 0 = 0
    rw [hleft0, hright0, hEnvZero]
    simp only [add_zero]
    exact hTzero00
  have hβlocal : ∀ μ ∈ B, ∀ ν, ν ≤ μ → β ν = βB ν := by
    intro μ hμ ν hνμ
    have hν : ν ∈ B := partialComparison_request_block_downward r μ ν hνμ hμ
    by_cases hνzero : ν = 0
    · subst ν
      change β (0 : AdditiveFastIndex S) = βB 0
      rw [hβzero, hβB0]
    · have hpartsZero : ¬ (residualLeftPart ν = 0 ∧ residualRightPart ν = 0) := by
        intro hparts
        have happend := partialComparison_reassemble_parts ν
        rw [hparts.1, hparts.2] at happend
        have hzeroappend :
            Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ) =
              (0 : AdditiveFastIndex S) := by
          ext i
          refine Fin.addCases (fun i => ?_) (fun j => ?_) i
          · simp [Fin.append]
          · simp [Fin.append]
        have hνeq : ν = 0 := by
          calc
            ν = Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ) :=
              happend.symm
            _ = 0 := hzeroappend
        exact hνzero hνeq
      have hmaj : Tzero.majorant (residualLeftPart ν) (residualRightPart ν) =
          T.majorant (residualLeftPart ν) (residualRightPart ν) := by
        change (if residualLeftPart ν = 0 ∧ residualRightPart ν = 0 then 0 else
          T.majorant (residualLeftPart ν) (residualRightPart ν)) = _
        simp [hpartsZero]
      have hνRequest : ν ∈ residualRequestBlock r := by simpa [B] using hν
      have hactual : actualB ν = Tzero.majorant
          (residualLeftPart ν) (residualRightPart ν) := by
        dsimp [actualB]
        rw [if_neg hνzero]
        simp [partialComparisonActualMajorantBlock, hνRequest, hmaj]
      simp [β, βB, envB, hν, hactual]
  have hActualSummable := partialComparisonActualMajorantBlock_summable T r
  have hActualBle (μ : AdditiveFastIndex S) :
      actualB μ ≤ partialComparisonActualMajorantBlock T r μ := by
    by_cases hzero : μ = 0
    · subst μ
      simp [actualB]
      exact partialComparisonActualMajorantBlock_nonneg T r 0
    · simp [actualB, hzero]
  have hActualRho : Summable (fun μ : AdditiveFastIndex S =>
      actualB μ * ρβ ^ additiveFastDegree μ) := by
    apply Summable.of_nonneg_of_le
      (fun μ => mul_nonneg (hActualB μ) (pow_nonneg hρβ.le _))
      (fun μ => by
        calc
          actualB μ * ρβ ^ additiveFastDegree μ ≤
              partialComparisonActualMajorantBlock T r μ * ρβ ^ additiveFastDegree μ :=
            mul_le_mul_of_nonneg_right (hActualBle μ) (pow_nonneg hρβ.le _)
          _ ≤ partialComparisonActualMajorantBlock T r μ * T.fastRadius ^ additiveFastDegree μ :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hρβ.le hρβT _) (partialComparisonActualMajorantBlock_nonneg T r μ))
      hActualSummable
  have hEnvSummable := partialComparisonTruncationEnvelope_summable F r W₁ hWformal
  have hEnvBRho : Summable (fun μ : AdditiveFastIndex S => envB μ *
      ρβ ^ additiveFastDegree μ) := by
    apply Summable.of_nonneg_of_le
      (fun μ => mul_nonneg (hEnvB μ) (pow_nonneg hρβ.le _))
      (fun μ => by
        dsimp [envB]
        split_ifs with hμ
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hρβ.le hρβF _) (hEnv0 μ)
        · have hnonneg : 0 ≤ partialComparisonTruncationEnvelope F r W₁ μ *
              (F.fastRadius / 2) ^ additiveFastDegree μ := by
            simpa [env] using mul_nonneg (hEnv0 μ)
              (pow_nonneg (div_nonneg F.fastRadius_positive.le (by norm_num)) _)
          simpa [envB, hμ] using hnonneg)
      hEnvSummable
  have hβBSummable : Summable (fun μ : AdditiveFastIndex S =>
      βB μ * ρβ ^ additiveFastDegree μ) := by
    have hsum := hActualRho.add hEnvBRho
    simpa [βB, add_mul] using hsum
  obtain ⟨Cβ, Λβ, hCβ, hΛβ, hβBgeom⟩ :=
    partialComparison_summable_geometric_bound βB hβB hρβ hβBSummable
  let side : Bool := partialComparisonRequestSide r
  let roState : ℝ := min T.stateRadius F.ordinaryRadius
  have hroStatePos : 0 < roState := by
    dsimp [roState]
    exact lt_min T.stateRadius_positive F.ordinaryRadius_positive
  let cauchy : AdditiveFastIndex S → ℝ := fun μ =>
    (2 : ℝ) ^ (residualSideDegree side μ + 2) / roState
  let Cc : ℝ := (2 : ℝ) ^ (partialComparisonRequestFixedDegree r + 2) / roState
  have hCc : 0 ≤ Cc := by
    dsimp [Cc]
    exact div_nonneg (pow_nonneg (by norm_num) _) hroStatePos.le
  have hcauchy : ∀ μ, 0 ≤ cauchy μ := by
    intro μ
    dsimp [cauchy]
    exact div_nonneg (pow_nonneg (by norm_num) _) hroStatePos.le
  have hCauchy : ∀ μ ∈ B, cauchy μ ≤ Cc := by
    intro μ hμ
    dsimp [cauchy, Cc, B, side]
    exact partialComparison_reservoir_cauchy_bound Tzero r hroStatePos μ hμ
  have hB0geom : ∀ μ ∈ B, β μ ≤ 1 * Cβ * Λβ ^ additiveFastDegree μ := by
    intro μ hμ
    have heq := hβlocal μ hμ μ le_rfl
    rw [heq]
    simpa [additiveFastDegree] using hβBgeom μ
  have hB0cgeom : ∀ μ ∈ B, (fun _ : AdditiveFastIndex S => (0 : ℝ)) μ ≤
      1 * Cβ * Λβ ^ additiveFastDegree μ := by
    intro μ hμ
    simp
    exact mul_nonneg hCβ (pow_nonneg hΛβ.le _)
  obtain ⟨Cside, Λside, hCside, hΛside, hsideGeom⟩ :=
    partialComparison_forcedPair_geometric Tzero r J₀ cauchy β βB β
      (fun _ => 0) hJ₀.le hcauchy hβ (fun _ => le_rfl) hβ hβB hβB0 hβlocal
      hρβ hβBSummable Cc hCc 1 Cβ Λβ (by norm_num) hCβ hΛβ hCauchy
      hB0geom hB0cgeom
  let Gdef : AdditiveFastIndex S → ℝ := fun μ =>
    2 * Cdef * Λdef ^ additiveFastDegree μ
  have hGdef : ∀ μ, 0 ≤ Gdef μ := by
    intro μ
    dsimp [Gdef]
    exact mul_nonneg (mul_nonneg (by norm_num) hCdef.le) (pow_nonneg hΛdef.le _)
  have hGdefGeom : ∀ μ ∈ B, Gdef μ ≤ 1 * (2 * Cdef) *
      Λdef ^ additiveFastDegree μ := by
    intro μ hμ
    have heq : Gdef μ = 1 * (2 * Cdef) * Λdef ^ additiveFastDegree μ := by
      dsimp [Gdef]
      ring
    exact heq.le
  obtain ⟨CdefPair, ΛdefPair, hCdefPair, hΛdefPair, hGdefGeom⟩ :=
    partialComparison_forcedPair_geometric Tzero r J₀ cauchy β βB Gdef Gdef
      hJ₀.le hcauchy hGdef hGdef hβ hβB hβB0 hβlocal hρβ hβBSummable Cc hCc
      1 (2 * Cdef) Λdef (by norm_num) (by linarith [hCdef]) hΛdef hCauchy
      hGdefGeom hGdefGeom
  let A : (Fin r.dimension → ℕ) → ℝ := fun ν =>
    T.majorant (residualLeftPart (r.index ν)) (residualRightPart (r.index ν)) +
      partialComparisonWeightedFormalMajorant F r W₁ ν
  have hA : ∀ ν, 0 ≤ A ν := by
    intro ν
    exact add_nonneg (T.majorant_nonnegative _ _)
      (partialComparisonWeightedFormalMajorant_nonneg F r W₁ hWformal ν)
  have hActualRequest := partialComparison_requestMajorant_summable_free T r hf₀ hf₀T
  have hFormalRequest := partialComparisonWeightedFormalMajorant_summable F r W₁ hWformal
  have hFormalAtF : ∀ ν, 0 ≤ partialComparisonWeightedFormalMajorant F r W₁ ν :=
    fun ν => partialComparisonWeightedFormalMajorant_nonneg F r W₁ hWformal ν
  have hFormalAtf₀ : Summable (fun ν : Fin r.dimension → ℕ =>
      partialComparisonWeightedFormalMajorant F r W₁ ν * f₀ ^ additiveFastDegree ν) := by
    apply Summable.of_nonneg_of_le
      (fun ν => mul_nonneg (hFormalAtF ν) (pow_nonneg hf₀.le _))
      (fun ν => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hf₀.le hf₀F _) (hFormalAtF ν)) hFormalRequest
  have hAsum : Summable (fun ν : Fin r.dimension → ℕ =>
      A ν * f₀ ^ additiveFastDegree ν) := by
    have hsum := hActualRequest.add hFormalAtf₀
    simpa [A, add_mul] using hsum
  let fixed : ℕ := partialComparisonRequestFixedDegree r
  let Λgeom : ℝ := max Λside ΛdefPair
  have hΛgeom : 0 < Λgeom := by
    dsimp [Λgeom]
    exact lt_of_lt_of_le hΛside (le_max_left _ _)
  have hΛsideBound : Λside ^ fixed ≤ max 1 (Λside ^ fixed) := le_max_right _ _
  have hΛdefBound : ΛdefPair ^ fixed ≤ max 1 (ΛdefPair ^ fixed) := le_max_right _ _
  have hΛsideFactor : 0 ≤ max 1 (Λside ^ fixed) :=
    le_trans (by norm_num) (le_max_left _ _)
  have hΛdefFactor : 0 ≤ max 1 (ΛdefPair ^ fixed) :=
    le_trans (by norm_num) (le_max_left _ _)
  have hΛsidePower (ν : Fin r.dimension → ℕ) :
      Λside ^ additiveFastDegree (r.index ν) ≤
        max 1 (Λside ^ fixed) * Λgeom ^ additiveFastDegree ν := by
    rw [partialComparison_requestIndex_degree]
    rw [pow_add]
    exact mul_le_mul hΛsideBound
      (pow_le_pow_left₀ hΛside.le (le_max_left _ _) _)
      (pow_nonneg hΛside.le _) hΛsideFactor
  have hΛdefPower (ν : Fin r.dimension → ℕ) :
      ΛdefPair ^ additiveFastDegree (r.index ν) ≤
        max 1 (ΛdefPair ^ fixed) * Λgeom ^ additiveFastDegree ν := by
    rw [partialComparison_requestIndex_degree]
    rw [pow_add]
    exact mul_le_mul hΛdefBound
      (pow_le_pow_left₀ hΛdefPair.le (le_max_right Λside ΛdefPair) _)
      (pow_nonneg hΛdefPair.le _) hΛdefFactor
  let Cgeom : ℝ := Cside * max 1 (Λside ^ fixed) +
    CdefPair * max 1 (ΛdefPair ^ fixed)
  have hCgeom : 0 ≤ Cgeom := by
    dsimp [Cgeom]
    positivity
  have hCgeomPos : 0 < Cgeom := by
    dsimp [Cgeom]
    have hmax : 1 ≤ max 1 (Λside ^ fixed) := le_max_left _ _
    have hterm : 0 < Cside * max 1 (Λside ^ fixed) :=
      mul_pos hCside (lt_of_lt_of_le (by norm_num) hmax)
    have hother : 0 ≤ CdefPair * max 1 (ΛdefPair ^ fixed) :=
      mul_nonneg hCdefPair.le (le_trans (by norm_num) (le_max_left _ _))
    exact lt_of_lt_of_le hterm (le_add_of_nonneg_right hother)
  let a₀ : ℝ := min (min (T.geometry.padding / 2) (1 / 2) / 16)
    (Real.log 2 / W₁)
  have ha₀ : 0 < a₀ := by
    dsimp [a₀]
    have hpad : 0 < min (T.geometry.padding / 2) (1 / 2) :=
      lt_min (by linarith [T.geometry.padding_positive]) (by norm_num)
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    exact lt_min (div_pos hpad (by norm_num)) (div_pos hlog hW₁pos)
  obtain ⟨θ, hθpos, hθle, hMsum, hInterp⟩ :=
    exists_interpolated_majorant A hA hf₀ hAsum Cgeom Λgeom a₀ hCgeom hΛgeom ha₀
  let c : ℝ := θ * a₀
  let M : (Fin r.dimension → ℕ) → ℝ := fun ν =>
    Real.rpow (A ν) (1 - θ) *
      Real.rpow (Cgeom * Λgeom ^ additiveFastDegree ν) θ
  refine ⟨W₁, c, M, hW₁, hWlow, mul_pos hθpos ha₀, ?_, ?_, ?_⟩
  · intro ν
    dsimp [M]
    apply mul_nonneg
    · exact Real.rpow_nonneg (hA ν) _
    · exact Real.rpow_nonneg
        (mul_nonneg hCgeom (pow_nonneg hΛgeom.le _)) _
  · simpa [M, f₀, additiveFastDegree] using hMsum
  · intro upper q R hq hR z w a u hw hz hball ha hu ν
    have hwpos : 0 < ‖w‖ := by
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (hW₁.trans hw)
    let J : ℕ := residualOptimalOrder W₁ w
    obtain ⟨hJone, hWJ, hfloor⟩ := partialComparisonOptimalOrder_spec hW₁pos hw
    have hJone' : 1 ≤ J := by simpa [J] using hJone
    have hWJ' : W₁ * (J : ℝ) ≤ ‖w‖ := by simpa [J] using hWJ
    have hfloor' : ‖w‖ / W₁ < (J : ℝ) + 1 := by simpa [J] using hfloor
    let ro : ℝ := min T.stateRadius F.ordinaryRadius
    have hropos : 0 < ro := by
      dsimp [ro]
      exact lt_min T.stateRadius_positive F.ordinaryRadius_positive
    have hroT : ro ≤ T.stateRadius := by dsimp [ro]; exact min_le_left _ _
    have hroF : ro ≤ F.ordinaryRadius := by dsimp [ro]; exact min_le_right _ _
    have huro : ‖u - (S.stateCenter : ℂ)‖ < ro := by
      dsimp [ro]
      have hmin : 0 < min T.stateRadius F.ordinaryRadius :=
        lt_min T.stateRadius_positive F.ordinaryRadius_positive
      linarith
    let pad : ℝ := min (T.geometry.padding / 2) (1 / 2)
    have hpadpos : 0 < pad := by
      dsimp [pad]
      exact lt_min (by linarith [T.geometry.padding_positive]) (by norm_num)
    have hpadle : pad ≤ 1 := by
      dsimp [pad]
      exact le_trans (min_le_right _ _) (by norm_num)
    let P : ℝ := pad / 4 * ‖w‖
    have hP : 0 < P := by dsimp [P]; positivity
    have h4P : 4 * P ≤ ‖w‖ := by
      calc
        4 * P = pad * ‖w‖ := by dsimp [P]; ring
        _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hpadle (norm_nonneg w)
        _ = ‖w‖ := by ring
    have h2P : 2 * P < pad * ‖w‖ := by
      dsimp [P]
      nlinarith [mul_pos hpadpos hwpos]
    have h2P' : 2 * P < min (Tzero.geometry.padding / 2) (1 / 2) * ‖w‖ := by
      change 2 * P < pad * ‖w‖
      exact h2P
    have hSquareData : ∀ σ ∈ residualSquare w P, ∀ u' : ℂ,
        ‖u' - (S.stateCenter : ℂ)‖ < ro →
        (((z, σ, a), u') ∈ additiveBParameterDomain Tzero.geometry S Tzero.profileRadius
          Tzero.parameterRadius Tzero.stateRadius upper q R ∧
          additiveBFormalArguments Tzero.geometry S upper q R ((z, σ, a), u') ∈
            additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius)) := by
      intro σ hσ u' hu'
      have hdata := partialComparison_square_data Tzero F hq hR hρa hρaT hρaF hηaT hηaF
        hroT hroF hz hball ha u' hu' hP h2P'
      exact hdata σ hσ
    have hW₁Jpos : 0 < W₁ * (J : ℝ) := by
      exact mul_pos hW₁pos (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hJone'))
    have hK₂ratio : K₂ / W₁ ≤ 1 / 4 := by
      apply (div_le_iff₀ hW₁pos).2
      linarith [hWK₂]
    have hK₂nonneg : 0 ≤ K₂ := by linarith [hK₂]
    have hK₂J : K₂ * (J : ℝ) ≤ ‖w‖ / 4 := by
      calc
        K₂ * (J : ℝ) = (K₂ / W₁) * (W₁ * (J : ℝ)) := by
          field_simp [ne_of_gt hW₁pos]
        _ ≤ (K₂ / W₁) * ‖w‖ :=
          mul_le_mul_of_nonneg_left hWJ' (div_nonneg hK₂nonneg hW₁pos.le)
        _ ≤ (1 / 4) * ‖w‖ :=
          mul_le_mul_of_nonneg_right hK₂ratio (norm_nonneg w)
        _ = ‖w‖ / 4 := by ring
    let E : ℝ := Real.exp (-(Real.log 2 / W₁) * ‖w‖)
    have hEpos : 0 < E := by dsimp [E]; exact Real.exp_pos _
    have hhalf := partialComparison_halfPow_floor_bound hW₁pos (norm_nonneg w) hfloor'
    let Mres : AdditiveFastIndex S → ℝ := fun μ => E * Gdef μ
    have hMres : ∀ μ, 0 ≤ Mres μ := by
      intro μ
      exact mul_nonneg hEpos.le (hGdef μ)
    have hwSquare : w ∈ residualSquare w P := by
      change |(w - w).re| ≤ P ∧ |(w - w).im| ≤ P
      constructor <;> simpa using hP.le
    have hpointdata := hSquareData w hwSquare u huro
    have hpointDomain := hpointdata.1
    have hpointBox4 := hpointdata.2
    let p : AdditiveResidualCoefficients S :=
      residualPartialFamily Tzero (residualFormalCoeffs S) true J upper q R
    let pc : AdditiveResidualCoefficients S :=
      residualPartialFamily Tzero (residualFormalCoeffs S) false J upper q R
    have hzDomain : z ∈ Tzero.geometry.domain upper q R := by
      change z ∈ additivePolygon Tzero.geometry.factor Tzero.geometry.slope
        Tzero.geometry.obstacle Tzero.geometry.tilt q R upper ∧ _ ∧ _ at hz
      unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
      exact Or.inl (Or.inl hz.1)
    have hσdomain : ∀ σ ∈ residualSquare w P,
        σ ∈ Tzero.geometry.domain upper q R := by
      intro σ hσ
      have hσball : σ ∈ Metric.ball w (pad * ‖w‖) :=
        partialComparison_square_mem_ball hσ h2P
      have hσball' : σ ∈ Metric.ball w
          (min (T.geometry.padding / 2) (1 / 2) * ‖w‖) := by
        simpa [pad] using hσball
      have hσpoly := hball hσball'
      unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
      exact Or.inl (Or.inl hσpoly)
    have hbox2 : ∀ σ ∈ residualSquare w P, ∀ u' : ℂ,
        ‖u' - (S.stateCenter : ℂ)‖ < ro →
        additiveBFormalArguments Tzero.geometry S upper q R ((z, σ, a), u') ∈
          additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius) := by
      intro σ hσ u' hu'
      exact residual_formal_arguments_mem (T := Tzero)
        (ϱ := 2 * F.profileRadius) (o := 2 * F.ordinaryRadius)
        hq hR hρa hρaT hηaT hroT hρaF
        (le_trans hηaF (by nlinarith [F.ordinaryRadius_positive]))
        (le_trans hroF (by nlinarith [F.ordinaryRadius_positive]))
        hz (hσdomain σ hσ) ha hu'
    have hσnormlower : ∀ σ ∈ residualSquare w P, ‖w‖ / 2 ≤ ‖σ‖ := by
      intro σ hσ
      have htriangle := partialComparison_norm_square_lower hσ
      have h2Pdiv : 2 * P ≤ ‖w‖ / 2 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        nlinarith only [h4P]
      have hstep : ‖σ‖ + 2 * P ≤ ‖σ‖ + ‖w‖ / 2 :=
        add_le_add (le_refl _) h2Pdiv
      have haux : ‖w‖ ≤ ‖σ‖ + ‖w‖ / 2 := htriangle.trans hstep
      linarith only [haux]
    have hσnormpos : ∀ σ ∈ residualSquare w P, 0 < ‖σ‖ := by
      intro σ hσ
      exact lt_of_lt_of_le (by positivity) (hσnormlower σ hσ)
    have hExpBound : ∀ σ ∈ residualSquare w P,
        ‖Complex.exp (-Tzero.geometry.logarithm upper q R σ)‖ ≤ 2 / (W₁ * (J : ℝ)) := by
      intro σ hσ
      have hexp : Complex.exp (-Tzero.geometry.logarithm upper q R σ) = σ⁻¹ := by
        calc
          Complex.exp (-Tzero.geometry.logarithm upper q R σ) =
              (Complex.exp (Tzero.geometry.logarithm upper q R σ))⁻¹ := by
                rw [Complex.exp_neg]
          _ = σ⁻¹ := by
                rw [Tzero.geometry.exponential upper q R σ hq hR (hσdomain σ hσ)]
      have hnorm : ‖Complex.exp (-Tzero.geometry.logarithm upper q R σ)‖ =
          1 / ‖σ‖ := by
        rw [hexp, norm_inv]
        simp [one_div]
      have hratio : 1 / ‖σ‖ ≤ 2 / (W₁ * (J : ℝ)) := by
        apply (div_le_div_iff₀ (hσnormpos σ hσ) hW₁Jpos).2
        have htwoσ : ‖w‖ ≤ 2 * ‖σ‖ := by
          calc
            ‖w‖ = 2 * (‖w‖ / 2) := by ring
            _ ≤ 2 * ‖σ‖ :=
              mul_le_mul_of_nonneg_left (hσnormlower σ hσ) (by norm_num)
        have hcross : 1 * (W₁ * (J : ℝ)) ≤ 2 * ‖σ‖ := by
          simpa using hWJ'.trans htwoσ
        exact hcross
      rw [hnorm]
      exact hratio
    have hAnalytic : ∀ μ, ∀ σ ∈ residualSquare w P, ∀ u' : ℂ,
        ‖u' - (S.stateCenter : ℂ)‖ < ro →
        AnalyticAt ℂ (fun y => p μ ((z, y.1, a), y.2)) (σ, u') ∧
        AnalyticAt ℂ (fun y => pc μ ((z, y.1, a), y.2)) (σ, u') := by
      intro μ σ hσ u' hu'
      have hdata := hSquareData σ hσ u' hu'
      constructor
      · simpa [p] using partialComparisonPartialFamily_analyticAt Tzero F hF hq hR hzDomain
          (hσdomain σ hσ) hdata.2 true J μ
      · simpa [pc] using partialComparisonPartialFamily_analyticAt Tzero F hF hq hR hzDomain
          (hσdomain σ hσ) hdata.2 false J μ
    have hsupport : ∀ μ, ∀ σ ∈ residualSquare w P, ∀ u' : ℂ,
        ‖u' - (S.stateCenter : ℂ)‖ < ro →
        (additiveImbalance S μ = 0 → p μ ((z, σ, a), u') = 0) ∧
        (additiveLeftCharge S μ = 0 ∨ additiveImbalance S μ ≠ 0 →
          pc μ ((z, σ, a), u') = 0) := by
      intro μ σ hσ u' hu'
      simpa [p, pc] using partialComparisonPartialFamily_support Tzero F hF J upper q R μ
        ((z, σ, a), u')
    have hbound : ∀ μ ∈ B, ∀ σ ∈ residualSquare w P, ∀ u' : ℂ,
        ‖u' - (S.stateCenter : ℂ)‖ < ro →
        ‖p μ ((z, σ, a), u')‖ ≤ env μ ∧
        ‖pc μ ((z, σ, a), u')‖ ≤ env μ ∧
        ‖deriv (fun v => p μ ((z, σ, a), v)) u'‖ ≤ β μ := by
      intro μ hμ σ hσ u' hu'
      have hμ' : μ ∈ residualRequestBlock r := by simpa [B] using hμ
      have hdata := hSquareData σ hσ u' hu'
      have hbounds := partialComparisonPartialFamily_bounds Tzero F hF r W₁ J upper q R
        z σ a u' μ hμ' hdata.2 hWformal hJone' (hExpBound σ hσ)
      rcases hbounds with ⟨hp, hpc, hderiv⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [p] using hp
      · simpa [pc] using hpc
      · calc
          ‖deriv (fun v => p μ ((z, σ, a), v)) u'‖ ≤ env μ := by simpa [p] using hderiv
          _ ≤ β μ := by
            dsimp [β]
            calc
              env μ ≤ env μ + Tzero.majorant (residualLeftPart μ) (residualRightPart μ) :=
                le_add_of_nonneg_right (Tzero.majorant_nonnegative _ _)
              _ = Tzero.majorant (residualLeftPart μ) (residualRightPart μ) + env μ := by ring
    have hK₂leσ : ∀ σ ∈ residualSquare w P, K₂ * (J : ℝ) ≤ ‖σ‖ := by
      intro σ hσ
      have hquarter : ‖w‖ / 4 ≤ ‖w‖ / 2 := by
        nlinarith only [norm_nonneg w]
      exact hK₂J.trans (hquarter.trans (hσnormlower σ hσ))
    have hratioPow : ∀ σ ∈ residualSquare w P,
        ((K₂ * (J : ℝ)) / ‖σ‖) ^ J ≤ (1 / 2 : ℝ) ^ J := by
      intro σ hσ
      have hratio0 : 0 ≤ (K₂ * (J : ℝ)) / ‖σ‖ :=
        div_nonneg (mul_nonneg hK₂nonneg (Nat.cast_nonneg _)) (hσnormpos σ hσ).le
      have hratioHalf : (K₂ * (J : ℝ)) / ‖σ‖ ≤ 1 / 2 := by
        apply (div_le_iff₀ (hσnormpos σ hσ)).2
        have hdouble : 2 * (K₂ * (J : ℝ)) ≤ ‖σ‖ := by
          calc
            2 * (K₂ * (J : ℝ)) ≤ 2 * (‖w‖ / 4) :=
              mul_le_mul_of_nonneg_left hK₂J (by norm_num)
            _ = ‖w‖ / 2 := by ring
            _ ≤ ‖σ‖ := hσnormlower σ hσ
        nlinarith only [hdouble]
      exact pow_le_pow_left₀ hratio0 hratioHalf J
    have hErrorScale : ∀ μ σ, σ ∈ residualSquare w P →
        Cdef * Λdef ^ additiveFastDegree μ *
            ((K₂ * (J : ℝ)) / ‖σ‖) ^ J ≤ Mres μ := by
      intro μ σ hσ
      calc
        Cdef * Λdef ^ additiveFastDegree μ *
            ((K₂ * (J : ℝ)) / ‖σ‖) ^ J ≤
          Cdef * Λdef ^ additiveFastDegree μ * (1 / 2 : ℝ) ^ J :=
            mul_le_mul_of_nonneg_left (hratioPow σ hσ)
              (mul_nonneg hCdef.le (pow_nonneg hΛdef.le _))
        _ ≤ Cdef * Λdef ^ additiveFastDegree μ *
              (2 * Real.exp (-(Real.log 2 / W₁) * ‖w‖)) :=
            mul_le_mul_of_nonneg_left hhalf
              (mul_nonneg hCdef.le (pow_nonneg hΛdef.le _))
        _ = Mres μ := by
              dsimp [Mres, E, Gdef]
              ring
    have hderive : ∀ μ ∈ B, additiveImbalance S μ ≠ 0 →
        ∀ σ ∈ residualSquare w P, ∀ u' : ℂ,
          ‖u' - (S.stateCenter : ℂ)‖ < ro →
          ∃ ρ, ‖ρ‖ ≤ Mres μ ∧
            HasDerivAt (fun w' => p μ ((z, w', a), u'))
              (additiveBCompositionCoefficient Tzero.geometry S upper q R p μ ((z, σ, a), u') -
                additiveBDriftProduct S p pc μ ((z, σ, a), u') -
                ((additiveImbalance S μ : ℂ) *
                    (1 + lateralSlowProfiles Tzero.geometry S.slow upper q R (z, σ, a)
                      (Fin.last S.slow.count)) +
                  (additiveFastPower S μ : ℂ) / σ) * p μ ((z, σ, a), u') + ρ) σ := by
      intro μ hμ himbal σ hσ u' hu'
      have hμ' : μ ∈ residualRequestBlock r := by simpa [B] using hμ
      have hD := hDefect J hJone' upper q R hq hR μ hμ' z σ a u'
        (hσdomain σ hσ) (hK₂leσ σ hσ) (hbox2 σ hσ u' hu')
      rcases hD.1 himbal with ⟨ρ, hρ, hh⟩
      refine ⟨ρ, ?_, ?_⟩
      · exact hρ.trans (hErrorScale μ σ hσ)
      · simpa [p, pc] using hh
    have hbalanced : ∀ μ ∈ B, additiveImbalance S μ = 0 →
        0 < additiveLeftCharge S μ → ∀ σ ∈ residualSquare w P, ∀ u' : ℂ,
        ‖u' - (S.stateCenter : ℂ)‖ < ro →
        ‖pc μ ((z, σ, a), u') -
          additiveBCompositionCoefficient Tzero.geometry S upper q R p μ ((z, σ, a), u')‖ ≤
          Mres μ := by
      intro μ hμ himbal hcharge σ hσ u' hu'
      have hμ' : μ ∈ residualRequestBlock r := by simpa [B] using hμ
      have hD := hDefect J hJone' upper q R hq hR μ hμ' z σ a u'
        (hσdomain σ hσ) (hK₂leσ σ hσ) (hbox2 σ hσ u' hu')
      have hraw := hD.2 himbal hcharge
      have hraw' : ‖pc μ ((z, σ, a), u') -
          additiveBCompositionCoefficient Tzero.geometry S upper q R p μ ((z, σ, a), u')‖ ≤
          Cdef * Λdef ^ additiveFastDegree μ * ((K₂ * (J : ℝ)) / ‖σ‖) ^ J := by
        simpa [p, pc] using hraw
      exact hraw'.trans (hErrorScale μ σ hσ)
    have hSquareEstimate := hSquareKernel side B hdown hpower upper q R hq hR z w a P ro
      hP h4P (hW16K.trans hw) hropos hroT
      (fun σ hσ u' hu' => (hSquareData σ hσ u' hu').1)
      p pc env β Mres hEnv0 hβ hMres hAnalytic hsupport hbound hderive hbalanced
    let μ : AdditiveFastIndex S := r.index ν
    let x : AdditiveBPoint S := ((z, w, a), u)
    have hμB : μ ∈ B := by simpa [μ, B] using hindex ν
    have huQuarter : ‖u - (S.stateCenter : ℂ)‖ < ro / 4 := by
      simpa [ro] using hu
    have hReservoir : ‖u - (S.stateCenter : ℂ)‖ <
        residualStateReservoir ro (residualSideDegree side μ) := by
      have hpowpos : 0 < (1 / 2 : ℝ) ^ (residualSideDegree side μ) :=
        pow_pos (by norm_num) _
      have hgap : ro / 4 < residualStateReservoir ro (residualSideDegree side μ) := by
        unfold residualStateReservoir
        have hmul : 0 < (ro / 4) * (1 / 2 : ℝ) ^ (residualSideDegree side μ) :=
          mul_pos (by positivity) hpowpos
        nlinarith only [hmul]
      exact huQuarter.trans hgap
    let bSide : AdditiveFastIndex S → ℝ × ℝ :=
      residualForcedDifferenceBound S (residualFieldMajorant S) (fun _ => J₀)
        cauchy β (fun _ => 0) β β β
    let bDef : AdditiveFastIndex S → ℝ × ℝ :=
      residualForcedDifferenceBound S (residualFieldMajorant S) (fun _ => J₀)
        cauchy Gdef Gdef β β β
    let bDefScaled : AdditiveFastIndex S → ℝ × ℝ :=
      residualForcedDifferenceBound S (residualFieldMajorant S) (fun _ => J₀)
        cauchy Mres Mres β β β
    have hSquareAtCenter := hSquareEstimate μ hμB w hwSquare u hReservoir kind
    have hSquareCenter :
        ‖residualCoefficientOf Tzero kind upper q R μ x -
            (if kind then p else pc) μ x‖ ≤
          (if kind then (bSide μ).1 else (bSide μ).2) * Real.exp (-(P / 4)) +
            (if kind then (bDefScaled μ).1 else (bDefScaled μ).2) := by
      by_cases hk : kind
      · simpa [hk, bSide, bDefScaled, cauchy, roState, ro, side, β, env, Mres, Gdef,
          x, residualSquareDepth] using hSquareAtCenter
      · simpa [hk, bSide, bDefScaled, cauchy, roState, ro, side, β, env, Mres, Gdef,
          x, residualSquareDepth] using hSquareAtCenter
    have hbSideNNraw := partialComparisonForcedDifferenceBound_nonneg
      (residualFieldMajorant S) (partialComparison_residualFieldMajorant_nonneg S)
      (fun _ => J₀) cauchy β (fun _ => 0) β β β (fun _ => hJ₀.le) hcauchy
      hβ (fun _ => le_rfl) hβ hβ hβ μ
    have hbSideNN : 0 ≤ (bSide μ).1 ∧ 0 ≤ (bSide μ).2 := by
      simpa [bSide] using hbSideNNraw
    have hbDefNNraw := partialComparisonForcedDifferenceBound_nonneg
      (residualFieldMajorant S) (partialComparison_residualFieldMajorant_nonneg S)
      (fun _ => J₀) cauchy Gdef Gdef β β β (fun _ => hJ₀.le) hcauchy
      hGdef hGdef hβ hβ hβ μ
    have hbDefNN : 0 ≤ (bDef μ).1 ∧ 0 ≤ (bDef μ).2 := by
      simpa [bDef] using hbDefNNraw
    have hscalePair := partialComparisonForcedDifferenceBound_scale
      (residualFieldMajorant S) (fun _ => J₀) cauchy Gdef Gdef β β β E μ
    have hscalePair' : (bDefScaled μ).1 = E * (bDef μ).1 ∧
        (bDefScaled μ).2 = E * (bDef μ).2 := by
      simpa [bDefScaled, bDef, Mres] using hscalePair
    have hbDefScaledNN : 0 ≤ (bDefScaled μ).1 ∧ 0 ≤ (bDefScaled μ).2 := by
      rw [hscalePair'.1, hscalePair'.2]
      exact ⟨mul_nonneg hEpos.le hbDefNN.1, mul_nonneg hEpos.le hbDefNN.2⟩
    have hSidePairGeom : (bSide μ).1 + (bSide μ).2 ≤
        Cside * Λside ^ additiveFastDegree μ := by
      have h := hsideGeom μ hμB
      simpa [bSide, one_mul] using h
    have hDefPairGeom : (bDef μ).1 + (bDef μ).2 ≤
        CdefPair * ΛdefPair ^ additiveFastDegree μ := by
      have h := hGdefGeom μ hμB
      simpa [bDef, one_mul] using h
    have hSide₁ : (bSide μ).1 ≤ Cside * Λside ^ additiveFastDegree μ := by
      exact (le_add_of_nonneg_right hbSideNN.2).trans hSidePairGeom
    have hSide₂ : (bSide μ).2 ≤ Cside * Λside ^ additiveFastDegree μ := by
      exact (le_add_of_nonneg_left hbSideNN.1).trans hSidePairGeom
    have hDef₁ : (bDef μ).1 ≤ CdefPair * ΛdefPair ^ additiveFastDegree μ := by
      exact (le_add_of_nonneg_right hbDefNN.2).trans hDefPairGeom
    have hDef₂ : (bDef μ).2 ≤ CdefPair * ΛdefPair ^ additiveFastDegree μ := by
      exact (le_add_of_nonneg_left hbDefNN.1).trans hDefPairGeom
    have hSideSelected : (if kind then (bSide μ).1 else (bSide μ).2) ≤
        Cside * Λside ^ additiveFastDegree μ := by
      by_cases hk : kind
      · simpa [hk] using hSide₁
      · simpa [hk] using hSide₂
    have hDefSelected : (if kind then (bDefScaled μ).1 else (bDefScaled μ).2) ≤
        E * (CdefPair * ΛdefPair ^ additiveFastDegree μ) := by
      by_cases hk : kind
      · rw [if_pos hk, hscalePair'.1]
        exact mul_le_mul_of_nonneg_left hDef₁ hEpos.le
      · rw [if_neg hk, hscalePair'.2]
        exact mul_le_mul_of_nonneg_left hDef₂ hEpos.le
    let CsideFixed : ℝ := Cside * max 1 (Λside ^ fixed)
    let CdefFixed : ℝ := CdefPair * max 1 (ΛdefPair ^ fixed)
    have hCsideFixed : 0 ≤ CsideFixed := by
      dsimp [CsideFixed]
      exact mul_nonneg hCside.le (le_trans (by norm_num) (le_max_left _ _))
    have hCdefFixed : 0 ≤ CdefFixed := by
      dsimp [CdefFixed]
      exact mul_nonneg hCdefPair.le (le_trans (by norm_num) (le_max_left _ _))
    have hSideSelectedIndex : (if kind then (bSide μ).1 else (bSide μ).2) ≤
        CsideFixed * Λgeom ^ additiveFastDegree ν := by
      calc
        (if kind then (bSide μ).1 else (bSide μ).2) ≤
            Cside * Λside ^ additiveFastDegree μ := hSideSelected
        _ ≤ Cside * (max 1 (Λside ^ fixed) * Λgeom ^ additiveFastDegree ν) :=
          mul_le_mul_of_nonneg_left (hΛsidePower ν) hCside.le
        _ = CsideFixed * Λgeom ^ additiveFastDegree ν := by
          dsimp [CsideFixed]
          ring
    have hDefSelectedIndex : (if kind then (bDefScaled μ).1 else (bDefScaled μ).2) ≤
        E * (CdefFixed * Λgeom ^ additiveFastDegree ν) := by
      have hbase : CdefPair * ΛdefPair ^ additiveFastDegree μ ≤
          CdefPair * (max 1 (ΛdefPair ^ fixed) * Λgeom ^ additiveFastDegree ν) :=
        mul_le_mul_of_nonneg_left (hΛdefPower ν) hCdefPair.le
      calc
        (if kind then (bDefScaled μ).1 else (bDefScaled μ).2) ≤
            E * (CdefPair * ΛdefPair ^ additiveFastDegree μ) := hDefSelected
        _ ≤ E * (CdefPair * (max 1 (ΛdefPair ^ fixed) * Λgeom ^ additiveFastDegree ν)) :=
          mul_le_mul_of_nonneg_left hbase hEpos.le
        _ = E * (CdefFixed * Λgeom ^ additiveFastDegree ν) := by
          dsimp [CdefFixed]
          ring
    have hpadOrder : a₀ ≤ pad / 16 := by dsimp [a₀]; exact min_le_left _ _
    have hlogOrder : a₀ ≤ Real.log 2 / W₁ := by dsimp [a₀]; exact min_le_right _ _
    have hPquarter : P / 4 = pad / 16 * ‖w‖ := by dsimp [P]; ring
    have hExpSide : Real.exp (-(P / 4)) ≤ Real.exp (-(a₀ * ‖w‖)) := by
      apply Real.exp_le_exp.mpr
      rw [hPquarter]
      have hmul := mul_le_mul_of_nonneg_right hpadOrder (norm_nonneg w)
      nlinarith only [hmul]
    have hExpDef : E ≤ Real.exp (-(a₀ * ‖w‖)) := by
      dsimp [E]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hlogOrder (norm_nonneg w)
      nlinarith only [hmul]
    have hSideTerm :
        (if kind then (bSide μ).1 else (bSide μ).2) * Real.exp (-(P / 4)) ≤
          (CsideFixed * Λgeom ^ additiveFastDegree ν) * Real.exp (-(a₀ * ‖w‖)) := by
      calc
        _ ≤ (CsideFixed * Λgeom ^ additiveFastDegree ν) * Real.exp (-(P / 4)) :=
          mul_le_mul_of_nonneg_right hSideSelectedIndex (Real.exp_nonneg _)
        _ ≤ (CsideFixed * Λgeom ^ additiveFastDegree ν) *
              Real.exp (-(a₀ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hExpSide
            (mul_nonneg hCsideFixed (pow_nonneg hΛgeom.le _))
    have hDefTerm :
        (if kind then (bDefScaled μ).1 else (bDefScaled μ).2) ≤
          (CdefFixed * Λgeom ^ additiveFastDegree ν) * Real.exp (-(a₀ * ‖w‖)) := by
      calc
        _ ≤ E * (CdefFixed * Λgeom ^ additiveFastDegree ν) := hDefSelectedIndex
        _ = (CdefFixed * Λgeom ^ additiveFastDegree ν) * E := by ring
        _ ≤ (CdefFixed * Λgeom ^ additiveFastDegree ν) * Real.exp (-(a₀ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hExpDef
            (mul_nonneg hCdefFixed (pow_nonneg hΛgeom.le _))
    have hGeometricTzero :
        ‖residualCoefficientOf Tzero kind upper q R μ x -
            (if kind then p else pc) μ x‖ ≤
          Cgeom * Λgeom ^ additiveFastDegree ν * Real.exp (-(a₀ * ‖w‖)) := by
      calc
        _ ≤ (if kind then (bSide μ).1 else (bSide μ).2) * Real.exp (-(P / 4)) +
              (if kind then (bDefScaled μ).1 else (bDefScaled μ).2) := hSquareCenter
        _ ≤ (CsideFixed * Λgeom ^ additiveFastDegree ν) * Real.exp (-(a₀ * ‖w‖)) +
              (CdefFixed * Λgeom ^ additiveFastDegree ν) * Real.exp (-(a₀ * ‖w‖)) :=
          add_le_add hSideTerm hDefTerm
        _ = Cgeom * Λgeom ^ additiveFastDegree ν * Real.exp (-(a₀ * ‖w‖)) := by
          dsimp [Cgeom, CsideFixed, CdefFixed]
          ring
    have hCoefficientEq : residualCoefficientOf T kind upper q R μ x =
        residualCoefficientOf Tzero kind upper q R μ x := by
      simp [residualCoefficientOf, Tzero, partialComparisonZeroOriginMajorant]
    have hPartialEq : residualPartialFamily T (residualFormalCoeffs S) kind J upper q R μ x =
        (if kind then p else pc) μ x := by
      cases kind <;> rfl
    have hGeometric :
        ‖residualCoefficientOf T kind upper q R μ x -
            residualPartialFamily T (residualFormalCoeffs S) kind J upper q R μ x‖ ≤
          Cgeom * Λgeom ^ additiveFastDegree ν * Real.exp (-(a₀ * ‖w‖)) := by
      rw [hCoefficientEq, hPartialEq]
      exact hGeometricTzero
    have hFormalWeighted :
        ‖residualPartialFamily Tzero (residualFormalCoeffs S) kind J upper q R μ x‖ ≤
          partialComparisonWeightedFormalMajorant F r W₁ ν := by
      simpa [μ, x] using partialComparisonPartialFamily_weighted_value_bound Tzero F hF r W₁ J
        upper q R ν x kind hpointBox4 hWformal hJone' (hExpBound w hwSquare)
    have hTruncWeighted : ‖(if kind then p else pc) μ x‖ ≤
        partialComparisonWeightedFormalMajorant F r W₁ ν := by
      by_cases hk : kind
      · simpa [hk, p, pc] using hFormalWeighted
      · simpa [hk, p, pc] using hFormalWeighted
    have hmajorizes := Tzero.majorizes upper q R (residualLeftPart μ) (residualRightPart μ)
      x hq hR hpointDomain
    rw [partialComparison_reassemble_parts μ] at hmajorizes
    have htransformMajor : ‖Tzero.transformCoefficient upper q R μ x‖ ≤
        Tzero.majorant (residualLeftPart μ) (residualRightPart μ) := by
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans hmajorizes
    have hdriftMajor : ‖Tzero.driftCoefficient upper q R μ x‖ ≤
        Tzero.majorant (residualLeftPart μ) (residualRightPart μ) := by
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans hmajorizes
    have hActualTzero : ‖residualCoefficientOf Tzero kind upper q R μ x‖ ≤
        Tzero.majorant (residualLeftPart μ) (residualRightPart μ) := by
      simp only [residualCoefficientOf]
      split_ifs with hk
      · exact htransformMajor
      · exact hdriftMajor
    have hActualMajor : ‖residualCoefficientOf T kind upper q R μ x‖ ≤
        T.majorant (residualLeftPart μ) (residualRightPart μ) := by
      rw [hCoefficientEq]
      have hmajcmp : Tzero.majorant (residualLeftPart μ) (residualRightPart μ) ≤
          T.majorant (residualLeftPart μ) (residualRightPart μ) := by
        by_cases hzero : residualLeftPart μ = 0 ∧ residualRightPart μ = 0
        · simp [Tzero, partialComparisonZeroOriginMajorant, hzero]
          exact T.majorant_nonnegative _ _
        · simp [Tzero, partialComparisonZeroOriginMajorant, hzero]
      exact hActualTzero.trans hmajcmp
    have hTrivial :
        ‖residualCoefficientOf T kind upper q R μ x -
            residualPartialFamily T (residualFormalCoeffs S) kind J upper q R μ x‖ ≤ A ν := by
      rw [hCoefficientEq, hPartialEq]
      calc
        ‖residualCoefficientOf Tzero kind upper q R μ x - (if kind then p else pc) μ x‖ ≤
            ‖residualCoefficientOf Tzero kind upper q R μ x‖ +
              ‖(if kind then p else pc) μ x‖ := norm_sub_le _ _
        _ ≤ T.majorant (residualLeftPart μ) (residualRightPart μ) +
              partialComparisonWeightedFormalMajorant F r W₁ ν :=
          add_le_add hActualMajor hTruncWeighted
        _ = A ν := by simp [A, μ]
    have hInterpolated := hInterp ν ‖w‖
      ‖residualCoefficientOf T kind upper q R μ x -
        residualPartialFamily T (residualFormalCoeffs S) kind J upper q R μ x‖
      (norm_nonneg w) (norm_nonneg _) hTrivial hGeometric
    simpa [M, c, μ, x, additiveFastDegree, mul_assoc] using hInterpolated

end Hilbert16.AdditiveB
