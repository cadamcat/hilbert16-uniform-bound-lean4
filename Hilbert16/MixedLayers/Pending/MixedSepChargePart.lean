import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Charge part of separated comparable passages
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/-! ### Dependent flag scales -/

private theorem sepCharge_stepDep {m k : ℕ} {F : FlagSignature m k} {B : ComplexSpace m}
    {X : ComplexSpace k} {i : Fin m} (hdep : i ∉ Set.range F.freeNode) (Z : Fin m → ℂ) :
    flagScaleStep F B X Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i) := by
  unfold flagScaleStep
  rw [dif_neg hdep]

private theorem sepCharge_stepFree {m k : ℕ} {F : FlagSignature m k} {B : ComplexSpace m}
    {X : ComplexSpace k} {i : Fin m} (hfree : i ∈ Set.range F.freeNode) (Z : Fin m → ℂ) :
    flagScaleStep F B X Z i = X (Classical.choose hfree) := by
  unfold flagScaleStep
  rw [dif_pos hfree]

private theorem sepCharge_iterate_stable {m k : ℕ} (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (d : ℕ) :
    ∀ i : Fin m, m - i.val ≤ d → ∀ s : ℕ, d ≤ s →
      (flagScaleStep F B X)^[s + 1] 0 i = (flagScaleStep F B X)^[s] 0 i := by
  induction d with
  | zero =>
    intro i hi
    have := i.isLt
    omega
  | succ d ih =>
    intro i hi s hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have e2 : (flagScaleStep F B X)^[s' + 1] 0 =
        flagScaleStep F B X ((flagScaleStep F B X)^[s'] 0) :=
      Function.iterate_succ_apply' _ _ _
    have e3 : (flagScaleStep F B X)^[s' + 1 + 1] 0 =
        flagScaleStep F B X ((flagScaleStep F B X)^[s' + 1] 0) :=
      Function.iterate_succ_apply' _ _ _
    rw [e3]
    rw [congrFun e2 i]
    by_cases hfree : i ∈ Set.range F.freeNode
    · rw [sepCharge_stepFree hfree, sepCharge_stepFree hfree]
    · rw [sepCharge_stepDep hfree, sepCharge_stepDep hfree]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : F.coefficient i j = 0
      · simp [hj]
      · have hlt : i < j := by
          by_contra h
          exact hj (F.triangular i j (not_lt.mp h))
        have hmj : m - j.val ≤ d := by
          have := j.isLt
          have : i.val < j.val := hlt
          omega
        rw [ih j hmj s' (by omega)]

private theorem sepCharge_scaleDep {m k : ℕ} (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (i : Fin m) (hdep : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hst := sepCharge_iterate_stable F B X m i (by have := i.isLt; omega) m le_rfl
  have hfix : flagScaleVector F B X i = flagScaleStep F B X (flagScaleVector F B X) i := by
    unfold flagScaleVector
    rw [← Function.iterate_succ_apply' (flagScaleStep F B X) m 0]
    exact hst.symm
  rw [hfix, sepCharge_stepDep hdep]

/-- A dependent flag scale is the exponential of its triangular formula in the later scales. -/
private theorem sepCharge_flagScales_dep (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    (i : Fin m) (hdep : i ∉ Set.range F.freeNode) :
    flagScales E x i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScales E x j +
      E.background (complexOrdinaryPart x) i) :=
  sepCharge_scaleDep F _ _ i hdep

/-! ### Primary clocks and the nodes of the two clocks -/

private theorem sepCharge_mixedPrimary_coeff (A : PrimitiveFlagMap (.mixed S C) D) (l : Fin m) :
    (mixedPrimary A).coefficient l = clockCoefficients (A.clockExpression 0) l := by
  unfold mixedPrimary
  have h := (mixed_first_clock_primary A).choose_spec
  generalize (mixed_first_clock_primary A).choose = r at h ⊢
  rw [h]
  rfl

private theorem sepCharge_second_primary (A : PrimitiveFlagMap (.mixed S C) D) :
    ∃ r, A.clockExpression 1 = .primary r := by
  have hprimary : (A.clockExpression 1).IsPrimary := A.large_clock_regime.2.1
  cases hclock : A.clockExpression 1 with
  | primary r => exact ⟨r, rfl⟩
  | ordinary value => simp only [hclock, ClockExpression.IsPrimary] at hprimary

private theorem sepCharge_dep_of_clock (A : PrimitiveFlagMap (.mixed S C) D) (l : Fin m)
    (h : clockCoefficients (A.clockExpression 0) l ≠ 0 ∨
      clockCoefficients (A.clockExpression 1) l ≠ 0) :
    l ∉ Set.range F.freeNode := by
  rcases h with h0 | h1
  · have hc : (mixedPrimary A).coefficient l ≠ 0 := by
      rw [sepCharge_mixedPrimary_coeff A l]
      exact h0
    exact (mixedPrimary A).primary_logs l hc
  · obtain ⟨r1, hclock1⟩ := sepCharge_second_primary A
    have hcoef1 : clockCoefficients (A.clockExpression 1) l = (A.primary r1).coefficient l := by
      rw [hclock1]
      rfl
    have hc : (A.primary r1).coefficient l ≠ 0 := by
      rw [← hcoef1]
      exact h1
    exact (A.primary r1).primary_logs l hc

private theorem sepCharge_lead_clock (A : PrimitiveFlagMap (.mixed S C) D) :
    clockCoefficients (A.clockExpression 0) (mixedLeadNode A) = mixedLeadCoeff A := by
  rw [← sepCharge_mixedPrimary_coeff A]
  rfl

private theorem sepCharge_lead_dep (A : PrimitiveFlagMap (.mixed S C) D) :
    mixedLeadNode A ∉ Set.range F.freeNode :=
  (mixedPrimary A).primary_logs _ (mixedLeadCoeff_pos A).ne'

/-- The ratio coefficients of the first clock vanish before the leading node. -/
private theorem sepCharge_clock_before (A : PrimitiveFlagMap (.mixed S C) D) (l : Fin m)
    (hl : l < mixedLeadNode A) : clockCoefficients (A.clockExpression 0) l = 0 := by
  rw [← sepCharge_mixedPrimary_coeff A l]
  exact (mixedPrimary A).positive_leading.choose_spec.2 l hl

/-! ### The detuning `c_W - c₀ c_L` -/

private theorem sepCharge_det_leadIndex (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) :
    leadIndex (mixedDetuningCoeff A c₀) = (mixedDetuningNode A c₀ : WithTop (Fin m)) := by
  cases hidx : leadIndex (mixedDetuningCoeff A c₀) with
  | top =>
      have hnode : mixedDetuningNode A c₀ = mixedLeadNode A := by
        unfold mixedDetuningNode
        rw [hidx, ← WithTop.none_eq_top]
        rfl
      rw [hnode] at hlead
      exact False.elim (lt_irrefl _ hlead)
  | coe j =>
      have hnode : mixedDetuningNode A c₀ = j := by
        unfold mixedDetuningNode
        rw [hidx, ← WithTop.some_eq_coe]
        rfl
      rw [hnode]

private theorem sepCharge_det_zero_before (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) {l : Fin m}
    (hl : l < mixedDetuningNode A c₀) : mixedDetuningCoeff A c₀ l = 0 := by
  classical
  by_contra hnz
  have hmem : l ∈ Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
  have hmin : leadIndex (mixedDetuningCoeff A c₀) ≤ (l : WithTop (Fin m)) := by
    unfold leadIndex
    exact Finset.min_le hmem
  rw [sepCharge_det_leadIndex A c₀ hlead] at hmin
  exact (not_le_of_gt hl) (WithTop.coe_le_coe.mp hmin)

private theorem sepCharge_det_ne_at (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) :
    mixedDetuningCoeff A c₀ (mixedDetuningNode A c₀) ≠ 0 := by
  classical
  let cH := mixedDetuningCoeff A c₀
  let T := Finset.univ.filter (fun j : Fin m => cH j ≠ 0)
  have hT : T.Nonempty := by
    by_contra h
    have hall : ∀ j, cH j = 0 := by
      intro j
      by_contra hj
      exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have htop : leadIndex cH = ⊤ := by
      unfold leadIndex
      simp [hall]
    have hnode : mixedDetuningNode A c₀ = mixedLeadNode A := by
      unfold mixedDetuningNode
      rw [htop, ← WithTop.none_eq_top]
      rfl
    rw [hnode] at hlead
    exact False.elim (lt_irrefl _ hlead)
  let j := T.min' hT
  have hjmem : j ∈ T := Finset.min'_mem T hT
  have hidxj : leadIndex cH = (j : WithTop (Fin m)) := by
    unfold leadIndex
    change T.min = (j : WithTop (Fin m))
    rw [← Finset.coe_min' hT]
  have hnodej : mixedDetuningNode A c₀ = j := by
    unfold mixedDetuningNode
    rw [hidxj, ← WithTop.some_eq_coe]
    rfl
  have hji : j = mixedDetuningNode A c₀ := hnodej.symm
  have hjne : cH j ≠ 0 := (Finset.mem_filter.mp hjmem).2
  simpa [cH, hji] using hjne

/-- The leading coefficient of the detuning is its coefficient at the detuning node. -/
private theorem sepCharge_detLead_eq (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) :
    mixedDetuningLeadCoeff A c₀ = mixedDetuningCoeff A c₀ (mixedDetuningNode A c₀) := by
  unfold mixedDetuningLeadCoeff leadValue
  rw [sepCharge_det_leadIndex A c₀ hlead]
  rfl

private theorem sepCharge_detLead_ne (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) :
    (mixedDetuningLeadCoeff A c₀ : ℂ) ≠ 0 := by
  rw [sepCharge_detLead_eq A c₀ hlead]
  exact Complex.ofReal_ne_zero.mpr (sepCharge_det_ne_at A c₀ hlead)

/-- A nonzero detuning coefficient belongs to a dependent node. -/
private theorem sepCharge_det_dep (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ) (l : Fin m)
    (h : mixedDetuningCoeff A c₀ l ≠ 0) : l ∉ Set.range F.freeNode := by
  apply sepCharge_dep_of_clock A l
  by_contra hcon
  push_neg at hcon
  apply h
  simp [mixedDetuningCoeff, hcon.1, hcon.2]

/-- The detuning node is dependent. -/
private theorem sepCharge_detNode_dep (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) :
    mixedDetuningNode A c₀ ∉ Set.range F.freeNode :=
  sepCharge_det_dep A c₀ _ (sepCharge_det_ne_at A c₀ hlead)

/-- The detuning vanishes below its node, so every nonzero detuning coefficient lies strictly after
the leading node of the first clock. -/
private theorem sepCharge_det_after (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) (l : Fin m)
    (h : mixedDetuningCoeff A c₀ l ≠ 0) (hne : l ≠ mixedDetuningNode A c₀) :
    mixedDetuningNode A c₀ < l := by
  rcases lt_trichotomy l (mixedDetuningNode A c₀) with hlt | heq | hgt
  · exact absurd (sepCharge_det_zero_before A c₀ hlead hlt) h
  · exact absurd heq hne
  · exact hgt

/-! ### The clock identities at a passage point -/

/-- The first clock is `A_L Z_i (1 + Θ_L)` at a passage point. -/
private theorem sepCharge_leadTheta {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (Q : ℕ) (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (Zs : Fin m → ℂ) (Lc oL : ℂ)
    (hLc : Lc = ∑ l, ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) * Zs l + oL)
    (hoL : oL = (Y.clock 0).value y.2)
    (hZi : Zs (mixedLeadNode A) ≠ 0)
    (hlead : y.1 ⟨Q, by omega⟩ = 1 / ((mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A)))
    (hslot : ∀ l : Fin m, MixedRatioUsed A l →
      y.1 ⟨Q + 1 + l.val, by omega⟩ = Zs l / Zs (mixedLeadNode A)) :
    Lc = (mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A) * (1 + mixedSepThetaL Y Q y) := by
  subst hoL
  have hcoef : ∀ l, (mixedPrimary A).coefficient l = clockCoefficients (A.clockExpression 0) l :=
    sepCharge_mixedPrimary_coeff A
  have hAL : (mixedLeadCoeff A : ℂ) ≠ 0 := by
    exact_mod_cast (mixedLeadCoeff_pos A).ne'
  have hAZ : (mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A) ≠ 0 := mul_ne_zero hAL hZi
  have hterm : ∀ l : Fin m,
      (mixedRatioCoeff A l : ℂ) * y.1 ⟨Q + 1 + l.val, by omega⟩ *
          ((mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A)) =
        (if l = mixedLeadNode A then 0 else (clockCoefficients (A.clockExpression 0) l : ℂ)) * Zs l := by
    intro l
    by_cases hl : l = mixedLeadNode A
    · subst hl
      simp [mixedRatioCoeff]
    · by_cases hc : (mixedPrimary A).coefficient l = 0
      · have hc' : clockCoefficients (A.clockExpression 0) l = 0 := by rw [← hcoef, hc]
        simp [mixedRatioCoeff, hl, hc, hc']
      · have hused : MixedRatioUsed A l := ⟨hl, hc⟩
        have hc' : ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) =
            (((mixedPrimary A).coefficient l : ℝ) : ℂ) := by rw [hcoef]
        simp only [mixedRatioCoeff, hl, if_false, ite_false]
        rw [hslot l hused, hc']
        push_cast
        field_simp
  have hsum : ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y.1 ⟨Q + 1 + l.val, by omega⟩ *
      ((mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A)) =
      ∑ l : Fin m, (if l = mixedLeadNode A then 0 else (clockCoefficients (A.clockExpression 0) l : ℂ)) * Zs l :=
    Finset.sum_congr rfl fun l _ => hterm l
  have hci : (clockCoefficients (A.clockExpression 0) (mixedLeadNode A) : ℂ) = (mixedLeadCoeff A : ℂ) := by
    rw [sepCharge_lead_clock A]
  have hcsplit : ∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * Zs l =
      (mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A) +
        ∑ l : Fin m, (if l = mixedLeadNode A then 0 else (clockCoefficients (A.clockExpression 0) l : ℂ)) * Zs l := by
    have h1 : ∀ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * Zs l =
        (if l = mixedLeadNode A then (mixedLeadCoeff A : ℂ) * Zs l else 0) +
          (if l = mixedLeadNode A then 0 else (clockCoefficients (A.clockExpression 0) l : ℂ)) * Zs l := by
      intro l
      by_cases hl : l = mixedLeadNode A
      · subst hl
        simp [hci]
      · simp [hl]
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hS1 : (∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y.1 ⟨Q + 1 + l.val, by omega⟩) *
      ((mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A)) =
      ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y.1 ⟨Q + 1 + l.val, by omega⟩ *
        ((mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A)) :=
    Finset.sum_mul _ _ _
  have hy : (mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A) *
      ((Y.clock 0).value y.2 * y.1 ⟨Q, by omega⟩) = (Y.clock 0).value y.2 := by
    rw [hlead]
    field_simp
  unfold mixedSepThetaL
  linear_combination hLc + hcsplit - hsum - hS1 - hy

/-- The detuning `W - c₀ L` is `A_H Z_{i'} (1 + Θ_H)` at a passage point. -/
private theorem sepCharge_detTheta {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ) (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (Zs : Fin m → ℂ) (Hc oH : ℂ)
    (hHc : Hc = ∑ l, ((mixedDetuningCoeff A c₀ l : ℝ) : ℂ) * Zs l + oH)
    (hoH : oH = mixedSepDetuningOrdinary Y c₀ y.2)
    (hlt : mixedLeadNode A < mixedDetuningNode A c₀)
    (hZi : Zs (mixedDetuningNode A c₀) ≠ 0)
    (hlead : y.1 ⟨Q + 1 + m, by omega⟩ =
      1 / ((mixedDetuningLeadCoeff A c₀ : ℂ) * Zs (mixedDetuningNode A c₀)))
    (hslot : ∀ l : Fin m, mixedDetuningRatioCoeff A c₀ l ≠ 0 →
      y.1 ⟨Q + 2 + m + l.val, by omega⟩ = Zs l / Zs (mixedDetuningNode A c₀)) :
    Hc = (mixedDetuningLeadCoeff A c₀ : ℂ) * Zs (mixedDetuningNode A c₀) * (1 + mixedSepThetaH Y c₀ Q y) := by
  subst hoH
  have hAHr : mixedDetuningLeadCoeff A c₀ ≠ 0 := by
    rw [sepCharge_detLead_eq A c₀ hlt]
    exact sepCharge_det_ne_at A c₀ hlt
  have hAH : (mixedDetuningLeadCoeff A c₀ : ℂ) ≠ 0 := sepCharge_detLead_ne A c₀ hlt
  have hlead_coeff : mixedDetuningCoeff A c₀ (mixedDetuningNode A c₀) =
      mixedDetuningLeadCoeff A c₀ := (sepCharge_detLead_eq A c₀ hlt).symm
  have hterm : ∀ l : Fin m,
      (mixedDetuningRatioCoeff A c₀ l : ℂ) * y.1 ⟨Q + 2 + m + l.val, by omega⟩ *
          ((mixedDetuningLeadCoeff A c₀ : ℂ) * Zs (mixedDetuningNode A c₀)) =
        (if l = mixedDetuningNode A c₀ then 0 else ((mixedDetuningCoeff A c₀ l : ℝ) : ℂ)) * Zs l := by
    intro l
    by_cases hl : l = mixedDetuningNode A c₀
    · subst hl
      simp [mixedDetuningRatioCoeff]
    · by_cases hr : mixedDetuningRatioCoeff A c₀ l = 0
      · have hc : mixedDetuningCoeff A c₀ l = 0 := by
          unfold mixedDetuningRatioCoeff at hr
          rw [if_neg hl] at hr
          rcases div_eq_zero_iff.mp hr with h | h
          · exact h
          · exact absurd h hAHr
        simp [hr, hc, hl]
      · have hs := hslot l hr
        have hrc : (mixedDetuningRatioCoeff A c₀ l : ℂ) =
            ((mixedDetuningCoeff A c₀ l : ℝ) : ℂ) / (mixedDetuningLeadCoeff A c₀ : ℂ) := by
          unfold mixedDetuningRatioCoeff
          rw [if_neg hl]
          push_cast
          rfl
        rw [hrc, hs, if_neg hl]
        field_simp
  have hsum : ∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) * y.1 ⟨Q + 2 + m + l.val, by omega⟩ *
      ((mixedDetuningLeadCoeff A c₀ : ℂ) * Zs (mixedDetuningNode A c₀)) =
      ∑ l : Fin m, (if l = mixedDetuningNode A c₀ then 0 else ((mixedDetuningCoeff A c₀ l : ℝ) : ℂ)) * Zs l :=
    Finset.sum_congr rfl fun l _ => hterm l
  have hcsplit : ∑ l : Fin m, ((mixedDetuningCoeff A c₀ l : ℝ) : ℂ) * Zs l =
      (mixedDetuningLeadCoeff A c₀ : ℂ) * Zs (mixedDetuningNode A c₀) +
        ∑ l : Fin m, (if l = mixedDetuningNode A c₀ then 0 else ((mixedDetuningCoeff A c₀ l : ℝ) : ℂ)) * Zs l := by
    have h1 : ∀ l : Fin m, ((mixedDetuningCoeff A c₀ l : ℝ) : ℂ) * Zs l =
        (if l = mixedDetuningNode A c₀ then (mixedDetuningLeadCoeff A c₀ : ℂ) * Zs l else 0) +
          (if l = mixedDetuningNode A c₀ then 0 else ((mixedDetuningCoeff A c₀ l : ℝ) : ℂ)) * Zs l := by
      intro l
      by_cases hl : l = mixedDetuningNode A c₀
      · subst hl
        simp [hlead_coeff]
      · simp [hl]
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hS1 : (∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) * y.1 ⟨Q + 2 + m + l.val, by omega⟩) *
      ((mixedDetuningLeadCoeff A c₀ : ℂ) * Zs (mixedDetuningNode A c₀)) =
      ∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) * y.1 ⟨Q + 2 + m + l.val, by omega⟩ *
        ((mixedDetuningLeadCoeff A c₀ : ℂ) * Zs (mixedDetuningNode A c₀)) :=
    Finset.sum_mul _ _ _
  have hy : (mixedDetuningLeadCoeff A c₀ : ℂ) * Zs (mixedDetuningNode A c₀) *
      (mixedSepDetuningOrdinary Y c₀ y.2 * y.1 ⟨Q + 1 + m, by omega⟩) = mixedSepDetuningOrdinary Y c₀ y.2 := by
    rw [hlead]
    field_simp
  unfold mixedSepThetaH
  linear_combination hHc + hcsplit - hsum - hS1 - hy


/-! ### Slot values at the passage point -/

private theorem sepCharge_shift_eq (x : ComplexSpace (n + k)) (μ : Space m) :
    flagShiftFrom E 0 μ x = Complex.exp (-∑ l : Fin m, (μ l : ℂ) * flagScales E x l) := by
  simp [flagShiftFrom]

/-- The `W - c₀ L` of the complex clocks is the detuning sum plus its ordinary part. -/
private theorem sepCharge_H_split {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (c₀ : ℝ) (x : ComplexSpace (n + k)) :
    flagComplexClock E (A.clockExpression 1) (Y.clock 1) x -
        (c₀ : ℂ) * flagComplexClock E (A.clockExpression 0) (Y.clock 0) x =
      ∑ j, ((mixedDetuningCoeff A c₀ j : ℝ) : ℂ) * flagScales E x j +
        mixedSepDetuningOrdinary Y c₀ (complexOrdinaryPart x) := by
  have hsum : ∑ j, ((mixedDetuningCoeff A c₀ j : ℝ) : ℂ) * flagScales E x j =
      ∑ j, ((clockCoefficients (A.clockExpression 1) j : ℝ) : ℂ) * flagScales E x j -
        (c₀ : ℂ) * ∑ j, ((clockCoefficients (A.clockExpression 0) j : ℝ) : ℂ) * flagScales E x j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold mixedDetuningCoeff
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  unfold flagComplexClock mixedSepDetuningOrdinary
  rw [hsum]
  ring

/-- The lead slot `Q` of the separated presentation is `1 / (A_L Z_i)` at every charge. -/
private theorem sepCharge_slot_lead {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (c₀ ν : ℝ) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (x : ComplexSpace (n + k))
    (t : Fin (Q + 2 * m + 2)) (ht : t.val = Q) (hdep : mixedLeadNode A ∉ Set.range F.freeNode) :
    flagShiftFrom E 0 (mixedSepExponent A c₀ ν Q dec t) x *
        mixedSepFactor Y c₀ ν Q dec t (complexOrdinaryPart x) =
      1 / ((mixedLeadCoeff A : ℂ) * flagScales E x (mixedLeadNode A)) := by
  have hnot : ¬ t.val < Q := by omega
  have hexp : mixedSepExponent A c₀ ν Q dec t = F.coefficient (mixedLeadNode A) := by
    simp [mixedSepExponent, hnot, ht]
  have hfac : mixedSepFactor Y c₀ ν Q dec t (complexOrdinaryPart x) =
      Complex.exp (-E.background (complexOrdinaryPart x) (mixedLeadNode A)) / (mixedLeadCoeff A : ℂ) := by
    simp [mixedSepFactor, hnot, ht]
  have hAL : (mixedLeadCoeff A : ℂ) ≠ 0 := by
    exact_mod_cast (mixedLeadCoeff_pos A).ne'
  rw [hexp, hfac, sepCharge_shift_eq, sepCharge_flagScales_dep E x _ hdep]
  simp only [Complex.exp_add, Complex.exp_neg]
  field_simp

/-- The detuning slot `Q + 1 + m` is `1 / (A_H Z_{i'})` at every charge. -/
private theorem sepCharge_slot_detLead {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (c₀ ν : ℝ) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (x : ComplexSpace (n + k))
    (t : Fin (Q + 2 * m + 2)) (ht : t.val = Q + 1 + m)
    (hdep : mixedDetuningNode A c₀ ∉ Set.range F.freeNode) :
    flagShiftFrom E 0 (mixedSepExponent A c₀ ν Q dec t) x *
        mixedSepFactor Y c₀ ν Q dec t (complexOrdinaryPart x) =
      1 / ((mixedDetuningLeadCoeff A c₀ : ℂ) * flagScales E x (mixedDetuningNode A c₀)) := by
  have hnot1 : ¬ t.val < Q := by omega
  have hnot2 : ¬ t.val = Q := by omega
  have hnot3 : ¬ t.val < Q + 1 + m := by omega
  have hexp : mixedSepExponent A c₀ ν Q dec t = F.coefficient (mixedDetuningNode A c₀) := by
    unfold mixedSepExponent
    simp only [dif_neg hnot1, if_neg hnot2, dif_neg hnot3, if_pos ht]
  have hfac : mixedSepFactor Y c₀ ν Q dec t (complexOrdinaryPart x) =
      Complex.exp (-E.background (complexOrdinaryPart x) (mixedDetuningNode A c₀)) /
        (mixedDetuningLeadCoeff A c₀ : ℂ) := by
    unfold mixedSepFactor
    simp only [dif_neg hnot1, if_neg hnot2, dif_neg hnot3, if_pos ht]
  rw [hexp, hfac, sepCharge_shift_eq, sepCharge_flagScales_dep E x _ hdep]
  simp only [Complex.exp_add, Complex.exp_neg]
  field_simp

/-- A used ratio slot `Q + 1 + l` (with `l` after the leading node) is `Z_l / Z_i`. -/
private theorem sepCharge_slot_ratioL {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (c₀ ν : ℝ) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (x : ComplexSpace (n + k)) (l : Fin m)
    (t : Fin (Q + 2 * m + 2)) (ht : t.val = Q + 1 + l.val) (hlt : mixedLeadNode A < l)
    (hdepI : mixedLeadNode A ∉ Set.range F.freeNode) (hdep : l ∉ Set.range F.freeNode) :
    flagShiftFrom E 0 (mixedSepExponent A c₀ ν Q dec t) x *
        mixedSepFactor Y c₀ ν Q dec t (complexOrdinaryPart x) =
      flagScales E x l / flagScales E x (mixedLeadNode A) := by
  have hnot1 : ¬ t.val < Q := by omega
  have hnot2 : ¬ t.val = Q := by omega
  have hlt3 : t.val < Q + 1 + m := by have := l.isLt; omega
  have hi : (mixedLeadNode A).val < t.val - (Q + 1) := by
    rw [ht, Nat.add_sub_cancel_left]
    exact hlt
  have hidx : t.val - (Q + 1) = l.val := by omega
  have hexp : mixedSepExponent A c₀ ν Q dec t =
      F.coefficient (mixedLeadNode A) - F.coefficient l := by
    unfold mixedSepExponent
    simp only [dif_neg hnot1, if_neg hnot2, dif_pos hlt3, dif_pos hi]
    simp only [hidx, Fin.eta]
  have hfac : mixedSepFactor Y c₀ ν Q dec t (complexOrdinaryPart x) =
      Complex.exp (E.background (complexOrdinaryPart x) l -
        E.background (complexOrdinaryPart x) (mixedLeadNode A)) := by
    unfold mixedSepFactor
    simp only [dif_neg hnot1, if_neg hnot2, dif_pos hlt3, dif_pos hi]
    simp only [hidx, Fin.eta]
  rw [hexp, hfac, sepCharge_shift_eq, sepCharge_flagScales_dep E x l hdep,
    sepCharge_flagScales_dep E x _ hdepI, ← Complex.exp_sub, ← Complex.exp_add]
  congr 1
  simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- A clock slot `(B, a, τ)` of charge `ν ≠ 0` is `exp(-(ν L + B H)) Z_i^a (Z_i/Z_{i'})^τ` at the passage point. -/
private theorem sepCharge_slot_clock {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (c₀ ν : ℝ) (hν : ν ≠ 0) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (x : ComplexSpace (n + k))
    (t : Fin (Q + 2 * m + 2)) (ht : t.val < Q) (B : ℚ) (a τ : ℕ)
    (hdec : dec ⟨t.val, ht⟩ = (B, a, τ))
    (hdepI : mixedLeadNode A ∉ Set.range F.freeNode)
    (hdepI' : mixedDetuningNode A c₀ ∉ Set.range F.freeNode) :
    flagShiftFrom E 0 (mixedSepExponent A c₀ ν Q dec t) x *
        mixedSepFactor Y c₀ ν Q dec t (complexOrdinaryPart x) =
      Complex.exp (-((ν : ℂ) * flagComplexClock E (A.clockExpression 0) (Y.clock 0) x +
          (B : ℂ) * (flagComplexClock E (A.clockExpression 1) (Y.clock 1) x -
            (c₀ : ℂ) * flagComplexClock E (A.clockExpression 0) (Y.clock 0) x))) *
        flagScales E x (mixedLeadNode A) ^ a *
        (flagScales E x (mixedLeadNode A) / flagScales E x (mixedDetuningNode A c₀)) ^ τ := by
  have hexp : mixedSepExponent A c₀ ν Q dec t = ν • clockCoefficients (A.clockExpression 0) +
      (B : ℝ) • mixedDetuningCoeff A c₀ - (a : ℝ) • F.coefficient (mixedLeadNode A) -
        (τ : ℝ) • (F.coefficient (mixedLeadNode A) - F.coefficient (mixedDetuningNode A c₀)) := by
    unfold mixedSepExponent
    simp only [dif_pos ht, if_neg hν, hdec]
  have hfac : mixedSepFactor Y c₀ ν Q dec t (complexOrdinaryPart x) =
      Complex.exp ((a : ℂ) * E.background (complexOrdinaryPart x) (mixedLeadNode A) +
        (τ : ℂ) * (E.background (complexOrdinaryPart x) (mixedLeadNode A) -
          E.background (complexOrdinaryPart x) (mixedDetuningNode A c₀)) -
        (ν : ℂ) * (Y.clock 0).value (complexOrdinaryPart x) -
        ((B : ℚ) : ℂ) * mixedSepDetuningOrdinary Y c₀ (complexOrdinaryPart x)) := by
    unfold mixedSepFactor
    simp only [dif_pos ht, if_neg hν, hdec]
  have hsumE : ∑ j : Fin m,
      ((((ν • clockCoefficients (A.clockExpression 0) + (B : ℝ) • mixedDetuningCoeff A c₀ -
          (a : ℝ) • F.coefficient (mixedLeadNode A) -
          (τ : ℝ) • (F.coefficient (mixedLeadNode A) - F.coefficient (mixedDetuningNode A c₀))) j : ℝ) :
          ℂ) * flagScales E x j) =
      (ν : ℂ) * ∑ j, ((clockCoefficients (A.clockExpression 0) j : ℝ) : ℂ) * flagScales E x j +
        ((B : ℚ) : ℂ) * ∑ j, ((mixedDetuningCoeff A c₀ j : ℝ) : ℂ) * flagScales E x j -
        (a : ℂ) * ∑ j, ((F.coefficient (mixedLeadNode A) j : ℝ) : ℂ) * flagScales E x j -
        (τ : ℂ) * (∑ j, ((F.coefficient (mixedLeadNode A) j : ℝ) : ℂ) * flagScales E x j -
          ∑ j, ((F.coefficient (mixedDetuningNode A c₀) j : ℝ) : ℂ) * flagScales E x j) := by
    have hterm : ∀ j : Fin m,
        ((((ν • clockCoefficients (A.clockExpression 0) + (B : ℝ) • mixedDetuningCoeff A c₀ -
          (a : ℝ) • F.coefficient (mixedLeadNode A) -
          (τ : ℝ) • (F.coefficient (mixedLeadNode A) - F.coefficient (mixedDetuningNode A c₀))) j : ℝ) :
          ℂ) * flagScales E x j) =
        (ν : ℂ) * (((clockCoefficients (A.clockExpression 0) j : ℝ) : ℂ) * flagScales E x j) +
          ((B : ℚ) : ℂ) * (((mixedDetuningCoeff A c₀ j : ℝ) : ℂ) * flagScales E x j) -
          (a : ℂ) * (((F.coefficient (mixedLeadNode A) j : ℝ) : ℂ) * flagScales E x j) -
          (τ : ℂ) * (((F.coefficient (mixedLeadNode A) j : ℝ) : ℂ) * flagScales E x j -
            ((F.coefficient (mixedDetuningNode A c₀) j : ℝ) : ℂ) * flagScales E x j) := by
      intro j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ratCast]
      ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hL : flagComplexClock E (A.clockExpression 0) (Y.clock 0) x =
      ∑ j, ((clockCoefficients (A.clockExpression 0) j : ℝ) : ℂ) * flagScales E x j +
        (Y.clock 0).value (complexOrdinaryPart x) := rfl
  rw [hexp, hfac, sepCharge_shift_eq, sepCharge_flagScales_dep E x _ hdepI,
    sepCharge_flagScales_dep E x _ hdepI', ← Complex.exp_sub, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  simp only [← Complex.exp_add]
  congr 1
  rw [hsumE, sepCharge_H_split Y c₀ x, hL]
  unfold mixedSepDetuningOrdinary
  ring

/-- Algebra of the separated clock part: with `L = P Z_i u_L`, `H = R Z_{i'} u_H`, the product of the
clock slot, the lead and detuning factors and the `δ`-factor is `e^{...} L^c L^{-d} H^s H^{-u}`. -/
private theorem sepCharge_core (L H : ℂ) (hL : L ≠ 0) (hH : H ≠ 0) (a b c d s u : ℕ)
    (hab : (a : ℤ) - b = (c : ℤ) - d + ((s : ℤ) - u)) :
    L ^ a * (L⁻¹) ^ b * (H / L) ^ ((s : ℤ) - u) = L ^ c * (L⁻¹) ^ d * H ^ s * (H⁻¹) ^ u := by
  have h1 : L ^ a * (L⁻¹) ^ b = L ^ ((a : ℤ) - b) := by
    rw [zpow_sub₀ hL, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  have h2 : L ^ c * (L⁻¹) ^ d = L ^ ((c : ℤ) - d) := by
    rw [zpow_sub₀ hL, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  have h3 : H ^ s * (H⁻¹) ^ u = H ^ ((s : ℤ) - u) := by
    rw [zpow_sub₀ hH, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  have h4 : (H / L) ^ ((s : ℤ) - u) = H ^ ((s : ℤ) - u) * L ^ (-((s : ℤ) - u)) := by
    rw [div_zpow, zpow_neg, div_eq_mul_inv]
  have h5 : L ^ ((a : ℤ) - b) * L ^ (-((s : ℤ) - u)) = L ^ ((c : ℤ) - d) := by
    rw [← zpow_add₀ hL]
    congr 1
    omega
  calc L ^ a * (L⁻¹) ^ b * (H / L) ^ ((s : ℤ) - u)
      = L ^ ((a : ℤ) - b) * (H ^ ((s : ℤ) - u) * L ^ (-((s : ℤ) - u))) := by rw [h1, h4]
    _ = (L ^ ((a : ℤ) - b) * L ^ (-((s : ℤ) - u))) * H ^ ((s : ℤ) - u) := by ring
    _ = L ^ ((c : ℤ) - d) * H ^ ((s : ℤ) - u) := by rw [h5]
    _ = (L ^ c * (L⁻¹) ^ d) * (H ^ s * (H⁻¹) ^ u) := by rw [h2, h3]
    _ = L ^ c * (L⁻¹) ^ d * H ^ s * (H⁻¹) ^ u := by ring

/-- The clock part of a separated monomial, after its slot is evaluated at the passage point, is
the monomial `E₀ L^c L^{-d} H^s H^{-u}` (with `L = P Z_i u_L`, `H = R Z_{i'} u_H`, `δ = H/L`). -/
private theorem sepCharge_monomial_core (E0 Zi Zi' P R uL uH h0 sl L H : ℂ) (lp e : ℤ) (c d s u : ℕ)
    (hZi : Zi ≠ 0) (hZi' : Zi' ≠ 0) (hP : P ≠ 0) (hR : R ≠ 0) (huL : uL ≠ 0) (huH : uH ≠ 0)
    (hL : L = P * Zi * uL) (hH : H = R * Zi' * uH) (hh0 : h0 = 1 / (P * Zi)) (hsl : sl = Zi' / Zi)
    (hlp : lp = (c : ℤ) - d + ((s : ℤ) - u)) (he : e = (s : ℤ) - u) :
    E0 * Zi ^ lp.toNat * (Zi / Zi') ^ (-e).toNat * (P * uL) ^ lp.toNat * (h0 * uL⁻¹) ^ (-lp).toNat *
        (if 0 ≤ e then (R / P * sl * uH / uL) ^ e.toNat else (P / R * uL / uH) ^ (-e).toNat) =
      E0 * L ^ c * (L⁻¹) ^ d * H ^ s * (H⁻¹) ^ u := by
  have hLne : L ≠ 0 := by
    rw [hL]
    exact mul_ne_zero (mul_ne_zero hP hZi) huL
  have hHne : H ≠ 0 := by
    rw [hH]
    exact mul_ne_zero (mul_ne_zero hR hZi') huH
  have hA : Zi ^ lp.toNat * (P * uL) ^ lp.toNat = L ^ lp.toNat := by
    rw [hL, ← mul_pow]
    congr 1
    ring
  have hB : (h0 * uL⁻¹) ^ (-lp).toNat = (L⁻¹) ^ (-lp).toNat := by
    congr 1
    rw [hh0, hL]
    field_simp
  have hab : ((lp.toNat : ℕ) : ℤ) - (((-lp).toNat : ℕ) : ℤ) = (c : ℤ) - d + ((s : ℤ) - u) := by
    rw [Int.toNat_sub_toNat_neg, hlp]
  have hcore := sepCharge_core L H hLne hHne lp.toNat (-lp).toNat c d s u hab
  have hsplit : E0 * Zi ^ lp.toNat * (Zi / Zi') ^ (-e).toNat * (P * uL) ^ lp.toNat *
      (h0 * uL⁻¹) ^ (-lp).toNat =
      E0 * (Zi ^ lp.toNat * (P * uL) ^ lp.toNat) * (h0 * uL⁻¹) ^ (-lp).toNat *
        (Zi / Zi') ^ (-e).toNat := by ring
  rw [hsplit, hA, hB]
  by_cases he0 : 0 ≤ e
  · have hτ : (-e).toNat = 0 := by
      rw [Int.toNat_eq_zero]
      omega
    have hδ : R / P * sl * uH / uL = H / L := by
      rw [hsl, hL, hH]
      field_simp
    have hpow : (H / L) ^ e.toNat = (H / L) ^ ((s : ℤ) - u) := by
      rw [← he, ← zpow_natCast, Int.toNat_of_nonneg he0]
    rw [if_pos he0, hτ, pow_zero, mul_one, hδ, hpow]
    calc E0 * L ^ lp.toNat * (L⁻¹) ^ (-lp).toNat * (H / L) ^ ((s : ℤ) - u)
        = E0 * (L ^ lp.toNat * (L⁻¹) ^ (-lp).toNat * (H / L) ^ ((s : ℤ) - u)) := by ring
      _ = E0 * (L ^ c * (L⁻¹) ^ d * H ^ s * (H⁻¹) ^ u) := by rw [hcore]
      _ = E0 * L ^ c * (L⁻¹) ^ d * H ^ s * (H⁻¹) ^ u := by ring
  · have hdiv : (P / R * uL / uH) ^ (-e).toNat = (P / R * uL / uH) ^ (-e).toNat := rfl
    have hpow2 : (Zi / Zi') ^ (-e).toNat * (P / R * uL / uH) ^ (-e).toNat =
        (L / H) ^ (-e).toNat := by
      rw [← mul_pow, hL, hH]
      congr 1
      field_simp
    have hdz : (L / H) ^ (-e).toNat = (H / L) ^ e := by
      conv_rhs => rw [show e = -(((-e).toNat : ℕ) : ℤ) by omega]
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
    rw [if_neg he0]
    calc E0 * (L ^ lp.toNat) * (L⁻¹) ^ (-lp).toNat * (Zi / Zi') ^ (-e).toNat *
          (P / R * uL / uH) ^ (-e).toNat
        = E0 * (L ^ lp.toNat * (L⁻¹) ^ (-lp).toNat) *
            ((Zi / Zi') ^ (-e).toNat * (P / R * uL / uH) ^ (-e).toNat) := by ring
      _ = E0 * (L ^ lp.toNat * (L⁻¹) ^ (-lp).toNat) * (H / L) ^ e := by rw [hpow2, hdz]
      _ = E0 * (L ^ lp.toNat * (L⁻¹) ^ (-lp).toNat * (H / L) ^ ((s : ℤ) - u)) := by rw [he]; ring
      _ = E0 * (L ^ c * (L⁻¹) ^ d * H ^ s * (H⁻¹) ^ u) := by rw [hcore]
      _ = E0 * L ^ c * (L⁻¹) ^ d * H ^ s * (H⁻¹) ^ u := by ring
      _ = E0 * L ^ c * (L⁻¹) ^ d * H ^ s * (H⁻¹) ^ u := by ring

/-! ### Charge zero: the tree costs -/

/-- Left contribution of one event to the main cost of a gap. -/
private def sepL (S : MixedSpec) (c₀ : ℝ) (μ : MixedFastIndex S) : ℝ :=
  ∑ j : Fin S.left.count, S.left.rate c₀ j * ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ)

/-- Right contribution of one event to the main cost of a gap. -/
private def sepR (S : MixedSpec) (c₀ : ℝ) (μ : MixedFastIndex S) : ℝ :=
  ∑ j : Fin S.right.count, S.right.rate c₀ j * ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ)

private theorem sepL_nonneg {S : MixedSpec} {c₀ : ℝ} (hr : ∀ j, 0 < S.left.rate c₀ j)
    (μ : MixedFastIndex S) : 0 ≤ sepL S c₀ μ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hr j).le (Nat.cast_nonneg _)

private theorem sepR_nonneg {S : MixedSpec} {c₀ : ℝ} (hr : ∀ j, 0 < S.right.rate c₀ j)
    (μ : MixedFastIndex S) : 0 ≤ sepR S c₀ μ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hr j).le (Nat.cast_nonneg _)

private theorem sepL_eq_zero {S : MixedSpec} {c₀ : ℝ} (hr : ∀ j, 0 < S.left.rate c₀ j)
    (μ : MixedFastIndex S) (h : sepL S c₀ μ = 0) (j : Fin S.left.count) :
    μ (Fin.castAdd S.right.count j) = 0 := by
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hr i).le (Nat.cast_nonneg _))).mp h j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hterm with h1 | h1
  · exact absurd h1 (hr j).ne'
  · exact_mod_cast h1

private theorem sepR_eq_zero {S : MixedSpec} {c₀ : ℝ} (hr : ∀ j, 0 < S.right.rate c₀ j)
    (μ : MixedFastIndex S) (h : sepR S c₀ μ = 0) (j : Fin S.right.count) :
    μ (Fin.natAdd S.left.count j) = 0 := by
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hr i).le (Nat.cast_nonneg _))).mp h j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hterm with h1 | h1
  · exact absurd h1 (hr j).ne'
  · exact_mod_cast h1

private theorem sepHom_nonneg {S : MixedSpec} (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    0 ≤ T.homogeneousCost g := by
  unfold OrderedMixedTree.homogeneousCost
  apply add_nonneg
  · split_ifs <;> norm_num
  · apply Finset.sum_nonneg
    intro parent _
    apply List.sum_nonneg
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    rcases c with _ | i
    · dsimp only
      split_ifs <;> norm_num
    · dsimp only
      split_ifs <;> norm_num

/-- The main cost of a gap is the sum of the event contributions on the side of the gap, plus the
homogeneous part when damped. -/
private theorem sepCost_eq {S : MixedSpec} {c₀ : ℝ} (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    mixedMainCost T.cost c₀ g =
      (∑ p : Fin T.eventCount, if g.val ≤ p.val then sepL S c₀ (T.index p) else sepR S c₀ (T.index p))
        + (if S.damped then c₀ * (T.homogeneousCost g : ℝ) else 0) := by
  unfold mixedMainCost OrderedMixedTree.cost sepL sepR mixedLeftCost mixedRightCost MixedRateList.rate
  have hcite : ∀ (P : Prop) [Decidable P] (x y : ℚ), ((if P then x else y : ℚ) : ℝ) = if P then (x : ℝ) else (y : ℝ) := by
    intro P _ x y
    split_ifs <;> rfl
  simp only [Bool.false_eq_true, ite_false, ite_true, hcite, Rat.cast_sum, Rat.cast_add, Rat.cast_mul,
    Rat.cast_zero, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_ofNat]
  rw [mul_add, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    split_ifs
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
  · split_ifs <;> simp

/-- At a gap of zero main cost every event contributes zero on the side the gap uses. -/
private theorem sep_event_zero {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) (h0 : mixedMainCost T.cost c₀ g = 0)
    (p : Fin T.eventCount) :
    (if g.val ≤ p.val then sepL S c₀ (T.index p) else sepR S c₀ (T.index p)) = 0 := by
  have hnn : ∀ q : Fin T.eventCount,
      0 ≤ (if g.val ≤ q.val then sepL S c₀ (T.index q) else sepR S c₀ (T.index q)) := by
    intro q
    split_ifs
    · exact sepL_nonneg hr.1 _
    · exact sepR_nonneg hr.2 _
  have hdamp : 0 ≤ (if S.damped then c₀ * (T.homogeneousCost g : ℝ) else 0) := by
    split_ifs
    · exact mul_nonneg hc₀.le (Rat.cast_nonneg.mpr (sepHom_nonneg T g))
    · exact le_refl _
  have hsum0 : (∑ q : Fin T.eventCount,
      (if g.val ≤ q.val then sepL S c₀ (T.index q) else sepR S c₀ (T.index q))) = 0 := by
    rw [sepCost_eq] at h0
    have hs : 0 ≤ ∑ q : Fin T.eventCount,
        (if g.val ≤ q.val then sepL S c₀ (T.index q) else sepR S c₀ (T.index q)) :=
      Finset.sum_nonneg fun q _ => hnn q
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hnn q)).mp hsum0 p (Finset.mem_univ p)

/-- At a gap of zero main cost the homogeneous and every slope contribution vanish. -/
private theorem sep_cost_snd_zero {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) (h0 : mixedMainCost T.cost c₀ g = 0) :
    (T.cost g).2 = 0 := by
  have hev : ∀ p : Fin T.eventCount,
      (if g.val ≤ p.val then mixedLeftCost S true (T.index p) else mixedRightCost S true (T.index p)) = 0 := by
    intro p
    have hz := sep_event_zero hc₀ hr T g h0 p
    split_ifs at hz ⊢
    · unfold mixedLeftCost
      apply Finset.sum_eq_zero
      intro j _
      rw [sepL_eq_zero hr.1 (T.index p) hz j]
      simp
    · unfold mixedRightCost
      apply Finset.sum_eq_zero
      intro j _
      rw [sepR_eq_zero hr.2 (T.index p) hz j]
      simp
  have hdamp : (if S.damped then c₀ * (T.homogeneousCost g : ℝ) else 0) = 0 := by
    have hsum_nn : 0 ≤ ∑ q : Fin T.eventCount,
        (if g.val ≤ q.val then sepL S c₀ (T.index q) else sepR S c₀ (T.index q)) := by
      apply Finset.sum_nonneg
      intro q _
      split_ifs
      · exact sepL_nonneg hr.1 _
      · exact sepR_nonneg hr.2 _
    have hdamp_nn : 0 ≤ (if S.damped then c₀ * (T.homogeneousCost g : ℝ) else 0) := by
      split_ifs
      · exact mul_nonneg hc₀.le (Rat.cast_nonneg.mpr (sepHom_nonneg T g))
      · exact le_refl _
    rw [sepCost_eq] at h0
    exact le_antisymm (by linarith) hdamp_nn
  unfold OrderedMixedTree.cost
  rw [Finset.sum_eq_zero (fun p _ => hev p), zero_add]
  by_cases hD : S.damped
  · rw [if_pos hD] at hdamp ⊢
    have hh : ((T.homogeneousCost g : ℚ) : ℝ) = 0 := by
      rcases mul_eq_zero.mp hdamp with h1 | h1
      · exact absurd h1 hc₀.ne'
      · exact h1
    exact_mod_cast hh
  · rw [if_neg hD]

/-- Two distinct gaps cannot both have zero main cost. -/
private theorem sep_gap_lt {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (T : OrderedMixedTree S) (g g' : Fin (T.eventCount + 1)) (hlt : g < g')
    (h : mixedMainCost T.cost c₀ g = 0) (h' : mixedMainCost T.cost c₀ g' = 0) : False := by
  have hgE : g.val < T.eventCount := by
    have h1 := g'.isLt
    have h2 := Fin.lt_def.mp hlt
    omega
  let p : Fin T.eventCount := ⟨g.val, hgE⟩
  have h1 := sep_event_zero hc₀ hr T g h p
  have h2 := sep_event_zero hc₀ hr T g' h' p
  have hgle : g.val ≤ p.val := le_refl _
  have hnotle : ¬ g'.val ≤ p.val := by
    have h3 := Fin.lt_def.mp hlt
    show ¬ g'.val ≤ g.val
    omega
  rw [if_pos hgle] at h1
  rw [if_neg hnotle] at h2
  have hL := sepL_eq_zero hr.1 (T.index p) h1
  have hR := sepR_eq_zero hr.2 (T.index p) h2
  rcases T.fast_event p with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [hL j] at hj
    exact lt_irrefl 0 hj
  · rw [hR j] at hj
    exact lt_irrefl 0 hj

/-- At most one gap has zero main cost. -/
private theorem sep_cluster_card_le {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (T : OrderedMixedTree S) : (mixedCollisionCluster T.cost c₀ 0).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  have ha' : mixedMainCost T.cost c₀ a = 0 := by simpa [mixedCollisionCluster] using ha
  have hb' : mixedMainCost T.cost c₀ b = 0 := by simpa [mixedCollisionCluster] using hb
  rcases lt_trichotomy a b with h | h | h
  · exact (sep_gap_lt hc₀ hr T a b h ha' hb').elim
  · exact h
  · exact (sep_gap_lt hc₀ hr T b a h hb' ha').elim

/-- At charge zero the separated coefficient of a tree vanishes unless the term is the zero-slope,
zero-power, nonnegative-`δ` term. -/
private theorem sep_coef_zero {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (T : OrderedMixedTree S) (B : ℚ) (l : ℕ) (e : ℤ) (h : ¬ (B = 0 ∧ l = 0 ∧ 0 ≤ e)) :
    mixedSeparatedCoefficient T.cost c₀ 0 B l e = 0 := by
  have hKB : ∀ j ∈ mixedCollisionCluster T.cost c₀ 0, (T.cost j).2 = 0 := by
    intro j hj
    apply sep_cost_snd_zero hc₀ hr T j
    simpa [mixedCollisionCluster] using hj
  have hKc := sep_cluster_card_le hc₀ hr T
  have hGK : mixedSlopeGroup T.cost c₀ 0 B ⊆ mixedCollisionCluster T.cost c₀ 0 :=
    Finset.filter_subset _ _
  have hGc : (mixedSlopeGroup T.cost c₀ 0 B).card ≤ 1 := (Finset.card_le_card hGK).trans hKc
  unfold mixedSeparatedCoefficient
  by_cases hB : B = 0
  · by_cases hl : l = 0
    · have he : e < 0 := by
        by_contra hcon
        exact h ⟨hB, hl, not_lt.mp hcon⟩
      have hKG : mixedCollisionCluster T.cost c₀ 0 \ mixedSlopeGroup T.cost c₀ 0 B = ∅ := by
        apply Finset.sdiff_eq_empty_iff_subset.mpr
        intro j hj
        unfold mixedSlopeGroup
        exact Finset.mem_filter.mpr ⟨hj, by rw [hKB j hj, hB]⟩
      rw [hKG, Finset.card_empty]
      apply Finset.sum_eq_zero
      intro k hk
      have hk1 : k < (mixedSlopeGroup T.cost c₀ 0 B).card := by
        rw [Finset.mem_range, hl, Nat.sub_zero] at hk
        exact hk
      have hk0 : k = 0 := by omega
      rw [if_neg]
      simp only [hk0, Nat.cast_zero, add_zero, Nat.cast_zero, not_le]
      exact he
    · have hz : (mixedSlopeGroup T.cost c₀ 0 B).card - l = 0 := by omega
      rw [hz, Finset.range_zero, Finset.sum_empty]
  · have hG0 : mixedSlopeGroup T.cost c₀ 0 B = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j hj hcon
      exact hB (by rw [← hcon, hKB j hj])
    rw [hG0, Finset.card_empty, Nat.zero_sub, Finset.range_zero, Finset.sum_empty]

/-- The tree sum of the separated coefficients at charge zero vanishes unless the term is the
zero-slope, zero-power, nonnegative-`δ` term. -/
private theorem sep_treeSum_zero {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (B : ℚ) (l : ℕ) (e : ℤ) (x : MixedCoefficientPoint S) (h : ¬ (B = 0 ∧ l = 0 ∧ 0 ≤ e)) :
    mixedTreeSeparatedSum c₀ 0 B l e x = 0 := by
  unfold mixedTreeSeparatedSum
  have hterm : ∀ T : OrderedMixedTree S,
      (if (0 : ℝ) ∈ mixedMainCharges T.cost c₀ then
        T.weight x * mixedSeparatedCoefficient T.cost c₀ 0 B l e else 0) = 0 := by
    intro T
    split_ifs
    · rw [sep_coef_zero hc₀ hr T B l e h, mul_zero]
    · rfl
  simp only [hterm, tsum_zero]

/-! ### Charge zero: the separated recipe and its jets -/

/-- A monomial of charge zero with no second-clock or inverse-detuning power and a nonpositive clock
charge: the free monomial and the zero-slope tree terms with `e ≥ 0`. -/
private def sepZeroMono (μ : MixedMonomial) : Prop :=
  μ.rate 0 = 0 ∧ μ.rate 1 = 0 ∧ μ.clockPower 1 = 0 ∧ μ.inversePower 1 = 0 ∧
    μ.inverseDetuningPower = 0 ∧ (μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower ≤ 0

/-- Ambient derivatives keep the rates of a monomial. -/
private theorem sepShift_rate (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).rate = μ.rate := by
  unfold mixedMonomialShift
  split <;> rfl

/-- The separated recipe at charge zero: each term is zero or a zero monomial. -/
private theorem sepBase_zero {S : MixedSpec} {c₀ : ℝ} [Countable (OrderedMixedTree S)]
    (hc₀ : 0 < c₀) (hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (p : ℕ)
    (hcharge : ((mixedSeparatedComplexRecipe S c₀).monomial p).rate 0 +
      c₀ * ((mixedSeparatedComplexRecipe S c₀).monomial p).rate 1 = 0) :
    (∀ (x : MixedCoefficientPoint S) (oL oW : ℂ), (mixedSeparatedComplexRecipe S c₀).coefficient p x oL oW = 0) ∨
      sepZeroMono ((mixedSeparatedComplexRecipe S c₀).monomial p) := by
  classical
  by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = p
  · simp only [mixedSeparatedComplexRecipe, dif_pos h] at hcharge ⊢
    revert hcharge
    rcases h.choose with _ | ⟨ν, B, l, e⟩
    · intro hcharge
      by_cases hd : S.damped
      · simp [mixedSeparatedMonomial, hd] at hcharge
        exact absurd hcharge hc₀.ne'
      · right
        simp [sepZeroMono, mixedSeparatedMonomial, hd]
    · intro hcharge
      simp only [mixedSeparatedMonomial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hcharge
      have hν0 : (ν : ℝ) = 0 := by linarith
      by_cases hcond : B = 0 ∧ l = 0 ∧ 0 ≤ e
      · right
        obtain ⟨hB, hl, he⟩ := hcond
        subst hl
        have hneg : (-e).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
        simp [sepZeroMono, mixedSeparatedMonomial, hν0, hB, hneg, Int.toNat_of_nonneg he]
      · left
        intro x oL oW
        simp only [hν0]
        exact sep_treeSum_zero hc₀ hr B l e x hcond
  · left
    intro x oL oW
    simp [mixedSeparatedComplexRecipe, h]

/-- The clock-power shift of a zero monomial stays a zero monomial. -/
private theorem sepZero_shift_c {μ : MixedMonomial} (h : sepZeroMono μ) :
    sepZeroMono { μ with clockPower := Function.update μ.clockPower 0 (μ.clockPower 0 - 1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨h0, h1, ?_, h3, h4, ?_⟩
  · dsimp only
    rw [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    exact h2
  · dsimp only
    rw [Function.update_self]
    omega

/-- The second-clock power shift of a zero monomial stays a zero monomial. -/
private theorem sepZero_shift_c1 {μ : MixedMonomial} (h : sepZeroMono μ) :
    sepZeroMono { μ with clockPower := Function.update μ.clockPower 1 (μ.clockPower 1 - 1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨h0, h1, ?_, h3, h4, h5⟩
  dsimp only
  rw [Function.update_self, h2]

/-- The inverse-clock shift of a zero monomial stays a zero monomial. -/
private theorem sepZero_shift_d {μ : MixedMonomial} (h : sepZeroMono μ) :
    sepZeroMono { μ with inversePower := Function.update μ.inversePower 0 (μ.inversePower 0 + 1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨h0, h1, h2, ?_, h4, ?_⟩
  · dsimp only
    rw [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    exact h3
  · dsimp only
    rw [Function.update_self]
    push_cast
    omega

/-- The detuning-power shift of a zero monomial stays a zero monomial. -/
private theorem sepZero_shift_s {μ : MixedMonomial} (h : sepZeroMono μ) :
    sepZeroMono { μ with detuningPower := μ.detuningPower - 1 } := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨h0, h1, h2, h3, h4, ?_⟩
  dsimp only
  omega

/-- The coefficients of the jets of the separated recipe do not depend on the clock remainders. -/
private theorem sepJet_coef_indep {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {c₀ : ℝ} [Countable (OrderedMixedTree S)] (word : List (Fin a)) :
    ∀ (p : ℕ) (x : MixedCoefficientPoint S) (oL oW : ℂ),
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p x oL oW =
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p x 0 0 := by
  induction word with
  | nil =>
    intro p x oL oW
    classical
    by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = p
    · simp only [MixedComplexRecipe.jet, mixedSeparatedComplexRecipe, dif_pos h]
      rcases h.choose with _ | ⟨ν, B, l, e⟩ <;> rfl
    · simp [MixedComplexRecipe.jet, mixedSeparatedComplexRecipe, h]
  | cons j rest ih =>
    intro p x oL oW
    obtain ⟨w, vL, vW, hdef⟩ : ∃ (w : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ),
        MixedComplexRecipe.jet C (j :: rest) (mixedSeparatedComplexRecipe S c₀) =
          MixedComplexRecipe.derivative w vL vW
            (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)) :=
      ⟨_, _, _, rfl⟩
    rw [hdef]
    simp only [MixedComplexRecipe.derivative]
    split_ifs with hk
    · have e1 : (fun y => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
          (p / 11) y oL oW) = fun y => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
          (p / 11) y 0 0 := funext fun y => ih (p / 11) y oL oW
      have e2 : (fun s => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
          (p / 11) x s oW) = fun _ => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
          (p / 11) x 0 0 := funext fun s => ih (p / 11) x s oW
      have e3 : (fun s => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
          (p / 11) x oL s) = fun _ => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
          (p / 11) x 0 0 := funext fun s => ih (p / 11) x oL s
      have e4 : (fun s => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
          (p / 11) x s 0) = fun _ => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
          (p / 11) x 0 0 := funext fun s => ih (p / 11) x s 0
      have e5 : (fun s => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
          (p / 11) x 0 s) = fun _ => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
          (p / 11) x 0 0 := funext fun s => ih (p / 11) x 0 s
      rw [e1, e2, e3, e4, e5]
      simp
    · rw [ih (p / 11) x oL oW]

/-- Charge-zero terms of the jets of the separated recipe: each coefficient is zero or the monomial is a
zero monomial. -/
private theorem sepJet_zero {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {c₀ : ℝ} [Countable (OrderedMixedTree S)] (hc₀ : 0 < c₀)
    (hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (word : List (Fin a)) :
    ∀ (p : ℕ),
      ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 0 +
        c₀ * ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 1 = 0 →
      (∀ (x : MixedCoefficientPoint S) (oL oW : ℂ),
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p x oL oW = 0) ∨
      sepZeroMono ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p) := by
  induction word with
  | nil => intro p hp; exact sepBase_zero hc₀ hr p hp
  | cons j rest ih =>
    intro p hp
    obtain ⟨w, vL, vW, hdef⟩ : ∃ (w : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ),
        MixedComplexRecipe.jet C (j :: rest) (mixedSeparatedComplexRecipe S c₀) =
          MixedComplexRecipe.derivative w vL vW
            (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)) :=
      ⟨_, _, _, rfl⟩
    rw [hdef] at hp ⊢
    have hmon : ∀ q : ℕ, (MixedComplexRecipe.derivative w vL vW
        (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀))).monomial q =
          mixedMonomialShift ((MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).monomial (q / 11))
            (q % 11) := fun _ => rfl
    have hq : ((MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).monomial (p / 11)).rate 0 +
        c₀ * ((MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).monomial (p / 11)).rate 1 = 0 := by
      rw [hmon, sepShift_rate] at hp
      exact hp
    have hcoef : ∀ x oL oW, (MixedComplexRecipe.derivative w vL vW
        (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀))).coefficient p x oL oW =
          if p % 11 = 0 then
            fderiv ℂ (fun y => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
                (p / 11) y oL oW) x w.2 +
              w.1.1 * deriv (fun s => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
                (p / 11) x s oW) oL +
              w.1.2 * deriv (fun s => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
                (p / 11) x oL s) oW
          else mixedMonomialFactor ((MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).monomial
                (p / 11)) vL vW (p % 11) *
              (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient (p / 11) x oL oW :=
      fun _ _ _ => rfl
    rcases ih (p / 11) hq with hz | hJ
    · left
      intro x oL oW
      rw [hcoef]
      have hz' : ∀ y oL' oW', (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
          (p / 11) y oL' oW' = 0 := fun y oL' oW' => hz y oL' oW'
      split_ifs
      · have e1 : (fun y => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
            (p / 11) y oL oW) = fun _ => 0 := funext fun y => hz' y oL oW
        have e2 : (fun s => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
            (p / 11) x s oW) = fun _ => 0 := funext fun s => hz' x s oW
        have e3 : (fun s => (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).coefficient
            (p / 11) x oL s) = fun _ => 0 := funext fun s => hz' x oL s
        rw [e1, e2, e3]
        simp
      · rw [hz' x oL oW, mul_zero]
    · obtain ⟨-, -, -, hi1, hid, -⟩ := id hJ
      obtain ⟨k, hk⟩ : ∃ k : ℕ, p % 11 = k := ⟨_, rfl⟩
      have hk11 : k < 11 := by omega
      rw [hmon, hk]
      interval_cases k
      · exact Or.inr hJ
      · exact Or.inr hJ
      · exact Or.inr (sepZero_shift_c hJ)
      · exact Or.inr (sepZero_shift_d hJ)
      · exact Or.inr (sepZero_shift_s hJ)
      · left
        intro x oL oW
        rw [hcoef x oL oW]
        simp [hk, mixedMonomialFactor, hid]
      · exact Or.inr hJ
      · exact Or.inr (sepZero_shift_c1 hJ)
      · left
        intro x oL oW
        rw [hcoef x oL oW]
        simp [hk, mixedMonomialFactor, hi1]
      · exact Or.inr (sepZero_shift_s hJ)
      · left
        intro x oL oW
        rw [hcoef x oL oW]
        simp [hk, mixedMonomialFactor, hid]

/-- A used detuning ratio slot `Q + 2 + m + l` (with `l` after the detuning node) is `Z_l / Z_{i'}`. -/
private theorem sepCharge_slot_ratioH {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (c₀ ν : ℝ) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (x : ComplexSpace (n + k)) (l : Fin m)
    (t : Fin (Q + 2 * m + 2)) (ht : t.val = Q + 2 + m + l.val) (hlt : mixedDetuningNode A c₀ < l)
    (hdepI : mixedDetuningNode A c₀ ∉ Set.range F.freeNode) (hdep : l ∉ Set.range F.freeNode) :
    flagShiftFrom E 0 (mixedSepExponent A c₀ ν Q dec t) x *
        mixedSepFactor Y c₀ ν Q dec t (complexOrdinaryPart x) =
      flagScales E x l / flagScales E x (mixedDetuningNode A c₀) := by
  have hnot1 : ¬ t.val < Q := by omega
  have hnot2 : ¬ t.val = Q := by omega
  have hnot3 : ¬ t.val < Q + 1 + m := by omega
  have hnot4 : ¬ t.val = Q + 1 + m := by omega
  have hlt3 : t.val < Q + 2 + 2 * m := by have := l.isLt; omega
  have hi : (mixedDetuningNode A c₀).val < t.val - (Q + 2 + m) := by
    rw [ht, show Q + 2 + m + l.val - (Q + 2 + m) = l.val by omega]
    exact hlt
  have hidx : t.val - (Q + 2 + m) = l.val := by omega
  have hexp : mixedSepExponent A c₀ ν Q dec t =
      F.coefficient (mixedDetuningNode A c₀) - F.coefficient l := by
    unfold mixedSepExponent
    simp only [dif_neg hnot1, if_neg hnot2, dif_neg hnot3, if_neg hnot4, dif_pos hlt3, dif_pos hi]
    simp only [hidx, Fin.eta]
  have hfac : mixedSepFactor Y c₀ ν Q dec t (complexOrdinaryPart x) =
      Complex.exp (E.background (complexOrdinaryPart x) l -
        E.background (complexOrdinaryPart x) (mixedDetuningNode A c₀)) := by
    unfold mixedSepFactor
    simp only [dif_neg hnot1, if_neg hnot2, dif_neg hnot3, if_neg hnot4, dif_pos hlt3, dif_pos hi]
    simp only [hidx, Fin.eta]
  rw [hexp, hfac, sepCharge_shift_eq, sepCharge_flagScales_dep E x l hdep,
    sepCharge_flagScales_dep E x _ hdepI, ← Complex.exp_sub, ← Complex.exp_add]
  congr 1
  simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- The argument of a presentation at a point is the shift times the factor of its exponent. -/
private theorem sepCharge_argument_eq {G : MixedTreeCoefficients S} {c₀ : ℝ} {R : MixedComplexRecipe S}
    {A : PrimitiveFlagMap (.mixed S C) D} {Y : MixedChartData A E} (M : MixedSepChargeRooms G Y R c₀)
    (ν : ℝ) (hν : 0 ≤ ν) (t : Fin (M.size ν + 2 * m + 2)) (x : ComplexSpace (n + k)) :
    (M.presentation ν hν).argument t x =
      flagShiftFrom E 0 (mixedSepExponent A c₀ ν (M.size ν) (M.dec ν) t) x *
        mixedSepFactor Y c₀ ν (M.size ν) (M.dec ν) t (complexOrdinaryPart x) :=
  rfl

/-- The clock part of a monomial, once its slot `j` is known. -/
private theorem sepCharge_clockPart_eq {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ) (enc : ℚ × ℕ × ℕ → Option (Fin Q)) (B : ℚ)
    (μ : MixedMonomial) (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) (j : Fin Q)
    (hj : enc (B, ((μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower).toNat,
      (-((μ.detuningPower : ℤ) - μ.inverseDetuningPower)).toNat) = some j) :
    mixedSepClockPart Y c₀ Q enc B μ y =
      y.1 ⟨j.val, by omega⟩ * ((mixedLeadCoeff A : ℂ) * (1 + mixedSepThetaL Y Q y)) ^
          ((μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower).toNat *
        (y.1 ⟨Q, by omega⟩ * (1 + mixedSepThetaL Y Q y)⁻¹) ^
          (-((μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower)).toNat *
        (if 0 ≤ (μ.detuningPower : ℤ) - μ.inverseDetuningPower then
          mixedSepDelta Y c₀ Q y ^ ((μ.detuningPower : ℤ) - μ.inverseDetuningPower).toNat
        else ((mixedLeadCoeff A : ℂ) / (mixedDetuningLeadCoeff A c₀ : ℂ) * (1 + mixedSepThetaL Y Q y) /
          (1 + mixedSepThetaH Y c₀ Q y)) ^ (-((μ.detuningPower : ℤ) - μ.inverseDetuningPower)).toNat) := by
  unfold mixedSepClockPart
  simp only [hj]

/-- The charge-zero clock part of a monomial with vanishing inverse detuning power and nonpositive clock
charge is the monomial `L^c L^{-d} H^s` at the passage point. -/
private theorem sepCharge_zeroClockPart_eq {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ) (μ : MixedMonomial)
    (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) (L H Zi Zi' : ℂ)
    (hZi : Zi ≠ 0) (hZi' : Zi' ≠ 0) (hP : (mixedLeadCoeff A : ℂ) ≠ 0)
    (hR : (mixedDetuningLeadCoeff A c₀ : ℂ) ≠ 0) (huL : 1 + mixedSepThetaL Y Q y ≠ 0)
    (huH : 1 + mixedSepThetaH Y c₀ Q y ≠ 0)
    (hL : L = (mixedLeadCoeff A : ℂ) * Zi * (1 + mixedSepThetaL Y Q y))
    (hH : H = (mixedDetuningLeadCoeff A c₀ : ℂ) * Zi' * (1 + mixedSepThetaH Y c₀ Q y))
    (hh0 : y.1 ⟨Q, by omega⟩ = 1 / ((mixedLeadCoeff A : ℂ) * Zi))
    (hsl : y.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩ = Zi' / Zi)
    (hlp : (μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower ≤ 0)
    (he : 0 ≤ (μ.detuningPower : ℤ) - μ.inverseDetuningPower) :
    mixedSepZeroClockPart Y c₀ Q μ y =
      L ^ μ.clockPower 0 * (L⁻¹) ^ μ.inversePower 0 * H ^ μ.detuningPower * (H⁻¹) ^ μ.inverseDetuningPower := by
  have hLne : L ≠ 0 := by
    rw [hL]
    exact mul_ne_zero (mul_ne_zero hP hZi) huL
  have hHne : H ≠ 0 := by
    rw [hH]
    exact mul_ne_zero (mul_ne_zero hR hZi') huH
  have hδ : mixedSepDelta Y c₀ Q y = H / L := by
    unfold mixedSepDelta
    rw [hsl, hL, hH]
    field_simp
  have hh : y.1 ⟨Q, by omega⟩ * (1 + mixedSepThetaL Y Q y)⁻¹ = L⁻¹ := by
    rw [hh0, hL]
    field_simp
  have hb : (((-((μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower)).toNat : ℕ) : ℤ) =
      -((μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower) :=
    Int.toNat_of_nonneg (by omega)
  have hab : ((0 : ℕ) : ℤ) - ((((-((μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower -
      μ.inverseDetuningPower)).toNat : ℕ) : ℤ)) =
      (μ.clockPower 0 : ℤ) - μ.inversePower 0 + ((μ.detuningPower : ℤ) - μ.inverseDetuningPower) := by
    rw [Nat.cast_zero, hb]
    ring
  have hcore := sepCharge_core L H hLne hHne 0 _ (μ.clockPower 0) (μ.inversePower 0)
    (μ.detuningPower) (μ.inverseDetuningPower) hab
  have hpow : (H / L) ^ ((μ.detuningPower : ℤ) - μ.inverseDetuningPower).toNat =
      (H / L) ^ ((μ.detuningPower : ℤ) - μ.inverseDetuningPower) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg he]
  simp only [mixedSepZeroClockPart]
  rw [if_pos ⟨hlp, he⟩, hh, hδ, hpow]
  rw [pow_zero, one_mul] at hcore
  exact hcore

/-- Band-zero extraction of a separated charge excludes zero detuning.
The detuning is its nonzero leading flag scale times a unit whose correction has norm below one quarter.
Source: `08-mixed.tex:453–485`. -/
theorem mixed_sep_detuning_ne_zero_of_extractDomain {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (M : MixedSepChargeRooms G Y (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀)
    (ν : ℝ) (hν : 0 ≤ ν) {x : ComplexSpace (n + k)} (hx : x ∈ (M.presentation ν hν).extractDomain 0) :
    (Y.point x).1.2 - (c₀ : ℂ) * (Y.point x).1.1 ≠ 0 := by
  classical
  have hlt : mixedLeadNode A < mixedDetuningNode A c₀ := M.detuning_lead
  have hdepI : mixedLeadNode A ∉ Set.range F.freeNode := sepCharge_lead_dep A
  have hdepI' : mixedDetuningNode A c₀ ∉ Set.range F.freeNode := sepCharge_detNode_dep A c₀ hlt
  have hAL : (mixedLeadCoeff A : ℂ) ≠ 0 := by
    exact_mod_cast (mixedLeadCoeff_pos A).ne'
  have hAH : (mixedDetuningLeadCoeff A c₀ : ℂ) ≠ 0 := sepCharge_detLead_ne A c₀ hlt
  have hZi_ne : flagScales E x (mixedLeadNode A) ≠ 0 := by
    rw [sepCharge_flagScales_dep E x _ hdepI]
    exact Complex.exp_ne_zero _
  have hZi'_ne : flagScales E x (mixedDetuningNode A c₀) ≠ 0 := by
    rw [sepCharge_flagScales_dep E x _ hdepI']
    exact Complex.exp_ne_zero _
  obtain ⟨y0, hy0⟩ : ∃ y0 : (Fin (M.size ν + 2 * m + 2) → ℂ) × ComplexSpace n,
      y0 = (M.presentation ν hν).pointAt 0 x := ⟨_, rfl⟩
  have hy2 : y0.2 = complexOrdinaryPart x := by
    rw [hy0]
    rfl
  have hy1 : ∀ t : Fin (M.size ν + 2 * m + 2), y0.1 t = (M.presentation ν hν).argument t x := by
    intro t
    rw [hy0]
    simp [FlagPresentation.pointAt, FlagPresentation.Early]
  have hroom := hx.2
  rw [← hy0] at hroom
  obtain ⟨-, -, hΘL, hΘH, -, -⟩ := hroom
  have huL : 1 + mixedSepThetaL Y (M.size ν) y0 ≠ 0 := by
    intro h
    have h' : mixedSepThetaL Y (M.size ν) y0 = -1 := by linear_combination h
    rw [h'] at hΘL
    norm_num at hΘL
  have huH : 1 + mixedSepThetaH Y c₀ (M.size ν) y0 ≠ 0 := by
    intro h
    have h' : mixedSepThetaH Y c₀ (M.size ν) y0 = -1 := by linear_combination h
    rw [h'] at hΘH
    norm_num at hΘH
  have hlead_slot : y0.1 ⟨M.size ν, by omega⟩ =
      1 / ((mixedLeadCoeff A : ℂ) * flagScales E x (mixedLeadNode A)) := by
    rw [hy1, sepCharge_argument_eq]
    exact sepCharge_slot_lead Y c₀ ν (M.size ν) (M.dec ν) x ⟨M.size ν, by omega⟩ rfl hdepI
  have hdet_slot : y0.1 ⟨M.size ν + 1 + m, by omega⟩ =
      1 / ((mixedDetuningLeadCoeff A c₀ : ℂ) * flagScales E x (mixedDetuningNode A c₀)) := by
    rw [hy1, sepCharge_argument_eq]
    exact sepCharge_slot_detLead Y c₀ ν (M.size ν) (M.dec ν) x ⟨M.size ν + 1 + m, by omega⟩ rfl hdepI'
  have hratioL : ∀ l : Fin m, MixedRatioUsed A l →
      y0.1 ⟨M.size ν + 1 + l.val, by omega⟩ = flagScales E x l / flagScales E x (mixedLeadNode A) := by
    intro l hl
    have hlt' : mixedLeadNode A < l := by
      rcases lt_trichotomy (mixedLeadNode A) l with h | h | h
      · exact h
      · exact absurd h.symm hl.1
      · exact absurd ((sepCharge_mixedPrimary_coeff A l).trans (sepCharge_clock_before A l h)) hl.2
    rw [hy1, sepCharge_argument_eq]
    exact sepCharge_slot_ratioL Y c₀ ν (M.size ν) (M.dec ν) x l ⟨M.size ν + 1 + l.val, by omega⟩ rfl hlt'
      hdepI ((mixedPrimary A).primary_logs l hl.2)
  have hratioδ : y0.1 ⟨M.size ν + 1 + (mixedDetuningNode A c₀).val, by omega⟩ =
      flagScales E x (mixedDetuningNode A c₀) / flagScales E x (mixedLeadNode A) := by
    rw [hy1, sepCharge_argument_eq]
    exact sepCharge_slot_ratioL Y c₀ ν (M.size ν) (M.dec ν) x (mixedDetuningNode A c₀)
      ⟨M.size ν + 1 + (mixedDetuningNode A c₀).val, by omega⟩ rfl hlt hdepI hdepI'
  have hratioH : ∀ l : Fin m, mixedDetuningRatioCoeff A c₀ l ≠ 0 →
      y0.1 ⟨M.size ν + 2 + m + l.val, by omega⟩ =
        flagScales E x l / flagScales E x (mixedDetuningNode A c₀) := by
    intro l hl
    have hne : l ≠ mixedDetuningNode A c₀ := by
      intro h
      apply hl
      unfold mixedDetuningRatioCoeff
      rw [if_pos h]
    have hcoef : mixedDetuningCoeff A c₀ l ≠ 0 := by
      intro h
      apply hl
      unfold mixedDetuningRatioCoeff
      rw [if_neg hne, h, zero_div]
    have hlt' : mixedDetuningNode A c₀ < l := sepCharge_det_after A c₀ hlt l hcoef hne
    rw [hy1, sepCharge_argument_eq]
    exact sepCharge_slot_ratioH Y c₀ ν (M.size ν) (M.dec ν) x l ⟨M.size ν + 2 + m + l.val, by omega⟩ rfl
      hlt' hdepI' (sepCharge_det_dep A c₀ l hcoef)
  have hLc : flagComplexClock E (A.clockExpression 0) (Y.clock 0) x =
      (mixedLeadCoeff A : ℂ) * flagScales E x (mixedLeadNode A) * (1 + mixedSepThetaL Y (M.size ν) y0) :=
    sepCharge_leadTheta Y (M.size ν) y0 (flagScales E x)
      (flagComplexClock E (A.clockExpression 0) (Y.clock 0) x) ((Y.clock 0).value (complexOrdinaryPart x))
      rfl (by rw [hy2]) hZi_ne hlead_slot hratioL
  have hHc : flagComplexClock E (A.clockExpression 1) (Y.clock 1) x -
      (c₀ : ℂ) * flagComplexClock E (A.clockExpression 0) (Y.clock 0) x =
      (mixedDetuningLeadCoeff A c₀ : ℂ) * flagScales E x (mixedDetuningNode A c₀) *
        (1 + mixedSepThetaH Y c₀ (M.size ν) y0) :=
    sepCharge_detTheta Y c₀ (M.size ν) y0 (flagScales E x) _
      (mixedSepDetuningOrdinary Y c₀ (complexOrdinaryPart x))
      (sepCharge_H_split Y c₀ x) (by rw [hy2]) hlt hZi'_ne hdet_slot hratioH
  change flagComplexClock E (A.clockExpression 1) (Y.clock 1) x -
    (c₀ : ℂ) * flagComplexClock E (A.clockExpression 0) (Y.clock 0) x ≠ 0
  rw [hHc]
  exact mul_ne_zero (mul_ne_zero hAH hZi'_ne) huH

/- Proof sketch. As `mixed_chargePart_eq_function` (Pending/MixedChargeExpansion.lean): at band `0` every slot carries its actual
value; term by term the clock part at actual arguments is `e^{-(ν - B c₀) L - B W} L^{c-d} H^{s-u}` (the clock slot of `(B, a, τ)` is
`Z_i^a (Z_i/Z_{i'})^τ e^{-νL - BH}`, `L = A_L Z_i (1+Θ_L)`, `H = A_H Z_{i'} (1+Θ_H)`, `δ = H/L`), for every term with nonzero coefficient
(`M.enc_complete`); the coefficients do not read the clock remainders. `Θ_L = Σ (c_l/A_L)(Z_l/Z_i) + o_L h₀` with `h₀ = 1/(A_L Z_i)`
(the slot factor carries `1/A_L`), so `A_L Z_i (1 + Θ_L)` is the complex clock; the same for `H`. At `ν = 0`: with `0 < c₀` and
positive rates every tree charge and the damped free monomial have positive charge, so only the free family (rates `0`, powers `0`)
has nonzero coefficients there, and its clock part is `mixedSepZeroClockPart = 1`. -/
/-- At a point of the band-zero extraction domain the separated charge part is the charge function at the passage point. -/
theorem mixed_sep_chargePart_eq_function {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (M : MixedSepChargeRooms G Y (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀)
    (hc₀ : 0 < c₀) (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) {x : ComplexSpace (n + k)} (hx : x ∈ (M.presentation ν hν).extractDomain 0) :
    (M.presentation ν hν).chargePart x =
      mixedSepChargeFunction (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν (Y.point x) := by
  classical
  have hlt : mixedLeadNode A < mixedDetuningNode A c₀ := M.detuning_lead
  have hdepI : mixedLeadNode A ∉ Set.range F.freeNode := sepCharge_lead_dep A
  have hdepI' : mixedDetuningNode A c₀ ∉ Set.range F.freeNode := sepCharge_detNode_dep A c₀ hlt
  have hAL : (mixedLeadCoeff A : ℂ) ≠ 0 := by
    exact_mod_cast (mixedLeadCoeff_pos A).ne'
  have hAH : (mixedDetuningLeadCoeff A c₀ : ℂ) ≠ 0 := sepCharge_detLead_ne A c₀ hlt
  have hZi_ne : flagScales E x (mixedLeadNode A) ≠ 0 := by
    rw [sepCharge_flagScales_dep E x _ hdepI]
    exact Complex.exp_ne_zero _
  have hZi'_ne : flagScales E x (mixedDetuningNode A c₀) ≠ 0 := by
    rw [sepCharge_flagScales_dep E x _ hdepI']
    exact Complex.exp_ne_zero _
  obtain ⟨y0, hy0⟩ : ∃ y0 : (Fin (M.size ν + 2 * m + 2) → ℂ) × ComplexSpace n,
      y0 = (M.presentation ν hν).pointAt 0 x := ⟨_, rfl⟩
  have hy2 : y0.2 = complexOrdinaryPart x := by
    rw [hy0]
    rfl
  have hy1 : ∀ t : Fin (M.size ν + 2 * m + 2), y0.1 t = (M.presentation ν hν).argument t x := by
    intro t
    rw [hy0]
    simp [FlagPresentation.pointAt, FlagPresentation.Early]
  have hroom := hx.2
  rw [← hy0] at hroom
  obtain ⟨-, -, hΘL, hΘH, -, -⟩ := hroom
  have huL : 1 + mixedSepThetaL Y (M.size ν) y0 ≠ 0 := by
    intro h
    have h' : mixedSepThetaL Y (M.size ν) y0 = -1 := by linear_combination h
    rw [h'] at hΘL
    norm_num at hΘL
  have huH : 1 + mixedSepThetaH Y c₀ (M.size ν) y0 ≠ 0 := by
    intro h
    have h' : mixedSepThetaH Y c₀ (M.size ν) y0 = -1 := by linear_combination h
    rw [h'] at hΘH
    norm_num at hΘH
  have hlead_slot : y0.1 ⟨M.size ν, by omega⟩ =
      1 / ((mixedLeadCoeff A : ℂ) * flagScales E x (mixedLeadNode A)) := by
    rw [hy1, sepCharge_argument_eq]
    exact sepCharge_slot_lead Y c₀ ν (M.size ν) (M.dec ν) x ⟨M.size ν, by omega⟩ rfl hdepI
  have hdet_slot : y0.1 ⟨M.size ν + 1 + m, by omega⟩ =
      1 / ((mixedDetuningLeadCoeff A c₀ : ℂ) * flagScales E x (mixedDetuningNode A c₀)) := by
    rw [hy1, sepCharge_argument_eq]
    exact sepCharge_slot_detLead Y c₀ ν (M.size ν) (M.dec ν) x ⟨M.size ν + 1 + m, by omega⟩ rfl hdepI'
  have hratioL : ∀ l : Fin m, MixedRatioUsed A l →
      y0.1 ⟨M.size ν + 1 + l.val, by omega⟩ = flagScales E x l / flagScales E x (mixedLeadNode A) := by
    intro l hl
    have hlt' : mixedLeadNode A < l := by
      rcases lt_trichotomy (mixedLeadNode A) l with h | h | h
      · exact h
      · exact absurd h.symm hl.1
      · exact absurd ((sepCharge_mixedPrimary_coeff A l).trans (sepCharge_clock_before A l h)) hl.2
    rw [hy1, sepCharge_argument_eq]
    exact sepCharge_slot_ratioL Y c₀ ν (M.size ν) (M.dec ν) x l ⟨M.size ν + 1 + l.val, by omega⟩ rfl hlt'
      hdepI ((mixedPrimary A).primary_logs l hl.2)
  have hratioδ : y0.1 ⟨M.size ν + 1 + (mixedDetuningNode A c₀).val, by omega⟩ =
      flagScales E x (mixedDetuningNode A c₀) / flagScales E x (mixedLeadNode A) := by
    rw [hy1, sepCharge_argument_eq]
    exact sepCharge_slot_ratioL Y c₀ ν (M.size ν) (M.dec ν) x (mixedDetuningNode A c₀)
      ⟨M.size ν + 1 + (mixedDetuningNode A c₀).val, by omega⟩ rfl hlt hdepI hdepI'
  have hratioH : ∀ l : Fin m, mixedDetuningRatioCoeff A c₀ l ≠ 0 →
      y0.1 ⟨M.size ν + 2 + m + l.val, by omega⟩ =
        flagScales E x l / flagScales E x (mixedDetuningNode A c₀) := by
    intro l hl
    have hne : l ≠ mixedDetuningNode A c₀ := by
      intro h
      apply hl
      unfold mixedDetuningRatioCoeff
      rw [if_pos h]
    have hcoef : mixedDetuningCoeff A c₀ l ≠ 0 := by
      intro h
      apply hl
      unfold mixedDetuningRatioCoeff
      rw [if_neg hne, h, zero_div]
    have hlt' : mixedDetuningNode A c₀ < l := sepCharge_det_after A c₀ hlt l hcoef hne
    rw [hy1, sepCharge_argument_eq]
    exact sepCharge_slot_ratioH Y c₀ ν (M.size ν) (M.dec ν) x l ⟨M.size ν + 2 + m + l.val, by omega⟩ rfl
      hlt' hdepI' (sepCharge_det_dep A c₀ l hcoef)
  have hLc : flagComplexClock E (A.clockExpression 0) (Y.clock 0) x =
      (mixedLeadCoeff A : ℂ) * flagScales E x (mixedLeadNode A) * (1 + mixedSepThetaL Y (M.size ν) y0) :=
    sepCharge_leadTheta Y (M.size ν) y0 (flagScales E x)
      (flagComplexClock E (A.clockExpression 0) (Y.clock 0) x) ((Y.clock 0).value (complexOrdinaryPart x))
      rfl (by rw [hy2]) hZi_ne hlead_slot hratioL
  have hHc : flagComplexClock E (A.clockExpression 1) (Y.clock 1) x -
      (c₀ : ℂ) * flagComplexClock E (A.clockExpression 0) (Y.clock 0) x =
      (mixedDetuningLeadCoeff A c₀ : ℂ) * flagScales E x (mixedDetuningNode A c₀) *
        (1 + mixedSepThetaH Y c₀ (M.size ν) y0) :=
    sepCharge_detTheta Y c₀ (M.size ν) y0 (flagScales E x) _
      (mixedSepDetuningOrdinary Y c₀ (complexOrdinaryPart x))
      (sepCharge_H_split Y c₀ x) (by rw [hy2]) hlt hZi'_ne hdet_slot hratioH
  set L := flagComplexClock E (A.clockExpression 0) (Y.clock 0) x with hLdef
  set W := flagComplexClock E (A.clockExpression 1) (Y.clock 1) x with hWdef
  set Zi := flagScales E x (mixedLeadNode A) with hZidef
  set Zi' := flagScales E x (mixedDetuningNode A c₀) with hZi'def
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = (mixedComplexLayout C
      (fun j => (Y.bounded j).value (complexOrdinaryPart x))).2 := ⟨_, rfl⟩
  let R := MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)
  show mixedSepChargeValue Y R c₀ ν (M.size ν) (M.enc ν) ((M.presentation ν hν).pointAt 0 x) =
    mixedSepChargeFunction R c₀ ν (Y.point x)
  rw [← hy0]
  unfold mixedSepChargeValue mixedSepChargeFunction
  simp only [MixedChartData.point]
  rw [hy2, ← hCp, ← hLdef, ← hWdef]
  refine tsum_congr fun p => ?_
  by_cases hcond : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧
      (R.monomial p).clockPower 1 = 0 ∧ (R.monomial p).inversePower 1 = 0
  · rw [if_pos hcond, if_pos hcond]
    have hcoefL : R.coefficient p Cp ((Y.clock 0).value (complexOrdinaryPart x))
        ((Y.clock 1).value (complexOrdinaryPart x)) = R.coefficient p Cp 0 0 :=
      sepJet_coef_indep (C := C) (c₀ := c₀) word p Cp _ _
    rw [hcoefL]
    by_cases hz : R.coefficient p Cp 0 0 = 0
    · rw [hz]
      simp
    · have hne : R.coefficient p ≠ 0 := by
        intro h
        apply hz
        rw [h]
        rfl
      by_cases hν0 : ν = 0
      · have hch : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = 0 := by
          rw [hcond.1, hν0]
        rcases sepJet_zero (C := C) (c₀ := c₀) hc₀ hrates word p hch with hzero | hJ
        · exact absurd (hzero Cp 0 0) hz
        · obtain ⟨h0r, h1r, -, -, h4r, h5r⟩ := hJ
          rw [if_pos hν0]
          have hzc := sepCharge_zeroClockPart_eq Y c₀ (M.size ν) (R.monomial p) y0 L (W - c₀ * L) Zi Zi'
            hZi_ne hZi'_ne hAL hAH huL huH hLc hHc hlead_slot hratioδ
            (by rw [h4r, Nat.cast_zero, sub_zero]; exact h5r)
            (by rw [h4r, Nat.cast_zero, sub_zero]; positivity)
          rw [hzc, h0r, h1r]
          simp only [Complex.ofReal_zero, zero_mul, neg_zero, sub_zero, zero_sub,
            Complex.exp_zero]
          ring
      · rw [if_neg hν0]
        obtain ⟨B, hB, hsome⟩ := M.enc_complete ν p hne hcond.1 hcond.2.1 hcond.2.2
        have hex : ∃ B' : ℚ, (B' : ℝ) = (R.monomial p).rate 1 := ⟨B, hB⟩
        rw [dif_pos hex]
        have hchoose : hex.choose = B := Rat.cast_injective (hex.choose_spec.trans hB.symm)
        rw [hchoose]
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
        rw [sepCharge_clockPart_eq Y c₀ (M.size ν) (M.enc ν) B (R.monomial p) y0 j hj]
        rw [hy1 ⟨j.val, by have := j.isLt; omega⟩, sepCharge_argument_eq,
          sepCharge_slot_clock Y c₀ ν hν0 (M.size ν) (M.dec ν) x ⟨j.val, by have := j.isLt; omega⟩ j.isLt B _ _
            (M.dec_enc ν _ j hj) hdepI hdepI']
        have key := sepCharge_monomial_core (Complex.exp (-((ν : ℂ) * L + (B : ℂ) * (W - c₀ * L))))
          Zi Zi' (mixedLeadCoeff A : ℂ) (mixedDetuningLeadCoeff A c₀ : ℂ)
          (1 + mixedSepThetaL Y (M.size ν) y0) (1 + mixedSepThetaH Y c₀ (M.size ν) y0)
          (y0.1 ⟨M.size ν, by omega⟩) (y0.1 ⟨M.size ν + 1 + (mixedDetuningNode A c₀).val, by
            have := (mixedDetuningNode A c₀).isLt; omega⟩)
          L (W - c₀ * L)
          (((R.monomial p).clockPower 0 : ℤ) - (R.monomial p).inversePower 0 +
            (R.monomial p).detuningPower - (R.monomial p).inverseDetuningPower)
          (((R.monomial p).detuningPower : ℤ) - (R.monomial p).inverseDetuningPower)
          ((R.monomial p).clockPower 0) ((R.monomial p).inversePower 0)
          ((R.monomial p).detuningPower) ((R.monomial p).inverseDetuningPower)
          hZi_ne hZi'_ne hAL hAH huL huH hLc hHc hlead_slot hratioδ (by ring) rfl
        have hexp : Complex.exp (-((R.monomial p).rate 0 : ℂ) * L - ((R.monomial p).rate 1 : ℂ) * W) =
            Complex.exp (-((ν : ℂ) * L + (B : ℂ) * (W - c₀ * L))) := by
          congr 1
          have hr : ((R.monomial p).rate 0 : ℂ) + c₀ * ((R.monomial p).rate 1 : ℂ) = (ν : ℂ) := by
            exact_mod_cast hcond.1
          have hBc : (B : ℂ) = ((R.monomial p).rate 1 : ℂ) := by
            rw [← hB, Complex.ofReal_ratCast]
          rw [hBc]
          linear_combination (-L) * hr
        rw [hexp]
        unfold mixedSepDelta
        linear_combination (R.coefficient p Cp 0 0) * key
  · rw [if_neg hcond, if_neg hcond]

end Hilbert16.MixedLayers
