import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionCostValues
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionResiduePolynomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.ConvolutionSeparated
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.FringeCosine
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.NearExpProduct
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.NearExpProductHalf
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.NearExpRatio
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ArcDecay
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ChargeCut
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ChargeLattice
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ClockFacts
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ClockRowUpper
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ClockRows
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ClocksCenter
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ColConstBound
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ColDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ColumnCut
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.CommonEdge
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ConeDistance
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ConeSector
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ConeSectorOff
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ConeWidth
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.DepthConvert
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ExpIntegral
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.Jets
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.LargeArcBound
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.LatticeShift
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.PoleProduct
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.PolygonMargin
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.RayDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.RayForm
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.RegroupFinite
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.RetainedSlot
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.RetainedSummable
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.RoomBase
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.RoomShift
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SectorConvolution
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SectorDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ShiftedDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ShiftedSlots
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SideRow
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SideShift
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SlopeProduct
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SlotsBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SlotsCentre
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SlotsExp
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.TailDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.TreeRegroup
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.TreeTailSum
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ValueShift
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallTransition_flagScaleVector_fixed (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  classical
  unfold flagScaleVector
  funext i
  let T := flagScaleStep F B X
  have hcoord : ∀ μ v, ∀ hv : v < m, m - v = μ → ∀ d, μ ≤ d →
      (T^[d] 0) ⟨v, hv⟩ = (T^[d + 1] 0) ⟨v, hv⟩ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro v hv hmeasure d hd
      cases d with
      | zero => omega
      | succ d' =>
        rw [Function.iterate_succ_apply' T d' 0,
          Function.iterate_succ_apply' T (d' + 1) 0]
        by_cases hfree : (⟨v, hv⟩ : Fin m) ∈ Set.range F.freeNode
        · simp [T, flagScaleStep, hfree]
        · have hsum :
            (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d'] 0) j)) =
              (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d' + 1] 0) j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient ⟨v, hv⟩ j = 0
            · simp [hzero]
            · have hlt : v < j.val := by
                by_contra hn
                have hle : j.val ≤ v := Nat.le_of_not_gt hn
                have htri := F.triangular ⟨v, hv⟩ j (Fin.le_iff_val_le_val.mpr hle)
                exact hzero htri
              have hmeasure' : m - j.val < μ := by omega
              have hstep : m - j.val ≤ d' := by omega
              have hrec := ih (m - j.val) hmeasure' j.val j.isLt rfl d' hstep
              rw [hrec]
          simp [T, flagScaleStep, hfree, hsum]
  have hstable := hcoord (m - i.val) i.val i.isLt rfl m (by omega)
  rw [Function.iterate_succ_apply' T m 0] at hstable
  exact hstable.symm

private theorem smallTransition_flagScales_dependent_eq {E : FlagChartExtension D}
    (x : ComplexSpace (n + k)) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i =
      Complex.exp (∑ l, (F.coefficient i l : ℂ) * flagScales E x l +
        E.background (complexOrdinaryPart x) i) := by
  have hfixed := congrFun (smallTransition_flagScaleVector_fixed F (E.background (complexOrdinaryPart x))
    (complexFreePart x)) i
  simpa [flagScales, flagScaleStep, hi] using hfixed.symm

private theorem smallTransition_binModulus_mem_binRange {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {x₀ x : ComplexSpace (n + k)} {p : ℤ} {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀)
    (hεlog : (1 + ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ ≤ Real.log 2)
    (hB : ‖(fastExtension D).background (complexOrdinaryPart x) g.ratioNode -
        (fastExtension D).background (complexOrdinaryPart x₀) g.ratioNode‖ ≤ ε₀)
    (hZ : ∀ l : Fin m, g.leadingNode 0 ≤ l →
        ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤ ε₀)
    (hbin₀ : binModulus (fastExtension D) g.ratioNode x₀ ∈
        Set.Icc ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p + 1))) :
    binModulus (fastExtension D) g.ratioNode x ∈ binRange p ∧
      (2 : ℝ) ^ (p - 3) < binModulus (fastExtension D) g.ratioNode x ∧
      binModulus (fastExtension D) g.ratioNode x < (2 : ℝ) ^ (p + 3) := by
  classical
  let E := fastExtension D
  let k₀ := g.ratioNode
  let Z := flagScales E x
  let Z₀ := flagScales E x₀
  have hkx : Z k₀ = Complex.exp (∑ l, (F.coefficient k₀ l : ℂ) * Z l +
      E.background (complexOrdinaryPart x) k₀) :=
    smallTransition_flagScales_dependent_eq x g.ratio_dependent
  have hkx₀ : Z₀ k₀ = Complex.exp (∑ l, (F.coefficient k₀ l : ℂ) * Z₀ l +
      E.background (complexOrdinaryPart x₀) k₀) :=
    smallTransition_flagScales_dependent_eq x₀ g.ratio_dependent
  let Δ : ℂ := (∑ l, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)) +
      (E.background (complexOrdinaryPart x) k₀ - E.background (complexOrdinaryPart x₀) k₀)
  have hsum_eq :
      (∑ l, (F.coefficient k₀ l : ℂ) * Z l + E.background (complexOrdinaryPart x) k₀) =
        (∑ l, (F.coefficient k₀ l : ℂ) * Z₀ l + E.background (complexOrdinaryPart x₀) k₀) + Δ := by
    dsimp [Δ]
    have hcongr : ∑ l : Fin m, (F.coefficient k₀ l : ℂ) * Z₀ l +
        ∑ l : Fin m, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l) =
        ∑ l : Fin m, (F.coefficient k₀ l : ℂ) * Z l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    linear_combination -hcongr
  have hZexp : Z k₀ = Z₀ k₀ * Complex.exp Δ := by
    rw [hkx, hkx₀, hsum_eq, Complex.exp_add]
  have hmod_eq : binModulus E k₀ x = binModulus E k₀ x₀ * Real.exp Δ.re := by
    change ‖Z k₀‖ = ‖Z₀ k₀‖ * Real.exp Δ.re
    rw [hZexp, norm_mul, Complex.norm_exp]
  have hterm_le : ∀ l : Fin m,
      ‖(F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ ≤ |F.coefficient k₀ l| * ε₀ := by
    intro l
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hle : l ≤ k₀
    · rw [F.triangular k₀ l hle, abs_zero, zero_mul, zero_mul]
    · have hlt : k₀ < l := not_le.mp hle
      have hlead : g.leadingNode 0 ≤ l := le_of_lt (lt_trans g.leading_lt_ratio hlt)
      exact mul_le_mul_of_nonneg_left (hZ l hlead) (abs_nonneg _)
  have hsum_norm :
      ‖∑ l : Fin m, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ ≤
        (∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ := by
    calc
      ‖∑ l : Fin m, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ ≤
          ∑ l : Fin m, ‖(F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |F.coefficient k₀ l| * ε₀ := Finset.sum_le_sum (fun l _ => hterm_le l)
      _ = (∑ l : Fin m, |F.coefficient k₀ l|) * ε₀ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ := by
        refine mul_le_mul_of_nonneg_right ?_ hε₀
        exact Finset.single_le_sum (f := fun i : Fin m => ∑ l : Fin m, |F.coefficient i l|)
          (fun i _ => Finset.sum_nonneg (fun l _ => abs_nonneg (F.coefficient i l)))
          (Finset.mem_univ k₀)
  have hΔnorm : ‖Δ‖ ≤ Real.log 2 := by
    calc
      ‖Δ‖ ≤ ‖∑ l : Fin m, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ +
          ‖E.background (complexOrdinaryPart x) k₀ - E.background (complexOrdinaryPart x₀) k₀‖ :=
        norm_add_le _ _
      _ ≤ (∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ + ε₀ := add_le_add hsum_norm hB
      _ = (1 + ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ := by ring
      _ ≤ Real.log 2 := hεlog
  have hΔre_abs : |Δ.re| ≤ Real.log 2 := (Complex.abs_re_le_norm Δ).trans hΔnorm
  have hΔre_low : -Real.log 2 ≤ Δ.re := neg_le_of_abs_le hΔre_abs
  have hΔre_high : Δ.re ≤ Real.log 2 := le_of_abs_le hΔre_abs
  have hexp_low : (2 : ℝ)⁻¹ ≤ Real.exp Δ.re := by
    calc
      (2 : ℝ)⁻¹ = (Real.exp (Real.log 2))⁻¹ := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (-Real.log 2) := (Real.exp_neg _).symm
      _ ≤ Real.exp Δ.re := Real.exp_le_exp.mpr hΔre_low
  have hexp_high : Real.exp Δ.re ≤ 2 := by
    calc
      Real.exp Δ.re ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hΔre_high
      _ = 2 := Real.exp_log (by norm_num)
  have ht₀_nonneg : 0 ≤ binModulus E k₀ x₀ := norm_nonneg _
  have hmod_low : (2 : ℝ) ^ (p - 2) ≤ binModulus E k₀ x := by
    have hp : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ (p - 1) * (2 : ℝ)⁻¹ := by
      have : p - 2 = (p - 1) - 1 := by ring
      rw [this, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, div_eq_mul_inv]
    rw [hmod_eq, hp]
    exact mul_le_mul hbin₀.1 hexp_low (by norm_num) ht₀_nonneg
  have hmod_high : binModulus E k₀ x ≤ (2 : ℝ) ^ (p + 2) := by
    have hp : (2 : ℝ) ^ (p + 2) = (2 : ℝ) ^ (p + 1) * 2 := by
      have : p + 2 = (p + 1) + 1 := by ring
      rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rw [hmod_eq, hp]
    exact mul_le_mul hbin₀.2 hexp_high (Real.exp_pos _).le (by positivity)
  have hlt_low : (2 : ℝ) ^ (p - 3) < (2 : ℝ) ^ (p - 2) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hlt_high : (2 : ℝ) ^ (p + 2) < (2 : ℝ) ^ (p + 3) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  exact ⟨⟨hmod_low, hmod_high⟩, lt_of_lt_of_le hlt_low hmod_low, lt_of_le_of_lt hmod_high hlt_high⟩

private theorem smallTransition_extraWeight_ge_clockRow_sum {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) :
    4 * (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 ≤ fastExtraWeight g := by
  classical
  let s₀ : FastSlotIndex g := ⟨FastSlot.charge, trivial⟩
  let l₀ : Fin m := g.leadingNode 0
  have hl₀_pos : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hexp : ∀ l : Fin m,
      fastSlotExponent g (smallOmega S : ℝ) 1 s₀.1 l = g.clockRow 0 l := by
    intro l
    have hcw : fastChargeWeight 1 = 1 := by unfold fastChargeWeight; norm_num
    simp [s₀, fastSlotExponent, hcw, smallOmega]
  have hexp₀ : |fastSlotExponent g (smallOmega S : ℝ) 1 s₀.1 l₀| = g.leadingCoeff 0 := by
    rw [hexp l₀]
    exact abs_of_pos hl₀_pos
  have hsum_s₀ :
      ∑ l : Fin m, |g.clockRow 0 l| / g.leadingCoeff 0 ≤
        ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (smallOmega S : ℝ) 1 s₀.1 l| /
            |fastSlotExponent g (smallOmega S : ℝ) 1 s₀.1 l'| := by
    refine Finset.sum_le_sum (fun l _ => ?_)
    have hmem : l₀ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ l₀
    have hle := Finset.single_le_sum
      (f := fun l' : Fin m => |fastSlotExponent g (smallOmega S : ℝ) 1 s₀.1 l| /
        |fastSlotExponent g (smallOmega S : ℝ) 1 s₀.1 l'|)
      (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) hmem
    simpa [hexp l, hexp₀] using hle
  have hsum_all :
      ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (smallOmega S : ℝ) 1 s₀.1 l| /
            |fastSlotExponent g (smallOmega S : ℝ) 1 s₀.1 l'| ≤
        ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
    have hle := Finset.single_le_sum
      (f := fun s : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
      (fun s _ => Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun l' _ =>
        div_nonneg (abs_nonneg _) (abs_nonneg _)))) (Finset.mem_univ s₀)
    simpa [s₀, fastSlotExponent, fastChargeWeight] using hle
  unfold fastExtraWeight
  have hdiv : 4 * (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 =
      4 * (∑ l : Fin m, |g.clockRow 0 l| / g.leadingCoeff 0) := by
    rw [← Finset.sum_div]
    ring
  rw [hdiv]
  exact mul_le_mul_of_nonneg_left (hsum_s₀.trans hsum_all) (by norm_num)

private theorem smallTransition_sideWeight_sufficiency {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {N ε s X Y K : ℝ}
    (hε : 0 < ε) (hN : ε < N)
    (hs : max 1 (N / ε) * (2 + fastExtraWeight g) ≤ s)
    (hY : 0 ≤ Y) (hbuf : s * Y ≤ X) :
    4 * N * (∑ l : Fin m, |g.clockRow 0 l|) * Y ≤ ε * g.leadingCoeff 0 * X ∧
      (N - 3 * ε / 4) * g.leadingCoeff 0 * X - (N - ε / 2) * K ≤
        (N - ε / 2) * (g.leadingCoeff 0 * X - (∑ l : Fin m, |g.clockRow 0 l|) * Y - K) := by
  let c := ∑ l : Fin m, |g.clockRow 0 l|
  let A_L := g.leadingCoeff 0
  have hA_pos : 0 < A_L := g.leading_pos 0
  have hc_nonneg : 0 ≤ c := Finset.sum_nonneg (fun l _ => abs_nonneg _)
  have hEW_nonneg : 0 ≤ fastExtraWeight g := fastExtraWeight_nonneg g
  have hmax : N / ε ≤ max 1 (N / ε) := le_max_right 1 (N / ε)
  have hNε_pos : 0 < N / ε := div_pos (lt_trans hε hN) hε
  have h4c : 4 * c ≤ A_L * (2 + fastExtraWeight g) := by
    have h1 := (div_le_iff₀ hA_pos).mp (smallTransition_extraWeight_ge_clockRow_sum g)
    have h2 : fastExtraWeight g * A_L ≤ (2 + fastExtraWeight g) * A_L := by nlinarith
    linarith
  have hs_lower : (N / ε) * (4 * c) ≤ s * A_L := by
    calc
      (N / ε) * (4 * c) ≤ (N / ε) * (A_L * (2 + fastExtraWeight g)) :=
        mul_le_mul_of_nonneg_left h4c hNε_pos.le
      _ = ((N / ε) * (2 + fastExtraWeight g)) * A_L := by ring
      _ ≤ (max 1 (N / ε) * (2 + fastExtraWeight g)) * A_L := by
        refine mul_le_mul_of_nonneg_right ?_ hA_pos.le
        exact mul_le_mul_of_nonneg_right hmax (by linarith)
      _ ≤ s * A_L := mul_le_mul_of_nonneg_right hs hA_pos.le
  have h4NcY : 4 * N * c * Y ≤ ε * A_L * X := by
    have h1 : (N / ε) * (4 * c) * Y ≤ s * A_L * Y :=
      mul_le_mul_of_nonneg_right hs_lower hY
    have h2 : s * A_L * Y = A_L * (s * Y) := by ring
    have h3 : A_L * (s * Y) ≤ A_L * X := mul_le_mul_of_nonneg_left hbuf hA_pos.le
    have h4 : (N / ε) * (4 * c) * Y ≤ A_L * X := h1.trans (h2.trans_le h3)
    have h5 := mul_le_mul_of_nonneg_left h4 hε.le
    have h6 : ε * ((N / ε) * (4 * c) * Y) = 4 * N * c * Y := by
      field_simp [hε.ne']
    linarith
  refine ⟨h4NcY, ?_⟩
  have hNpos : 0 < N := lt_trans hε hN
  have hsub : (N - ε / 2) * c * Y ≤ N * c * Y := by
    nlinarith [mul_nonneg hc_nonneg hY]
  have hbound : 4 * ((N - ε / 2) * c * Y) ≤ ε * A_L * X := by linarith
  linarith

section SmallTailLibrary

open Complex

/-! ### Library part RA: sectors of the tree tails (membership and the residue identity of one sector) -/

private theorem stTail_cone_norm_ge_left (u w : ℂ) (x y : ℝ) (hw : w ≠ 0) :
    |x| * |(starRingEnd ℂ u * w).im| / ‖w‖ ≤ ‖(x : ℂ) * u + (y : ℂ) * w‖ := by
  rw [div_le_iff₀ (norm_pos_iff.mpr hw)]
  exact abs_mul_abs_im_le_norm_add_mul u w x y

private theorem stTail_cone_norm_ge_right (u w : ℂ) (x y : ℝ) (hu : u ≠ 0) :
    |y| * |(starRingEnd ℂ u * w).im| / ‖u‖ ≤ ‖(x : ℂ) * u + (y : ℂ) * w‖ := by
  have h := abs_mul_abs_im_le_norm_add_mul w u y x
  have him : |(starRingEnd ℂ w * u).im| = |(starRingEnd ℂ u * w).im| := by
    have : starRingEnd ℂ w * u = starRingEnd ℂ (starRingEnd ℂ u * w) := by
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [this, Complex.conj_im, abs_neg]
  rw [him, add_comm] at h
  rw [div_le_iff₀ (norm_pos_iff.mpr hu)]
  exact h

private theorem stTail_ne_zero_of_im (u w : ℂ) (huw : 0 < (starRingEnd ℂ u * w).im) : u ≠ 0 ∧ w ≠ 0 := by
  constructor
  · rintro rfl
    simp at huw
  · rintro rfl
    simp at huw

/-- A cone point with nonzero coefficients is not zero. -/
private theorem stTail_cone_ne_zero (u w : ℂ) (huw : 0 < (starRingEnd ℂ u * w).im) (x y : ℝ) (hy : y ≠ 0) :
    (x : ℂ) * u + (y : ℂ) * w ≠ 0 := by
  have hu := (stTail_ne_zero_of_im u w huw).1
  have h := stTail_cone_norm_ge_right u w x y hu
  intro h0
  rw [h0, norm_zero] at h
  have : 0 < |y| * |(starRingEnd ℂ u * w).im| / ‖u‖ :=
    div_pos (mul_pos (abs_pos.mpr hy) (abs_pos.mpr huw.ne')) (norm_pos_iff.mpr hu)
  linarith

private theorem stTail_cone_ne_zero' (u w : ℂ) (huw : 0 < (starRingEnd ℂ u * w).im) (x y : ℝ) (hx : x ≠ 0) :
    (x : ℂ) * u + (y : ℂ) * w ≠ 0 := by
  have hw := (stTail_ne_zero_of_im u w huw).2
  have h := stTail_cone_norm_ge_left u w x y hw
  intro h0
  rw [h0, norm_zero] at h
  have : 0 < |x| * |(starRingEnd ℂ u * w).im| / ‖w‖ :=
    div_pos (mul_pos (abs_pos.mpr hx) (abs_pos.mpr huw.ne')) (norm_pos_iff.mpr hw)
  linarith

/-- Membership of a cone point with nonzero coefficients in the annular sector of the cone. -/
private theorem stTail_mem (V u w : ℂ) (huw : 0 < (starRingEnd ℂ u * w).im) {x y r₀ R : ℝ} (hr₀ : 0 < r₀)
    (hlo : r₀ < ‖(x : ℂ) * u + (y : ℂ) * w‖) (hhi : ‖(x : ℂ) * u + (y : ℂ) * w‖ < R) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    (InSector V r₀ R (arg u) (arg u + arg (w / u)) (V + ((x : ℂ) * u + (y : ℂ) * w)) ↔ (0 < x ∧ 0 < y)) ∧
      (InSector V r₀ R (arg u) (arg u + arg (w / u)) (V + ((x : ℂ) * u + (y : ℂ) * w)) ∨
        OffSector V r₀ R (arg u) (arg u + arg (w / u)) (V + ((x : ℂ) * u + (y : ℂ) * w))) := by
  by_cases hpos : 0 < x ∧ 0 < y
  · have hin := inSector_of_cone V u w huw hpos.1 hpos.2 hlo hhi
    exact ⟨⟨fun _ => hpos, fun _ => hin⟩, Or.inl hin⟩
  · have hneg : x < 0 ∨ y < 0 := by
      rcases not_and_or.mp hpos with h | h
      · exact Or.inl (lt_of_le_of_ne (not_lt.mp h) hx)
      · exact Or.inr (lt_of_le_of_ne (not_lt.mp h) hy)
    have hoff : OffSector V r₀ R (arg u) (arg u + arg (w / u)) (V + ((x : ℂ) * u + (y : ℂ) * w)) :=
      offSector_of_not_cone V u w huw hr₀ hneg
    refine ⟨⟨fun hin => ?_, fun h => absurd h hpos⟩, Or.inr hoff⟩
    obtain ⟨ρ, hρ, θ, hθ, heq⟩ := hin
    exact absurd heq (hoff ρ (Set.Ioo_subset_Icc_self hρ) θ (Set.Ioo_subset_Icc_self hθ))

private theorem stTail_exp_arg (u : ℂ) (hu : u ≠ 0) : exp ((arg u : ℂ) * I) = u / (‖u‖ : ℂ) := by
  have h := norm_mul_exp_arg_mul_I u
  have hn : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hu).ne'
  rw [eq_div_iff hn, mul_comm]
  exact h

private theorem stTail_exp_arg_add (u w : ℂ) (hu : u ≠ 0) (hw : w ≠ 0) :
    exp (((arg u + arg (w / u) : ℝ) : ℂ) * I) = w / (‖w‖ : ℂ) := by
  have hwu : w / u ≠ 0 := div_ne_zero hw hu
  push_cast
  rw [add_mul, Complex.exp_add, stTail_exp_arg u hu, stTail_exp_arg (w / u) hwu, norm_div]
  have hn : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hu).ne'
  have hn' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hw).ne'
  push_cast
  field_simp

/-- The integrand of the tree tails is continuous along a ray that avoids every pole. -/
private theorem stTail_continuousOn_ray (r : ℕ) (a : Fin (r + 1) → ℂ) (L V e : ℂ) (s : Set ℝ)
    (havoid : ∀ ρ ∈ s, ∀ j, V + (ρ : ℂ) * e + a j ≠ 0) :
    ContinuousOn (fun ρ : ℝ => exp ((V + (ρ : ℂ) * e) * L) * ∏ j, (V + (ρ : ℂ) * e + a j)⁻¹) s := by
  apply ContinuousOn.mul
  · exact Continuous.continuousOn (by fun_prop)
  · apply continuousOn_finset_prod
    intro j _
    exact ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) (fun ρ hρ => havoid ρ hρ j)

open Classical in
/-- One sector of the tree tails: when every pole is a cone point `V + x u + y w` with nonzero coefficients at distance
in `(r₀, R)` from the vertex, the rays and arcs of the sector give `2π i` times the residue terms of the poles with
positive coefficients. -/
private theorem stTail_sector (r : ℕ) (a : Fin (r + 1) → ℂ) (L V u w : ℂ) (huw : 0 < (starRingEnd ℂ u * w).im)
    {r₀ R : ℝ} (hr₀ : 0 < r₀) (x y : Fin (r + 1) → ℝ)
    (hpole : ∀ j, -a j = V + ((x j : ℂ) * u + (y j : ℂ) * w)) (hx : ∀ j, x j ≠ 0) (hy : ∀ j, y j ≠ 0)
    (hlo : ∀ j, r₀ < ‖(x j : ℂ) * u + (y j : ℂ) * w‖) (hhi : ∀ j, ‖(x j : ℂ) * u + (y j : ℂ) * w‖ < R) :
    sectorRay (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) V (u / (‖u‖ : ℂ)) r₀ R -
        sectorRay (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) V (w / (‖w‖ : ℂ)) r₀ R +
        I * sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) V R (arg u) (arg u + arg (w / u)) -
        I * sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) V r₀ (arg u) (arg u + arg (w / u)) =
      2 * Real.pi * I * ∑ v ∈ convolutionCostValues a,
        if (∃ j, a j = v ∧ 0 < x j ∧ 0 < y j) then exp (-v * L) * convolutionResiduePolynomial a v L else 0 := by
  obtain ⟨hu, hw⟩ := stTail_ne_zero_of_im u w huw
  have hrR : r₀ < R := (hlo 0).trans (hhi 0)
  have hmem := fun j => stTail_mem V u w huw hr₀ (hlo j) (hhi j) (hx j) (hy j)
  have hwidth := arg_div_mem_Ioo_of_cone u w huw
  have hθ : arg u < arg u + arg (w / u) := by linarith [hwidth.1]
  have hθ₂ : arg u + arg (w / u) < arg u + 2 * Real.pi := by linarith [hwidth.2, Real.pi_pos]
  have hconv := sectorBoundaryIntegral_convolution r a L V hr₀ hrR hθ hθ₂ (fun j => by
    rw [hpole j]; exact (hmem j).2)
  -- the edges avoid the poles
  have havoid₁ : ∀ ρ ∈ Set.Icc r₀ R, ∀ j, V + (ρ : ℂ) * exp ((arg u : ℂ) * I) + a j ≠ 0 := by
    intro ρ _ j h0
    have hj := hpole j
    rw [stTail_exp_arg u hu] at h0
    have hn : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hu).ne'
    apply stTail_cone_ne_zero u w huw (x j - ρ / ‖u‖) (y j) (hy j)
    have : a j = -(V + ((x j : ℂ) * u + (y j : ℂ) * w)) := by rw [← hj, neg_neg]
    rw [this] at h0
    push_cast
    linear_combination -h0
  have havoid₂ : ∀ ρ ∈ Set.Icc r₀ R, ∀ j,
      V + (ρ : ℂ) * exp (((arg u + arg (w / u) : ℝ) : ℂ) * I) + a j ≠ 0 := by
    intro ρ _ j h0
    have hj := hpole j
    rw [stTail_exp_arg_add u w hu hw] at h0
    have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hw).ne'
    apply stTail_cone_ne_zero' u w huw (x j) (y j - ρ / ‖w‖) (hx j)
    have : a j = -(V + ((x j : ℂ) * u + (y j : ℂ) * w)) := by rw [← hj, neg_neg]
    rw [this] at h0
    push_cast
    linear_combination -h0
  have hrays := sectorBoundaryIntegral_eq_rays (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) V hr₀ hrR.le
    (stTail_continuousOn_ray r a L V _ _ havoid₁) (stTail_continuousOn_ray r a L V _ _ havoid₂)
  rw [stTail_exp_arg u hu, stTail_exp_arg_add u w hu hw] at hrays
  rw [← hrays, hconv, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
  have hiff : InSector V r₀ R (arg u) (arg u + arg (w / u)) (-a j) ↔ ∃ i, a i = a j ∧ 0 < x i ∧ 0 < y i := by
    constructor
    · intro hin
      rw [hpole j] at hin
      exact ⟨j, rfl, (hmem j).1.mp hin⟩
    · rintro ⟨i, hi, hpos⟩
      rw [← hi, hpole i]
      exact (hmem i).1.mpr hpos
  by_cases hP : ∃ i, a i = a j ∧ 0 < x i ∧ 0 < y i
  · rw [if_pos (hiff.mpr hP), if_pos hP]
  · rw [if_neg (fun h => hP (hiff.mp h)), if_neg hP]


/-! ### Library part RB: the partition of the tail residues into three sectors -/

private theorem stTail_cost_inj {r : ℕ} (A B : Fin (r + 1) → ℝ) (h : ℂ) (hhim : h.im ≠ 0) {i j : Fin (r + 1)}
    (hij : (A i : ℂ) + h * (B i : ℂ) = (A j : ℂ) + h * (B j : ℂ)) : A i = A j ∧ B i = B j := by
  have him := congrArg Complex.im hij
  have hre := congrArg Complex.re hij
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_add, mul_zero, add_zero, add_re, mul_re,
    sub_zero, zero_mul] at him hre
  have hB : B i = B j := by
    have : h.im * (B i - B j) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hhim
    · linarith
  refine ⟨?_, hB⟩
  rw [hB] at hre
  linarith

/-! ### Library part RC: the contour identity of the tree tails -/

private theorem stTail_avoid_u {r : ℕ} (a : Fin (r + 1) → ℂ) (V u w : ℂ) (huw : 0 < (starRingEnd ℂ u * w).im)
    (x y : Fin (r + 1) → ℝ) (hpole : ∀ j, -a j = V + ((x j : ℂ) * u + (y j : ℂ) * w)) (hy : ∀ j, y j ≠ 0) :
    ∀ ρ : ℝ, ∀ j, V + (ρ : ℂ) * (u / (‖u‖ : ℂ)) + a j ≠ 0 := by
  intro ρ j h0
  have hj := hpole j
  apply stTail_cone_ne_zero u w huw (x j - ρ / ‖u‖) (y j) (hy j)
  have : a j = -(V + ((x j : ℂ) * u + (y j : ℂ) * w)) := by rw [← hj, neg_neg]
  rw [this] at h0
  push_cast
  linear_combination -h0

private theorem stTail_avoid_w {r : ℕ} (a : Fin (r + 1) → ℂ) (V u w : ℂ) (huw : 0 < (starRingEnd ℂ u * w).im)
    (x y : Fin (r + 1) → ℝ) (hpole : ∀ j, -a j = V + ((x j : ℂ) * u + (y j : ℂ) * w)) (hx : ∀ j, x j ≠ 0) :
    ∀ ρ : ℝ, ∀ j, V + (ρ : ℂ) * (w / (‖w‖ : ℂ)) + a j ≠ 0 := by
  intro ρ j h0
  have hj := hpole j
  apply stTail_cone_ne_zero' u w huw (x j) (y j - ρ / ‖w‖) (hx j)
  have : a j = -(V + ((x j : ℂ) * u + (y j : ℂ) * w)) := by rw [← hj, neg_neg]
  rw [this] at h0
  push_cast
  linear_combination -h0

private theorem stTail_ray_integrable {r : ℕ} (a : Fin (r + 1) → ℂ) (L V e : ℂ) (r₀ R : ℝ)
    (havoid : ∀ ρ : ℝ, ∀ j, V + (ρ : ℂ) * e + a j ≠ 0) :
    IntervalIntegrable (fun ρ : ℝ => (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (V + (ρ : ℂ) * e) * e)
      MeasureTheory.volume r₀ R := by
  apply ContinuousOn.intervalIntegrable
  exact (stTail_continuousOn_ray _ a L V e _ (fun ρ _ j => havoid ρ j)).mul continuousOn_const

private theorem stTail_im_conj_mul_neg_one (h : ℂ) : (starRingEnd ℂ (-h) * (-1 : ℂ)).im = -h.im := by
  simp [Complex.mul_im]

private theorem stTail_im_conj_mul_slant (h : ℂ) (K' : ℝ) :
    (starRingEnd ℂ (-h) * (-1 + (K' : ℂ) * h)).im = -h.im := by
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    map_neg]
  ring

/-! ### Library part RD: the contour identity of the tree tails for `Im h > 0` -/

private theorem stTail_im_conj_neg_one_mul (h : ℂ) : (starRingEnd ℂ (-1 : ℂ) * (-h)).im = h.im := by
  simp [Complex.mul_im]

private theorem stTail_im_conj_slant_mul (h : ℂ) (K' : ℝ) :
    (starRingEnd ℂ (-1 + (K' : ℂ) * h) * (-h)).im = h.im := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    map_add, map_neg, map_one, map_mul, Complex.conj_ofReal]
  ring

open Classical in
private theorem stTail_sum_and_comm {r : ℕ} (a : Fin (r + 1) → ℂ) (F : ℂ → ℂ) (p q : Fin (r + 1) → Prop) :
    (∑ v ∈ convolutionCostValues a, if (∃ j, a j = v ∧ p j ∧ q j) then F v else 0) =
      ∑ v ∈ convolutionCostValues a, if (∃ j, a j = v ∧ q j ∧ p j) then F v else 0 := by
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hc : ∃ j, a j = v ∧ p j ∧ q j
  · obtain ⟨j, h1, h2, h3⟩ := hc
    rw [if_pos ⟨j, h1, h2, h3⟩, if_pos ⟨j, h1, h3, h2⟩]
  · rw [if_neg hc, if_neg (fun ⟨j, h1, h3, h2⟩ => hc ⟨j, h1, h2, h3⟩)]

/-! ### Library part RE: generic contour facts -/


private theorem stTailR₀_le_one (μ : ℝ) (h : ℂ) : stTailR₀ μ h ≤ 1 := min_le_left _ _

private theorem stTailR₀_le (μ : ℝ) (h : ℂ) : stTailR₀ μ h ≤ μ * |h.im| / 2 := min_le_right _ _

private theorem stTail_re_dir (V z L : ℂ) (ρ : ℝ) (hz : z ≠ 0) :
    ((V + (ρ : ℂ) * (z / (‖z‖ : ℂ))) * L).re = (V * L).re + ρ * (z * L).re / ‖z‖ := by
  have : (V + (ρ : ℂ) * (z / (‖z‖ : ℂ))) * L = V * L + ((ρ / ‖z‖ : ℝ) : ℂ) * (z * L) := by
    push_cast; ring
  rw [this, Complex.add_re, Complex.re_ofReal_mul]
  ring

private theorem stTail_near_right (u e₀ z : ℂ) (x y : ℝ) (hz : z = -((x : ℂ) * u + (y : ℂ) * e₀)) (hu : u ≠ 0) :
    |y| * |(starRingEnd ℂ u * e₀).im| / ‖u‖ ≤ ‖z‖ := by
  rw [hz, norm_neg]; exact stTail_cone_norm_ge_right u e₀ x y hu

private theorem stTail_near_left (u e₀ z : ℂ) (x y : ℝ) (hz : z = -((x : ℂ) * u + (y : ℂ) * e₀)) (he : e₀ ≠ 0) :
    |x| * |(starRingEnd ℂ u * e₀).im| / ‖e₀‖ ≤ ‖z‖ := by
  rw [hz, norm_neg]; exact stTail_cone_norm_ge_left u e₀ x y he

private theorem stTail_norm_unit (z : ℂ) (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact div_self (norm_ne_zero_iff.mpr hz)

/-! ### Library part RF: arc decay and constants -/

private theorem smallPoleConst_nonneg {f lam μ Y₀ S : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hS : 0 ≤ S) :
    0 ≤ smallPoleConst f lam μ Y₀ S := by
  unfold smallPoleConst
  apply mul_nonneg _ (Real.exp_pos _).le
  have : 0 < S + 1 := by linarith
  positivity

private theorem smallTailBudget_nonneg {f : ℝ} (hf : 0 < f) (r : ℕ) : 0 ≤ smallTailBudget f r := by
  unfold smallTailBudget; positivity

private theorem stTail_re_unit_nonpos (u L : ℂ) (hu : u ≠ 0) (h : (u * L).re ≤ 0) :
    (u / (‖u‖ : ℂ) * L).re ≤ 0 := by
  have : u / (‖u‖ : ℂ) * L = ((1 / ‖u‖ : ℝ) : ℂ) * (u * L) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

/-- `Re (s L) ≤ Re (V L)` on the arcs of a sector whose two edges decay. -/
private theorem stTail_arc_decay (V u w L : ℂ) (huw : 0 < (starRingEnd ℂ u * w).im) (hu : (u * L).re ≤ 0)
    (hw : (w * L).re ≤ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ y ∈ Set.Icc (arg u) (arg u + arg (w / u)), ((V + (ρ : ℂ) * exp ((y : ℂ) * I)) * L).re ≤ (V * L).re := by
  intro y hy
  obtain ⟨hu0, hw0⟩ := stTail_ne_zero_of_im u w huw
  have hwid := arg_div_mem_Ioo_of_cone u w huw
  have hdec := re_exp_mul_nonpos_of_edges L hy.1 hy.2 (by linarith [hwid.2])
    (by rw [stTail_exp_arg u hu0]; exact stTail_re_unit_nonpos u L hu0 hu)
    (by rw [stTail_exp_arg_add u w hu0 hw0]; exact stTail_re_unit_nonpos w L hw0 hw)
  have : (V + (ρ : ℂ) * exp ((y : ℂ) * I)) * L = V * L + (ρ : ℂ) * (exp ((y : ℂ) * I) * L) := by ring
  rw [this, Complex.add_re, Complex.re_ofReal_mul]
  nlinarith

/-- A radius beyond every cost and every bounded vertex. -/
private theorem stTail_radius (r : ℕ) (a : Fin (r + 1) → ℂ) (f M : ℝ) (hf : 0 < f) (hM : 0 ≤ M) :
    ∃ R : ℝ, 1 ≤ R ∧ 9 / 16 * f * r ≤ R ∧ ∀ (V : ℂ), ‖V‖ ≤ M → ∀ R' : ℝ, R ≤ R' → ∀ j,
      ‖V‖ + ‖a j‖ ≤ R' / 2 ∧ ‖a j + V‖ < R' := by
  refine ⟨2 * (M + ∑ j, ‖a j‖) + 9 / 16 * f * r + 2, ?_, ?_, ?_⟩
  · have : 0 ≤ ∑ j, ‖a j‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have : 0 ≤ 9 / 16 * f * r := by positivity
    linarith
  · have : 0 ≤ ∑ j, ‖a j‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    linarith
  · intro V hV R' hR' j
    have hs : ‖a j‖ ≤ ∑ i, ‖a i‖ :=
      Finset.single_le_sum (f := fun i => ‖a i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
    have : 0 ≤ 9 / 16 * f * r := by positivity
    have hs0 : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have h1 : ‖V‖ + ‖a j‖ ≤ R' / 2 := by linarith
    refine ⟨h1, ?_⟩
    have := norm_add_le (a j) V
    have : 0 < R' := by linarith
    linarith

/-- A cost `A + h B` with `A ≥ 0`, `B ≥ -K₀ A`, `K₀ ‖h‖ ≤ 1/4` and `h` in the half-plane `Re h ≥ -‖h‖/2` has modulus
at least `3/4 A` (for `B ≥ 0` the distance from `-A` to the ray `ℝ₊ h` is at least `A sin 60°`). -/
private theorem stCost_norm_half {A B K₀ : ℝ} (h : ℂ) (hA : 0 ≤ A) (hK₀ : 0 ≤ K₀) (hB : -(K₀ * A) ≤ B)
    (hh : -(‖h‖ / 2) ≤ h.re) (hhK : K₀ * ‖h‖ ≤ 1 / 4) : 3 / 4 * A ≤ ‖(A : ℂ) + h * (B : ℂ)‖ := by
  have hnn := norm_nonneg ((A : ℂ) + h * (B : ℂ))
  have hh0 := norm_nonneg h
  by_cases hB0 : 0 ≤ B
  · have hsq : ‖(A : ℂ) + h * (B : ℂ)‖ ^ 2 = (A + B * h.re) ^ 2 + (B * h.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    have hn2 : ‖h‖ ^ 2 = h.re ^ 2 + h.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h1 : -(A * B * (‖h‖ / 2)) ≤ A * B * h.re := by
      have := mul_le_mul_of_nonneg_left hh (mul_nonneg hA hB0); linarith
    have hexp : (A + B * h.re) ^ 2 + (B * h.im) ^ 2 = A ^ 2 + 2 * (A * B * h.re) + B ^ 2 * ‖h‖ ^ 2 := by
      rw [hn2]; ring
    have key : (3 / 4 * A) ^ 2 ≤ ‖(A : ℂ) + h * (B : ℂ)‖ ^ 2 := by
      rw [hsq, hexp]
      nlinarith [sq_nonneg (B * ‖h‖ - A / 2), sq_nonneg A]
    by_contra hlt
    push Not at hlt
    nlinarith [mul_self_lt_mul_self hnn hlt]
  · have hBneg : B < 0 := not_le.mp hB0
    have hmul : ‖h * (B : ℂ)‖ = ‖h‖ * |B| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnormA : ‖(A : ℂ)‖ = A := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
    have h3 : ‖(A : ℂ)‖ - ‖h * (B : ℂ)‖ ≤ ‖(A : ℂ) + h * (B : ℂ)‖ := by
      have := norm_sub_norm_le (A : ℂ) (-(h * (B : ℂ)))
      simpa [sub_neg_eq_add] using this
    rw [hnormA, hmul] at h3
    have hAB : |B| ≤ K₀ * A := by rw [abs_of_neg hBneg]; linarith
    have hkey : ‖h‖ * |B| ≤ K₀ * ‖h‖ * A := by
      calc ‖h‖ * |B| ≤ ‖h‖ * (K₀ * A) := mul_le_mul_of_nonneg_left hAB hh0
        _ = K₀ * ‖h‖ * A := by ring
    nlinarith [mul_le_mul_of_nonneg_right hhK hA]

/-- `norm_expProd_le_smallPoleConst` with `h` in the half-plane `Re h ≥ -‖h‖/2`. -/
private theorem stPointBound (r : ℕ) (A B : Fin (r + 1) → ℝ) (h L s : ℂ) {f K₀ lam μ Y₀ S : ℝ}
    (hf : 0 < f) (hK₀ : 0 ≤ K₀) (hh : -(‖h‖ / 2) ≤ h.re) (hhK : K₀ * ‖h‖ ≤ 1 / 4) (hlam : 0 < lam) (hμ : 0 < μ)
    (hY₀ : 0 ≤ Y₀) (hA : ∀ j, 0 ≤ A j) (hneg : ∀ j, -(K₀ * A j) ≤ B j)
    (hpair : ∀ i j : Fin (r + 1), f * |(i : ℝ) - (j : ℝ)| ≤ A i + A j)
    (hs : ‖s‖ ≤ S)
    (hnear : ∀ j, A j < 8 * (S + 1) → lam * (μ + max 0 (A j - Y₀)) ≤ ‖s + ((A j : ℂ) + h * (B j : ℂ))‖) :
    ‖exp (s * L) * ∏ j, (s + ((A j : ℂ) + h * (B j : ℂ)))⁻¹‖ ≤
      Real.exp (s * L).re * smallPoleConst f lam μ Y₀ S * smallTailBudget f r := by
  have hS : 0 ≤ S := le_trans (norm_nonneg s) hs
  have hY : (0 : ℝ) < 8 * (S + 1) := by linarith
  have hτ : (0 : ℝ) < 9 / 16 := by norm_num
  -- far costs: `‖s + a j‖ ≥ 9/16 A j` once `8 (S + 1) ≤ A j`
  have hfar : ∀ j : Fin (r + 1), 8 * (S + 1) ≤ A j →
      9 / 16 * A j ≤ ‖s + ((A j : ℂ) + h * (B j : ℂ))‖ := by
    intro j hj
    have hlow : 3 / 4 * A j ≤ ‖(A j : ℂ) + h * (B j : ℂ)‖ :=
      stCost_norm_half h (hA j) hK₀ (hneg j) hh hhK
    have hsplit : ‖(A j : ℂ) + h * (B j : ℂ)‖ ≤ ‖s + ((A j : ℂ) + h * (B j : ℂ))‖ + ‖s‖ := by
      have h1 := norm_sub_le (s + ((A j : ℂ) + h * (B j : ℂ))) s
      have e : s + ((A j : ℂ) + h * (B j : ℂ)) - s = (A j : ℂ) + h * (B j : ℂ) := by ring
      rw [e] at h1
      exact h1
    have hSA : S ≤ A j / 8 := by linarith
    linarith [hA j]
  -- the inverse pole product, bounded by the sorted-cost estimate
  have hP : ∏ j, (‖s + ((A j : ℂ) + h * (B j : ℂ))‖)⁻¹ ≤
      (1 / (9 / 16 * (8 * (S + 1))) + 1 / (lam * μ)) *
        Real.exp ((2 * (8 * (S + 1)) / f + 1) * Real.log (max 1 (2 * (9 / 16) / lam)) +
          (4 * Y₀ / f + 1) * Real.log (max 1 (2 * (9 / 16) * Y₀ / (lam * μ)))) *
        ((2 / (9 / 16 * f)) ^ r / (r.factorial : ℝ)) :=
    prod_inv_le_of_sorted_costs r A (fun j => ‖s + ((A j : ℂ) + h * (B j : ℂ))‖) hf hτ hlam hμ hY hY₀ hA
      hpair hfar hnear
  -- identify the constants with `smallPoleConst` and `smallTailBudget`
  have hC : (1 / (9 / 16 * (8 * (S + 1))) + 1 / (lam * μ)) *
        Real.exp ((2 * (8 * (S + 1)) / f + 1) * Real.log (max 1 (2 * (9 / 16) / lam)) +
          (4 * Y₀ / f + 1) * Real.log (max 1 (2 * (9 / 16) * Y₀ / (lam * μ)))) *
        ((2 / (9 / 16 * f)) ^ r / (r.factorial : ℝ)) =
      smallPoleConst f lam μ Y₀ S * smallTailBudget f r := by
    unfold smallPoleConst smallTailBudget
    have e1 : (1 : ℝ) / (9 / 16 * (8 * (S + 1))) = 2 / (9 * (S + 1)) := by
      rw [show (9 : ℝ) / 16 * (8 * (S + 1)) = 9 * (S + 1) / 2 by ring, one_div_div]
    have e2 : (2 * (9 / 16) / lam : ℝ) = 9 / (8 * lam) := by ring
    have e3 : (2 * (9 / 16) * Y₀ / (lam * μ) : ℝ) = 9 * Y₀ / (8 * lam * μ) := by ring
    have e4 : (2 / (9 / 16 * f) : ℝ) = 32 / (9 * f) := by ring
    have e5 : (2 * (8 * (S + 1)) / f : ℝ) = 16 * (S + 1) / f := by ring
    rw [e1, e2, e3, e4, e5]
  -- the norm of the product, then the bound
  have hnorm : ‖exp (s * L) * ∏ j, (s + ((A j : ℂ) + h * (B j : ℂ)))⁻¹‖ =
      Real.exp (s * L).re * ∏ j, (‖s + ((A j : ℂ) + h * (B j : ℂ))‖)⁻¹ := by
    rw [norm_mul, Complex.norm_exp, norm_prod]
    simp only [norm_inv]
  rw [hnorm]
  have hE : 0 ≤ Real.exp (s * L).re := (Real.exp_pos _).le
  have key := mul_le_mul_of_nonneg_left hP hE
  rw [hC] at key
  refine key.trans (le_of_eq ?_)
  ring

/-- `norm_sectorArc_expProd_le` with `h` in the half-plane `Re h ≥ -‖h‖/2`. -/
private theorem norm_sectorArc_expProd_le_half (r : ℕ) (A B : Fin (r + 1) → ℝ) (h L V : ℂ) {f K₀ lam μ Y₀ ρ θ₁ θ₂ D : ℝ}
    (hf : 0 < f) (hK₀ : 0 ≤ K₀) (hh : -(‖h‖ / 2) ≤ h.re) (hhK : K₀ * ‖h‖ ≤ 1 / 4) (hlam : 0 < lam) (hμ : 0 < μ)
    (hY₀ : 0 ≤ Y₀) (hA : ∀ j, 0 ≤ A j) (hneg : ∀ j, -(K₀ * A j) ≤ B j)
    (hpair : ∀ i j : Fin (r + 1), f * |(i : ℝ) - (j : ℝ)| ≤ A i + A j)
    (hρ : 0 ≤ ρ) (hθ : θ₁ ≤ θ₂)
    (hdecay : ∀ y ∈ Set.Icc θ₁ θ₂, ((V + (ρ : ℂ) * exp ((y : ℂ) * I)) * L).re ≤ D)
    (hnear : ∀ y ∈ Set.Icc θ₁ θ₂, ∀ j, A j < 8 * (‖V‖ + ρ + 1) →
      lam * (μ + max 0 (A j - Y₀)) ≤ ‖V + (ρ : ℂ) * exp ((y : ℂ) * I) + ((A j : ℂ) + h * (B j : ℂ))‖) :
    ‖sectorArc (fun s => exp (s * L) * ∏ j, (s + ((A j : ℂ) + h * (B j : ℂ)))⁻¹) V ρ θ₁ θ₂‖ ≤
      (θ₂ - θ₁) * ρ * Real.exp D * smallPoleConst f lam μ Y₀ (‖V‖ + ρ) * smallTailBudget f r := by
  have hS1 : 0 < ‖V‖ + ρ + 1 := by linarith [norm_nonneg V]
  have hC0 : 0 ≤ smallPoleConst f lam μ Y₀ (‖V‖ + ρ) := by
    unfold smallPoleConst
    have hlm : 0 < lam * μ := mul_pos hlam hμ
    have h1 : 0 ≤ 2 / (9 * (‖V‖ + ρ + 1)) + 1 / (lam * μ) :=
      add_nonneg (div_nonneg (by norm_num) (by linarith)) (div_nonneg zero_le_one hlm.le)
    exact mul_nonneg h1 (Real.exp_pos _).le
  have hT0 : 0 ≤ smallTailBudget f r := by
    unfold smallTailBudget
    exact div_nonneg (pow_nonneg (div_nonneg (by norm_num) (by linarith)) r) (Nat.cast_nonneg _)
  unfold sectorArc
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := θ₁) (b := θ₂)
    (C := Real.exp D * smallPoleConst f lam μ Y₀ (‖V‖ + ρ) * smallTailBudget f r * ρ) ?_).trans_eq ?_
  · intro y hy
    rw [Set.uIoc_of_le hθ] at hy
    have hyI : y ∈ Set.Icc θ₁ θ₂ := ⟨hy.1.le, hy.2⟩
    have hnorm_e : ‖exp ((y : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I y
    have hnr : ‖(ρ : ℂ) * exp ((y : ℂ) * I)‖ = ρ := by
      rw [norm_mul, hnorm_e, mul_one, Complex.norm_of_nonneg hρ]
    have hs : ‖V + (ρ : ℂ) * exp ((y : ℂ) * I)‖ ≤ ‖V‖ + ρ :=
      (norm_add_le _ _).trans (by rw [hnr])
    have hbase := stPointBound r A B h L (V + (ρ : ℂ) * exp ((y : ℂ) * I))
      hf hK₀ hh hhK hlam hμ hY₀ hA hneg hpair hs (fun j hj => hnear y hyI j hj)
    have hexp : Real.exp ((V + (ρ : ℂ) * exp ((y : ℂ) * I)) * L).re ≤ Real.exp D :=
      Real.exp_le_exp.mpr (hdecay y hyI)
    have hF : ‖exp ((V + (ρ : ℂ) * exp ((y : ℂ) * I)) * L) *
        ∏ j, ((V + (ρ : ℂ) * exp ((y : ℂ) * I)) + ((A j : ℂ) + h * (B j : ℂ)))⁻¹‖ ≤
        Real.exp D * smallPoleConst f lam μ Y₀ (‖V‖ + ρ) * smallTailBudget f r :=
      hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hC0) hT0)
    try dsimp only
    rw [norm_mul, hnr]
    exact mul_le_mul_of_nonneg_right hF hρ
  · rw [abs_of_nonneg (sub_nonneg.mpr hθ)]
    ring

/-- `norm_sectorRay_expProd_le_of_segment` with `h` in the half-plane `Re h ≥ -‖h‖/2`. -/
private theorem norm_sectorRay_expProd_le_of_segment_half (r : ℕ) (A B : Fin (r + 1) → ℝ) (h L V e : ℂ)
    {f K₀ lam μ Y₀ a b D : ℝ}
    (hf : 0 < f) (hK₀ : 0 ≤ K₀) (hh : -(‖h‖ / 2) ≤ h.re) (hhK : K₀ * ‖h‖ ≤ 1 / 4) (hlam : 0 < lam) (hμ : 0 < μ)
    (hY₀ : 0 ≤ Y₀) (hA : ∀ j, 0 ≤ A j) (hneg : ∀ j, -(K₀ * A j) ≤ B j)
    (hpair : ∀ i j : Fin (r + 1), f * |(i : ℝ) - (j : ℝ)| ≤ A i + A j)
    (he : ‖e‖ = 1) (ha : 0 ≤ a) (hab : a ≤ b)
    (hdecay : ∀ ρ ∈ Set.Icc a b, ((V + (ρ : ℂ) * e) * L).re ≤ D)
    (hnear : ∀ ρ ∈ Set.Icc a b, ∀ j, A j < 8 * (‖V‖ + b + 1) →
      lam * (μ + max 0 (A j - Y₀)) ≤ ‖V + (ρ : ℂ) * e + ((A j : ℂ) + h * (B j : ℂ))‖) :
    ‖sectorRay (fun s => exp (s * L) * ∏ j, (s + ((A j : ℂ) + h * (B j : ℂ)))⁻¹) V e a b‖ ≤
      (b - a) * Real.exp D * smallPoleConst f lam μ Y₀ (‖V‖ + b) * smallTailBudget f r := by
  have hS : 0 ≤ ‖V‖ + b := by linarith [norm_nonneg V]
  have hC : 0 ≤ smallPoleConst f lam μ Y₀ (‖V‖ + b) := by
    unfold smallPoleConst
    exact mul_nonneg (add_nonneg (div_nonneg (by norm_num) (by linarith))
      (div_nonneg zero_le_one (mul_nonneg hlam.le hμ.le))) (Real.exp_nonneg _)
  have hT : 0 ≤ smallTailBudget f r := by
    unfold smallTailBudget
    exact div_nonneg (pow_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hf.le)) r)
      (Nat.cast_nonneg _)
  have hbound : ∀ x ∈ Set.uIoc a b,
      ‖(fun s : ℂ => exp (s * L) * ∏ j, (s + ((A j : ℂ) + h * (B j : ℂ)))⁻¹) (V + (x : ℂ) * e) * e‖ ≤
        Real.exp D * smallPoleConst f lam μ Y₀ (‖V‖ + b) * smallTailBudget f r := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hx' : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
    have hx0 : 0 ≤ x := ha.trans hx'.1
    have hsn : ‖V + (x : ℂ) * e‖ ≤ ‖V‖ + b := by
      calc ‖V + (x : ℂ) * e‖ ≤ ‖V‖ + ‖(x : ℂ) * e‖ := norm_add_le _ _
        _ = ‖V‖ + x := by
          rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
        _ ≤ ‖V‖ + b := by linarith [hx'.2]
    have hpt := stPointBound r A B h L (V + (x : ℂ) * e) hf hK₀ hh hhK hlam hμ hY₀ hA
      hneg hpair hsn (fun j hj => hnear x hx' j hj)
    have hexp : Real.exp ((V + (x : ℂ) * e) * L).re ≤ Real.exp D := Real.exp_le_exp.mpr (hdecay x hx')
    dsimp only
    rw [norm_mul, he, mul_one]
    exact hpt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hC) hT)
  unfold sectorRay
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hint
  refine hint.trans (le_of_eq ?_)
  ring

/-- The near-pole constant is nonnegative at every nonnegative modulus. -/
private theorem stPoleConst_nonneg_ray {f lam μ Y₀ S : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hS : 0 ≤ S) :
    0 ≤ smallPoleConst f lam μ Y₀ S := by
  unfold smallPoleConst
  exact mul_nonneg (add_nonneg (div_nonneg (by norm_num) (by linarith)) (div_nonneg zero_le_one (mul_pos hlam hμ).le))
    (Real.exp_pos _).le

/-- Enlarging the modulus by `ρ ≥ 0` multiplies the near-pole constant by at most `exp (16 log Λ ρ / f)`, where
`Λ = max 1 (9 / (8 λ)) ≥ 1`. -/
private theorem stPoleConst_add_le_ray {f lam μ Y₀ S ρ : ℝ} (hS : 0 ≤ S) (hρ : 0 ≤ ρ) :
    smallPoleConst f lam μ Y₀ (S + ρ) ≤
      smallPoleConst f lam μ Y₀ S * Real.exp (16 * Real.log (max 1 (9 / (8 * lam))) / f * ρ) := by
  unfold smallPoleConst
  have hexp : Real.exp ((16 * (S + ρ + 1) / f + 1) * Real.log (max 1 (9 / (8 * lam))) +
      (4 * Y₀ / f + 1) * Real.log (max 1 (9 * Y₀ / (8 * lam * μ)))) =
      Real.exp ((16 * (S + 1) / f + 1) * Real.log (max 1 (9 / (8 * lam))) +
        (4 * Y₀ / f + 1) * Real.log (max 1 (9 * Y₀ / (8 * lam * μ)))) *
        Real.exp (16 * Real.log (max 1 (9 / (8 * lam))) / f * ρ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfirst : 2 / (9 * (S + ρ + 1)) ≤ 2 / (9 * (S + 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hk : 2 / (9 * (S + ρ + 1)) + 1 / (lam * μ) ≤ 2 / (9 * (S + 1)) + 1 / (lam * μ) := by linarith
  have hE2 := Real.exp_pos ((16 * (S + 1) / f + 1) * Real.log (max 1 (9 / (8 * lam))) +
    (4 * Y₀ / f + 1) * Real.log (max 1 (9 * Y₀ / (8 * lam * μ))))
  have hδ := Real.exp_pos (16 * Real.log (max 1 (9 / (8 * lam))) / f * ρ)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hE2.le) hδ.le
  rw [hexp]
  linarith [h2]

/-- `norm_sectorRay_expProd_le` with `h` in the half-plane `Re h ≥ -‖h‖/2`. -/
private theorem norm_sectorRay_expProd_le_half (r : ℕ) (A B : Fin (r + 1) → ℝ) (h L V e : ℂ) {f K₀ lam μ Y₀ a b c D : ℝ}
    (hf : 0 < f) (hK₀ : 0 ≤ K₀) (hh : -(‖h‖ / 2) ≤ h.re) (hhK : K₀ * ‖h‖ ≤ 1 / 4) (hlam : 0 < lam) (hμ : 0 < μ)
    (hY₀ : 0 ≤ Y₀) (hA : ∀ j, 0 ≤ A j) (hneg : ∀ j, -(K₀ * A j) ≤ B j)
    (hpair : ∀ i j : Fin (r + 1), f * |(i : ℝ) - (j : ℝ)| ≤ A i + A j)
    (he : ‖e‖ = 1) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (hloss : 16 * Real.log (max 1 (9 / (8 * lam))) / f ≤ c / 2)
    (hdecay : ∀ ρ ∈ Set.Icc a b, ((V + (ρ : ℂ) * e) * L).re ≤ D - c * ρ)
    (hnear : ∀ ρ ∈ Set.Icc a b, ∀ j, A j < 8 * (‖V‖ + ρ + 1) →
      lam * (μ + max 0 (A j - Y₀)) ≤ ‖V + (ρ : ℂ) * e + ((A j : ℂ) + h * (B j : ℂ))‖) :
    ‖sectorRay (fun s => exp (s * L) * ∏ j, (s + ((A j : ℂ) + h * (B j : ℂ)))⁻¹) V e a b‖ ≤
      2 / c * Real.exp D * smallPoleConst f lam μ Y₀ ‖V‖ * smallTailBudget f r := by
  have hV : 0 ≤ ‖V‖ := norm_nonneg V
  have hPnn : 0 ≤ smallPoleConst f lam μ Y₀ ‖V‖ := stPoleConst_nonneg_ray hlam hμ hV
  have hT : 0 ≤ smallTailBudget f r := by
    unfold smallTailBudget
    exact div_nonneg (pow_nonneg (div_nonneg (by norm_num) (by linarith)) _) (Nat.cast_nonneg _)
  -- pointwise bound on the integrand along the ray
  have hpt : ∀ ρ ∈ Set.Icc a b, ‖exp ((V + (ρ : ℂ) * e) * L) *
      ∏ j, (V + (ρ : ℂ) * e + ((A j : ℂ) + h * (B j : ℂ)))⁻¹‖ ≤
        smallPoleConst f lam μ Y₀ ‖V‖ * smallTailBudget f r * Real.exp (D - c / 2 * ρ) := by
    intro ρ hρ
    have hρ0 : 0 ≤ ρ := ha.trans hρ.1
    have hs : ‖V + (ρ : ℂ) * e‖ ≤ ‖V‖ + ρ := by
      calc ‖V + (ρ : ℂ) * e‖ ≤ ‖V‖ + ‖(ρ : ℂ) * e‖ := norm_add_le _ _
        _ = ‖V‖ + ρ := by rw [norm_mul, he, Complex.norm_real, Real.norm_of_nonneg hρ0, mul_one]
    have key := stPointBound r A B h L (V + (ρ : ℂ) * e) hf hK₀ hh hhK hlam hμ hY₀ hA hneg
      hpair hs (hnear ρ hρ)
    have hE : Real.exp ((V + (ρ : ℂ) * e) * L).re ≤ Real.exp (D - c * ρ) :=
      Real.exp_le_exp.mpr (hdecay ρ hρ)
    have hloss' : Real.exp (16 * Real.log (max 1 (9 / (8 * lam))) / f * ρ) ≤ Real.exp (c / 2 * ρ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hloss hρ0)
    have hP : smallPoleConst f lam μ Y₀ (‖V‖ + ρ) ≤
        smallPoleConst f lam μ Y₀ ‖V‖ * Real.exp (c / 2 * ρ) :=
      (stPoleConst_add_le_ray hV hρ0).trans (mul_le_mul_of_nonneg_left hloss' hPnn)
    have hP' : 0 ≤ smallPoleConst f lam μ Y₀ (‖V‖ + ρ) :=
      stPoleConst_nonneg_ray hlam hμ (by linarith)
    have hexp : Real.exp (D - c * ρ) * Real.exp (c / 2 * ρ) = Real.exp (D - c / 2 * ρ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc ‖exp ((V + (ρ : ℂ) * e) * L) * ∏ j, (V + (ρ : ℂ) * e + ((A j : ℂ) + h * (B j : ℂ)))⁻¹‖
        ≤ Real.exp ((V + (ρ : ℂ) * e) * L).re * smallPoleConst f lam μ Y₀ (‖V‖ + ρ) * smallTailBudget f r := key
      _ ≤ Real.exp (D - c * ρ) * (smallPoleConst f lam μ Y₀ ‖V‖ * Real.exp (c / 2 * ρ)) * smallTailBudget f r :=
          mul_le_mul_of_nonneg_right (mul_le_mul hE hP hP' (Real.exp_pos _).le) hT
      _ = smallPoleConst f lam μ Y₀ ‖V‖ * smallTailBudget f r * Real.exp (D - c / 2 * ρ) := by
          rw [← hexp]
          ring
  -- integrate the pointwise bound over the ray
  have hint := integral_exp_sub_mul_le (a := a) (b := b) (c := c / 2) (d := D) (by linarith) hab
  have hconst : ∫ ρ : ℝ in a..b, smallPoleConst f lam μ Y₀ ‖V‖ * smallTailBudget f r * Real.exp (D - c / 2 * ρ) =
      smallPoleConst f lam μ Y₀ ‖V‖ * smallTailBudget f r * ∫ ρ : ℝ in a..b, Real.exp (D - c / 2 * ρ) :=
    intervalIntegral.integral_const_mul _ _
  have hK : 0 ≤ smallPoleConst f lam μ Y₀ ‖V‖ * smallTailBudget f r := mul_nonneg hPnn hT
  have hexpa : Real.exp (D - c / 2 * a) ≤ Real.exp D := by
    have : 0 ≤ c / 2 * a := mul_nonneg (by linarith) ha
    exact Real.exp_le_exp.mpr (by linarith)
  have hfin : Real.exp (D - c / 2 * a) / (c / 2) ≤ Real.exp D / (c / 2) :=
    div_le_div_of_nonneg_right hexpa (by linarith)
  have hmain : ‖∫ ρ : ℝ in a..b, (exp ((V + (ρ : ℂ) * e) * L) *
      ∏ j, (V + (ρ : ℂ) * e + ((A j : ℂ) + h * (B j : ℂ)))⁻¹) * e‖ ≤
      ∫ ρ : ℝ in a..b, smallPoleConst f lam μ Y₀ ‖V‖ * smallTailBudget f r * Real.exp (D - c / 2 * ρ) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab
    · exact MeasureTheory.ae_of_all _ (fun t ht => by
        rw [norm_mul, he, mul_one]
        exact hpt t (Set.Ioc_subset_Icc_self ht))
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  unfold sectorRay
  refine (hmain.trans (le_of_eq hconst)).trans ?_
  refine (mul_le_mul_of_nonneg_left hint hK).trans ?_
  refine (mul_le_mul_of_nonneg_left hfin hK).trans (le_of_eq ?_)
  ring

/-! ### Library part SA: generic pieces of the tree-tail contours (vertices `-α - β h`) -/

/-- The common hypotheses of the pole-product bounds of one tree with costs `A j + h B j`. -/
private structure StCore {r : ℕ} (A B : Fin (r + 1) → ℝ) (h L : ℂ) (f K₀ μ : ℝ) : Prop where
  hf : 0 < f
  hK₀ : 0 ≤ K₀
  hμ : 0 < μ
  hA : ∀ j, 0 ≤ A j
  hneg : ∀ j, -(K₀ * A j) ≤ B j
  hpair : ∀ i j : Fin (r + 1), f * |(i : ℝ) - (j : ℝ)| ≤ A i + A j
  hhre : -(‖h‖ / 2) ≤ h.re
  hhim : h.im ≠ 0
  hh1 : ‖h‖ ≤ 1
  hhK : K₀ * ‖h‖ ≤ 1 / 4
  hW : 0 < (h * L).re
  hL : 0 < L.re

section Core

variable {r : ℕ} {A B : Fin (r + 1) → ℝ} {h L : ℂ} {f K₀ μ : ℝ}

private theorem StCore.h_ne (H : StCore A B h L f K₀ μ) : h ≠ 0 := fun h0 => H.hhim (by rw [h0, Complex.zero_im])

private theorem StCore.norm_pos (H : StCore A B h L f K₀ μ) : 0 < ‖h‖ := norm_pos_iff.mpr H.h_ne

private theorem StCore.sig_pos (H : StCore A B h L f K₀ μ) : 0 < |h.im| := abs_pos.mpr H.hhim

private theorem StCore.sig_le (H : StCore A B h L f K₀ μ) : |h.im| ≤ |h.im| / ‖h‖ := by
  rw [le_div_iff₀ H.norm_pos]
  have := H.hh1; have := H.sig_pos; nlinarith

/-- A ray in the direction `-h` from the vertex `-α - β h`, on which the near poles are at distance
`|A - α| s_α` (`s_α = |Im h| / ‖h‖`). -/
private theorem stCore_rayU (H : StCore A B h L f K₀ μ) {α β Y₀ a b : ℝ} (hY₀ : 0 ≤ Y₀) (hαY : α ≤ Y₀)
    (hμα : ∀ j, μ ≤ |A j - α|) (ha : 0 ≤ a) (hab : a ≤ b)
    (hloss : 16 * Real.log (max 1 (9 / (8 * (|h.im| / ‖h‖ / 2)))) / f ≤ (h * L).re / ‖h‖ / 2) :
    ‖sectorRay (fun s => exp (s * L) * ∏ j, (s + ((A j : ℂ) + h * (B j : ℂ)))⁻¹) (-(α : ℂ) - (β : ℂ) * h)
        (-h / (‖-h‖ : ℂ)) a b‖ ≤
      2 / ((h * L).re / ‖h‖) * Real.exp ((-(α : ℂ) - (β : ℂ) * h) * L).re *
        smallPoleConst f (|h.im| / ‖h‖ / 2) μ Y₀ ‖-(α : ℂ) - (β : ℂ) * h‖ * smallTailBudget f r := by
  have hnh := H.norm_pos
  have hnegh : -h ≠ 0 := neg_ne_zero.mpr H.h_ne
  refine norm_sectorRay_expProd_le_half r A B h L _ _ H.hf H.hK₀ H.hhre H.hhK
    (by have := H.sig_pos; positivity) H.hμ hY₀ H.hA H.hneg H.hpair (stTail_norm_unit _ hnegh) ha hab
    (div_pos H.hW hnh) hloss ?_ ?_
  · intro ρ _
    rw [stTail_re_dir _ _ _ _ hnegh, norm_neg, neg_mul, Complex.neg_re]
    ring_nf
    exact le_refl _
  · intro ρ _ j _
    have hz : (-(α : ℂ) - (β : ℂ) * h) + (ρ : ℂ) * (-h / (‖-h‖ : ℂ)) + ((A j : ℂ) + h * (B j : ℂ)) =
        -(((B j - β - ρ / ‖h‖ : ℝ) : ℂ) * (-h) + ((A j - α : ℝ) : ℂ) * (-1 : ℂ)) := by
      rw [norm_neg]; push_cast; field_simp; ring
    have hb := stTail_near_right (-h) (-1) _ _ _ hz hnegh
    have hval : |A j - α| * |(starRingEnd ℂ (-h) * (-1 : ℂ)).im| / ‖-h‖ = |A j - α| * (|h.im| / ‖h‖) := by
      rw [stTail_im_conj_mul_neg_one, abs_neg, norm_neg]; ring
    rw [hval] at hb
    have hm : μ + max 0 (A j - Y₀) ≤ 2 * |A j - α| := by
      have h1 := hμα j
      have h2 : max 0 (A j - Y₀) ≤ |A j - α| :=
        max_le (abs_nonneg _) ((by linarith : A j - Y₀ ≤ A j - α).trans (le_abs_self _))
      linarith
    have hs : 0 ≤ |h.im| / ‖h‖ := by have := H.sig_pos; positivity
    calc |h.im| / ‖h‖ / 2 * (μ + max 0 (A j - Y₀)) ≤ |h.im| / ‖h‖ / 2 * (2 * |A j - α|) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = |A j - α| * (|h.im| / ‖h‖) := by ring
      _ ≤ _ := hb

/-- A segment in the direction `-1` from the vertex `-α - β h`, on which every pole is at distance `|B - β| |Im h|`. -/
private theorem stCore_segE (H : StCore A B h L f K₀ μ) {α β Y₀ a b : ℝ} (hY₀ : 0 ≤ Y₀)
    (hμβ : ∀ j, μ ≤ |B j - β|) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbY : 8 * (‖-(α : ℂ) - (β : ℂ) * h‖ + b + 1) ≤ Y₀) :
    ‖sectorRay (fun s => exp (s * L) * ∏ j, (s + ((A j : ℂ) + h * (B j : ℂ)))⁻¹) (-(α : ℂ) - (β : ℂ) * h)
        (-1 / (‖(-1 : ℂ)‖ : ℂ)) a b‖ ≤
      (b - a) * Real.exp ((-(α : ℂ) - (β : ℂ) * h) * L).re *
        smallPoleConst f (|h.im| / 4) μ Y₀ (‖-(α : ℂ) - (β : ℂ) * h‖ + b) * smallTailBudget f r := by
  have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
  refine norm_sectorRay_expProd_le_of_segment_half r A B h L _ _ H.hf H.hK₀ H.hhre H.hhK
    (by have := H.sig_pos; positivity) H.hμ hY₀ H.hA H.hneg H.hpair (stTail_norm_unit _ hneg1) ha hab ?_ ?_
  · intro ρ hρ
    rw [stTail_re_dir _ _ _ _ hneg1, norm_neg, norm_one, neg_mul, one_mul, Complex.neg_re]
    have := H.hL
    have : 0 ≤ ρ := ha.trans hρ.1
    nlinarith
  · intro ρ _ j hj
    have hz : (-(α : ℂ) - (β : ℂ) * h) + (ρ : ℂ) * (-1 / (‖(-1 : ℂ)‖ : ℂ)) + ((A j : ℂ) + h * (B j : ℂ)) =
        -(((B j - β : ℝ) : ℂ) * (-h) + ((A j - α - ρ : ℝ) : ℂ) * (-1 : ℂ)) := by
      rw [norm_neg, norm_one]; push_cast; ring
    have hb' := stTail_near_left (-h) (-1) _ _ _ hz hneg1
    have hval : |B j - β| * |(starRingEnd ℂ (-h) * (-1 : ℂ)).im| / ‖(-1 : ℂ)‖ = |B j - β| * |h.im| := by
      rw [stTail_im_conj_mul_neg_one, abs_neg, norm_neg, norm_one, div_one]
    rw [hval] at hb'
    have hmax : max 0 (A j - Y₀) = 0 := max_eq_left (by linarith)
    rw [hmax, add_zero]
    have h1 : |h.im| * μ ≤ |h.im| * |B j - β| := mul_le_mul_of_nonneg_left (hμβ j) H.sig_pos.le
    have h2 := mul_pos H.sig_pos H.hμ
    linarith

/-- The slanted edge in the direction `-1 + K' h` from the vertex `-α`. -/
private theorem stCore_rayW (H : StCore A B h L f K₀ μ) {K' α βT Y₀ a b : ℝ} (hY₀ : 0 ≤ Y₀)
    (hαY : 2 * α + |βT| ≤ Y₀)
    (hα : 0 ≤ α) (hK'2 : 2 ≤ K') (hK'K₀ : 2 * K₀ ≤ K') (hK'h : K' * ‖h‖ ≤ 1) (hK'W : 2 * K' * (h * L).re ≤ L.re)
    (hμT : ∀ j, μ ≤ |B j - βT + K' * (A j - α)|) (ha : 0 ≤ a) (hab : a ≤ b)
    (hloss₄ : 16 * Real.log (max 1 (9 / (8 * (|h.im| / 4)))) / f ≤ L.re / 4 / 2) :
    ‖sectorRay (fun s => exp (s * L) * ∏ j, (s + ((A j : ℂ) + h * (B j : ℂ)))⁻¹) (-(α : ℂ) - (βT : ℂ) * h)
        ((-1 + (K' : ℂ) * h) / (‖-1 + (K' : ℂ) * h‖ : ℂ)) a b‖ ≤
      2 / (L.re / 4) * Real.exp ((-(α : ℂ) - (βT : ℂ) * h) * L).re *
        smallPoleConst f (|h.im| / 4) μ Y₀ ‖-(α : ℂ) - (βT : ℂ) * h‖ * smallTailBudget f r := by
  have hLp := H.hL
  set w : ℂ := -1 + (K' : ℂ) * h with hw_def
  have hwn : ‖w‖ ≤ 2 := by
    calc ‖w‖ ≤ ‖(-1 : ℂ)‖ + ‖(K' : ℂ) * h‖ := norm_add_le _ _
      _ = 1 + K' * ‖h‖ := by
        rw [norm_neg, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ 2 := by linarith
  have hwL : (w * L).re ≤ -(L.re / 2) := by
    have : (w * L).re = -L.re + K' * (h * L).re := by
      rw [hw_def, add_mul, Complex.add_re, neg_mul, one_mul, Complex.neg_re, mul_assoc, Complex.re_ofReal_mul]
    rw [this]; linarith
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, zero_mul, Complex.zero_re] at hwL; linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine norm_sectorRay_expProd_le_half r A B h L _ _ H.hf H.hK₀ H.hhre H.hhK (by have := H.sig_pos; positivity)
    H.hμ hY₀ H.hA H.hneg H.hpair (stTail_norm_unit _ hw0) ha hab (by linarith) hloss₄ ?_ ?_
  · intro ρ hρ
    have hρ0 : 0 ≤ ρ := ha.trans hρ.1
    rw [stTail_re_dir _ _ _ _ hw0]
    have : ρ * (w * L).re / ‖w‖ ≤ -(L.re / 4 * ρ) := by
      rw [div_le_iff₀ hwpos]
      have : ρ * (w * L).re ≤ ρ * (-(L.re / 2)) := mul_le_mul_of_nonneg_left hwL hρ0
      nlinarith [mul_nonneg (mul_nonneg hLp.le hρ0) (by linarith : (0 : ℝ) ≤ 2 - ‖w‖)]
    linarith
  · intro ρ _ j _
    have hz : (-(α : ℂ) - (βT : ℂ) * h) + (ρ : ℂ) * (w / (‖w‖ : ℂ)) + ((A j : ℂ) + h * (B j : ℂ)) =
        -(((B j - βT + K' * (A j - α) : ℝ) : ℂ) * (-h) + ((A j - α - ρ / ‖w‖ : ℝ) : ℂ) * w) := by
      have : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
      rw [hw_def]; push_cast; field_simp; ring
    have hb' := stTail_near_left (-h) w _ _ _ hz hw0
    rw [hw_def, stTail_im_conj_mul_slant, abs_neg, ← hw_def] at hb'
    have hx1 := hμT j
    have hx2 : max 0 (A j - Y₀) ≤ |B j - βT + K' * (A j - α)| := by
      apply max_le (abs_nonneg _)
      by_cases hAY : A j ≤ Y₀
      · linarith [abs_nonneg (B j - βT + K' * (A j - α))]
      · push_neg at hAY
        have hn := H.hneg j
        have hAj := H.hA j
        have hβ := neg_abs_le βT
        have hβ' := le_abs_self βT
        have h1 : (K' / 2 - 1) * (A j - 2 * α) ≥ 0 := mul_nonneg (by linarith) (by linarith)
        have h2 : K₀ * A j ≤ K' / 2 * A j := by nlinarith
        have h3 : A j - Y₀ ≤ B j - βT + K' * (A j - α) := by nlinarith
        exact h3.trans (le_abs_self _)
    have hσ := H.sig_pos
    calc |h.im| / 4 * (μ + max 0 (A j - Y₀))
        ≤ |h.im| / 4 * (2 * |B j - βT + K' * (A j - α)|) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = |B j - βT + K' * (A j - α)| * |h.im| / 2 := by ring
      _ ≤ |B j - βT + K' * (A j - α)| * |h.im| / ‖w‖ := by
          apply div_le_div_of_nonneg_left (by positivity) hwpos hwn
      _ ≤ _ := hb'

private theorem stCore_small_arc (H : StCore A B h L f K₀ μ) {Y₀ r₀ E : ℝ} (hY₀ : 0 ≤ Y₀) (hr₀ : 0 < r₀)
    (hr₀μ : r₀ ≤ μ * |h.im| / 2) (V u w : ℂ)
    (huw : 0 < (starRingEnd ℂ u * w).im) (hu : (u * L).re ≤ 0) (hw : (w * L).re ≤ 0)
    (hnearV : ∀ j, μ * |h.im| ≤ ‖((A j : ℂ) + h * (B j : ℂ)) + V‖)
    (hVY : 8 * (‖V‖ + r₀ + 1) ≤ Y₀) (hE : (V * L).re ≤ E) :
    ‖sectorArc (fun s => exp (s * L) * ∏ j, (s + ((A j : ℂ) + h * (B j : ℂ)))⁻¹) V r₀
        (arg u) (arg u + arg (w / u))‖ ≤
      Real.pi * r₀ * Real.exp E * smallPoleConst f (|h.im| / 4) μ Y₀ (‖V‖ + r₀) * smallTailBudget f r := by
  have hwid := arg_div_mem_Ioo_of_cone u w huw
  have hσ := H.sig_pos
  have hμ := H.hμ
  have harc := norm_sectorArc_expProd_le_half r A B h L V (lam := |h.im| / 4) (μ := μ)
    (Y₀ := Y₀) (ρ := r₀) (θ₁ := arg u) (θ₂ := arg u + arg (w / u))
    (D := (V * L).re) H.hf H.hK₀ H.hhre H.hhK (by positivity) H.hμ hY₀ H.hA H.hneg H.hpair hr₀.le
    (by linarith [hwid.1]) (stTail_arc_decay V u w L huw hu hw hr₀.le) (by
      intro y _ j hj
      have hmax : max 0 (A j - Y₀) = 0 := max_eq_left (by linarith)
      rw [hmax, add_zero]
      have h1 := hnearV j
      have h2 : ‖((A j : ℂ) + h * (B j : ℂ)) + V‖ ≤
          ‖V + (r₀ : ℂ) * exp ((y : ℂ) * I) + ((A j : ℂ) + h * (B j : ℂ))‖ + r₀ := by
        have : ((A j : ℂ) + h * (B j : ℂ)) + V =
            (V + (r₀ : ℂ) * exp ((y : ℂ) * I) + ((A j : ℂ) + h * (B j : ℂ))) - (r₀ : ℂ) * exp ((y : ℂ) * I) := by
          ring
        rw [this]
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr₀]
      nlinarith)
  have hC := smallPoleConst_nonneg (f := f) (Y₀ := Y₀) (by positivity : 0 < |h.im| / 4) H.hμ
    (by positivity : 0 ≤ ‖V‖ + r₀)
  have hB := smallTailBudget_nonneg H.hf r
  refine harc.trans ?_
  have hθ : arg u + arg (w / u) - arg u ≤ Real.pi := by linarith [hwid.2]
  have hθ0 : 0 ≤ arg u + arg (w / u) - arg u := by linarith [hwid.1]
  have hEx := Real.exp_le_exp.mpr hE
  have hpos : 0 ≤ r₀ * smallPoleConst f (|h.im| / 4) μ Y₀ (‖V‖ + r₀) * smallTailBudget f r := by positivity
  calc (arg u + arg (w / u) - arg u) * r₀ * Real.exp (V * L).re *
        smallPoleConst f (|h.im| / 4) μ Y₀ (‖V‖ + r₀) * smallTailBudget f r
      = (arg u + arg (w / u) - arg u) * Real.exp (V * L).re *
          (r₀ * smallPoleConst f (|h.im| / 4) μ Y₀ (‖V‖ + r₀) * smallTailBudget f r) := by ring
    _ ≤ Real.pi * Real.exp E * (r₀ * smallPoleConst f (|h.im| / 4) μ Y₀ (‖V‖ + r₀) * smallTailBudget f r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hθ hEx (Real.exp_pos _).le Real.pi_pos.le) hpos
    _ = _ := by ring

private theorem stCore_big_arc (H : StCore A B h L f K₀ μ) {E : ℝ} (V u w : ℂ)
    (huw : 0 < (starRingEnd ℂ u * w).im) (hu : (u * L).re ≤ 0) (hw : (w * L).re ≤ 0) {R : ℝ} (hR : 0 < R)
    (hfar : ∀ j, ‖V‖ + ‖(A j : ℂ) + h * (B j : ℂ)‖ ≤ R / 2) (hRr : 9 / 16 * f * r ≤ R) (hE : (V * L).re ≤ E) :
    ‖sectorArc (fun s => exp (s * L) * ∏ j, (s + ((A j : ℂ) + h * (B j : ℂ)))⁻¹) V R
        (arg u) (arg u + arg (w / u))‖ ≤ 2 * Real.pi * Real.exp E * smallTailBudget f r := by
  have hwid := arg_div_mem_Ioo_of_cone u w huw
  have harc := norm_sectorArc_expProd_le_of_large r (fun j => (A j : ℂ) + h * (B j : ℂ)) L V H.hf hR
    (by linarith [hwid.1] : arg u ≤ arg u + arg (w / u)) hfar hRr (stTail_arc_decay V u w L huw hu hw hR.le)
  refine harc.trans ?_
  have hB := smallTailBudget_nonneg H.hf r
  have hEx := Real.exp_le_exp.mpr hE
  have hθ : arg u + arg (w / u) - arg u ≤ Real.pi := by linarith [hwid.2]
  have hθ0 : 0 ≤ arg u + arg (w / u) - arg u := by linarith [hwid.1]
  have : 2 * (arg u + arg (w / u) - arg u) * Real.exp (V * L).re ≤ 2 * Real.pi * Real.exp E := by
    have := mul_le_mul hθ hEx (Real.exp_pos _).le Real.pi_pos.le
    linarith
  exact mul_le_mul_of_nonneg_right this hB

end Core


/-! ### Library part SB: the contour identities of a column pair and of the slanted sector -/

section Identities

variable {r : ℕ} (A B : Fin (r + 1) → ℝ) (h L : ℂ) (a : Fin (r + 1) → ℂ)

private theorem stCol_norm_eq (V z : ℂ) (j : Fin (r + 1)) (hz : -a j = V + z) : ‖z‖ = ‖a j + V‖ := by
  rw [show z = -(a j + V) by linear_combination -hz, norm_neg]

open Classical in
/-- A column pair `Q(α₁, β) - Q(α₂, β)` (quadrants with edges `-h`, `-1`), `Im h < 0`. -/
private theorem stCol_pair_neg (ha : ∀ j, a j = (A j : ℂ) + h * (B j : ℂ)) (hhim : h.im < 0) {α₁ α₂ β r₀ R : ℝ}
    (hα : α₁ ≤ α₂) (hr₀ : 0 < r₀) (hA1 : ∀ j, A j - α₁ ≠ 0) (hA2 : ∀ j, A j - α₂ ≠ 0) (hB : ∀ j, B j - β ≠ 0)
    (hlo1 : ∀ j, r₀ < ‖a j + (-(α₁ : ℂ) - (β : ℂ) * h)‖) (hlo2 : ∀ j, r₀ < ‖a j + (-(α₂ : ℂ) - (β : ℂ) * h)‖)
    (hhi1 : ∀ j, ‖a j + (-(α₁ : ℂ) - (β : ℂ) * h)‖ < R) (hhi2 : ∀ j, ‖a j + (-(α₂ : ℂ) - (β : ℂ) * h)‖ < R) :
    2 * Real.pi * I * ((∑ v ∈ convolutionCostValues a, if (∃ j, a j = v ∧ 0 < B j - β ∧ 0 < A j - α₁) then
          exp (-v * L) * convolutionResiduePolynomial a v L else 0) -
        ∑ v ∈ convolutionCostValues a, if (∃ j, a j = v ∧ 0 < B j - β ∧ 0 < A j - α₂) then
          exp (-v * L) * convolutionResiduePolynomial a v L else 0) =
      (sectorRay (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₁ : ℂ) - (β : ℂ) * h) (-h / (‖-h‖ : ℂ))
          r₀ (R + (α₂ - α₁)) -
        sectorRay (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₁ : ℂ) - (β : ℂ) * h) (-1 / (‖(-1 : ℂ)‖ : ℂ))
          r₀ (r₀ + (α₂ - α₁)) -
        sectorRay (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₂ : ℂ) - (β : ℂ) * h) (-h / (‖-h‖ : ℂ)) r₀ R) +
      I * (sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₁ : ℂ) - (β : ℂ) * h) (R + (α₂ - α₁))
            (arg (-h)) (arg (-h) + arg (-1 / -h)) -
          sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₁ : ℂ) - (β : ℂ) * h) r₀
            (arg (-h)) (arg (-h) + arg (-1 / -h)) -
          sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₂ : ℂ) - (β : ℂ) * h) R
            (arg (-h)) (arg (-h) + arg (-1 / -h)) +
          sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₂ : ℂ) - (β : ℂ) * h) r₀
            (arg (-h)) (arg (-h) + arg (-1 / -h))) := by
  have hQ : 0 < (starRingEnd ℂ (-h) * (-1 : ℂ)).im := by rw [stTail_im_conj_mul_neg_one]; linarith
  have hp1 : ∀ j, -a j = (-(α₁ : ℂ) - (β : ℂ) * h) +
      (((B j - β : ℝ) : ℂ) * (-h) + ((A j - α₁ : ℝ) : ℂ) * (-1 : ℂ)) := fun j => by
    rw [ha]; push_cast; ring
  have hp2 : ∀ j, -a j = (-(α₂ : ℂ) - (β : ℂ) * h) +
      (((B j - β : ℝ) : ℂ) * (-h) + ((A j - α₂ : ℝ) : ℂ) * (-1 : ℂ)) := fun j => by
    rw [ha]; push_cast; ring
  have hd : 0 ≤ α₂ - α₁ := by linarith
  have s1 := stTail_sector r a L _ (-h) (-1) hQ (R := R + (α₂ - α₁)) hr₀ (fun j => B j - β) (fun j => A j - α₁)
    hp1 hB hA1 (fun j => by rw [stCol_norm_eq a _ _ j (hp1 j)]; exact hlo1 j)
    (fun j => by rw [stCol_norm_eq a _ _ j (hp1 j)]; linarith [hhi1 j])
  have s2 := stTail_sector r a L _ (-h) (-1) hQ (R := R) hr₀ (fun j => B j - β) (fun j => A j - α₂)
    hp2 hB hA2 (fun j => by rw [stCol_norm_eq a _ _ j (hp2 j)]; exact hlo2 j)
    (fun j => by rw [stCol_norm_eq a _ _ j (hp2 j)]; exact hhi2 j)
  have e := sectorRay_sub_of_common_edge (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹)
    (-(α₁ : ℂ) - (β : ℂ) * h) (-1 / (‖(-1 : ℂ)‖ : ℂ)) hd (show r₀ + (α₂ - α₁) ≤ R + (α₂ - α₁) by
      linarith [hlo1 0, hhi1 0])
    (stTail_ray_integrable a L _ _ r₀ (R + (α₂ - α₁))
      (stTail_avoid_w a _ (-h) (-1) hQ (fun j => B j - β) (fun j => A j - α₁) hp1 hB))
  have hV : -(α₁ : ℂ) - (β : ℂ) * h + ((α₂ - α₁ : ℝ) : ℂ) * (-1 / (‖(-1 : ℂ)‖ : ℂ)) =
      -(α₂ : ℂ) - (β : ℂ) * h := by
    rw [norm_neg, norm_one]; push_cast; ring
  rw [hV, add_sub_cancel_right] at e
  rw [mul_sub, ← s1, ← s2, ← e]
  ring

open Classical in
/-- A column pair, `Im h > 0` (edges in the order `-1`, `-h`). -/
private theorem stCol_pair_pos (ha : ∀ j, a j = (A j : ℂ) + h * (B j : ℂ)) (hhim : 0 < h.im) {α₁ α₂ β r₀ R : ℝ}
    (hα : α₁ ≤ α₂) (hr₀ : 0 < r₀) (hA1 : ∀ j, A j - α₁ ≠ 0) (hA2 : ∀ j, A j - α₂ ≠ 0) (hB : ∀ j, B j - β ≠ 0)
    (hlo1 : ∀ j, r₀ < ‖a j + (-(α₁ : ℂ) - (β : ℂ) * h)‖) (hlo2 : ∀ j, r₀ < ‖a j + (-(α₂ : ℂ) - (β : ℂ) * h)‖)
    (hhi1 : ∀ j, ‖a j + (-(α₁ : ℂ) - (β : ℂ) * h)‖ < R) (hhi2 : ∀ j, ‖a j + (-(α₂ : ℂ) - (β : ℂ) * h)‖ < R) :
    2 * Real.pi * I * ((∑ v ∈ convolutionCostValues a, if (∃ j, a j = v ∧ 0 < B j - β ∧ 0 < A j - α₁) then
          exp (-v * L) * convolutionResiduePolynomial a v L else 0) -
        ∑ v ∈ convolutionCostValues a, if (∃ j, a j = v ∧ 0 < B j - β ∧ 0 < A j - α₂) then
          exp (-v * L) * convolutionResiduePolynomial a v L else 0) =
      -(sectorRay (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₁ : ℂ) - (β : ℂ) * h) (-h / (‖-h‖ : ℂ))
          r₀ (R + (α₂ - α₁)) -
        sectorRay (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₁ : ℂ) - (β : ℂ) * h) (-1 / (‖(-1 : ℂ)‖ : ℂ))
          r₀ (r₀ + (α₂ - α₁)) -
        sectorRay (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₂ : ℂ) - (β : ℂ) * h) (-h / (‖-h‖ : ℂ)) r₀ R) +
      I * (sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₁ : ℂ) - (β : ℂ) * h) (R + (α₂ - α₁))
            (arg (-1)) (arg (-1) + arg (-h / -1)) -
          sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₁ : ℂ) - (β : ℂ) * h) r₀
            (arg (-1)) (arg (-1) + arg (-h / -1)) -
          sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₂ : ℂ) - (β : ℂ) * h) R
            (arg (-1)) (arg (-1) + arg (-h / -1)) +
          sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α₂ : ℂ) - (β : ℂ) * h) r₀
            (arg (-1)) (arg (-1) + arg (-h / -1))) := by
  have hQ : 0 < (starRingEnd ℂ (-1 : ℂ) * (-h)).im := by rw [stTail_im_conj_neg_one_mul]; exact hhim
  have hp1 : ∀ j, -a j = (-(α₁ : ℂ) - (β : ℂ) * h) +
      (((A j - α₁ : ℝ) : ℂ) * (-1 : ℂ) + ((B j - β : ℝ) : ℂ) * (-h)) := fun j => by
    rw [ha]; push_cast; ring
  have hp2 : ∀ j, -a j = (-(α₂ : ℂ) - (β : ℂ) * h) +
      (((A j - α₂ : ℝ) : ℂ) * (-1 : ℂ) + ((B j - β : ℝ) : ℂ) * (-h)) := fun j => by
    rw [ha]; push_cast; ring
  have hd : 0 ≤ α₂ - α₁ := by linarith
  have s1 := stTail_sector r a L _ (-1) (-h) hQ (R := R + (α₂ - α₁)) hr₀ (fun j => A j - α₁) (fun j => B j - β)
    hp1 hA1 hB (fun j => by rw [stCol_norm_eq a _ _ j (hp1 j)]; exact hlo1 j)
    (fun j => by rw [stCol_norm_eq a _ _ j (hp1 j)]; linarith [hhi1 j])
  have s2 := stTail_sector r a L _ (-1) (-h) hQ (R := R) hr₀ (fun j => A j - α₂) (fun j => B j - β)
    hp2 hA2 hB (fun j => by rw [stCol_norm_eq a _ _ j (hp2 j)]; exact hlo2 j)
    (fun j => by rw [stCol_norm_eq a _ _ j (hp2 j)]; exact hhi2 j)
  rw [stTail_sum_and_comm a _ (fun j => 0 < A j - α₁) (fun j => 0 < B j - β)] at s1
  rw [stTail_sum_and_comm a _ (fun j => 0 < A j - α₂) (fun j => 0 < B j - β)] at s2
  have e := sectorRay_sub_of_common_edge (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹)
    (-(α₁ : ℂ) - (β : ℂ) * h) (-1 / (‖(-1 : ℂ)‖ : ℂ)) hd (show r₀ + (α₂ - α₁) ≤ R + (α₂ - α₁) by
      linarith [hlo1 0, hhi1 0])
    (stTail_ray_integrable a L _ _ r₀ (R + (α₂ - α₁))
      (stTail_avoid_u a _ (-1) (-h) hQ (fun j => A j - α₁) (fun j => B j - β) hp1 hB))
  have hV : -(α₁ : ℂ) - (β : ℂ) * h + ((α₂ - α₁ : ℝ) : ℂ) * (-1 / (‖(-1 : ℂ)‖ : ℂ)) =
      -(α₂ : ℂ) - (β : ℂ) * h := by
    rw [norm_neg, norm_one]; push_cast; ring
  rw [hV, add_sub_cancel_right] at e
  rw [mul_sub, ← s1, ← s2, ← e]
  ring

open Classical in
/-- The slanted sector `T(α)` with edges `-h`, `-1 + K' h` from the vertex `-α`, for either sign of `Im h`
(`σ = 1` for `Im h < 0`, `σ = -1` for `Im h > 0`). -/
private theorem stCol_slant (ha : ∀ j, a j = (A j : ℂ) + h * (B j : ℂ)) (hhim : h.im ≠ 0) {α βT K' r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hA : ∀ j, A j - α ≠ 0) (hT : ∀ j, B j - βT + K' * (A j - α) ≠ 0)
    (hlo : ∀ j, r₀ < ‖a j + (-(α : ℂ) - (βT : ℂ) * h)‖) (hhi : ∀ j, ‖a j + (-(α : ℂ) - (βT : ℂ) * h)‖ < R) :
    ∃ σ u w : ℂ, ‖σ‖ = 1 ∧ 0 < (starRingEnd ℂ u * w).im ∧
      ((u = -h ∧ w = -1 + (K' : ℂ) * h) ∨ (u = -1 + (K' : ℂ) * h ∧ w = -h)) ∧
      2 * Real.pi * I * (∑ v ∈ convolutionCostValues a,
          if (∃ j, a j = v ∧ 0 < B j - βT + K' * (A j - α) ∧ 0 < A j - α) then
            exp (-v * L) * convolutionResiduePolynomial a v L else 0) =
        σ * (sectorRay (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α : ℂ) - (βT : ℂ) * h) (-h / (‖-h‖ : ℂ)) r₀ R -
          sectorRay (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α : ℂ) - (βT : ℂ) * h)
            ((-1 + (K' : ℂ) * h) / (‖-1 + (K' : ℂ) * h‖ : ℂ)) r₀ R) +
        I * (sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α : ℂ) - (βT : ℂ) * h) R (arg u) (arg u + arg (w / u)) -
          sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) (-(α : ℂ) - (βT : ℂ) * h) r₀ (arg u) (arg u + arg (w / u))) := by
  have hpT : ∀ j, -a j = (-(α : ℂ) - (βT : ℂ) * h) +
      (((B j - βT + K' * (A j - α) : ℝ) : ℂ) * (-h) + ((A j - α : ℝ) : ℂ) * (-1 + (K' : ℂ) * h)) := fun j => by
    rw [ha]; push_cast; ring
  have hpT' : ∀ j, -a j = (-(α : ℂ) - (βT : ℂ) * h) +
      (((A j - α : ℝ) : ℂ) * (-1 + (K' : ℂ) * h) + ((B j - βT + K' * (A j - α) : ℝ) : ℂ) * (-h)) := fun j => by
    rw [ha]; push_cast; ring
  rcases lt_or_gt_of_ne hhim with hneg | hpos
  · have hTc : 0 < (starRingEnd ℂ (-h) * (-1 + (K' : ℂ) * h)).im := by
      rw [stTail_im_conj_mul_slant]; linarith
    have s := stTail_sector r a L _ (-h) (-1 + (K' : ℂ) * h) hTc (R := R) hr₀ (fun j => B j - βT + K' * (A j - α))
      (fun j => A j - α) hpT hT hA (fun j => by rw [stCol_norm_eq a _ _ j (hpT j)]; exact hlo j)
      (fun j => by rw [stCol_norm_eq a _ _ j (hpT j)]; exact hhi j)
    refine ⟨1, -h, -1 + (K' : ℂ) * h, by simp, hTc, Or.inl ⟨rfl, rfl⟩, ?_⟩
    rw [← s]; ring
  · have hTc : 0 < (starRingEnd ℂ (-1 + (K' : ℂ) * h) * (-h)).im := by
      rw [stTail_im_conj_slant_mul]; exact hpos
    have s := stTail_sector r a L _ (-1 + (K' : ℂ) * h) (-h) hTc (R := R) hr₀ (fun j => A j - α)
      (fun j => B j - βT + K' * (A j - α)) hpT' hA hT (fun j => by rw [stCol_norm_eq a _ _ j (hpT' j)]; exact hlo j)
      (fun j => by rw [stCol_norm_eq a _ _ j (hpT' j)]; exact hhi j)
    rw [stTail_sum_and_comm a _ (fun j => 0 < A j - α) (fun j => 0 < B j - βT + K' * (A j - α))] at s
    refine ⟨-1, -1 + (K' : ℂ) * h, -h, by simp, hTc, Or.inr ⟨rfl, rfl⟩, ?_⟩
    rw [← s]; ring

end Identities


/-! ### Library part SC: the column partition of the tail residues -/

private theorem stCol_column_sum (Bj : ℝ) (n K q : ℕ) (hq : 0 < q) (C : ℝ → ℝ) (x : ℂ) :
    (∑ k ∈ Finset.range K,
      ((if 0 < Bj - C ((k : ℝ) / q) ∧ 0 < (n : ℝ) / q - ((k : ℝ) / q - 1 / (2 * q)) then x else 0) -
        (if 0 < Bj - C ((k : ℝ) / q) ∧ 0 < (n : ℝ) / q - ((k : ℝ) / q + 1 / (2 * q)) then x else 0))) =
      if n < K ∧ 0 < Bj - C ((n : ℝ) / q) then x else 0 := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : ∀ k : ℕ, (n : ℝ) / q - ((k : ℝ) / q - 1 / (2 * q)) = ((n : ℝ) - k + 1 / 2) / q := fun k => by
    field_simp; ring
  have e2 : ∀ k : ℕ, (n : ℝ) / q - ((k : ℝ) / q + 1 / (2 * q)) = ((n : ℝ) - k - 1 / 2) / q := fun k => by
    field_simp; ring
  have hoff : ∀ k ∈ Finset.range K, k ≠ n →
      ((if 0 < Bj - C ((k : ℝ) / q) ∧ 0 < (n : ℝ) / q - ((k : ℝ) / q - 1 / (2 * q)) then x else 0) -
        (if 0 < Bj - C ((k : ℝ) / q) ∧ 0 < (n : ℝ) / q - ((k : ℝ) / q + 1 / (2 * q)) then x else 0)) = 0 := by
    intro k _ hkn
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      have h1 : 0 < (n : ℝ) / q - ((k : ℝ) / q - 1 / (2 * q)) := by rw [e1]; apply div_pos _ hq'; linarith
      have h2 : 0 < (n : ℝ) / q - ((k : ℝ) / q + 1 / (2 * q)) := by rw [e2]; apply div_pos _ hq'; linarith
      simp only [h1, h2, and_true, sub_self]
    · have hk : (n : ℝ) + 1 ≤ k := by exact_mod_cast hgt
      have h1 : ¬ 0 < (n : ℝ) / q - ((k : ℝ) / q - 1 / (2 * q)) := by
        rw [e1, not_lt]; apply div_nonpos_of_nonpos_of_nonneg _ hq'.le; linarith
      have h2 : ¬ 0 < (n : ℝ) / q - ((k : ℝ) / q + 1 / (2 * q)) := by
        rw [e2, not_lt]; apply div_nonpos_of_nonpos_of_nonneg _ hq'.le; linarith
      simp only [h1, h2, and_false, if_false, sub_self]
  by_cases hn : n < K
  · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn) hoff]
    have h1 : 0 < (n : ℝ) / q - ((n : ℝ) / q - 1 / (2 * q)) := by rw [e1]; apply div_pos _ hq'; linarith
    have h2 : ¬ 0 < (n : ℝ) / q - ((n : ℝ) / q + 1 / (2 * q)) := by
      rw [e2, not_lt]; apply div_nonpos_of_nonpos_of_nonneg _ hq'.le; linarith
    simp only [h1, h2, and_true, and_false, if_false, sub_zero, hn, true_and]
  · rw [Finset.sum_eq_zero (fun k hk => hoff k hk (by rintro rfl; exact hn (Finset.mem_range.mp hk)))]
    simp [hn]

open Classical in
/-- The tail residues (costs outside `{A < A₀, B < C A}`) are the residues of the slanted sector plus, for each lattice
column `k/q < A₀`, those of the pair of quadrants about the column. -/
private theorem stCol_partition {r : ℕ} (A B : Fin (r + 1) → ℝ) (h : ℂ) (a : Fin (r + 1) → ℂ)
    (ha : ∀ j, a j = (A j : ℂ) + h * (B j : ℂ)) (hhim : h.im ≠ 0) {A₀ βT K' : ℝ} {q : ℕ} (hq : 0 < q)
    (C : ℝ → ℝ) (hlat : ∀ j, ∃ n : ℕ, A j = n / q) (hA₀ : ∀ j, A j ≠ A₀) (hBC : ∀ j, B j ≠ C (A j))
    (hT : ∀ j, A₀ < A j → 0 < B j - βT + K' * (A j - A₀)) (F : ℂ → ℂ) :
    (∑ v ∈ convolutionCostValues a, F v) -
        ∑ v ∈ convolutionCostValues a, (if (∃ j, a j = v ∧ A j < A₀ ∧ B j < C (A j)) then F v else 0) =
      (∑ v ∈ convolutionCostValues a,
          if (∃ j, a j = v ∧ 0 < B j - βT + K' * (A j - A₀) ∧ 0 < A j - A₀) then F v else 0) +
        ∑ k ∈ Finset.range ⌈(q : ℝ) * A₀⌉₊,
          ((∑ v ∈ convolutionCostValues a, if (∃ j, a j = v ∧ 0 < B j - C ((k : ℝ) / q) ∧
              0 < A j - ((k : ℝ) / q - 1 / (2 * q))) then F v else 0) -
            ∑ v ∈ convolutionCostValues a, if (∃ j, a j = v ∧ 0 < B j - C ((k : ℝ) / q) ∧
              0 < A j - ((k : ℝ) / q + 1 / (2 * q))) then F v else 0) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
  have key : ∀ p : ℝ → ℝ → Prop, (∃ i, a i = a j ∧ p (A i) (B i)) ↔ p (A j) (B j) := by
    intro p
    constructor
    · rintro ⟨i, hi, hp⟩
      rw [ha, ha] at hi
      obtain ⟨h1, h2⟩ := stTail_cost_inj A B h hhim hi
      rwa [h1, h2] at hp
    · intro hp
      exact ⟨j, rfl, hp⟩
  have e1 := key (fun x y => x < A₀ ∧ y < C x)
  have e2 := key (fun x y => 0 < y - βT + K' * (x - A₀) ∧ 0 < x - A₀)
  have e3 : ∀ k : ℕ, (∃ i, a i = a j ∧ 0 < B i - C ((k : ℝ) / q) ∧ 0 < A i - ((k : ℝ) / q - 1 / (2 * q))) ↔
      (0 < B j - C ((k : ℝ) / q) ∧ 0 < A j - ((k : ℝ) / q - 1 / (2 * q))) := fun k =>
    key (fun x y => 0 < y - C ((k : ℝ) / q) ∧ 0 < x - ((k : ℝ) / q - 1 / (2 * q)))
  have e4 : ∀ k : ℕ, (∃ i, a i = a j ∧ 0 < B i - C ((k : ℝ) / q) ∧ 0 < A i - ((k : ℝ) / q + 1 / (2 * q))) ↔
      (0 < B j - C ((k : ℝ) / q) ∧ 0 < A j - ((k : ℝ) / q + 1 / (2 * q))) := fun k =>
    key (fun x y => 0 < y - C ((k : ℝ) / q) ∧ 0 < x - ((k : ℝ) / q + 1 / (2 * q)))
  simp only [e1, e2, e3, e4]
  obtain ⟨n, hn⟩ := hlat j
  rw [hn, stCol_column_sum (B j) n _ q hq C (F (a j))]
  rw [← hn]
  have hAj := hA₀ j
  have hBj := hBC j
  rcases lt_or_gt_of_ne hAj with hlt | hgt
  · have hnK : n < ⌈(q : ℝ) * A₀⌉₊ := by
      rw [Nat.lt_ceil]
      have : (n : ℝ) / q < A₀ := hn ▸ hlt
      rwa [div_lt_iff₀ hq', mul_comm] at this
    have hT0 : ¬ (0 < B j - βT + K' * (A j - A₀) ∧ 0 < A j - A₀) := fun hc => by linarith [hc.2]
    rw [if_neg hT0]
    rcases lt_or_gt_of_ne hBj with hBl | hBg
    · rw [if_pos ⟨hlt, hBl⟩, if_neg (fun hc => by linarith [hc.2])]; ring
    · rw [if_neg (fun hc => by linarith [hc.2]), if_pos ⟨hnK, by linarith⟩]; ring
  · have hnK : ¬ n < ⌈(q : ℝ) * A₀⌉₊ := by
      rw [not_lt, Nat.ceil_le]
      have : A₀ < (n : ℝ) / q := hn ▸ hgt
      rw [lt_div_iff₀ hq', mul_comm] at this
      exact this.le
    rw [if_neg (fun hc => by linarith [hc.1]), if_pos ⟨hT j hgt, by linarith⟩,
      if_neg (fun hc => hnK hc.1)]
    ring


/-! ### Library part SD: the tail estimate of one tree with a column cut -/

/-- The hypotheses of the tail estimate of one tree whose retained residues are `{A < A₀, B < C A}`: the core
conditions, lattice main costs `A ∈ ℕ/q`, the cuts at lattice distance `μ`, the slanted sector, the size `|C| ‖h‖` of the
cut vertices on the columns below `A₀`, the depth of each column and the two loss conditions. -/
private structure StColHyp {r : ℕ} (A B : Fin (r + 1) → ℝ) (h L : ℂ) (f K₀ K' μ A₀ βT E₀ Cmax : ℝ) (q : ℕ) (C : ℝ → ℝ) :
    Prop where
  core : StCore A B h L f K₀ μ
  hq : 0 < q
  hlat : ∀ j, ∃ n : ℕ, A j = n / q
  hμq : μ ≤ 1 / (2 * q)
  hA₀ : 0 ≤ A₀
  hμA : ∀ j, μ ≤ |A j - A₀|
  hμC : ∀ j, ∀ k < ⌈(q : ℝ) * A₀⌉₊, μ ≤ |B j - C ((k : ℝ) / q)|
  hBC : ∀ j, B j ≠ C (A j)
  hμT : ∀ j, μ ≤ |B j - βT + K' * (A j - A₀)|
  hT : ∀ j, A₀ < A j → 0 < B j - βT + K' * (A j - A₀)
  hβT : |βT| ≤ Cmax
  hET : -(A₀ * L.re) - βT * (h * L).re ≤ E₀
  hK'2 : 2 ≤ K'
  hK'K₀ : 2 * K₀ ≤ K'
  hK'h : K' * ‖h‖ ≤ 1
  hK'W : 2 * K' * (h * L).re ≤ L.re
  hCmax0 : 0 ≤ Cmax
  hCmax : ∀ k < ⌈(q : ℝ) * A₀⌉₊, |C ((k : ℝ) / q)| * ‖h‖ ≤ Cmax
  hdepth : ∀ k < ⌈(q : ℝ) * A₀⌉₊, -(((k : ℝ) / q - 1 / (2 * q)) * L.re) - C ((k : ℝ) / q) * (h * L).re ≤ E₀
  hloss₁ : 16 * Real.log (max 1 (9 / (8 * (|h.im| / ‖h‖ / 2)))) / f ≤ (h * L).re / ‖h‖ / 2
  hloss₄ : 16 * Real.log (max 1 (9 / (8 * (|h.im| / 4)))) / f ≤ L.re / 4 / 2

private theorem stCol_lat_off (n k q : ℕ) (hq : 0 < q) :
    1 / (2 * q) ≤ |(n : ℝ) / q - ((k : ℝ) / q - 1 / (2 * q))| ∧
      1 / (2 * q) ≤ |(n : ℝ) / q - ((k : ℝ) / q + 1 / (2 * q))| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : (n : ℝ) / q - ((k : ℝ) / q - 1 / (2 * q)) = ((n : ℝ) - k + 1 / 2) / q := by field_simp; ring
  have e2 : (n : ℝ) / q - ((k : ℝ) / q + 1 / (2 * q)) = ((n : ℝ) - k - 1 / 2) / q := by field_simp; ring
  have hhalf : 1 / (2 * (q : ℝ)) = (1 / 2) / q := by field_simp
  rw [e1, e2, hhalf, abs_div, abs_div, abs_of_pos hq']
  constructor <;> apply div_le_div_of_nonneg_right _ hq'.le
  · rcases le_or_gt k n with hkn | hkn
    · have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      rw [abs_of_pos (by linarith)]; linarith
    · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hkn
      rw [abs_of_neg (by linarith)]; linarith
  · rcases lt_or_ge k n with hkn | hkn
    · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
      rw [abs_of_pos (by linarith)]; linarith
    · have : (n : ℝ) ≤ k := by exact_mod_cast hkn
      rw [abs_of_neg (by linarith)]; linarith

section Bounds

variable {r : ℕ} {A B : Fin (r + 1) → ℝ} {h L : ℂ} {f K₀ K' μ A₀ βT E₀ Cmax : ℝ} {q : ℕ} {C : ℝ → ℝ}

private theorem stCore_vertex_near (H : StCore A B h L f K₀ μ) (V : ℂ) (x y : ℝ) (j : Fin (r + 1))
    (hz : ((A j : ℂ) + h * (B j : ℂ)) + V = -((x : ℂ) * (-h) + (y : ℂ) * (-1 : ℂ))) (hy : μ ≤ |y|) :
    μ * |h.im| ≤ ‖((A j : ℂ) + h * (B j : ℂ)) + V‖ := by
  have hb := stTail_near_right (-h) (-1) _ x y hz (neg_ne_zero.mpr H.h_ne)
  rw [stTail_im_conj_mul_neg_one, abs_neg, norm_neg] at hb
  have h3 : |y| * |h.im| ≤ |y| * |h.im| / ‖h‖ := by
    rw [le_div_iff₀ H.norm_pos]
    have := H.hh1
    have : 0 ≤ |y| * |h.im| := by positivity
    nlinarith
  have h4 : μ * |h.im| ≤ |y| * |h.im| := mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  linarith

private theorem stCol_vertex_norm (α β : ℝ) (h : ℂ) : ‖-(α : ℂ) - (β : ℂ) * h‖ ≤ |α| + |β| * ‖h‖ := by
  calc ‖-(α : ℂ) - (β : ℂ) * h‖ ≤ ‖-(α : ℂ)‖ + ‖(β : ℂ) * h‖ := norm_sub_le _ _
    _ = |α| + |β| * ‖h‖ := by rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]

private theorem stCol_vertex_re (α β : ℝ) (h L : ℂ) :
    ((-(α : ℂ) - (β : ℂ) * h) * L).re = -(α * L.re) - β * (h * L).re := by
  rw [sub_mul, Complex.sub_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, mul_assoc, Complex.re_ofReal_mul]

private theorem StColHyp.dir (H : StColHyp A B h L f K₀ K' μ A₀ βT E₀ Cmax q C) :
    ((-h) * L).re ≤ 0 ∧ ((-1 : ℂ) * L).re ≤ 0 ∧ ((-1 + (K' : ℂ) * h) * L).re ≤ 0 := by
  have hLp := H.core.hL
  refine ⟨by rw [neg_mul, Complex.neg_re]; linarith [H.core.hW], by rw [neg_mul, one_mul, Complex.neg_re]; linarith,
    ?_⟩
  have : ((-1 + (K' : ℂ) * h) * L).re = -L.re + K' * (h * L).re := by
    rw [add_mul, Complex.add_re, neg_mul, one_mul, Complex.neg_re, mul_assoc, Complex.re_ofReal_mul]
  rw [this]; have := H.hK'W; have := H.hK'2; have := H.core.hW; nlinarith

private theorem stCol_norm_combo2 (σ : ℂ) (hσ : ‖σ‖ = 1) (x₁ x₂ y₁ y₂ : ℂ) :
    ‖σ * (x₁ - x₂) + I * (y₁ - y₂)‖ ≤ ‖x₁‖ + ‖x₂‖ + (‖y₁‖ + ‖y₂‖) := by
  have e := norm_add_le (σ * (x₁ - x₂)) (I * (y₁ - y₂))
  rw [norm_mul, hσ, one_mul, norm_mul, Complex.norm_I, one_mul] at e
  have := norm_sub_le x₁ x₂
  have := norm_sub_le y₁ y₂
  linarith

private theorem stCol_norm_combo3 (σ : ℂ) (hσ : ‖σ‖ = 1) (x₁ x₂ x₃ y₁ y₂ y₃ y₄ : ℂ) :
    ‖σ * (x₁ - x₂ - x₃) + I * (y₁ - y₂ - y₃ + y₄)‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + (‖y₁‖ + ‖y₂‖ + ‖y₃‖ + ‖y₄‖) := by
  have e := norm_add_le (σ * (x₁ - x₂ - x₃)) (I * (y₁ - y₂ - y₃ + y₄))
  rw [norm_mul, hσ, one_mul, norm_mul, Complex.norm_I, one_mul] at e
  have := norm_sub_le (x₁ - x₂) x₃
  have := norm_sub_le x₁ x₂
  have := norm_add_le (y₁ - y₂ - y₃) y₄
  have := norm_sub_le (y₁ - y₂) y₃
  have := norm_sub_le y₁ y₂
  linarith

end Bounds


/-! ### Library part SE: the bounds of the slanted sector and of the columns, and the tail estimate -/

private theorem stCol_exp_mono {p c b D D' : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (hb : 0 ≤ b) (hD : D ≤ D') :
    p * Real.exp D * c * b ≤ p * Real.exp D' * c * b :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hD) hp) hc) hb

private theorem stCol_norm_combo3p (x₁ x₂ x₃ y₁ y₂ y₃ y₄ : ℂ) :
    ‖(x₁ - x₂ - x₃) + I * (y₁ - y₂ - y₃ + y₄)‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + (‖y₁‖ + ‖y₂‖ + ‖y₃‖ + ‖y₄‖) := by
  have := stCol_norm_combo3 1 (by simp) x₁ x₂ x₃ y₁ y₂ y₃ y₄
  rwa [one_mul] at this

private theorem stCol_norm_combo3n (x₁ x₂ x₃ y₁ y₂ y₃ y₄ : ℂ) :
    ‖-(x₁ - x₂ - x₃) + I * (y₁ - y₂ - y₃ + y₄)‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + (‖y₁‖ + ‖y₂‖ + ‖y₃‖ + ‖y₄‖) := by
  have := stCol_norm_combo3 (-1) (by simp) x₁ x₂ x₃ y₁ y₂ y₃ y₄
  rwa [neg_one_mul] at this

section Final

variable {r : ℕ} {A B : Fin (r + 1) → ℝ} {h L : ℂ} {f K₀ K' μ A₀ βT E₀ Cmax : ℝ} {q : ℕ} {C : ℝ → ℝ}

private theorem StColHyp.Y₀_nonneg (H : StColHyp A B h L f K₀ K' μ A₀ βT E₀ Cmax q C) : 0 ≤ stColY₀ A₀ Cmax h := by
  unfold stColY₀; have := H.hA₀; have := H.hCmax0; linarith

private theorem StColHyp.r₀_pos (H : StColHyp A B h L f K₀ K' μ A₀ βT E₀ Cmax q C) : 0 < stTailR₀ μ h := by
  unfold stTailR₀; exact lt_min one_pos (by have := H.core.sig_pos; have := H.core.hμ; positivity)

open Classical in
private theorem stCol_T_bound (H : StColHyp A B h L f K₀ K' μ A₀ βT E₀ Cmax q C) {R : ℝ} (hR1 : 1 ≤ R)
    (hRr : 9 / 16 * f * r ≤ R)
    (hfar : ∀ j, ‖-(A₀ : ℂ) - (βT : ℂ) * h‖ + ‖(A j : ℂ) + h * (B j : ℂ)‖ ≤ R / 2)
    (hhi : ∀ j, ‖((A j : ℂ) + h * (B j : ℂ)) + (-(A₀ : ℂ) - (βT : ℂ) * h)‖ < R) :
    ‖2 * Real.pi * I * (∑ v ∈ convolutionCostValues (fun j => (A j : ℂ) + h * (B j : ℂ)),
        if (∃ j, (A j : ℂ) + h * (B j : ℂ) = v ∧ 0 < B j - βT + K' * (A j - A₀) ∧ 0 < A j - A₀) then
          exp (-v * L) * convolutionResiduePolynomial (fun j => (A j : ℂ) + h * (B j : ℂ)) v L else 0)‖ ≤
      stColTPart f μ A₀ βT Cmax h L * smallTailBudget f r * Real.exp E₀ := by
  have Hc := H.core
  have hr₀ := H.r₀_pos
  have hμ := Hc.hμ
  have hσ := Hc.sig_pos
  have hA0 : ∀ j, A j - A₀ ≠ 0 := fun j h0 => by have := H.hμA j; rw [h0, abs_zero] at this; linarith
  have hT0 : ∀ j, B j - βT + K' * (A j - A₀) ≠ 0 := fun j h0 => by
    have := H.hμT j; rw [h0, abs_zero] at this; linarith
  have hnear : ∀ j, μ * |h.im| ≤ ‖((A j : ℂ) + h * (B j : ℂ)) + (-(A₀ : ℂ) - (βT : ℂ) * h)‖ := fun j =>
    stCore_vertex_near Hc _ (B j - βT) (A j - A₀) j (by push_cast; ring) (H.hμA j)
  have hlt : stTailR₀ μ h < μ * |h.im| := by have := stTailR₀_le μ h; nlinarith
  obtain ⟨σ, u, w, hσ1, huw, hcase, hid⟩ := stCol_slant A B h L (fun j => (A j : ℂ) + h * (B j : ℂ))
    (fun j => rfl) Hc.hhim (α := A₀) (βT := βT) (K' := K') (r₀ := stTailR₀ μ h) (R := R) hr₀ hA0 hT0
    (fun j => hlt.trans_le (hnear j)) hhi
  obtain ⟨hhL, h1L, hwL⟩ := H.dir
  have huwL : (u * L).re ≤ 0 ∧ (w * L).re ≤ 0 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hhL, hwL⟩
    · exact ⟨hwL, hhL⟩
  rw [hid]
  refine (stCol_norm_combo2 σ hσ1 _ _ _ _).trans ?_
  have hY₀ := H.Y₀_nonneg
  have hA₀' := H.hA₀
  have hβ := H.hβT
  have hh1 := Hc.hh1
  have hVn : ‖-(A₀ : ℂ) - (βT : ℂ) * h‖ ≤ A₀ + Cmax := by
    refine (stCol_vertex_norm _ _ h).trans ?_
    rw [abs_of_nonneg H.hA₀]
    have : |βT| * ‖h‖ ≤ |βT| := by nlinarith [abs_nonneg βT, norm_nonneg h]
    linarith
  have hE : ((-(A₀ : ℂ) - (βT : ℂ) * h) * L).re ≤ E₀ := by rw [stCol_vertex_re]; exact H.hET
  have hc1 : 0 ≤ 2 / ((h * L).re / ‖h‖) := by have := Hc.hW; have := Hc.norm_pos; positivity
  have hc4 : 0 ≤ 2 / (L.re / 4) := by have := Hc.hL; positivity
  have hB := smallTailBudget_nonneg Hc.hf r
  have hnh := Hc.norm_pos
  have X1 := (stCore_rayU Hc (α := A₀) (β := βT) (Y₀ := stColY₀ A₀ Cmax h) (a := stTailR₀ μ h) (b := R) hY₀
    (by unfold stColY₀; linarith [abs_nonneg βT]) H.hμA hr₀.le
    (by linarith [stTailR₀_le_one μ h]) H.hloss₁).trans (stCol_exp_mono hc1
      (smallPoleConst_nonneg (by positivity) hμ (norm_nonneg _)) hB hE)
  have X2 := (stCore_rayW Hc (K' := K') (α := A₀) (βT := βT) (Y₀ := stColY₀ A₀ Cmax h) (a := stTailR₀ μ h)
    (b := R) hY₀ (by unfold stColY₀; linarith [abs_nonneg βT]) H.hA₀ H.hK'2 H.hK'K₀ H.hK'h
    H.hK'W H.hμT hr₀.le (by linarith [stTailR₀_le_one μ h]) H.hloss₄).trans (stCol_exp_mono hc4
      (smallPoleConst_nonneg (by positivity) hμ (norm_nonneg _)) hB hE)
  have Y1 := stCore_big_arc Hc (E := E₀) _ u w huw huwL.1 huwL.2 (by linarith) hfar hRr hE
  have Y2 := stCore_small_arc Hc (Y₀ := stColY₀ A₀ Cmax h) (E := E₀) hY₀ hr₀ (stTailR₀_le μ h)
    _ u w huw huwL.1 huwL.2 hnear (by unfold stColY₀; linarith [stTailR₀_le_one μ h, abs_nonneg βT]) hE
  calc _ ≤ _ := add_le_add (add_le_add X1 X2) (add_le_add Y1 Y2)
    _ = _ := by unfold stColTPart; ring

open Classical in
private theorem stCol_col_bound (H : StColHyp A B h L f K₀ K' μ A₀ βT E₀ Cmax q C) (k : ℕ) (hk : k < ⌈(q : ℝ) * A₀⌉₊)
    {R : ℝ} (hR1 : 1 ≤ R) (hRr : 9 / 16 * f * r ≤ R)
    (hfar : ∀ (V : ℂ), ‖V‖ ≤ A₀ + 1 + Cmax → ∀ R' : ℝ, R ≤ R' → ∀ j,
      ‖V‖ + ‖(A j : ℂ) + h * (B j : ℂ)‖ ≤ R' / 2 ∧ ‖((A j : ℂ) + h * (B j : ℂ)) + V‖ < R') :
    ‖2 * Real.pi * I * ((∑ v ∈ convolutionCostValues (fun j => (A j : ℂ) + h * (B j : ℂ)),
        if (∃ j, (A j : ℂ) + h * (B j : ℂ) = v ∧ 0 < B j - C ((k : ℝ) / q) ∧
          0 < A j - ((k : ℝ) / q - 1 / (2 * q))) then
          exp (-v * L) * convolutionResiduePolynomial (fun j => (A j : ℂ) + h * (B j : ℂ)) v L else 0) -
      ∑ v ∈ convolutionCostValues (fun j => (A j : ℂ) + h * (B j : ℂ)),
        if (∃ j, (A j : ℂ) + h * (B j : ℂ) = v ∧ 0 < B j - C ((k : ℝ) / q) ∧
          0 < A j - ((k : ℝ) / q + 1 / (2 * q))) then
          exp (-v * L) * convolutionResiduePolynomial (fun j => (A j : ℂ) + h * (B j : ℂ)) v L else 0)‖ ≤
      stColPart f μ A₀ Cmax q C h L k * smallTailBudget f r * Real.exp E₀ := by
  have Hc := H.core
  have hr₀ := H.r₀_pos
  have hr₀1 := stTailR₀_le_one μ h
  have hμ := Hc.hμ
  have hσ := Hc.sig_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast H.hq
  have hLp := Hc.hL
  have hnh := Hc.norm_pos
  have hkA : (k : ℝ) / q < A₀ := by
    have := Nat.lt_ceil.mp hk
    rw [div_lt_iff₀ hq', mul_comm]; exact this
  have hk0 : 0 ≤ (k : ℝ) / q := by positivity
  have hiq : 1 / (2 * (q : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ q := by exact_mod_cast H.hq
    linarith
  have hiq0 : 0 < 1 / (2 * (q : ℝ)) := by positivity
  -- lattice distances of the two vertical edges
  have hoff : ∀ j, μ ≤ |A j - ((k : ℝ) / q - 1 / (2 * q))| ∧ μ ≤ |A j - ((k : ℝ) / q + 1 / (2 * q))| := by
    intro j
    obtain ⟨n, hn⟩ := H.hlat j
    obtain ⟨h1, h2⟩ := stCol_lat_off n k q H.hq
    rw [hn]
    exact ⟨H.hμq.trans h1, H.hμq.trans h2⟩
  have hA1 : ∀ j, A j - ((k : ℝ) / q - 1 / (2 * q)) ≠ 0 := fun j h0 => by
    have := (hoff j).1; rw [h0, abs_zero] at this; linarith
  have hA2 : ∀ j, A j - ((k : ℝ) / q + 1 / (2 * q)) ≠ 0 := fun j h0 => by
    have := (hoff j).2; rw [h0, abs_zero] at this; linarith
  have hBβ : ∀ j, B j - C ((k : ℝ) / q) ≠ 0 := fun j h0 => by
    have := H.hμC j k hk; rw [h0, abs_zero] at this; linarith
  have hn1 : ∀ j, μ * |h.im| ≤ ‖((A j : ℂ) + h * (B j : ℂ)) +
      (-(((k : ℝ) / q - 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h)‖ := fun j =>
    stCore_vertex_near Hc _ (B j - C ((k : ℝ) / q)) (A j - ((k : ℝ) / q - 1 / (2 * q))) j (by push_cast; ring)
      (hoff j).1
  have hn2 : ∀ j, μ * |h.im| ≤ ‖((A j : ℂ) + h * (B j : ℂ)) +
      (-(((k : ℝ) / q + 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h)‖ := fun j =>
    stCore_vertex_near Hc _ (B j - C ((k : ℝ) / q)) (A j - ((k : ℝ) / q + 1 / (2 * q))) j (by push_cast; ring)
      (hoff j).2
  have hlt : stTailR₀ μ h < μ * |h.im| := by have := stTailR₀_le μ h; nlinarith
  have hCk := H.hCmax k hk
  have hh0 := norm_nonneg h
  have hV1 : ‖-(((k : ℝ) / q - 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h‖ ≤ A₀ + 1 + Cmax := by
    refine (stCol_vertex_norm _ _ h).trans ?_
    have : |(k : ℝ) / q - 1 / (2 * q)| ≤ A₀ + 1 := by rw [abs_le]; constructor <;> linarith
    have : |C ((k : ℝ) / q)| * ‖h‖ ≤ Cmax := hCk
    linarith
  have hV2 : ‖-(((k : ℝ) / q + 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h‖ ≤ A₀ + 1 + Cmax := by
    refine (stCol_vertex_norm _ _ h).trans ?_
    have : |(k : ℝ) / q + 1 / (2 * q)| ≤ A₀ + 1 := by rw [abs_le]; constructor <;> linarith
    have : |C ((k : ℝ) / q)| * ‖h‖ ≤ Cmax := hCk
    linarith
  have hE1 : ((-(((k : ℝ) / q - 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h) * L).re ≤ E₀ := by
    rw [stCol_vertex_re]; exact H.hdepth k hk
  have hE2 : ((-(((k : ℝ) / q + 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h) * L).re ≤ E₀ := by
    rw [stCol_vertex_re]; have := H.hdepth k hk; have := mul_pos hiq0 hLp; nlinarith
  have hY₀ := H.Y₀_nonneg
  have hY1 : 8 * (‖-(((k : ℝ) / q - 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h‖ + stTailR₀ μ h + 1) ≤
      stColY₀ A₀ Cmax h := by unfold stColY₀; linarith
  have hY2 : 8 * (‖-(((k : ℝ) / q + 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h‖ + stTailR₀ μ h + 1) ≤
      stColY₀ A₀ Cmax h := by unfold stColY₀; linarith
  have hd : 0 ≤ (k : ℝ) / q + 1 / (2 * q) - ((k : ℝ) / q - 1 / (2 * q)) := by linarith
  have hd1 : (k : ℝ) / q + 1 / (2 * q) - ((k : ℝ) / q - 1 / (2 * q)) ≤ 1 := by linarith
  have hαY1 : (k : ℝ) / q - 1 / (2 * q) ≤ stColY₀ A₀ Cmax h := by
    unfold stColY₀; have := H.hCmax0; linarith
  have hαY2 : (k : ℝ) / q + 1 / (2 * q) ≤ stColY₀ A₀ Cmax h := by
    unfold stColY₀; have := H.hCmax0; linarith
  -- the pieces
  have X1 := stCore_rayU Hc (α := (k : ℝ) / q - 1 / (2 * q)) (β := C ((k : ℝ) / q)) (Y₀ := stColY₀ A₀ Cmax h)
    (a := stTailR₀ μ h) (b := R + ((k : ℝ) / q + 1 / (2 * q) - ((k : ℝ) / q - 1 / (2 * q)))) hY₀ hαY1
    (fun j => (hoff j).1) hr₀.le (by linarith) H.hloss₁
  have X2 := stCore_segE Hc (α := (k : ℝ) / q - 1 / (2 * q)) (β := C ((k : ℝ) / q)) (Y₀ := stColY₀ A₀ Cmax h)
    (a := stTailR₀ μ h) (b := stTailR₀ μ h + ((k : ℝ) / q + 1 / (2 * q) - ((k : ℝ) / q - 1 / (2 * q)))) hY₀
    (fun j => H.hμC j k hk) hr₀.le (by linarith) (by unfold stColY₀; linarith)
  have X3 := stCore_rayU Hc (α := (k : ℝ) / q + 1 / (2 * q)) (β := C ((k : ℝ) / q)) (Y₀ := stColY₀ A₀ Cmax h)
    (a := stTailR₀ μ h) (b := R) hY₀ hαY2 (fun j => (hoff j).2) hr₀.le (by linarith) H.hloss₁
  have hB := smallTailBudget_nonneg Hc.hf r
  have hc1 : 0 ≤ 2 / ((h * L).re / ‖h‖) := by have := Hc.hW; have := Hc.norm_pos; positivity
  have hC1 := smallPoleConst_nonneg (f := f) (Y₀ := stColY₀ A₀ Cmax h) (by positivity : 0 < |h.im| / ‖h‖ / 2)
    hμ (norm_nonneg (-(((k : ℝ) / q - 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h))
  have hC2 := smallPoleConst_nonneg (f := f) (Y₀ := stColY₀ A₀ Cmax h) (by positivity : 0 < |h.im| / 4) hμ
    (by positivity : 0 ≤ ‖-(((k : ℝ) / q - 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h‖ +
      (stTailR₀ μ h + ((k : ℝ) / q + 1 / (2 * q) - ((k : ℝ) / q - 1 / (2 * q)))))
  have hC3 := smallPoleConst_nonneg (f := f) (Y₀ := stColY₀ A₀ Cmax h) (by positivity : 0 < |h.im| / ‖h‖ / 2)
    hμ (norm_nonneg (-(((k : ℝ) / q + 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h))
  have X1' := X1.trans (stCol_exp_mono hc1 hC1 hB hE1)
  have X2' := X2.trans (stCol_exp_mono (by linarith) hC2 hB hE1)
  have X3' := X3.trans (stCol_exp_mono hc1 hC3 hB hE2)
  obtain ⟨hhL, h1L, hwL⟩ := H.dir
  have hfar1 := fun R' (hR' : R ≤ R') j => (hfar _ hV1 R' hR' j).1
  have hfar2 := fun R' (hR' : R ≤ R') j => (hfar _ hV2 R' hR' j).1
  have hhi1 := fun j => (hfar _ hV1 R le_rfl j).2
  have hhi2 := fun j => (hfar _ hV2 R le_rfl j).2
  have hRd : R ≤ R + ((k : ℝ) / q + 1 / (2 * q) - ((k : ℝ) / q - 1 / (2 * q))) := by linarith
  rcases lt_or_gt_of_ne Hc.hhim with hneg | hpos
  · have hQ : 0 < (starRingEnd ℂ (-h) * (-1 : ℂ)).im := by rw [stTail_im_conj_mul_neg_one]; linarith
    rw [stCol_pair_neg A B h L _ (fun j => rfl) hneg (by linarith) hr₀ hA1 hA2 hBβ
      (fun j => hlt.trans_le (hn1 j)) (fun j => hlt.trans_le (hn2 j)) hhi1 hhi2]
    have Y1 := stCore_big_arc Hc (E := E₀) _ (-h) (-1) hQ hhL h1L (by linarith) (hfar1 _ hRd)
      (hRr.trans hRd) hE1
    have Y2 := stCore_small_arc Hc (Y₀ := stColY₀ A₀ Cmax h) (E := E₀) hY₀ hr₀ (stTailR₀_le μ h)
      _ (-h) (-1) hQ hhL h1L hn1 hY1 hE1
    have Y3 := stCore_big_arc Hc (E := E₀) _ (-h) (-1) hQ hhL h1L (by linarith) (hfar2 _ le_rfl)
      hRr hE2
    have Y4 := stCore_small_arc Hc (Y₀ := stColY₀ A₀ Cmax h) (E := E₀) hY₀ hr₀ (stTailR₀_le μ h)
      _ (-h) (-1) hQ hhL h1L hn2 hY2 hE2
    refine (stCol_norm_combo3p _ _ _ _ _ _ _).trans ?_
    calc _ ≤ _ := add_le_add (add_le_add (add_le_add X1' X2') X3') (add_le_add (add_le_add (add_le_add Y1 Y2) Y3) Y4)
      _ = _ := by unfold stColPart; ring
  · have hQ : 0 < (starRingEnd ℂ (-1 : ℂ) * (-h)).im := by rw [stTail_im_conj_neg_one_mul]; exact hpos
    rw [stCol_pair_pos A B h L _ (fun j => rfl) hpos (by linarith) hr₀ hA1 hA2 hBβ
      (fun j => hlt.trans_le (hn1 j)) (fun j => hlt.trans_le (hn2 j)) hhi1 hhi2]
    have Y1 := stCore_big_arc Hc (E := E₀) _ (-1) (-h) hQ h1L hhL (by linarith) (hfar1 _ hRd)
      (hRr.trans hRd) hE1
    have Y2 := stCore_small_arc Hc (Y₀ := stColY₀ A₀ Cmax h) (E := E₀) hY₀ hr₀ (stTailR₀_le μ h)
      _ (-1) (-h) hQ h1L hhL hn1 hY1 hE1
    have Y3 := stCore_big_arc Hc (E := E₀) _ (-1) (-h) hQ h1L hhL (by linarith) (hfar2 _ le_rfl)
      hRr hE2
    have Y4 := stCore_small_arc Hc (Y₀ := stColY₀ A₀ Cmax h) (E := E₀) hY₀ hr₀ (stTailR₀_le μ h)
      _ (-1) (-h) hQ h1L hhL hn2 hY2 hE2
    refine (stCol_norm_combo3n _ _ _ _ _ _ _).trans ?_
    calc _ ≤ _ := add_le_add (add_le_add (add_le_add X1' X2') X3') (add_le_add (add_le_add (add_le_add Y1 Y2) Y3) Y4)
      _ = _ := by unfold stColPart; ring

open Classical in
/-- The tail estimate of one tree with the column cut `{A < A₀, B < C A}`: the convolution minus its retained
residues is at most `stColConst` times the factorial budget times `e^{-A₀ Re L}`. -/
private theorem stCol_le (H : StColHyp A B h L f K₀ K' μ A₀ βT E₀ Cmax q C) :
    ‖exponentialConvolution (List.ofFn (fun j => (A j : ℂ) + h * (B j : ℂ))) L -
        ∑ v ∈ convolutionCostValues (fun j => (A j : ℂ) + h * (B j : ℂ)),
          (if (∃ j, (A j : ℂ) + h * (B j : ℂ) = v ∧ A j < A₀ ∧ B j < C (A j)) then
            exp (-v * L) * convolutionResiduePolynomial (fun j => (A j : ℂ) + h * (B j : ℂ)) v L else 0)‖ ≤
      stColConst f μ A₀ βT Cmax q C h L * smallTailBudget f r * Real.exp E₀ := by
  have Hc := H.core
  have hA₀ : ∀ j, A j ≠ A₀ := fun j h0 => by
    have := H.hμA j; rw [h0, sub_self, abs_zero] at this; linarith [Hc.hμ]
  rw [exponentialConvolution_separated, stCol_partition A B h _ (fun j => rfl) Hc.hhim H.hq C H.hlat hA₀ H.hBC H.hT]
  obtain ⟨R, hR1, hRr, hRfar⟩ := stTail_radius r (fun j => (A j : ℂ) + h * (B j : ℂ)) f
    (A₀ + 1 + Cmax) Hc.hf (by have := H.hA₀; have := H.hCmax0; linarith)
  have hVT : ‖-(A₀ : ℂ) - (βT : ℂ) * h‖ ≤ A₀ + 1 + Cmax := by
    refine (stCol_vertex_norm _ _ h).trans ?_
    rw [abs_of_nonneg H.hA₀]
    have := H.hβT
    have : |βT| * ‖h‖ ≤ |βT| := by nlinarith [abs_nonneg βT, norm_nonneg h, Hc.hh1]
    linarith
  have hT := stCol_T_bound H hR1 hRr (fun j => (hRfar _ hVT R le_rfl j).1) (fun j => (hRfar _ hVT R le_rfl j).2)
  have hcol := fun k (hk : k ∈ Finset.range ⌈(q : ℝ) * A₀⌉₊) =>
    stCol_col_bound H k (Finset.mem_range.mp hk) hR1 hRr hRfar
  have hpi := Real.pi_pos
  have hnorm : ∀ X : ℂ, ‖2 * Real.pi * I * X‖ = 2 * Real.pi * ‖X‖ := fun X => by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpi, Complex.norm_two]
  have hB := smallTailBudget_nonneg Hc.hf r
  have key : 2 * Real.pi * ‖(∑ v ∈ convolutionCostValues (fun j => (A j : ℂ) + h * (B j : ℂ)),
        if (∃ j, (A j : ℂ) + h * (B j : ℂ) = v ∧ 0 < B j - βT + K' * (A j - A₀) ∧ 0 < A j - A₀) then
          exp (-v * L) * convolutionResiduePolynomial (fun j => (A j : ℂ) + h * (B j : ℂ)) v L else 0) +
      ∑ k ∈ Finset.range ⌈(q : ℝ) * A₀⌉₊,
        ((∑ v ∈ convolutionCostValues (fun j => (A j : ℂ) + h * (B j : ℂ)),
          if (∃ j, (A j : ℂ) + h * (B j : ℂ) = v ∧ 0 < B j - C ((k : ℝ) / q) ∧
            0 < A j - ((k : ℝ) / q - 1 / (2 * q))) then
            exp (-v * L) * convolutionResiduePolynomial (fun j => (A j : ℂ) + h * (B j : ℂ)) v L else 0) -
        ∑ v ∈ convolutionCostValues (fun j => (A j : ℂ) + h * (B j : ℂ)),
          if (∃ j, (A j : ℂ) + h * (B j : ℂ) = v ∧ 0 < B j - C ((k : ℝ) / q) ∧
            0 < A j - ((k : ℝ) / q + 1 / (2 * q))) then
            exp (-v * L) * convolutionResiduePolynomial (fun j => (A j : ℂ) + h * (B j : ℂ)) v L else 0)‖ ≤
      (stColTPart f μ A₀ βT Cmax h L + ∑ k ∈ Finset.range ⌈(q : ℝ) * A₀⌉₊, stColPart f μ A₀ Cmax q C h L k) *
        smallTailBudget f r * Real.exp E₀ := by
    rw [← hnorm, mul_add, Finset.mul_sum (Finset.range ⌈(q : ℝ) * A₀⌉₊)]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl (norm_sum_le _ _)
      _ ≤ _ := add_le_add hT (Finset.sum_le_sum hcol)
      _ = _ := by rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  unfold stColConst
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [key]

end Final



/-! ### Library part TA: the column hypotheses of one tree from its cost structure -/

/-- The column cut of a bin: `C x = (M - σ x + 1/2)/q`. -/
private def stCut (S : MixedSpec) (M : ℕ) (x : ℝ) : ℝ :=
  ((M : ℝ) - (mixedSmallSlopeShift S x : ℝ) + 1 / 2) / (mixedRateDenominator S : ℝ)

private theorem stTree_lat_B (hcost : MixedSmallCostControl S) (T : OrderedMixedTree S) (j : Fin (T.eventCount + 1)) :
    ∃ z : ℤ, ((T.cost j).2 : ℝ) = (z : ℝ) / (mixedRateDenominator S : ℝ) := by
  obtain ⟨z, hz⟩ := (hcost.lattice T j).2
  exact ⟨z, by rw [hz]; push_cast; ring⟩

private theorem stTree_main_eq (T : OrderedMixedTree S) (j : Fin (T.eventCount + 1)) :
    mixedMainCost T.cost 0 j = ((T.cost j).1 : ℝ) := by
  unfold mixedMainCost; ring

private theorem stTree_lat_A (hcost : MixedSmallCostControl S) (T : OrderedMixedTree S) (j : Fin (T.eventCount + 1)) :
    ∃ n : ℕ, ((T.cost j).1 : ℝ) = (n : ℝ) / (mixedRateDenominator S : ℝ) := by
  obtain ⟨z, hz⟩ := (hcost.lattice T j).1
  have hq : (0 : ℝ) < mixedRateDenominator S := by exact_mod_cast hcost.denominator_positive
  have hA : ((T.cost j).1 : ℝ) = (z : ℝ) / (mixedRateDenominator S : ℝ) := by rw [hz]; push_cast; ring
  have h0 : 0 ≤ ((T.cost j).1 : ℝ) := by rw [← stTree_main_eq]; exact hcost.main_nonnegative T j
  have hz0 : (0 : ℝ) ≤ z := by
    rw [hA] at h0; exact (div_nonneg_iff.mp h0).elim (fun h => h.1) (fun h => by linarith [h.2])
  refine ⟨z.toNat, ?_⟩
  rw [hA]; congr 1
  have : (0 : ℤ) ≤ z := by exact_mod_cast hz0
  exact_mod_cast (Int.toNat_of_nonneg this).symm

/-- The cost-structural fields of `StColHyp` for one tree, with the cut `A₀`, the column cut `stCut S M`, an integer
slanted slope `K'` and the slanted vertex `βT`; the point fields are hypotheses. -/
private theorem stTree_hyp (hcost : MixedSmallCostControl S) (T : OrderedMixedTree S) {h L : ℂ}
    {μ A₀ βT E₀ Cmax : ℝ} {K' M : ℕ}
    (hμ : 0 < μ) (hμq : μ ≤ 1 / (2 * (mixedRateDenominator S : ℝ))) (hA₀ : 0 ≤ A₀)
    (hμA : ∀ z : ℤ, μ ≤ |(z : ℝ) / (mixedRateDenominator S : ℝ) - A₀|)
    (hμT : ∀ z : ℤ, μ ≤ |(z : ℝ) / (mixedRateDenominator S : ℝ) - ((K' : ℝ) * A₀ + βT)|)
    (hβ0 : mixedNegativeSlopeConstant S * A₀ ≤ -βT)
    (hhre : -(‖h‖ / 2) ≤ h.re) (hhim : h.im ≠ 0) (hh1 : ‖h‖ ≤ 1)
    (hhK : mixedNegativeSlopeConstant S * ‖h‖ ≤ 1 / 4) (hW : 0 < (h * L).re) (hL : 0 < L.re)
    (hβT : |βT| ≤ Cmax) (hET : -(A₀ * L.re) - βT * (h * L).re ≤ E₀)
    (hK'2 : 2 ≤ (K' : ℝ)) (hK'K₀ : 2 * mixedNegativeSlopeConstant S ≤ K') (hK'h : (K' : ℝ) * ‖h‖ ≤ 1)
    (hK'W : 2 * (K' : ℝ) * (h * L).re ≤ L.re) (hCmax0 : 0 ≤ Cmax)
    (hCmax : ∀ k < ⌈(mixedRateDenominator S : ℝ) * A₀⌉₊,
      |stCut S M ((k : ℝ) / (mixedRateDenominator S : ℕ))| * ‖h‖ ≤ Cmax)
    (hdepth : ∀ k < ⌈(mixedRateDenominator S : ℝ) * A₀⌉₊,
      -((((k : ℝ) / (mixedRateDenominator S : ℕ)) - 1 / (2 * (mixedRateDenominator S : ℕ))) * L.re) -
        stCut S M ((k : ℝ) / (mixedRateDenominator S : ℕ)) * (h * L).re ≤ E₀)
    (hloss₁ : 16 * Real.log (max 1 (9 / (8 * (|h.im| / ‖h‖ / 2)))) / S.fastLower ≤ (h * L).re / ‖h‖ / 2)
    (hloss₄ : 16 * Real.log (max 1 (9 / (8 * (|h.im| / 4)))) / S.fastLower ≤ L.re / 4 / 2)
    (hf : 0 < S.fastLower) :
    StColHyp (fun j => ((T.cost j).1 : ℝ)) (fun j => ((T.cost j).2 : ℝ)) h L S.fastLower
      (mixedNegativeSlopeConstant S) K' μ A₀ βT E₀ Cmax (mixedRateDenominator S) (stCut S M) := by
  have hq := hcost.denominator_positive
  have hqr : (0 : ℝ) < mixedRateDenominator S := by exact_mod_cast hq
  have hK₀ : 0 ≤ mixedNegativeSlopeConstant S := by
    unfold mixedNegativeSlopeConstant
    have h1 : 0 ≤ ∑ j, (if 0 < S.left.intercept j then max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ))
        else 0) := Finset.sum_nonneg fun j _ => by split_ifs <;> simp
    have h2 : 0 ≤ ∑ j, (if 0 < S.right.intercept j then max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ))
        else 0) := Finset.sum_nonneg fun j _ => by split_ifs <;> simp
    linarith
  have hneg : ∀ j, -(mixedNegativeSlopeConstant S * ((T.cost j).1 : ℝ)) ≤ ((T.cost j).2 : ℝ) :=
    hcost.negative_slope T
  have hAnn : ∀ j, 0 ≤ ((T.cost j).1 : ℝ) := fun j => by rw [← stTree_main_eq]; exact hcost.main_nonnegative T j
  have hcut : ∀ j (x : ℝ), 1 / (2 * (mixedRateDenominator S : ℝ)) ≤ |((T.cost j).2 : ℝ) - stCut S M x| := by
    intro j x
    obtain ⟨z, hz⟩ := stTree_lat_B hcost T j
    rw [hz]; unfold stCut
    exact (columnCut_spec _ hq z _ M).2
  refine
    { core := { hf := hf, hK₀ := hK₀, hμ := hμ, hA := hAnn, hneg := hneg, hpair := ?_, hhre := hhre, hhim := hhim,
                hh1 := hh1, hhK := hhK, hW := hW, hL := hL }
      hq := hq, hlat := stTree_lat_A hcost T, hμq := hμq, hA₀ := hA₀, hμA := ?_, hμC := ?_, hBC := ?_, hμT := ?_,
      hT := ?_, hβT := hβT, hET := hET, hK'2 := hK'2, hK'K₀ := hK'K₀, hK'h := hK'h, hK'W := hK'W,
      hCmax0 := hCmax0, hCmax := hCmax, hdepth := hdepth, hloss₁ := hloss₁, hloss₄ := hloss₄ }
  · intro i j; have := hcost.main_pair T i j; rwa [stTree_main_eq, stTree_main_eq] at this
  · intro j
    obtain ⟨n, hn⟩ := stTree_lat_A hcost T j
    have := hμA (n : ℤ); rw [Int.cast_natCast] at this; rw [hn]; exact this
  · intro j k _; exact le_trans hμq (hcut j _)
  · intro j heq
    have := hcut j ((T.cost j).1 : ℝ)
    rw [heq, sub_self, abs_zero] at this
    have : 0 < 1 / (2 * (mixedRateDenominator S : ℝ)) := by positivity
    linarith
  · intro j
    obtain ⟨n, hn⟩ := stTree_lat_A hcost T j
    obtain ⟨z, hz⟩ := stTree_lat_B hcost T j
    have := hμT (z + K' * n)
    have heq : ((T.cost j).2 : ℝ) - βT + (K' : ℝ) * (((T.cost j).1 : ℝ) - A₀) =
        (((z + K' * n : ℤ) : ℝ) / (mixedRateDenominator S : ℝ) - ((K' : ℝ) * A₀ + βT)) := by
      rw [hn, hz]; push_cast; field_simp; ring
    rw [heq]; exact this
  · intro j hj
    have h1 := hneg j
    have h2 : 0 < ((K' : ℝ) - mixedNegativeSlopeConstant S) * (((T.cost j).1 : ℝ) - A₀) := by
      apply mul_pos _ (by linarith); linarith
    nlinarith



/-! ### Library part TB: the tree sum of the tail estimates -/

/-- The retained residues of one tree below the cut `A₀` and the column cut `C`. -/
private def stRetained (T : OrderedMixedTree S) (A₀ : ℝ) (C : ℝ → ℝ) (h L : ℂ) : ℂ := by
  classical
  exact ∑ v ∈ convolutionCostValues (fun j => (((T.cost j).1 : ℝ) : ℂ) + h * (((T.cost j).2 : ℝ) : ℂ)),
    (if (∃ j, (((T.cost j).1 : ℝ) : ℂ) + h * (((T.cost j).2 : ℝ) : ℂ) = v ∧ ((T.cost j).1 : ℝ) < A₀ ∧
        ((T.cost j).2 : ℝ) < C ((T.cost j).1 : ℝ)) then
      exp (-v * L) * convolutionResiduePolynomial
        (fun j => (((T.cost j).1 : ℝ) : ℂ) + h * (((T.cost j).2 : ℝ) : ℂ)) v L else 0)

private theorem stTree_conv_eq (T : OrderedMixedTree S) (L W : ℂ) :
    exponentialConvolution (List.ofFn (fun j => ((T.cost j).1 : ℂ) + (W / L) * ((T.cost j).2 : ℂ))) L =
      exponentialConvolution (List.ofFn (fun j => (((T.cost j).1 : ℝ) : ℂ) + (W / L) * (((T.cost j).2 : ℝ) : ℂ))) L := by
  simp only [Complex.ofReal_ratCast]

open Classical in
/-- The tree series minus the retained residues of every tree, under the column hypotheses of every tree with common
parameters: summable, and bounded by the common tail constant times the majorant sum times `e^{E₀}`. -/
private theorem stTrees_le (G : MixedTreeCoefficients S) {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius))
    {L W : ℂ} {K₀ K' μ A₀ βT E₀ Cmax : ℝ} {q : ℕ} {C : ℝ → ℝ}
    (hS : Summable (fun T : OrderedMixedTree S => T.term L W x))
    (hf : 0 < S.fastLower)
    (H : ∀ T : OrderedMixedTree S, StColHyp (fun j => ((T.cost j).1 : ℝ)) (fun j => ((T.cost j).2 : ℝ)) (W / L) L
      S.fastLower K₀ K' μ A₀ βT E₀ Cmax q C) :
    Summable (fun T : OrderedMixedTree S => T.weight x * stRetained T A₀ C (W / L) L) ∧
      ‖∑' T : OrderedMixedTree S, T.term L W x -
          ∑' T : OrderedMixedTree S, T.weight x * stRetained T A₀ C (W / L) L‖ ≤
        stColConst S.fastLower μ A₀ βT Cmax q C (W / L) L *
          (∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) * Real.exp E₀ := by
  rcases isEmpty_or_nonempty (OrderedMixedTree S) with hE | hNe
  · refine ⟨summable_empty, ?_⟩
    simp [tsum_empty]
  have hK : 0 ≤ stColConst S.fastLower μ A₀ βT Cmax q C (W / L) L := by
    have h1 := stCol_le (H (Classical.arbitrary _))
    have hb : 0 < smallTailBudget S.fastLower (Classical.arbitrary (OrderedMixedTree S)).eventCount := by
      unfold smallTailBudget; positivity
    by_contra hneg
    push Not at hneg
    have : stColConst S.fastLower μ A₀ βT Cmax q C (W / L) L *
        smallTailBudget S.fastLower (Classical.arbitrary (OrderedMixedTree S)).eventCount * Real.exp E₀ < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hb) (Real.exp_pos _)
    exact absurd (lt_of_le_of_lt h1 this) (not_lt.mpr (norm_nonneg _))
  refine summable_and_norm_tsum_sub_le_of_tail (fun T => T.weight x)
    (fun T => exponentialConvolution (List.ofFn (fun j => ((T.cost j).1 : ℂ) + (W / L) * ((T.cost j).2 : ℂ))) L)
    (fun T => stRetained T A₀ C (W / L) L) (fun T => T.eventCount) G.majorant hf hK
    (fun T => G.majorizes T x hx) G.summable hS ?_
  intro T
  rw [stTree_conv_eq]
  have := stCol_le (H T)
  unfold stRetained
  convert this using 3



/-! ### Library part TC: the choice of the cuts for a depth -/

/-- The cuts of a depth `N > 0` with slack `δ > 0`: the main-charge cut `A₀` (same lattice points below as `N`,
within `δ/2` below `N`), the integer slanted slope `K'`, the slanted vertex `βT = -(K₀ A₀ + θ)` with `θ ≤ δ`, and a
common lattice offset `μ`. -/
private theorem stCuts_exist (hcost : MixedSmallCostControl S) {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ) :
    ∃ (μ A₀ θ : ℝ) (K' : ℕ),
      0 < μ ∧ μ ≤ 1 / (2 * (mixedRateDenominator S : ℝ)) ∧ 0 < A₀ ∧ N - δ / 2 ≤ A₀ ∧ A₀ ≤ N + 1 / (mixedRateDenominator S : ℝ) ∧
      ⌈(mixedRateDenominator S : ℝ) * A₀⌉₊ = ⌈(mixedRateDenominator S : ℝ) * N⌉₊ ∧
      (∀ z : ℤ, ((z : ℝ) / (mixedRateDenominator S : ℝ) < A₀ ↔ (z : ℝ) / (mixedRateDenominator S : ℝ) < N)) ∧
      (∀ z : ℤ, μ ≤ |(z : ℝ) / (mixedRateDenominator S : ℝ) - A₀|) ∧
      0 < θ ∧ θ ≤ δ ∧
      (∀ z : ℤ, μ ≤ |(z : ℝ) / (mixedRateDenominator S : ℝ) -
        ((K' : ℝ) * A₀ + -(mixedNegativeSlopeConstant S * A₀ + θ))|) ∧
      (2 : ℝ) ≤ K' ∧ 2 * mixedNegativeSlopeConstant S ≤ K' ∧ K' = 2 * ⌈mixedNegativeSlopeConstant S⌉₊ + 2 := by
  set q := mixedRateDenominator S with hqdef
  have hq : 0 < q := hcost.denominator_positive
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set t : ℝ := min (1 / 2) (q * δ / 2) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht2 : t ≤ 1 / 2 := min_le_left _ _
  have htq : t / q ≤ δ / 2 := by
    rw [div_le_iff₀ hqr]; have := min_le_right (1 / 2 : ℝ) (q * δ / 2); linarith
  obtain ⟨hA0, hAN, hceil, hlat⟩ := chargeCut_spec q hq hN ht0 ht2 rfl
  set A₀ := ((⌈(q : ℝ) * N⌉₊ : ℝ) - t) / q with hA₀
  set K' : ℕ := 2 * ⌈mixedNegativeSlopeConstant S⌉₊ + 2 with hK'
  set θ₀ : ℝ := min δ (1 / (2 * q)) with hθ₀
  have hθ₀0 : 0 < θ₀ := lt_min hδ (by positivity)
  have hθ₀q : θ₀ < 1 / (q : ℝ) := by
    have : θ₀ ≤ 1 / (2 * q) := min_le_right _ _
    have : 1 / (2 * (q : ℝ)) < 1 / q := by
      apply one_div_lt_one_div_of_lt hqr; linarith
    linarith
  obtain ⟨θ, μT, hθ1, hθ2, hμT0, hμT⟩ := exists_shift_off_lattice q hq
    (-(((K' : ℝ) - mixedNegativeSlopeConstant S) * A₀)) θ₀ hθ₀0 hθ₀q
  refine ⟨min (1 / (2 * q)) (min (t / q) μT), A₀, θ, K', ?_, min_le_left _ _, hA0, by linarith, ?_, hceil,
    fun z => (hlat z).1, ?_, by linarith, le_trans hθ2 (min_le_left _ _), ?_, ?_, ?_, hK'⟩
  · exact lt_min (by positivity) (lt_min (by positivity) hμT0)
  · have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (q : ℝ) * N)
    rw [hA₀, div_le_iff₀ hqr]
    have : (N + 1 / (q : ℝ)) * q = q * N + 1 := by field_simp
    rw [this]; linarith
  · intro z; exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hlat z).2
  · intro z
    have h := hμT (-z)
    have heq : |((-z : ℤ) : ℝ) / q - (-(((K' : ℝ) - mixedNegativeSlopeConstant S) * A₀) + θ)| =
        |(z : ℝ) / q - ((K' : ℝ) * A₀ + -(mixedNegativeSlopeConstant S * A₀ + θ))| := by
      rw [← abs_neg]; congr 1; push_cast; ring
    rw [heq] at h
    exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) h
  · simp only [hK', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have := Nat.cast_nonneg (α := ℝ) ⌈mixedNegativeSlopeConstant S⌉₊; linarith
  · simp only [hK', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have := Nat.le_ceil (mixedNegativeSlopeConstant S); linarith




/-! ### Library part TD: the presentation sum at a point is the free output plus the retained residues -/

/-- The free terms of the charges below `N` sum to the free output. -/
private theorem stFree_sum (hq : 0 < mixedRateDenominator S) {F : Finset ℝ} (hF0 : (0 : ℝ) ∈ F) (W : ℂ)
    (pt : MixedCoefficientPoint S) :
    ∑ ν ∈ F, smallFreeTerm S ν (exp (-((smallOmega S : ℝ) : ℂ) * W)) pt = mixedFreeOutput S W pt := by
  rw [Finset.sum_eq_single (0 : ℝ)]
  · unfold smallFreeTerm mixedFreeOutput
    simp only [if_true]
    split_ifs with hd
    · congr 1
      rw [← Complex.exp_nat_mul]
      congr 1
      have hqc : ((mixedRateDenominator S : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      unfold smallOmega
      push_cast
      field_simp
    · exact one_mul _
  · intro ν _ hν
    unfold smallFreeTerm
    simp [hν]
  · intro h; exact absurd hF0 h

/-- The main charges of a tree are lattice points `z / q`. -/
private theorem stMain_lattice (hcost : MixedSmallCostControl S) (T : OrderedMixedTree S) {ν : ℝ}
    (hν : ν ∈ mixedMainCharges T.cost 0) : ∃ z : ℤ, ν = (z : ℝ) / (mixedRateDenominator S : ℝ) := by
  classical
  unfold mixedMainCharges at hν
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hν
  obtain ⟨z, hz⟩ := (hcost.lattice T j).1
  refine ⟨z, ?_⟩
  unfold mixedMainCost
  rw [hz]; push_cast; ring

/-- The main charges of a tree are nonnegative. -/
private theorem stMain_nonneg (hcost : MixedSmallCostControl S) (T : OrderedMixedTree S) {ν : ℝ}
    (hν : ν ∈ mixedMainCharges T.cost 0) : 0 ≤ ν := by
  classical
  unfold mixedMainCharges at hν
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hν
  exact hcost.main_nonnegative T j

open Classical in
/-- The core identity at a point: the closed-form presentation values of the charges below `N` sum to the free output
plus the retained residues of every tree below the cut `A₀` (which has the same lattice points below it as `N`) and
the column cut of `M`. The series of every charge and power must be summable (the room gives it,
`smallRetainedSum_summable`). -/
private theorem stCore_identity (R : MixedSmallResidueCalculus) (hC : MixedSmallRegularComponents S)
    (hcost : MixedSmallCostControl S) {F : Finset ℝ} {N A₀ : ℝ} (M : ℕ)
    (hF : ∀ ν, ν ∈ F ↔ ν ∈ smallChargeSet S ∧ ν < N) (hN : 0 < N)
    (hA₀ : ∀ z : ℤ, ((z : ℝ) / (mixedRateDenominator S : ℝ) < A₀ ↔ (z : ℝ) / (mixedRateDenominator S : ℝ) < N))
    {L W : ℂ} (hL : L ≠ 0) (hW : W ≠ 0) (hh : (W / L).im ≠ 0) (pt : MixedCoefficientPoint S)
    (hs : ∀ ν ∈ F, ∀ l ∈ Finset.range (mixedSmallClusterBound S ν),
      Summable (fun i : MixedSmallActualIndex S => if i.1 ≤ M then
        mixedSmallActualTerm S ν l i (W / L, (exp (-((smallOmega S : ℝ) : ℂ) * W), pt)) else 0)) :
    Summable (fun T : OrderedMixedTree S => T.weight pt * stRetained T A₀ (stCut S M) (W / L) L) ∧
      ∑ ν ∈ F, (smallFreeTerm S ν (exp (-((smallOmega S : ℝ) : ℂ) * W)) pt +
          exp (-(ν : ℂ) * L + ((mixedSmallSlopeShift S ν : ℂ) * ((smallOmega S : ℝ) : ℂ)) * W) *
            ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
              L ^ l * (L / W) ^ mixedSmallInverseShift S ν *
                smallRetainedSum S ν l M (W / L, (exp (-((smallOmega S : ℝ) : ℂ) * W), pt))) =
        mixedFreeOutput S W pt + ∑' T : OrderedMixedTree S, T.weight pt * stRetained T A₀ (stCut S M) (W / L) L := by
  set h : ℂ := W / L with hdef
  set Dv : ℂ := exp (-((smallOmega S : ℝ) : ℂ) * W) with hDv
  have hq := hcost.denominator_positive
  have hh0 : h ≠ 0 := div_ne_zero hW hL
  have hF0 : (0 : ℝ) ∈ F := (hF 0).2 ⟨Set.mem_insert _ _, hN⟩
  -- the summand of a charge, a power, a slope index and a tree
  let c : ℝ → ℕ → ℂ := fun ν l =>
    exp (-(ν : ℂ) * L + ((mixedSmallSlopeShift S ν : ℂ) * ((smallOmega S : ℝ) : ℂ)) * W) *
      (L ^ l * (L / W) ^ mixedSmallInverseShift S ν)
  let f : ℝ → ℕ → ℕ → OrderedMixedTree S → ℂ := fun ν l m T =>
    c ν l * mixedSmallActualTerm S ν l (m, T) (h, (Dv, pt))
  have hfs : ∀ ν ∈ F, ∀ l ∈ Finset.range (mixedSmallClusterBound S ν),
      Summable (fun i : ℕ × OrderedMixedTree S => if i.1 ≤ M then f ν l i.1 i.2 else 0) := by
    intro ν hν l hl
    have := (hs ν hν l hl).mul_left (c ν l)
    refine this.congr (fun i => ?_)
    simp only [f]
    split_ifs <;> simp
  obtain ⟨hsum, heq⟩ := summable_and_sum_tsum_cut_eq F (mixedSmallClusterBound S) M f hfs
  -- the regrouped summand of a tree
  have htree : ∀ T : OrderedMixedTree S,
      ∑ ν ∈ F, ∑ m ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (mixedSmallClusterBound S ν), f ν l m T =
        T.weight pt * stRetained T A₀ (stCut S M) h L := by
    intro T
    -- each summand
    have hterm : ∀ ν m l, f ν l m T =
        if ν ∈ mixedMainCharges T.cost 0 then T.weight pt * (L ^ l *
          (exp (-((ν : ℂ) + ((mixedSmallSlopeIndex S ν m : ℚ) : ℂ) * h) * L) *
            mixedSmallRetainedCoefficient T.cost 0 ν (mixedSmallSlopeIndex S ν m) l h)) else 0 := by
      intro ν m l
      simp only [f, c]
      unfold mixedSmallActualTerm
      by_cases hνT : ν ∈ mixedMainCharges T.cost 0
      · rw [if_pos hνT, if_pos hνT]
        have hν0 := stMain_nonneg hcost T hνT
        have hret := hC.retained ν hν0 T (mixedSmallSlopeIndex S ν m) l h hh0
        have hslot := slot_retained_eq_residue ν T m l L W hL hW hret
        rw [← hslot]
        simp only [hdef, hDv]
        ring
      · rw [if_neg hνT, if_neg hνT]; simp
    simp_rw [hterm]
    -- restrict the charges to those of the tree
    have hfilter : F.filter (fun ν => ν ∈ mixedMainCharges T.cost 0) =
        (mixedMainCharges T.cost 0).filter (fun ν => ν < A₀) := by
      ext ν
      simp only [Finset.mem_filter, hF]
      constructor
      · rintro ⟨⟨-, hνN⟩, hνT⟩
        obtain ⟨z, rfl⟩ := stMain_lattice hcost T hνT
        exact ⟨hνT, (hA₀ z).2 hνN⟩
      · rintro ⟨hνT, hνA⟩
        obtain ⟨z, hz⟩ := stMain_lattice hcost T hνT
        refine ⟨⟨Set.mem_insert_of_mem _ ⟨T, hνT⟩, ?_⟩, hνT⟩
        rw [hz] at hνA ⊢; exact (hA₀ z).1 hνA
    have hsplit : ∀ ν, (∑ m ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        if ν ∈ mixedMainCharges T.cost 0 then T.weight pt * (L ^ l *
          (exp (-((ν : ℂ) + ((mixedSmallSlopeIndex S ν m : ℚ) : ℂ) * h) * L) *
            mixedSmallRetainedCoefficient T.cost 0 ν (mixedSmallSlopeIndex S ν m) l h)) else 0) =
        if ν ∈ mixedMainCharges T.cost 0 then T.weight pt * ∑ m ∈ Finset.range (M + 1),
          exp (-((ν : ℂ) + ((mixedSmallSlopeIndex S ν m : ℚ) : ℂ) * h) * L) *
            ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
              L ^ l * mixedSmallRetainedCoefficient T.cost 0 ν (mixedSmallSlopeIndex S ν m) l h else 0 := by
      intro ν
      split_ifs with hνT
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring
      · simp
    simp_rw [hsplit]
    rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
    congr 1
    have hreg := tree_retained_regroup R hC.orders hcost T h L (by rw [hdef]; exact hh) A₀ M
    rw [← hreg]
    unfold stRetained stCut
    rfl
  have hsum' : Summable (fun T : OrderedMixedTree S => T.weight pt * stRetained T A₀ (stCut S M) h L) :=
    hsum.congr htree
  refine ⟨hsum', ?_⟩
  rw [Finset.sum_add_distrib, stFree_sum hq hF0 W pt]
  congr 1
  rw [← tsum_congr htree, ← heq]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  unfold smallRetainedSum
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr (fun i => ?_)
  simp only [f, c]
  split_ifs <;> ring


open Classical in
/-- The core bound at a point: the tree output minus the closed-form presentation values of the charges below `N` is
at most the common tail constant times the majorant sum times `e^{E₀}`, under the column hypotheses of every tree. -/
private theorem stCore_le (G : MixedTreeCoefficients S) (R : MixedSmallResidueCalculus)
    (hC : MixedSmallRegularComponents S) (hcost : MixedSmallCostControl S) {F : Finset ℝ} {N A₀ : ℝ} (M : ℕ)
    (hF : ∀ ν, ν ∈ F ↔ ν ∈ smallChargeSet S ∧ ν < N) (hN : 0 < N)
    (hA₀ : ∀ z : ℤ, ((z : ℝ) / (mixedRateDenominator S : ℝ) < A₀ ↔ (z : ℝ) / (mixedRateDenominator S : ℝ) < N))
    {L W : ℂ} (hL : L ≠ 0) (hW : W ≠ 0) (hh : (W / L).im ≠ 0) {pt : MixedCoefficientPoint S}
    (hpt : pt ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius))
    (hs : ∀ ν ∈ F, ∀ l ∈ Finset.range (mixedSmallClusterBound S ν),
      Summable (fun i : MixedSmallActualIndex S => if i.1 ≤ M then
        mixedSmallActualTerm S ν l i (W / L, (exp (-((smallOmega S : ℝ) : ℂ) * W), pt)) else 0))
    (hS : Summable (fun T : OrderedMixedTree S => T.term L W pt)) (hf : 0 < S.fastLower)
    {K₀ K' μ βT E₀ Cmax : ℝ}
    (H : ∀ T : OrderedMixedTree S, StColHyp (fun j => ((T.cost j).1 : ℝ)) (fun j => ((T.cost j).2 : ℝ)) (W / L) L
      S.fastLower K₀ K' μ A₀ βT E₀ Cmax (mixedRateDenominator S) (stCut S M)) :
    ‖mixedSmallTreeOutput G (L, W) pt -
        ∑ ν ∈ F, (smallFreeTerm S ν (exp (-((smallOmega S : ℝ) : ℂ) * W)) pt +
          exp (-(ν : ℂ) * L + ((mixedSmallSlopeShift S ν : ℂ) * ((smallOmega S : ℝ) : ℂ)) * W) *
            ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
              L ^ l * (L / W) ^ mixedSmallInverseShift S ν *
                smallRetainedSum S ν l M (W / L, (exp (-((smallOmega S : ℝ) : ℂ) * W), pt)))‖ ≤
      stColConst S.fastLower μ A₀ βT Cmax (mixedRateDenominator S) (stCut S M) (W / L) L *
        (∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) * Real.exp E₀ := by
  obtain ⟨-, heq⟩ := stCore_identity R hC hcost M hF hN hA₀ hL hW hh pt hs
  rw [heq]
  have h2 := (stTrees_le G hpt hS hf H).2
  unfold mixedSmallTreeOutput
  simp only at h2 ⊢
  have e : mixedFreeOutput S W pt + ∑' T : OrderedMixedTree S, T.term L W pt -
      (mixedFreeOutput S W pt + ∑' T : OrderedMixedTree S, T.weight pt * stRetained T A₀ (stCut S M) (W / L) L) =
      ∑' T : OrderedMixedTree S, T.term L W pt -
        ∑' T : OrderedMixedTree S, T.weight pt * stRetained T A₀ (stCut S M) (W / L) L := by ring
  rw [e]; exact h2








/-! ### Library part TE: the transition at a clock pair near a fringe pair -/

private theorem stK₀_one_le (S : MixedSpec) : 1 ≤ mixedNegativeSlopeConstant S := by
  unfold mixedNegativeSlopeConstant
  have h1 : 0 ≤ ∑ j, (if 0 < S.left.intercept j then max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ))
      else 0) := Finset.sum_nonneg fun j _ => by split_ifs <;> simp
  have h2 : 0 ≤ ∑ j, (if 0 < S.right.intercept j then max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ))
      else 0) := Finset.sum_nonneg fun j _ => by split_ifs <;> simp
  linarith

/-- The column cut of a bin on the columns below `A₀`: bounded below by `M/q - K₀ A₀ - 3/(2q)` and in modulus by
`M/q + K₀ A₀ + 2/q`. -/
private theorem stCut_bounds (hq : 0 < mixedRateDenominator S) (M : ℕ) {A₀ x : ℝ} (hx0 : 0 ≤ x) (hxA : x ≤ A₀) :
    (M : ℝ) / (mixedRateDenominator S : ℝ) - mixedNegativeSlopeConstant S * A₀ -
        3 / (2 * (mixedRateDenominator S : ℝ)) ≤ stCut S M x ∧
      |stCut S M x| ≤ (M : ℝ) / (mixedRateDenominator S : ℝ) + mixedNegativeSlopeConstant S * A₀ +
        2 / (mixedRateDenominator S : ℝ) := by
  have hqr : (0 : ℝ) < mixedRateDenominator S := by exact_mod_cast hq
  have hK₀ := stK₀_one_le S
  have hσ0 : (0 : ℝ) ≤ (mixedSmallSlopeShift S x : ℝ) := Nat.cast_nonneg _
  have hσ1 : (mixedSmallSlopeShift S x : ℝ) ≤ (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * A₀ + 1 := by
    unfold mixedSmallSlopeShift
    have h0 : 0 ≤ (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * x := by positivity
    have := Nat.ceil_lt_add_one h0
    have h2 : (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * x ≤
        (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * A₀ :=
      mul_le_mul_of_nonneg_left hxA (by positivity)
    linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  unfold stCut
  constructor
  · rw [le_div_iff₀ hqr]
    have e : ((M : ℝ) / (mixedRateDenominator S : ℝ) - mixedNegativeSlopeConstant S * A₀ -
        3 / (2 * (mixedRateDenominator S : ℝ))) * (mixedRateDenominator S : ℝ) =
        (M : ℝ) - (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * A₀ - 3 / 2 := by
      field_simp
    rw [e]; linarith
  · rw [abs_le]
    constructor
    · rw [le_div_iff₀ hqr]
      have e : -((M : ℝ) / (mixedRateDenominator S : ℝ) + mixedNegativeSlopeConstant S * A₀ +
          2 / (mixedRateDenominator S : ℝ)) * (mixedRateDenominator S : ℝ) =
          -((M : ℝ) + (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * A₀ + 2) := by
        field_simp
      rw [e]; nlinarith
    · rw [div_le_iff₀ hqr]
      have e : ((M : ℝ) / (mixedRateDenominator S : ℝ) + mixedNegativeSlopeConstant S * A₀ +
          2 / (mixedRateDenominator S : ℝ)) * (mixedRateDenominator S : ℝ) =
          (M : ℝ) + (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * A₀ + 2 := by
        field_simp
      rw [e]
      have : 0 ≤ (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * A₀ := by
        have : 0 ≤ A₀ := hx0.trans hxA
        positivity
      linarith

/-- The closed-form presentation value of a charge at the clocks `(L, W)` and the coefficient point `pt`. -/
private def stPres (S : MixedSpec) (ν : ℝ) (M : ℕ) (L W : ℂ) (pt : MixedCoefficientPoint S) : ℂ :=
  smallFreeTerm S ν (exp (-((smallOmega S : ℝ) : ℂ) * W)) pt +
    exp (-(ν : ℂ) * L + ((mixedSmallSlopeShift S ν : ℂ) * ((smallOmega S : ℝ) : ℂ)) * W) *
      ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        L ^ l * (L / W) ^ mixedSmallInverseShift S ν *
          smallRetainedSum S ν l M (W / L, (exp (-((smallOmega S : ℝ) : ℂ) * W), pt))

set_option maxHeartbeats 4000000 in
open Classical in
/-- The transition at a clock pair `(L, W)` within `1` of a fringe pair `(L₀, W₀)`: for a depth `N > 0` and a slack
`δ > 0` there are cuts `A₀, θ, K'` and thresholds `Kr, Kg, Kl, TL` and a constant `K` such that, for every bin
`p ≥ 0` with cutoff `M = fastCutoff cut p`, if `(L₀, W₀)` has large clocks, the half-plane product, the ratio
`‖L₀/W₀‖ ∈ [max(Kr, cb 2^p), Cb 2^p]`, the cosine gap with `Kg` and the logarithmic size bound with `Kl`, and `(L, W)`
satisfies the two side inequalities of the cuts, then the tree output at `(L, W, pt)` is within `K e^{-(N - 2δ) Re L}`
of the closed-form presentation values of the charges below `N`. -/
private theorem stClock_le (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) {F : Finset ℝ} {N δ : ℝ}
    (hF : ∀ ν, ν ∈ F ↔ ν ∈ smallChargeSet S ∧ ν < N) (hN : 0 < N) (hδ : 0 < δ)
    {cut cb Cb : ℝ} (hcut : 0 < cut) (hcb : 0 < cb) (hCb : 0 < Cb) :
    ∃ (A₀ θ : ℝ) (K' : ℕ) (Kr Kg Kl TL K : ℝ),
      N - δ / 2 ≤ A₀ ∧ A₀ ≤ N + 1 / (mixedRateDenominator S : ℝ) ∧ 0 < θ ∧ θ ≤ δ ∧
      K' = 2 * ⌈mixedNegativeSlopeConstant S⌉₊ + 2 ∧ 1 ≤ Kr ∧ 1 ≤ Kg ∧ 1 ≤ Kl ∧ 1 ≤ TL ∧
      ∀ (p : ℕ) (L₀ W₀ L W : ℂ) (pt : MixedCoefficientPoint S),
        ‖L - L₀‖ ≤ 1 → ‖W - W₀‖ ≤ 1 → 16 ≤ ‖L₀‖ → 16 ≤ ‖W₀‖ → TL ≤ L₀.re → 4 ≤ W₀.re →
        -(‖W₀‖ * ‖L₀‖ / 4) ≤ (W₀ * (starRingEnd ℂ) L₀).re →
        16 * (4 * Kg) * ‖W₀‖ * L₀.re ≤ ‖L₀‖ * W₀.re →
        Kl * (Real.log (2 + ‖L₀ / W₀‖) + Real.log (2 + ‖W₀‖)) ≤ L₀.re →
        Kr ≤ ‖L₀ / W₀‖ → cb * 2 ^ p ≤ ‖L₀ / W₀‖ → ‖L₀ / W₀‖ ≤ Cb * 2 ^ p →
        (mixedNegativeSlopeConstant S * A₀ + θ) * W.re ≤ (A₀ - N + δ) * L.re →
        2 * (K' : ℝ) * W.re ≤ L.re →
        pt ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius) →
        (∀ ν ∈ F, ∀ l ∈ Finset.range (mixedSmallClusterBound S ν),
          Summable (fun i : MixedSmallActualIndex S => if i.1 ≤ fastCutoff cut p then
            mixedSmallActualTerm S ν l i (W / L, (exp (-((smallOmega S : ℝ) : ℂ) * W), pt)) else 0)) →
        Summable (fun T : OrderedMixedTree S => T.term L W pt) →
        ‖mixedSmallTreeOutput G (L, W) pt - ∑ ν ∈ F, stPres S ν (fastCutoff cut p) L W pt‖ ≤
          K * Real.exp (-((N - 2 * δ) * L.re)) := by
  have hcost := I.costs
  have hq := hcost.denominator_positive
  set q : ℕ := mixedRateDenominator S with hqdef
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set K₀ : ℝ := mixedNegativeSlopeConstant S with hK₀def
  have hK₀ : 1 ≤ K₀ := stK₀_one_le S
  set f : ℝ := S.fastLower with hfdef
  have hf : 0 < f := S.fastLower_positive
  obtain ⟨μ, A₀, θ, K', hμ, hμq, hA₀pos, hA₀lo, hA₀hi, -, hA₀N, hμA, hθ0, hθδ, hμT, hK'2, hK'K₀, hK'eq⟩ :=
    stCuts_exist hcost hN hδ
  -- the constants
  set Cmax : ℝ := max (K₀ * (N + 1) + δ + 1) (2 * cut / ((q : ℝ) * cb) + 2 * (K₀ * (N + 1) + 3) / cb) with hCmaxdef
  set b : ℝ := stColExpB f A₀ Cmax with hbdef
  have hb : 0 ≤ b := by
    rw [hbdef]; unfold stColExpB stColSmax
    have : 0 ≤ Cmax := le_trans (by positivity) (le_max_left _ _)
    positivity
  set Kr : ℝ := 2 * (K' : ℝ) + 8 * K₀ + 8 with hKrdef
  set Kg : ℝ := max (96 / f) (2 * (q : ℝ) * Cb * (N + 4) / cut) + 1 with hKgdef
  set Kl : ℝ := max (512 / f) (b / δ) + 1 with hKldef
  set TL : ℝ := 768 / f + 5 with hTLdef
  set Sm : ℝ := ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ) with hSm
  set K : ℝ := stColK f μ A₀ Cmax q * Real.exp (3 * b + 1 + δ) * Sm with hKdef
  have hCmax0 : 0 ≤ Cmax := le_trans (by positivity) (le_max_left _ _)
  have hq1' : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one hqr]; exact hq1
  have hA₀le : A₀ ≤ N + 1 := by linarith
  have hK'0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg _
  have hSm : 0 ≤ Sm := tsum_nonneg fun T => div_nonneg (G.majorant_nonnegative T) (Nat.cast_nonneg _)
  have hKst : 0 ≤ stColK f μ A₀ Cmax q := by
    unfold stColK
    have := Real.pi_pos
    have : 0 ≤ (q : ℝ) * A₀ := by positivity
    positivity
  have hKg1 : 96 / f + 1 ≤ Kg := by
    rw [hKgdef]; have := le_max_left (96 / f) (2 * (q : ℝ) * Cb * (N + 4) / cut); linarith
  have hKg2 : 2 * (q : ℝ) * Cb * (N + 4) / cut ≤ Kg := by
    rw [hKgdef]; have := le_max_right (96 / f) (2 * (q : ℝ) * Cb * (N + 4) / cut); linarith
  have hKl1 : 512 / f ≤ Kl := by
    rw [hKldef]; have := le_max_left (512 / f) (b / δ); linarith
  have hKl2 : b / δ ≤ Kl := by
    rw [hKldef]; have := le_max_right (512 / f) (b / δ); linarith
  have hf96 : 0 ≤ 96 / f := by positivity
  have hf512 : 0 ≤ 512 / f := by positivity
  have hKg : 1 ≤ Kg := by linarith
  have hKl : 1 ≤ Kl := by
    rw [hKldef]; have := le_max_left (512 / f) (b / δ); linarith
  have hKr1 : 1 ≤ Kr := by rw [hKrdef]; linarith
  have hTL1 : 1 ≤ TL := by
    rw [hTLdef]; have : 0 ≤ 768 / f := by positivity
    linarith
  refine ⟨A₀, θ, K', Kr, Kg, Kl, TL, K, hA₀lo, hA₀hi, hθ0, hθδ, hK'eq, hKr1, hKg, hKl, hTL1, ?_⟩
  intro p L₀ W₀ L W pt hL hW hL₀ hW₀ hTL hW4 h1 hgap hlog hKr hcbp hCbp hET hK'W hpt hs hS
  have h768 : 0 ≤ 768 / f := by positivity
  have hL4 : 4 ≤ L₀.re := by rw [hTLdef] at hTL; linarith
  obtain ⟨hhalf, hratio, hL3, hW3, hcos, him, hlog4⟩ :=
    small_clock_facts_of_near hKg hKl hL hW hL₀ hW₀ hL4 hW4 h1 hgap hlog
  have hLre : TL - 1 ≤ L.re := by
    have := (Complex.abs_re_le_norm (L - L₀)); rw [Complex.sub_re] at this
    have := (abs_le.mp this).1; linarith
  have hLre' : 768 / f + 4 ≤ L.re := by rw [hTLdef] at hLre; linarith
  have hLne : L ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hL3; linarith
  have hWne : W ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hW3; linarith
  set h : ℂ := W / L with hhdef
  have hWh : h * L = W := div_mul_cancel₀ W hLne
  have hLn : 0 < ‖L‖ := norm_pos_iff.mpr hLne
  have hWn : 0 < ‖W‖ := norm_pos_iff.mpr hWne
  have hhn : ‖h‖ = ‖W‖ / ‖L‖ := norm_div W L
  have hh0 : 0 ≤ ‖h‖ := norm_nonneg h
  have hr₀ : ‖L₀ / W₀‖ = ‖L₀‖ / ‖W₀‖ := norm_div L₀ W₀
  have hL₀p : 0 < ‖L₀‖ := by linarith
  have hW₀p : 0 < ‖W₀‖ := by linarith
  -- the ratio against the ratio of the fringe pair
  have hnh : ‖h‖ * ‖L₀ / W₀‖ ≤ 2 := by
    rw [hr₀]
    calc ‖h‖ * (‖L₀‖ / ‖W₀‖) ≤ 2 * ‖W₀‖ / ‖L₀‖ * (‖L₀‖ / ‖W₀‖) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = 2 := by field_simp
  have hnh2 : 1 / 2 ≤ ‖h‖ * ‖L₀ / W₀‖ := by
    rw [hr₀, hhn]
    have hWl : ‖W₀‖ - 1 ≤ ‖W‖ := by
      have := norm_sub_norm_le W₀ W; rw [← norm_neg (W₀ - W), neg_sub] at this; linarith
    have hLu : ‖L‖ ≤ ‖L₀‖ + 1 := by
      have := norm_le_insert' L L₀; linarith
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    have a1 : (‖W₀‖ - 1) * ‖L₀‖ ≤ ‖W‖ * ‖L₀‖ := mul_le_mul_of_nonneg_right hWl hL₀p.le
    have a2 : ‖L‖ * ‖W₀‖ ≤ (‖L₀‖ + 1) * ‖W₀‖ := mul_le_mul_of_nonneg_right hLu hW₀p.le
    have a3 : ‖L₀‖ * 16 ≤ ‖L₀‖ * ‖W₀‖ := mul_le_mul_of_nonneg_left hW₀ hL₀p.le
    have a4 : 16 * ‖W₀‖ ≤ ‖L₀‖ * ‖W₀‖ := mul_le_mul_of_nonneg_right hL₀ hW₀p.le
    linarith
  have hhKr : ‖h‖ * Kr ≤ 2 := le_trans (mul_le_mul_of_nonneg_left hKr hh0) hnh
  have hKr8 : 8 ≤ Kr := by rw [hKrdef]; linarith
  have hKrK' : 2 * (K' : ℝ) ≤ Kr := by rw [hKrdef]; linarith
  have hKrK₀ : 8 * K₀ ≤ Kr := by rw [hKrdef]; linarith
  have hh1 : ‖h‖ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hKr8 hh0; linarith
  have hK'h : (K' : ℝ) * ‖h‖ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hKrK' hh0; linarith
  have hhK : K₀ * ‖h‖ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hKrK₀ hh0; linarith
  have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have hcbh : cb * 2 ^ p * ‖h‖ ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hcbp hh0; linarith
  have hcbh' : cb * ‖h‖ ≤ 2 := by
    have := mul_le_mul_of_nonneg_right h2p (mul_nonneg hcb.le hh0); linarith
  have hCbh : 1 / 2 ≤ Cb * 2 ^ p * ‖h‖ := by
    have := mul_le_mul_of_nonneg_left hCbp hh0; linarith
  -- the cosine gap at `(L, W)` in the ratio
  have hWlow : Kg * ‖h‖ * L.re ≤ W.re := by
    have e : Kg * ‖h‖ * L.re * ‖L‖ = Kg * ‖W‖ * L.re := by rw [hhn]; field_simp
    have : Kg * ‖h‖ * L.re * ‖L‖ ≤ W.re * ‖L‖ := by rw [e]; linarith [hcos]
    exact le_of_mul_le_mul_right this hLn
  have hhim : h.im ≠ 0 := by
    intro h0
    have : 0 < ‖h‖ * W.re / (2 * ‖W‖) := by
      have : 0 < ‖h‖ := by rw [hhn]; positivity
      positivity
    rw [h0, abs_zero] at him; linarith
  -- the cutoff of the bin
  set M : ℕ := fastCutoff cut p with hMdef
  have hMe : (M : ℝ) = (⌊cut * (2 : ℝ) ^ p⌋₊ : ℝ) + 1 := by
    rw [hMdef]; unfold fastCutoff
    rw [show (2 : ℝ) ^ ((p : ℕ) : ℤ) = 2 ^ p from zpow_natCast 2 p]; push_cast; ring
  have hMlo : cut * 2 ^ p ≤ (M : ℝ) := by
    rw [hMe]; have := Nat.lt_floor_add_one (cut * (2 : ℝ) ^ p); linarith
  have hMhi : (M : ℝ) ≤ cut * 2 ^ p + 1 := by
    rw [hMe]; have := Nat.floor_le (by positivity : (0 : ℝ) ≤ cut * (2 : ℝ) ^ p); linarith
  -- the columns
  have hcol : ∀ k < ⌈(q : ℝ) * A₀⌉₊, 0 ≤ (k : ℝ) / q ∧ (k : ℝ) / q ≤ A₀ := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    have := Nat.lt_ceil.mp hk
    rw [div_le_iff₀ hqr]; linarith
  have hCmax : ∀ k < ⌈(q : ℝ) * A₀⌉₊, |stCut S M ((k : ℝ) / (q : ℕ))| * ‖h‖ ≤ Cmax := by
    intro k hk
    obtain ⟨hx0, hxA⟩ := hcol k hk
    have hb2 := (stCut_bounds hq M hx0 hxA).2
    refine le_trans ?_ (le_max_right _ _)
    have e1 : ((M : ℝ) / q + K₀ * A₀ + 2 / q) * ‖h‖ ≤ (cut * 2 ^ p + 1) / q * ‖h‖ + (K₀ * (N + 1) + 2) * ‖h‖ := by
      have a1 : (M : ℝ) / q ≤ (cut * 2 ^ p + 1) / q := div_le_div_of_nonneg_right hMhi hqr.le
      have a2 : 2 / (q : ℝ) ≤ 2 := by rw [div_le_iff₀ hqr]; linarith
      have a3 : K₀ * A₀ ≤ K₀ * (N + 1) := mul_le_mul_of_nonneg_left hA₀le (by linarith)
      have hsum : (M : ℝ) / q + K₀ * A₀ + 2 / q ≤ (cut * 2 ^ p + 1) / q + (K₀ * (N + 1) + 2) := by linarith
      calc ((M : ℝ) / q + K₀ * A₀ + 2 / q) * ‖h‖ ≤ ((cut * 2 ^ p + 1) / q + (K₀ * (N + 1) + 2)) * ‖h‖ :=
            mul_le_mul_of_nonneg_right hsum hh0
        _ = _ := by ring
    have e2 : (cut * 2 ^ p + 1) / q * ‖h‖ ≤ 2 * cut / ((q : ℝ) * cb) + ‖h‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hqr]
      have a1 : cut * 2 ^ p * ‖h‖ * cb ≤ 2 * cut := by
        have := mul_le_mul_of_nonneg_left hcbh hcut.le; linarith
      have h3 : (2 * cut / ((q : ℝ) * cb) + ‖h‖) * q = 2 * cut / cb + q * ‖h‖ := by field_simp
      have h4 : cut * 2 ^ p * ‖h‖ ≤ 2 * cut / cb := by rw [le_div_iff₀ hcb]; linarith
      have h5 : ‖h‖ ≤ q * ‖h‖ := le_mul_of_one_le_left hh0 hq1
      rw [h3]; linarith
    have e3 : (K₀ * (N + 1) + 3) * ‖h‖ ≤ 2 * (K₀ * (N + 1) + 3) / cb := by
      rw [le_div_iff₀ hcb]
      have hc : 0 ≤ K₀ * (N + 1) + 3 := by positivity
      have := mul_le_mul_of_nonneg_left hcbh' hc; linarith
    calc |stCut S M ((k : ℝ) / (q : ℕ))| * ‖h‖ ≤ ((M : ℝ) / q + K₀ * A₀ + 2 / q) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hb2 hh0
      _ ≤ _ := by linarith
  have hβT : |-(K₀ * A₀ + θ)| ≤ Cmax := by
    rw [abs_neg, abs_of_pos (by positivity)]
    refine le_trans ?_ (le_max_left _ _)
    have : K₀ * A₀ ≤ K₀ * (N + 1) := mul_le_mul_of_nonneg_left hA₀le (by linarith)
    linarith
  -- the depth of the columns
  have hW0 : 0 ≤ W.re := by linarith
  have hL0 : 0 ≤ L.re := by linarith
  have hK'2' : (2 : ℝ) ≤ K' := by exact_mod_cast hK'2
  have hW4' : 4 * W.re ≤ L.re := by
    have := mul_le_mul_of_nonneg_right hK'2' hW0; linarith
  have hdepth : ∀ k < ⌈(q : ℝ) * A₀⌉₊,
      -((((k : ℝ) / (q : ℕ)) - 1 / (2 * (q : ℕ))) * L.re) - stCut S M ((k : ℝ) / (q : ℕ)) * (h * L).re ≤
        -((N - δ) * L.re) := by
    intro k hk
    obtain ⟨hx0, hxA⟩ := hcol k hk
    have hb1 := (stCut_bounds hq M hx0 hxA).1
    rw [hWh]
    have hMW : (N + 4) * L.re ≤ (M : ℝ) / q * W.re := by
      have h1' : cut * Kg / (2 * q * Cb) * L.re ≤ (M : ℝ) / q * W.re := by
        have hA : cut * 2 ^ p / q * (Kg * ‖h‖ * L.re) ≤ (M : ℝ) / q * W.re := by
          have hcq : cut * 2 ^ p / q ≤ (M : ℝ) / q := div_le_div_of_nonneg_right hMlo hqr.le
          exact mul_le_mul hcq hWlow (by positivity) (by positivity)
        have hB : cut * Kg / (2 * q * Cb) * L.re ≤ cut * 2 ^ p / q * (Kg * ‖h‖ * L.re) := by
          rw [show cut * 2 ^ p / q * (Kg * ‖h‖ * L.re) = cut * Kg * L.re / q * (2 ^ p * ‖h‖) by ring]
          have h2h : 1 / (2 * Cb) ≤ 2 ^ p * ‖h‖ := by
            rw [div_le_iff₀ (by positivity)]; linarith
          have : 0 ≤ cut * Kg * L.re / q := by positivity
          calc cut * Kg / (2 * q * Cb) * L.re = cut * Kg * L.re / q * (1 / (2 * Cb)) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left h2h this
        linarith
      have h2' : (N + 4) * L.re ≤ cut * Kg / (2 * q * Cb) * L.re := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        rw [le_div_iff₀ (by positivity)]
        have := (div_le_iff₀ hcut).mp hKg2
        linarith
      linarith
    have hstW : ((M : ℝ) / q - K₀ * A₀ - 3 / (2 * q)) * W.re ≤ stCut S M ((k : ℝ) / (q : ℕ)) * W.re :=
      mul_le_mul_of_nonneg_right hb1 hW0
    have h32 : 3 / (2 * (q : ℝ)) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hAN : A₀ - N + δ ≤ 1 + δ := by linarith
    have hETL : (K₀ * A₀ + θ) * W.re ≤ (1 + δ) * L.re := le_trans hET (mul_le_mul_of_nonneg_right hAN hL0)
    have hhalfq : 1 / (2 * (q : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have f1 := mul_le_mul_of_nonneg_right h32 hW0
    have f2 := mul_nonneg hθ0.le hW0
    have f3 := mul_le_mul_of_nonneg_right hhalfq hL0
    have f4 : δ * L.re ≥ 0 := mul_nonneg hδ.le hL0
    have hxL : 0 ≤ (k : ℝ) / (q : ℕ) * L.re := by positivity
    have e : -((((k : ℝ) / (q : ℕ)) - 1 / (2 * (q : ℕ))) * L.re) = -((k : ℝ) / (q : ℕ) * L.re) + 1 / (2 * q) * L.re := by
      push_cast; ring
    rw [e]
    linarith
  -- the losses
  have hIm4 : 4 ≤ 4 / |h.im| := by
    rw [le_div_iff₀ (abs_pos.mpr hhim)]
    have : |h.im| ≤ 1 := le_trans (Complex.abs_im_le_norm h) hh1
    linarith
  have hloss₁ : 16 * Real.log (max 1 (9 / (8 * (|h.im| / ‖h‖ / 2)))) / f ≤ (h * L).re / ‖h‖ / 2 := by
    have hhpos : 0 < ‖h‖ := by rw [hhn]; positivity
    have hs1 : |h.im| ≤ |h.im| / ‖h‖ := by
      rw [le_div_iff₀ hhpos]; nlinarith [abs_nonneg h.im]
    have harg : max 1 (9 / (8 * (|h.im| / ‖h‖ / 2))) ≤ 4 / |h.im| := by
      apply max_le (by linarith)
      have hi : 0 < |h.im| := abs_pos.mpr hhim
      have g1 : 9 / (8 * (|h.im| / ‖h‖ / 2)) ≤ 9 / (4 * |h.im|) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have g2 : 9 / (4 * |h.im|) ≤ 4 / |h.im| := by
        rw [div_le_div_iff₀ (by positivity) hi]; linarith
      linarith
    have hlogle : Real.log (max 1 (9 / (8 * (|h.im| / ‖h‖ / 2)))) ≤ 3 + (L.re + 1) / Kl :=
      le_trans (Real.log_le_log (by positivity) harg) hlog4
    have hR : Kg * L.re / 2 ≤ (h * L).re / ‖h‖ / 2 := by
      rw [hWh]; apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [le_div_iff₀ hhpos]; linarith
    have hKlf : 16 / f * ((L.re + 1) / Kl) ≤ (L.re + 1) / 32 := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hf).mp hKl1) (by linarith : (0 : ℝ) ≤ L.re + 1)
      linarith
    have : 16 * Real.log (max 1 (9 / (8 * (|h.im| / ‖h‖ / 2)))) / f ≤ 16 / f * (3 + (L.re + 1) / Kl) := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hlogle (by positivity)
    have h48 : 48 / f ≤ 48 / f * L.re := le_mul_of_one_le_right (by positivity) (by linarith)
    have hKgL : (96 / f + 1) * L.re / 2 ≤ Kg * L.re / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); exact mul_le_mul_of_nonneg_right hKg1 (by linarith)
    have e5 : 16 / f * (3 + (L.re + 1) / Kl) = 48 / f + 16 / f * ((L.re + 1) / Kl) := by ring
    have e6 : (96 / f + 1) * L.re / 2 = 48 / f * L.re + L.re / 2 := by ring
    linarith
  have hloss₄ : 16 * Real.log (max 1 (9 / (8 * (|h.im| / 4)))) / f ≤ L.re / 4 / 2 := by
    have hi : 0 < |h.im| := abs_pos.mpr hhim
    have harg : max 1 (9 / (8 * (|h.im| / 4))) ≤ 2 * (4 / |h.im|) := by
      apply max_le (by linarith)
      have g1 : 9 / (8 * (|h.im| / 4)) = (9 / 2) / |h.im| := by field_simp; ring
      have g2 : (9 / 2) / |h.im| ≤ 8 / |h.im| := div_le_div_of_nonneg_right (by norm_num) hi.le
      have g3 : 2 * (4 / |h.im|) = 8 / |h.im| := by ring
      rw [g1, g3]; exact g2
    have hlogle : Real.log (max 1 (9 / (8 * (|h.im| / 4)))) ≤ 1 + (3 + (L.re + 1) / Kl) := by
      refine le_trans (Real.log_le_log (by positivity) harg) ?_
      rw [Real.log_mul (by norm_num) (by positivity)]
      have : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
    have hKlf : 16 / f * ((L.re + 1) / Kl) ≤ (L.re + 1) / 32 := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hf).mp hKl1) (by linarith : (0 : ℝ) ≤ L.re + 1)
      linarith
    have : 16 * Real.log (max 1 (9 / (8 * (|h.im| / 4)))) / f ≤ 16 / f * (1 + (3 + (L.re + 1) / Kl)) := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hlogle (by positivity)
    have h64 : 64 / f ≤ L.re / 12 := by
      have : 768 / f ≤ L.re := by linarith
      have e : 64 / f = 768 / f / 12 := by ring
      rw [e]; linarith
    have e5 : 16 / f * (1 + (3 + (L.re + 1) / Kl)) = 64 / f + 16 / f * ((L.re + 1) / Kl) := by ring
    linarith
  -- the hypotheses of every tree
  have H : ∀ T : OrderedMixedTree S, StColHyp (fun j => ((T.cost j).1 : ℝ)) (fun j => ((T.cost j).2 : ℝ)) h L
      f K₀ K' μ A₀ (-(K₀ * A₀ + θ)) (-((N - δ) * L.re)) Cmax q (stCut S M) := by
    intro T
    refine stTree_hyp hcost T hμ hμq hA₀pos.le hμA hμT (by linarith) (by linarith [hhalf]) hhim hh1 hhK
      (by rw [hWh]; linarith) (by linarith) hβT ?_ (by exact_mod_cast hK'2) hK'K₀ hK'h (by rw [hWh]; linarith)
      hCmax0 hCmax hdepth hloss₁ hloss₄ hf
    rw [hWh]; linarith
  have key := stCore_le G I.residues I.components hcost M hF hN hA₀N hLne hWne hhim hpt hs hS hf H
  -- the tail constant
  have hCC := stColConst_le_exp_log (C := stCut S M) (L := L) hf hμ hA₀pos.le hCmax0 hq hβT hCmax hh1 hhim
    (by rw [hWh]; linarith) (by linarith)
  have hexp : stColExpB f A₀ Cmax * Real.log (4 / |h.im|) + -((N - δ) * L.re) ≤
      3 * b + 1 + δ + -((N - 2 * δ) * L.re) := by
    have h1' : b * Real.log (4 / |h.im|) ≤ b * (3 + (L.re + 1) / Kl) := mul_le_mul_of_nonneg_left hlog4 hb
    have h2' : b * ((L.re + 1) / Kl) ≤ δ * (L.re + 1) := by
      have hKl0 : 0 < Kl := by linarith
      rw [mul_div_assoc', div_le_iff₀ hKl0]
      have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hKl2) (by linarith : (0 : ℝ) ≤ L.re + 1)
      linarith
    have h3' : δ * (L.re + 1) = δ * L.re + δ := by ring
    have e4 : b * (3 + (L.re + 1) / Kl) = 3 * b + b * ((L.re + 1) / Kl) := by ring
    linarith
  unfold stPres
  refine key.trans ?_
  calc stColConst f μ A₀ (-(K₀ * A₀ + θ)) Cmax q (stCut S M) h L * Sm * Real.exp (-((N - δ) * L.re))
      ≤ stColK f μ A₀ Cmax q * Real.exp (stColExpB f A₀ Cmax * Real.log (4 / |h.im|)) * Sm *
          Real.exp (-((N - δ) * L.re)) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hSm) (Real.exp_pos _).le
    _ = stColK f μ A₀ Cmax q * Sm *
          Real.exp (stColExpB f A₀ Cmax * Real.log (4 / |h.im|) + -((N - δ) * L.re)) := by
        rw [Real.exp_add]; ring
    _ ≤ stColK f μ A₀ Cmax q * Sm * Real.exp (3 * b + 1 + δ + -((N - 2 * δ) * L.re)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (mul_nonneg hKst hSm)
    _ = K * Real.exp (-((N - 2 * δ) * L.re)) := by
        rw [hKdef, Real.exp_add]; ring

end SmallTailLibrary

section SmallFringeLibrary

private theorem fastExtraWeight_ge_clockRow_sum_sm {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) :
    4 * (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 ≤ fastExtraWeight g := by
  classical
  let s₀ : FastSlotIndex g := ⟨FastSlot.charge, trivial⟩
  let l₀ : Fin m := g.leadingNode 0
  have hl₀_pos : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hexp : ∀ l : Fin m,
      fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l = g.clockRow 0 l := by
    intro l
    have hcw : fastChargeWeight 1 = 1 := by unfold fastChargeWeight; norm_num
    simp [s₀, fastSlotExponent, hcw]
  have hexp₀ : |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l₀| = g.leadingCoeff 0 := by
    rw [hexp l₀]
    exact abs_of_pos hl₀_pos
  have hsum_s₀ :
      ∑ l : Fin m, |g.clockRow 0 l| / g.leadingCoeff 0 ≤
        ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l'| := by
    refine Finset.sum_le_sum (fun l _ => ?_)
    have hmem : l₀ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ l₀
    have hle := Finset.single_le_sum
      (f := fun l' : Fin m => |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l| /
        |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l'|)
      (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) hmem
    simpa [hexp l, hexp₀] using hle
  have hsum_all :
      ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l'| ≤
        ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
    refine Finset.single_le_sum
      (f := fun s : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
      (fun s _ => ?_) (Finset.mem_univ s₀)
    exact Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun l' _ =>
      div_nonneg (abs_nonneg _) (abs_nonneg _)))
  unfold fastExtraWeight
  have hdiv : 4 * (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 =
      4 * (∑ l : Fin m, |g.clockRow 0 l| / g.leadingCoeff 0) := by
    rw [← Finset.sum_div]
    ring
  rw [hdiv]
  exact mul_le_mul_of_nonneg_left (hsum_s₀.trans hsum_all) (by norm_num)

private theorem exp_ge_mul_pow_eventually_local_sm (q : ℕ) (B : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, B * x ^ q ≤ Real.exp x := by
  have hpow := Real.tendsto_exp_div_pow_atTop q
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (hpow.eventually_ge_atTop B)
  refine ⟨max x₁ 1, le_max_right _ _, fun x hx => ?_⟩
  have hx₁x : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxpow_pos : 0 < x ^ q := pow_pos (by linarith) q
  exact (le_div_iff₀ hxpow_pos).1 (hx₁ x hx₁x)

private theorem exp_div_one_add_pow_eventually_ge_local'_sm (p : ℕ) (B : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, B ≤ Real.exp x / (1 + x) ^ p := by
  obtain ⟨x₀, hx₀1, hx₀⟩ := exp_ge_mul_pow_eventually_local_sm p (B * (2 : ℝ) ^ p)
  refine ⟨x₀, hx₀1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hx₀1.trans hx
  have hden_pos : 0 < (1 + x) ^ p := pow_pos (by linarith) p
  rw [le_div_iff₀ hden_pos]
  have hden_le : (1 + x) ^ p ≤ (2 * x) ^ p :=
    pow_le_pow_left₀ (by linarith) (by linarith) p
  rcases le_or_gt 0 B with hB | hB
  · calc
      B * (1 + x) ^ p ≤ B * (2 * x) ^ p := mul_le_mul_of_nonneg_left hden_le hB
      _ = B * (2 : ℝ) ^ p * x ^ p := by rw [mul_pow]; ring
      _ ≤ Real.exp x := hx₀ x hx
  · have hneg : B * (1 + x) ^ p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hB.le hden_pos.le
    linarith [Real.exp_pos x]

private theorem exists_clock_box_bound_local_sm {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {Gt : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g Gt) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius), ∀ c : Fin 2,
      ‖((fastChartData A).clock c).value w‖ ≤ R₀ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center (2 * κ.radius)
  have hK_compact : IsCompact Kset := isCompact_closedBall center (2 * κ.radius)
  have hK_nonempty : Kset.Nonempty :=
    ⟨center, Metric.mem_closedBall_self (by linarith [κ.radius_pos])⟩
  have hK_ord : Kset ⊆ (fastChartData A).ordinaryDomain := by
    intro w hw
    apply κ.ball_inside
    exact Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith [κ.radius_pos]))
  have hbound_c : ∀ c : Fin 2, ∃ Bc : ℝ, ∀ w ∈ Kset,
      ‖((fastChartData A).clock c).value w‖ ≤ Bc := by
    intro c
    have hK_dom : Kset ⊆ ((fastChartData A).clock c).domain := by
      intro w hw
      have hord := hK_ord hw
      match c with
      | ⟨0, _⟩ => exact hord.1.1.2
      | ⟨1, _⟩ => exact hord.1.2
    have hcont : ContinuousOn (fun w => ‖((fastChartData A).clock c).value w‖) Kset :=
      (((fastChartData A).clock c).analytic.continuousOn.mono hK_dom).norm
    obtain ⟨w₀, _, hw₀⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont
    exact ⟨‖((fastChartData A).clock c).value w₀‖, fun w hw => hw₀ hw⟩
  obtain ⟨B₀, hB₀⟩ := hbound_c 0
  obtain ⟨B₁, hB₁⟩ := hbound_c 1
  refine ⟨max 1 (max B₀ B₁), le_max_left _ _, fun w hw c => ?_⟩
  match c with
  | ⟨0, _⟩ => exact (hB₀ w hw).trans ((le_max_left B₀ B₁).trans (le_max_right 1 _))
  | ⟨1, _⟩ => exact (hB₁ w hw).trans ((le_max_right B₀ B₁).trans (le_max_right 1 _))

private theorem charge_sideWeight_le_fastExtraWeight_local_sm {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) :
    4 * ∑ l : Fin m, |if l = g.leadingNode 0 then 0
      else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤ fastExtraWeight g := by
  have hpos : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hle : ∑ l : Fin m, |if l = g.leadingNode 0 then 0
      else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
        (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun l _ => ?_)
    split_ifs
    · rw [abs_zero]
      exact div_nonneg (abs_nonneg _) hpos.le
    · rw [abs_div]
      change |g.clockRow 0 l| / |g.leadingCoeff 0| ≤ |g.clockRow 0 l| / g.leadingCoeff 0
      rw [abs_of_pos hpos]
  have hmain := fastExtraWeight_ge_clockRow_sum_sm g
  have h4 := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 4)
  have hrew : 4 * ((∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0) =
      4 * (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 := by ring
  linarith

private def laterGapComparisons_local_sm (m : ℕ) (a : Fin m) (g₀ : ℝ) :
    List (RateExpression m × ℝ) :=
  ((List.finRange m).filter (fun b' => decide (a < b'))).map (fun b' => (gapExpression a b', g₀))

private theorem laterGapComparisons_chart_local_sm {a : Fin m} {g₀ : ℝ} :
    ∀ e ∈ laterGapComparisons_local_sm m a g₀, ChartComparison e := by
  intro e he
  simp only [laterGapComparisons_local_sm, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and] at he
  obtain ⟨b', hab, rfl⟩ := he
  exact Or.inr ⟨a, b', hab, rfl⟩

private theorem ready_laterGapComparisons_local_sm {P : FreePath F} {a : Fin m} {g₀ u : ℝ}
    (h : (⟨laterGapComparisons_local_sm m a g₀⟩ : RateThreshold m).Ready P u) :
    ∀ b' : Fin m, a < b' → g₀ ≤ P.referenceLog a u - P.referenceLog b' u := by
  intro b' hab
  have hmem : (gapExpression a b', g₀) ∈ laterGapComparisons_local_sm m a g₀ := by
    simp only [laterGapComparisons_local_sm, List.mem_map, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and]
    exact ⟨b', hab, rfl⟩
  have heval := h _ hmem
  change g₀ ≤ P.referenceLog a u + -1 * P.referenceLog b' u at heval
  linarith

private theorem sum_leading_split_local_sm (c : Space m) (lead : Fin m)
    (hlow : ∀ l, l < lead → c l = 0) (Z : Fin m → ℂ) :
    ∑ l : Fin m, (c l : ℂ) * Z l =
      (c lead : ℂ) * Z lead + ∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lead)]
  congr 1
  symm
  apply Finset.sum_subset
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.mpr ⟨hl.ne', Finset.mem_univ l⟩
  · intro l hl hnot
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hlt : l < lead := lt_of_le_of_ne (le_of_not_gt hnot) hl
    simp [hlow l hlt]

private theorem clock_norm_approx_local_sm {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j lead : Fin m} {z : ℂ} (hj : j ≤ lead)
    (hz : z ∈ (G.room sign j).domain) (herr : G.error.value z.re ≤ 1)
    {c : Space m} (hlead_pos : 0 < c lead) (hlow : ∀ l, l < lead → c l = 0)
    {rem : ℂ} {R₀ : ℝ} (hrem : ‖rem‖ ≤ R₀)
    (hlog_lead : 1 + Real.log (max 1 (64 * R₀ / c lead)) ≤ P.referenceLog lead z.re)
    (hgap : ∀ l : Fin m, lead < l →
      2 + Real.log (max 1 (64 * (∑ q : Fin m, |c q|) / c lead)) ≤
        P.referenceLog lead z.re - P.referenceLog l z.re) :
    ‖(∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z + rem) -
        (c lead : ℂ) * (G.determination sign j).scale lead z‖ ≤
      (1 / 32 : ℝ) * ‖(c lead : ℂ) * (G.determination sign j).scale lead z‖ := by
  let B := G.determination sign j
  let u := z.re
  let Z : Fin m → ℂ := fun l => B.scale l z
  have hlead_norm : ‖(c lead : ℂ) * Z lead‖ = c lead * ‖Z lead‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlead_pos.le]
  have hZlead_norm : ‖Z lead‖ = Real.exp ((B.logarithm lead z).re) := by
    simp [Z, BandDetermination.scale, Complex.norm_exp]
  have hang_lead := G.angular_real sign j lead z hj hz
  have hre_lead_lower : P.referenceLog lead u - 1 ≤ (B.logarithm lead z).re := by
    have h1 := (abs_le.mp hang_lead).1
    linarith
  have hrem_bound : ‖rem‖ ≤ (1 / 64 : ℝ) * (c lead * ‖Z lead‖) := by
    have hmax_pos : 0 < max 1 (64 * R₀ / c lead) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hexp_le : max 1 (64 * R₀ / c lead) ≤ ‖Z lead‖ := by
      rw [hZlead_norm, ← Real.exp_log hmax_pos]
      exact Real.exp_le_exp.mpr (by linarith [hlog_lead, hre_lead_lower])
    have hdiv_le : 64 * R₀ / c lead ≤ ‖Z lead‖ := (le_max_right _ _).trans hexp_le
    have hmul : 64 * R₀ ≤ c lead * ‖Z lead‖ := by
      have := (div_le_iff₀ hlead_pos).mp hdiv_le
      linarith
    linarith
  let Sc : ℝ := ∑ q : Fin m, |c q|
  have hSc_pos : 0 < Sc := by
    have hle : |c lead| ≤ Sc :=
      Finset.single_le_sum (fun q _ => abs_nonneg (c q)) (Finset.mem_univ lead)
    linarith [abs_of_pos hlead_pos]
  have hlater_term : ∀ l ∈ Finset.univ.filter (lead < ·),
      ‖(c l : ℂ) * Z l‖ ≤ |c l| * ((c lead / (64 * Sc)) * ‖Z lead‖) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hjl : j ≤ l := hj.trans hl.le
    have hang_l := G.angular_real sign j l z hjl hz
    have hre_l_upper : (B.logarithm l z).re ≤ P.referenceLog l u + 1 := by
      have h2 := (abs_le.mp hang_l).2
      linarith
    have hgap_l := hgap l hl
    have hmax_pos : 0 < max 1 (64 * Sc / c lead) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hre_ineq : (B.logarithm l z).re + Real.log (max 1 (64 * Sc / c lead)) ≤
        (B.logarithm lead z).re := by
      linarith
    have hexp_ineq : ‖Z l‖ * max 1 (64 * Sc / c lead) ≤ ‖Z lead‖ := by
      have hZl_norm : ‖Z l‖ = Real.exp ((B.logarithm l z).re) := by
        simp [Z, BandDetermination.scale, Complex.norm_exp]
      rw [hZl_norm, hZlead_norm, ← Real.exp_log hmax_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hre_ineq
    have hZl_mul : ‖Z l‖ * (64 * Sc / c lead) ≤ ‖Z lead‖ := by
      calc
        ‖Z l‖ * (64 * Sc / c lead) ≤ ‖Z l‖ * max 1 (64 * Sc / c lead) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
        _ ≤ ‖Z lead‖ := hexp_ineq
    have hZl_bound : ‖Z l‖ ≤ (c lead / (64 * Sc)) * ‖Z lead‖ := by
      have hpos : 0 < 64 * Sc / c lead := by positivity
      have h1 : ‖Z l‖ ≤ ‖Z lead‖ / (64 * Sc / c lead) := (le_div_iff₀ hpos).mpr hZl_mul
      have h2 : ‖Z lead‖ / (64 * Sc / c lead) = (c lead / (64 * Sc)) * ‖Z lead‖ := by
        field_simp
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hZl_bound (abs_nonneg _)
  have hlater_sum : ‖∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l‖ ≤
      (1 / 64 : ℝ) * (c lead * ‖Z lead‖) := by
    calc
      ‖∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l‖ ≤
          ∑ l ∈ Finset.univ.filter (lead < ·), ‖(c l : ℂ) * Z l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.univ.filter (lead < ·), |c l| * ((c lead / (64 * Sc)) * ‖Z lead‖) :=
          Finset.sum_le_sum hlater_term
      _ ≤ ∑ l : Fin m, |c l| * ((c lead / (64 * Sc)) * ‖Z lead‖) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro l
          exact mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
      _ = Sc * ((c lead / (64 * Sc)) * ‖Z lead‖) := by
          dsimp [Sc]
          rw [Finset.sum_mul]
      _ = (1 / 64 : ℝ) * (c lead * ‖Z lead‖) := by
          have : Sc ≠ 0 := hSc_pos.ne'
          field_simp
  have hsplit : (∑ l : Fin m, (c l : ℂ) * Z l + rem) - (c lead : ℂ) * Z lead =
      (∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l) + rem := by
    rw [sum_leading_split_local_sm c lead hlow Z]
    ring
  change ‖(∑ l : Fin m, (c l : ℂ) * Z l + rem) - (c lead : ℂ) * Z lead‖ ≤
    (1 / 32 : ℝ) * ‖(c lead : ℂ) * Z lead‖
  rw [hsplit, hlead_norm]
  linarith [norm_add_le (∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l) rem,
    hlater_sum, hrem_bound]

private theorem positive_cos_phase_bound_local'_sm {θ : ℝ} (hcos : 0 < Real.cos θ)
    (hbound : |θ| < 3 * Real.pi / 2) : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor
  · by_contra h
    have hθ : θ ≤ -(Real.pi / 2) := le_of_not_gt h
    have hneg : Real.pi / 2 ≤ -θ := by linarith
    have hup : -θ ≤ Real.pi + Real.pi / 2 := by
      have habs := (abs_lt.mp hbound).1
      linarith
    have hn := Real.cos_nonpos_of_pi_div_two_le_of_le hneg hup
    have hp : 0 < Real.cos (-θ) := by simpa only [Real.cos_neg] using hcos
    linarith
  · by_contra h
    have hθ : Real.pi / 2 ≤ θ := le_of_not_gt h
    have hup : θ ≤ Real.pi + Real.pi / 2 := by
      have habs := (abs_lt.mp hbound).2
      linarith
    have hn := Real.cos_nonpos_of_pi_div_two_le_of_le hθ hup
    linarith

private theorem positive_cos_phase_propagates_local'_sm {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc (min a b) (max a b)))
    (hcos : ∀ x ∈ Set.Icc (min a b) (max a b), 0 < Real.cos (f x))
    (ha : f a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    f b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  by_cases hab : a ≤ b
  · have hf' : ContinuousOn f (Set.Icc a b) := by
      simpa [min_eq_left hab, max_eq_right hab] using hf
    have hcos' : ∀ x ∈ Set.Icc a b, 0 < Real.cos (f x) := fun x hx =>
      hcos x (by simpa [min_eq_left hab, max_eq_right hab] using hx)
    constructor
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf' ⟨le_of_not_gt h, ha.1.le⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf' ⟨ha.2.le, le_of_not_gt h⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
  · have hba : b ≤ a := (le_total b a).resolve_right hab
    have hf' : ContinuousOn f (Set.Icc b a) := by
      simpa [min_eq_right hba, max_eq_left hba] using hf
    have hcos' : ∀ x ∈ Set.Icc b a, 0 < Real.cos (f x) := fun x hx =>
      hcos x (by simpa [min_eq_right hba, max_eq_left hba] using hx)
    constructor
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hba hf' ⟨le_of_not_gt h, ha.1.le⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hba hf' ⟨ha.2.le, le_of_not_gt h⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx

private theorem atHeight_re_cov_local_sm (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).re = u := by
  simp [atHeight]

private theorem signedHeight_atHeight_cov_local_sm (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private theorem atHeight_signedHeight_cov_local_sm (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

private theorem atHeight_mem_band_iff_cov_local_sm {sign : Bool} (B : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ B.domain ↔ B.start < u ∧ B.lower u < v ∧ v < B.upper u := by
  simp [BandRoom.domain, atHeight_re_cov_local_sm, signedHeight_atHeight_cov_local_sm]

private theorem retained_phase_principal_on_band_sm {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {i kb : Fin m} {z : ℂ} (hik : i ≤ kb)
    (hz : z ∈ (G.room sign i).domain) (herror : G.error.value z.re ≤ (1 / 4 : ℝ)) :
    ((G.determination sign i).logarithm kb z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  let u := z.re
  have hroomstart : (G.room sign i).start < u := hz.1
  have hratekPos : 0 < P.rate kb u :=
    lt_of_lt_of_le (div_pos (by linarith [G.reference_positive sign i kb u hroomstart])
      G.constant_positive) (G.real_rate_bounds sign i kb u hroomstart).1
  have hcosRoom (w : ℂ) (hw : w ∈ (G.room sign i).domain) :
      0 < Real.cos ((G.determination sign i).logarithm kb w).im := by
    have hlog := G.reference_positive sign i kb w.re hw.1
    have hden : 0 < (1 + P.referenceLog kb w.re) ^ G.bufferPower := pow_pos (by linarith) _
    have hnum : 0 < P.scale kb w.re := Real.exp_pos _
    have hre : 0 < ((G.determination sign i).scale kb w).re :=
      (div_pos hnum hden).trans_le (G.retained_buffer sign i kb w hik hw)
    change 0 < (Complex.exp ((G.determination sign i).logarithm kb w)).re at hre
    rw [Complex.exp_re] at hre
    by_contra hcos
    have hnonpos : Real.exp ((G.determination sign i).logarithm kb w).re *
        Real.cos ((G.determination sign i).logarithm kb w).im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (Real.exp_pos ((G.determination sign i).logarithm kb w).re).le (le_of_not_gt hcos)
    linarith
  let gp := (G.room sign i).good u
  have hsmall := (G.room sign i).collar_small u hroomstart
  have hcollar := (G.room sign i).collar_positive u hroomstart
  have hwidth := (G.room sign i).side_positive u hroomstart
  have horder := (G.room sign i).ordered u hroomstart
  have hgoodLower : (G.room sign i).lower u < gp :=
    horder.1.trans (sub_lt_self _ hcollar)
  have hgoodUpper : gp < (G.room sign i).upper u := by
    have h₁ : gp < gp + (G.room sign i).collarWidth u := by linarith
    have h₂ := horder.2.1
    have h₃ : (G.room sign i).side u - (G.room sign i).sideWidth u <
        (G.room sign i).side u + (G.room sign i).sideWidth u := by linarith
    exact h₁.trans (h₂.trans (h₃.trans horder.2.2))
  have hwgood : atHeight sign u gp ∈ (G.room sign i).domain :=
    (atHeight_mem_band_iff_cov_local_sm (G.room sign i) u gp).2 ⟨hroomstart, hgoodLower, hgoodUpper⟩
  let wgood := atHeight sign u gp
  let θi := ((G.determination sign i).logarithm i wgood).im
  have hgoodphase := G.good_phase sign i u hroomstart
  have hθiabs : |θi| < Real.pi / 2 := by
    cases sign with
    | false =>
        have hneg : θi < 0 := by simpa [θi, wgood, gp, lateralSign] using hgoodphase.1
        rw [abs_of_neg hneg]
        simpa [θi, wgood, gp, lateralSign] using hgoodphase.2
    | true =>
        have hpos : 0 < θi := by simpa [θi, wgood, gp, lateralSign] using hgoodphase.1
        rw [abs_of_pos hpos]
        simpa [θi, wgood, gp, lateralSign] using hgoodphase.2
  have hrateiPos : 0 < P.rate i u := G.rates_positive sign i u hroomstart
  have hanglei := G.angular_imaginary sign i i wgood le_rfl hwgood
  have himg : wgood.im = lateralSign sign * gp := by simp [wgood, atHeight]
  have hlateralAbs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  have himgAbs : |wgood.im| = gp := by
    rw [himg, abs_mul, hlateralAbs, one_mul, abs_of_pos hsmall.1]
  have hangleiBound : |θi - wgood.im * P.rate i u| ≤ (1 / 4 : ℝ) * (gp * P.rate i u) := by
    calc
      |θi - wgood.im * P.rate i u| ≤ G.error.value u * |wgood.im| * P.rate i u := by
        simpa [θi, wgood, atHeight, u] using hanglei
      _ = G.error.value u * (gp * P.rate i u) := by rw [himgAbs]; ring
      _ ≤ (1 / 4 : ℝ) * (gp * P.rate i u) :=
        mul_le_mul_of_nonneg_right herror (mul_nonneg hsmall.1.le hrateiPos.le)
  have hprodAbs : |wgood.im * P.rate i u| = gp * P.rate i u := by
    rw [abs_mul, himgAbs, abs_of_pos hrateiPos]
  have htrianglei : gp * P.rate i u ≤ |θi| + |wgood.im * P.rate i u - θi| := by
    calc
      gp * P.rate i u = |wgood.im * P.rate i u| := hprodAbs.symm
      _ = |(wgood.im * P.rate i u - θi) + θi| := by congr 1; ring
      _ ≤ |θi| + |wgood.im * P.rate i u - θi| := by
        simpa [add_comm] using abs_add_le (wgood.im * P.rate i u - θi) θi
  have hdiffi : |wgood.im * P.rate i u - θi| ≤ (1 / 4 : ℝ) * (gp * P.rate i u) := by
    simpa [abs_sub_comm] using hangleiBound
  have hgoodRate : gp * P.rate i u < 2 * Real.pi / 3 := by
    linarith [htrianglei, hdiffi, hθiabs]
  have hrateOrder : P.rate kb u ≤ P.rate i u := by
    rcases eq_or_lt_of_le hik with rfl | hlt
    · exact le_rfl
    · exact (G.real_rate_order sign i i kb u hroomstart hlt).le
  have hgpRatek : gp * P.rate kb u ≤ gp * P.rate i u :=
    mul_le_mul_of_nonneg_left hrateOrder hsmall.1.le
  let f : ℝ → ℝ := fun t => ((G.determination sign i).logarithm kb (atHeight sign u t)).im
  have hanglek := G.angular_imaginary sign i kb wgood hik hwgood
  have hanglekBound : |f gp - wgood.im * P.rate kb u| ≤ (1 / 4 : ℝ) * (gp * P.rate kb u) := by
    calc
      |f gp - wgood.im * P.rate kb u| ≤ G.error.value u * |wgood.im| * P.rate kb u := by
        simpa [f, wgood, atHeight, u] using hanglek
      _ = G.error.value u * (gp * P.rate kb u) := by rw [himgAbs]; ring
      _ ≤ (1 / 4 : ℝ) * (gp * P.rate kb u) :=
        mul_le_mul_of_nonneg_right herror (mul_nonneg hsmall.1.le hratekPos.le)
  have hprodkAbs : |wgood.im * P.rate kb u| = gp * P.rate kb u := by
    rw [abs_mul, himgAbs, abs_of_pos hratekPos]
  have htrianglek : |f gp| ≤ |f gp - wgood.im * P.rate kb u| + |wgood.im * P.rate kb u| := by
    simpa [sub_add_cancel] using abs_add_le (f gp - wgood.im * P.rate kb u) (wgood.im * P.rate kb u)
  have hboundk : |f gp| < 3 * Real.pi / 2 := by
    linarith [htrianglek, hanglekBound, hprodkAbs, hgpRatek, hgoodRate]
  have hphase₀ : f gp ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    positive_cos_phase_bound_local'_sm (hcosRoom _ hwgood) hboundk
  have hanchorBounds := (atHeight_mem_band_iff_cov_local_sm (G.room sign i) u gp).1 hwgood
  let v := signedHeight sign z
  have hzline : atHeight sign u v = z := atHeight_signedHeight_cov_local_sm sign z
  have hzroomline : atHeight sign u v ∈ (G.room sign i).domain := by rw [hzline]; exact hz
  have hzBounds := (atHeight_mem_band_iff_cov_local_sm (G.room sign i) u v).1 hzroomline
  have hpoints : ∀ s ∈ Set.Icc (min gp v) (max gp v),
      atHeight sign u s ∈ (G.room sign i).domain := by
    intro s hs
    exact (atHeight_mem_band_iff_cov_local_sm (G.room sign i) u s).2
      ⟨hroomstart, (lt_min hanchorBounds.2.1 hzBounds.2.1).trans_le hs.1,
        hs.2.trans_lt (max_lt hanchorBounds.2.2 hzBounds.2.2)⟩
  have hlogContinuous : ContinuousOn
      (fun w : ℂ => ((G.determination sign i).logarithm kb w).im)
      ((G.determination sign i).domain) :=
    Complex.continuous_im.continuousOn.comp
      ((G.determination sign i).logarithm_smooth kb).continuousOn
      (fun _ _ => Set.mem_univ _)
  have hlineContinuous : Continuous (fun s : ℝ => atHeight sign u s) := by
    unfold atHeight
    fun_prop
  have hphaseContinuous : ContinuousOn f (Set.Icc (min gp v) (max gp v)) :=
    hlogContinuous.comp hlineContinuous.continuousOn
      (fun s hs => G.domain_inside sign i (hpoints s hs))
  have hcosSlice : ∀ s ∈ Set.Icc (min gp v) (max gp v), 0 < Real.cos (f s) :=
    fun s hs => hcosRoom _ (hpoints s hs)
  have hphaseTarget := positive_cos_phase_propagates_local'_sm hphaseContinuous hcosSlice hphase₀
  change ((G.determination sign i).logarithm kb (atHeight sign u v)).im ∈ _ at hphaseTarget
  rwa [hzline] at hphaseTarget

private theorem not_straight_phase_and_angle_strong_sm {f_i f_n W_clk L_clk : ℂ}
    {A₁ A₀ v Λ_n Λ_i : ℝ} (hA₁ : 0 < A₁) (hA₀ : 0 < A₀)
    (hW_approx : ‖W_clk - (A₁ : ℂ) * Complex.exp f_i‖ ≤
      (1 / 32 : ℝ) * ‖(A₁ : ℂ) * Complex.exp f_i‖)
    (hL_approx : ‖L_clk - (A₀ : ℂ) * Complex.exp f_n‖ ≤
      (1 / 32 : ℝ) * ‖(A₀ : ℂ) * Complex.exp f_n‖)
    (hnot_straight : (5 / 2 : ℝ) * L_clk.re ≤ ‖L_clk‖)
    (hθi : f_i.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθn : f_n.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hΛn_pos : 0 < Λ_n) (hΛ_lt : Λ_n < Λ_i)
    (hang_n : |f_n.im - v * Λ_n| ≤ (1 / 4 : ℝ) * |v| * Λ_n)
    (hang_i : |f_i.im - v * Λ_i| ≤ (1 / 4 : ℝ) * |v| * Λ_i) :
    4 * Real.pi / 15 < |v| * Λ_n ∧
      0 < (W_clk * (starRingEnd ℂ) L_clk).re := by
  let W₀ : ℂ := (A₁ : ℂ) * Complex.exp f_i
  let L₀ : ℂ := (A₀ : ℂ) * Complex.exp f_n
  let δ₁ : ℂ := W_clk - W₀
  let δ₀ : ℂ := L_clk - L₀
  have hW₀_norm : ‖W₀‖ = A₁ * Real.exp f_i.re := by
    simp [W₀, Complex.norm_real, Real.norm_of_nonneg hA₁.le, Complex.norm_exp]
  have hL₀_norm : ‖L₀‖ = A₀ * Real.exp f_n.re := by
    simp [L₀, Complex.norm_real, Real.norm_of_nonneg hA₀.le, Complex.norm_exp]
  have hW₀_pos : 0 < ‖W₀‖ := by rw [hW₀_norm]; positivity
  have hL₀_pos : 0 < ‖L₀‖ := by rw [hL₀_norm]; positivity
  have hL₀_re : L₀.re = ‖L₀‖ * Real.cos f_n.im := by
    rw [hL₀_norm]
    simp [L₀, Complex.mul_re, Complex.exp_re]
    ring
  have hL_eq : L_clk = L₀ + δ₀ := by simp [δ₀]
  have hW_eq : W_clk = W₀ + δ₁ := by simp [δ₁]
  have hδ₀_norm : ‖δ₀‖ ≤ (1 / 32 : ℝ) * ‖L₀‖ := hL_approx
  have hδ₁_norm : ‖δ₁‖ ≤ (1 / 32 : ℝ) * ‖W₀‖ := hW_approx
  have hL_upper : ‖L_clk‖ ≤ (33 / 32 : ℝ) * ‖L₀‖ := by
    rw [hL_eq]
    linarith [norm_add_le L₀ δ₀, hδ₀_norm]
  have hL_re_lower : ‖L₀‖ * Real.cos f_n.im - (1 / 32 : ℝ) * ‖L₀‖ ≤ L_clk.re := by
    have hδ₀_re : -‖δ₀‖ ≤ δ₀.re := neg_le_of_abs_le (Complex.abs_re_le_norm δ₀)
    have hre_add : L_clk.re = L₀.re + δ₀.re := by rw [hL_eq, Complex.add_re]
    linarith [hL₀_re, hδ₀_re, hδ₀_norm]
  have hcos_n : Real.cos f_n.im ≤ 71 / 160 :=
    le_of_mul_le_mul_left (by linarith [hnot_straight, hL_upper, hL_re_lower]) hL₀_pos
  have hθn_gt : Real.pi / 3 < |f_n.im| := by
    by_contra hle
    push Not at hle
    have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos |f_n.im| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) hle
    rw [Real.cos_pi_div_three, Real.cos_abs] at hcos_ge
    linarith
  have hvΛ_abs : |v * Λ_n| = |v| * Λ_n := by rw [abs_mul, abs_of_pos hΛn_pos]
  have hθn_upper : |f_n.im| ≤ (5 / 4 : ℝ) * (|v| * Λ_n) := by
    have htri : |f_n.im| ≤ |f_n.im - v * Λ_n| + |v * Λ_n| := by
      simpa [sub_add_cancel] using abs_add_le (f_n.im - v * Λ_n) (v * Λ_n)
    linarith [htri, hang_n, hvΛ_abs]
  have hvΛ_lower : 4 * Real.pi / 15 < |v| * Λ_n := by linarith
  have hv_abs_pos : 0 < |v| := by
    by_contra h
    push Not at h
    have hv0 : |v| = 0 := le_antisymm h (abs_nonneg v)
    rw [hv0, zero_mul] at hvΛ_lower
    linarith [Real.pi_pos]
  have hv_ne : v ≠ 0 := abs_pos.mp hv_abs_pos
  have hdiff_le : |f_i.im - f_n.im| ≤ Real.pi / 3 := by
    apply abs_le.mpr
    rcases lt_or_gt_of_ne hv_ne with hv | hv
    · have hvabs : |v| = -v := abs_of_neg hv
      have hn_neg : f_n.im ≤ (3 / 4 : ℝ) * (v * Λ_n) := by
        have h2 := (abs_le.mp hang_n).2
        rw [hvabs] at h2
        linarith
      have hn_lt0 : f_n.im < 0 := by linarith [mul_neg_of_neg_of_pos hv hΛn_pos]
      have hn_lt_third : f_n.im < -(Real.pi / 3) := by
        have habs_n : |f_n.im| = -f_n.im := abs_of_neg hn_lt0
        linarith [hθn_gt]
      have hi_neg : f_i.im ≤ (3 / 4 : ℝ) * (v * Λ_i) := by
        have h2 := (abs_le.mp hang_i).2
        rw [hvabs] at h2
        linarith
      have h_order : v * Λ_i < v * Λ_n := mul_lt_mul_of_neg_left hΛ_lt hv
      have hvΛn_neg : v * Λ_n < -(4 * Real.pi / 15) := by
        rw [hvabs] at hvΛ_lower
        linarith
      have hi_lt_fifth : f_i.im < -(Real.pi / 5) := by
        linarith
      exact ⟨by linarith [hθi.1, hn_lt_third, Real.pi_pos],
        by linarith [hθn.1, hi_lt_fifth, Real.pi_pos]⟩
    · have hvabs : |v| = v := abs_of_pos hv
      have hn_pos : (3 / 4 : ℝ) * (v * Λ_n) ≤ f_n.im := by
        have h1 := (abs_le.mp hang_n).1
        rw [hvabs] at h1
        linarith
      have hn_gt0 : 0 < f_n.im := by linarith [mul_pos hv hΛn_pos]
      have hn_gt_third : Real.pi / 3 < f_n.im := by
        have habs_n : |f_n.im| = f_n.im := abs_of_pos hn_gt0
        linarith [hθn_gt]
      have hi_pos : (3 / 4 : ℝ) * (v * Λ_i) ≤ f_i.im := by
        have h1 := (abs_le.mp hang_i).1
        rw [hvabs] at h1
        linarith
      have h_order : v * Λ_n < v * Λ_i := mul_lt_mul_of_pos_left hΛ_lt hv
      have hvΛn_pos : 4 * Real.pi / 15 < v * Λ_n := by
        rwa [hvabs] at hvΛ_lower
      have hi_gt_fifth : Real.pi / 5 < f_i.im := by
        linarith
      exact ⟨by linarith [hθn.2, hi_gt_fifth, Real.pi_pos],
        by linarith [hθi.2, hn_gt_third, Real.pi_pos]⟩
  have hcos_diff : 1 / 2 ≤ Real.cos (f_i.im - f_n.im) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos]) hdiff_le
  have hprod₀_re : (W₀ * (starRingEnd ℂ) L₀).re =
      ‖W₀‖ * ‖L₀‖ * Real.cos (f_i.im - f_n.im) := by
    rw [hW₀_norm, hL₀_norm, Real.cos_sub]
    simp [W₀, L₀, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.exp_re, Complex.exp_im]
    ring
  let Eprod : ℂ := W_clk * (starRingEnd ℂ) L_clk - W₀ * (starRingEnd ℂ) L₀
  have hEprod_eq : Eprod =
      W₀ * (starRingEnd ℂ) δ₀ + δ₁ * (starRingEnd ℂ) L₀ + δ₁ * (starRingEnd ℂ) δ₀ := by
    dsimp [Eprod]
    rw [hW_eq, hL_eq, map_add]
    ring
  have hEprod_norm : ‖Eprod‖ ≤ (65 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) := by
    have ht1 : ‖W₀‖ * ‖δ₀‖ ≤ (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) := by
      calc
        ‖W₀‖ * ‖δ₀‖ ≤ ‖W₀‖ * ((1 / 32 : ℝ) * ‖L₀‖) :=
          mul_le_mul_of_nonneg_left hδ₀_norm hW₀_pos.le
        _ = (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) := by ring
    have ht2 : ‖δ₁‖ * ‖L₀‖ ≤ (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) := by
      calc
        ‖δ₁‖ * ‖L₀‖ ≤ ((1 / 32 : ℝ) * ‖W₀‖) * ‖L₀‖ :=
          mul_le_mul_of_nonneg_right hδ₁_norm hL₀_pos.le
        _ = (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) := by ring
    have ht3 : ‖δ₁‖ * ‖δ₀‖ ≤ (1 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) := by
      calc
        ‖δ₁‖ * ‖δ₀‖ ≤ ((1 / 32 : ℝ) * ‖W₀‖) * ((1 / 32 : ℝ) * ‖L₀‖) :=
          mul_le_mul hδ₁_norm hδ₀_norm (norm_nonneg _) (mul_nonneg (by positivity) hW₀_pos.le)
        _ = (1 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) := by ring
    calc
      ‖Eprod‖ = ‖W₀ * (starRingEnd ℂ) δ₀ + δ₁ * (starRingEnd ℂ) L₀ + δ₁ * (starRingEnd ℂ) δ₀‖ := by
        rw [hEprod_eq]
      _ ≤ ‖W₀ * (starRingEnd ℂ) δ₀ + δ₁ * (starRingEnd ℂ) L₀‖ + ‖δ₁ * (starRingEnd ℂ) δ₀‖ :=
        norm_add_le _ _
      _ ≤ ‖W₀ * (starRingEnd ℂ) δ₀‖ + ‖δ₁ * (starRingEnd ℂ) L₀‖ + ‖δ₁ * (starRingEnd ℂ) δ₀‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = ‖W₀‖ * ‖δ₀‖ + ‖δ₁‖ * ‖L₀‖ + ‖δ₁‖ * ‖δ₀‖ := by
        have h1a : ‖W₀ * (starRingEnd ℂ) δ₀‖ = ‖W₀‖ * ‖δ₀‖ := by rw [norm_mul, RCLike.norm_conj]
        have h1b : ‖δ₁ * (starRingEnd ℂ) L₀‖ = ‖δ₁‖ * ‖L₀‖ := by rw [norm_mul, RCLike.norm_conj]
        have h1c : ‖δ₁ * (starRingEnd ℂ) δ₀‖ = ‖δ₁‖ * ‖δ₀‖ := by rw [norm_mul, RCLike.norm_conj]
        rw [h1a, h1b, h1c]
      _ ≤ (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) + (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) +
          (1 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) :=
        add_le_add (add_le_add ht1 ht2) ht3
      _ = (65 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) := by ring
  have hEprod_re : -‖Eprod‖ ≤ Eprod.re := neg_le_of_abs_le (Complex.abs_re_le_norm Eprod)
  have hprod_re_pos : 0 < (W_clk * (starRingEnd ℂ) L_clk).re := by
    have hsplit : (W_clk * (starRingEnd ℂ) L_clk).re = (W₀ * (starRingEnd ℂ) L₀).re + Eprod.re := by
      dsimp [Eprod]
      ring
    have hWL_pos : 0 < ‖W₀‖ * ‖L₀‖ := mul_pos hW₀_pos hL₀_pos
    have hmain_prod : (1 / 2 : ℝ) * (‖W₀‖ * ‖L₀‖) ≤ (W₀ * (starRingEnd ℂ) L₀).re := by
      rw [hprod₀_re]
      calc
        (1 / 2 : ℝ) * (‖W₀‖ * ‖L₀‖) = (‖W₀‖ * ‖L₀‖) * (1 / 2 : ℝ) := by ring
        _ ≤ (‖W₀‖ * ‖L₀‖) * Real.cos (f_i.im - f_n.im) :=
          mul_le_mul_of_nonneg_left hcos_diff hWL_pos.le
    linarith only [hsplit, hmain_prod, hEprod_re, hEprod_norm, hWL_pos]
  exact ⟨hvΛ_lower, hprod_re_pos⟩

private theorem fastExtraWeight_ge_clockRow_sm {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) :
    4 * (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 ≤ fastExtraWeight g := by
  let s_ch : FastSlotIndex g := ⟨.charge, trivial⟩
  have hA_pos : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hexp_eq : ∀ l : Fin m,
      fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 l = g.clockRow 0 l := by
    intro l
    change fastChargeWeight 1 * g.clockRow 0 l = g.clockRow 0 l
    have hw : fastChargeWeight 1 = 1 := by simp [fastChargeWeight]
    rw [hw, one_mul]
  have hexp_lead : |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 (g.leadingNode 0)| =
      g.leadingCoeff 0 := by
    rw [hexp_eq (g.leadingNode 0)]
    exact abs_of_pos hA_pos
  have hsum_s : ∑ l : Fin m, |g.clockRow 0 l| / g.leadingCoeff 0 ≤
      ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
    calc
      ∑ l : Fin m, |g.clockRow 0 l| / g.leadingCoeff 0
        = ∑ l : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 (g.leadingNode 0)| := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hexp_eq l, hexp_lead]
      _ ≤ ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 l'| := by
          refine Finset.sum_le_sum fun l _ => ?_
          exact Finset.single_le_sum
            (f := fun l' : Fin m =>
              |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 l| /
                |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 l'|)
            (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_univ (g.leadingNode 0))
      _ ≤ ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
          exact Finset.single_le_sum
            (f := fun s : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
                |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
            (fun s _ => Finset.sum_nonneg fun l _ =>
              Finset.sum_nonneg fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_univ s_ch)
  unfold fastExtraWeight
  rw [← Finset.sum_div] at hsum_s
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hsum_s (by norm_num)

private theorem fastSideWeight_later_scales_bound_sm
    {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0)
    {N ε : ℝ} (hε : 0 < ε) (hN : 0 < N)
    {W : PacketRequest m n k b}
    (hW : max 1 (N / ε) * (2 + fastExtraWeight g) ≤ W.minimumSideWeight)
    (T : PacketTest F n b W) {sign : Bool} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign (g.leadingNode 0)).fringe)
    (hbg : ∀ l, (T.geometry.determination sign (g.leadingNode 0)).background z l =
      (fastExtension D).background (T.ordinary.value z) l) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 0 < l),
        |g.clockRow 0 l| * (flagScales (fastExtension D) (T.input z) l).re ≤
      (ε / (4 * N)) * g.leadingCoeff 0 *
        (flagScales (fastExtension D) (T.input z) (g.leadingNode 0)).re := by
  let i := g.leadingNode 0
  have hz_dom : z ∈ (T.geometry.room sign i).domain :=
    (BandRoom.fringe_subset_belowSide _).trans (BandRoom.belowSide_subset_domain _) hz
  have hscale_eq : ∀ l : Fin m,
      flagScales (fastExtension D) (T.input z) l =
        (T.geometry.determination sign i).scale l z :=
    flagScales_input_eq_scale (fastExtension D) T hz_dom hbg
  have hscale_re_nn : ∀ l : Fin m, i ≤ l →
      0 ≤ (flagScales (fastExtension D) (T.input z) l).re := by
    intro l hl
    rw [hscale_eq l]
    have href_pos := T.geometry.reference_positive sign i l z.re hz_dom.1
    have hden_pos : 0 < (1 + T.path.referenceLog l z.re) ^ T.geometry.bufferPower :=
      pow_pos (by linarith) _
    have hpos : 0 < T.path.scale l z.re / (1 + T.path.referenceLog l z.re) ^ T.geometry.bufferPower :=
      div_pos (Real.exp_pos _) hden_pos
    exact hpos.le.trans (T.geometry.retained_buffer sign i l z hl hz_dom)
  have hside_buf : T.geometry.sideWeight *
      (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        (flagScales (fastExtension D) (T.input z) l).re) ≤
      (flagScales (fastExtension D) (T.input z) i).re := by
    have hsb := T.geometry.side_buffer sign i z hz
    have hrem_nn : 0 ≤ T.path.scale i z.re /
        (T.geometry.constant * Real.rpow (T.path.referenceLog i z.re) (T.geometry.sidePower + 1)) := by
      have href := T.geometry.reference_positive sign i i z.re hz_dom.1
      exact div_nonneg (Real.exp_pos _).le
        (mul_nonneg T.geometry.constant_positive.le (Real.rpow_nonneg (by linarith) _))
    have hsum_eq : (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        (flagScales (fastExtension D) (T.input z) l).re) =
      ∑ l ∈ Finset.univ.filter (i < ·), ((T.geometry.determination sign i).scale l z).re :=
      Finset.sum_congr rfl fun l _ => by rw [hscale_eq l]
    rw [hsum_eq, hscale_eq i]
    linarith
  let C_sum : ℝ := ∑ l : Fin m, |g.clockRow 0 l|
  have hrow_le_sum : ∀ l : Fin m, |g.clockRow 0 l| ≤ C_sum := fun l =>
    Finset.single_le_sum (f := fun l' : Fin m => |g.clockRow 0 l'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  have hsum_later_le :
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        |g.clockRow 0 l| * (flagScales (fastExtension D) (T.input z) l).re ≤
      C_sum * ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        (flagScales (fastExtension D) (T.input z) l).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hil : i ≤ l := (Finset.mem_filter.mp hl).2.le
    exact mul_le_mul_of_nonneg_right (hrow_le_sum l) (hscale_re_nn l hil)
  have hA_pos : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hextra := fastExtraWeight_ge_clockRow_sm g
  have hNε_le : (N / ε) * (4 * C_sum / g.leadingCoeff 0) ≤ T.geometry.sideWeight := by
    have h1 : N / ε ≤ max 1 (N / ε) := le_max_right _ _
    have h2 : 4 * C_sum / g.leadingCoeff 0 ≤ 2 + fastExtraWeight g := by dsimp [C_sum]; linarith
    have h3 : (N / ε) * (4 * C_sum / g.leadingCoeff 0) ≤
        max 1 (N / ε) * (2 + fastExtraWeight g) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    exact h3.trans (hW.trans T.side_weight_guard)
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
      (flagScales (fastExtension D) (T.input z) l).re :=
    Finset.sum_nonneg fun l hl => hscale_re_nn l (Finset.mem_filter.mp hl).2.le
  have hmul_sw : (N / ε) * (4 * C_sum / g.leadingCoeff 0) *
      (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        (flagScales (fastExtension D) (T.input z) l).re) ≤
      (flagScales (fastExtension D) (T.input z) i).re :=
    (mul_le_mul_of_nonneg_right hNε_le hsum_nn).trans hside_buf
  have hpos_fac : 0 < (ε / (4 * N)) * g.leadingCoeff 0 := by positivity
  have hmul_fac := mul_le_mul_of_nonneg_left hmul_sw hpos_fac.le
  have hcancel : (ε / (4 * N)) * g.leadingCoeff 0 *
      ((N / ε) * (4 * C_sum / g.leadingCoeff 0) *
        (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
          (flagScales (fastExtension D) (T.input z) l).re)) =
      C_sum * ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        (flagScales (fastExtension D) (T.input z) l).re := by
    field_simp [hε.ne', hN.ne', hA_pos.ne']
  rw [hcancel] at hmul_fac
  exact hsum_later_le.trans hmul_fac

/-- The phases of the leading band and of a later node at a fringe point: the later phase lags behind by the gap of the
rates, so the two phases differ by less than a right angle and the later cosine is at least a fixed multiple of the
height times the rate gap. -/
private theorem ftPhase_gap_sm {s v θi θn Λi Λn e : ℝ} (hs : s = 1 ∨ s = -1) (hsv : 0 < s * v)
    (hΛn : 0 < Λn) (hΛ : Λn < Λi) (he0 : 0 ≤ e) (he : e ≤ 1 / 4)
    (hi : |θi - v * Λi| ≤ e * |v| * Λi) (hn : |θn - v * Λn| ≤ e * |v| * Λn)
    (hg : |(θi - θn) - v * (Λi - Λn)| ≤ e * |v| * (Λi - Λn))
    (hpi : |θi| < Real.pi / 2) (hpn : |θn| < Real.pi / 2) :
    0 ≤ Real.cos (θi - θn) ∧ (3 / 8 : ℝ) * |v| * (Λi - Λn) ≤ Real.cos θn := by
  have hv : |v| = s * v := by
    rcases hs with rfl | rfl
    · rw [one_mul] at hsv ⊢; exact abs_of_pos hsv
    · have : v < 0 := by linarith
      rw [abs_of_neg this]; ring
  have hsabs : ∀ x : ℝ, |s * x| = |x| := by
    intro x; rcases hs with rfl | rfl <;> simp
  have hslow : ∀ x : ℝ, -|x| ≤ s * x := by
    intro x; have := neg_abs_le (s * x); rw [hsabs] at this; exact this
  have hsup : ∀ x : ℝ, s * x ≤ |x| := by
    intro x; have := le_abs_self (s * x); rw [hsabs] at this; exact this
  have hcos_s : ∀ x : ℝ, Real.cos (s * x) = Real.cos x := by
    intro x; rcases hs with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  have hvpos : 0 < |v| := by rw [hv]; exact hsv
  have hgap0 : 0 < Λi - Λn := by linarith
  -- the signed phases
  have hxi : (3 / 4 : ℝ) * |v| * Λi ≤ s * θi := by
    have h1 := hslow (θi - v * Λi)
    have h2 : s * θi = s * (θi - v * Λi) + (s * v) * Λi := by ring
    have h3 : e * |v| * Λi ≤ (1 / 4) * |v| * Λi :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hvpos.le) (by linarith)
    rw [h2, ← hv]; linarith
  have hxn : (3 / 4 : ℝ) * |v| * Λn ≤ s * θn := by
    have h1 := hslow (θn - v * Λn)
    have h2 : s * θn = s * (θn - v * Λn) + (s * v) * Λn := by ring
    have h3 : e * |v| * Λn ≤ (1 / 4) * |v| * Λn :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hvpos.le) hΛn.le
    rw [h2, ← hv]; linarith
  have hxd : (3 / 4 : ℝ) * |v| * (Λi - Λn) ≤ s * θi - s * θn := by
    have h1 := hslow ((θi - θn) - v * (Λi - Λn))
    have h2 : s * θi - s * θn = s * ((θi - θn) - v * (Λi - Λn)) + (s * v) * (Λi - Λn) := by ring
    have h3 : e * |v| * (Λi - Λn) ≤ (1 / 4) * |v| * (Λi - Λn) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hvpos.le) hgap0.le
    rw [h2, ← hv]; linarith
  have hxi_up : s * θi < Real.pi / 2 := (hsup θi).trans_lt hpi
  have hxn_pos : 0 < s * θn := lt_of_lt_of_le (by have := mul_pos hvpos hΛn; linarith) hxn
  have hxi_pos : 0 < s * θi := lt_of_lt_of_le (by have := mul_pos hvpos (hΛn.trans hΛ); linarith) hxi
  have hxn_up : s * θn < Real.pi / 2 := (hsup θn).trans_lt hpn
  constructor
  · rw [← hcos_s (θi - θn), mul_sub]
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith
  · set y : ℝ := (3 / 4 : ℝ) * |v| * (Λi - Λn) with hy
    have hy0 : 0 ≤ y := by positivity
    have hyle : y ≤ Real.pi / 2 := by linarith
    have hcos1 : Real.cos (Real.pi / 2 - y) ≤ Real.cos (s * θn) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hxn_pos.le (by linarith [Real.pi_pos]) (by linarith)
    rw [Real.cos_pi_div_two_sub, hcos_s] at hcos1
    have hsin := Real.mul_le_sin hy0 hyle
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; linarith
    have : (3 / 8 : ℝ) * |v| * (Λi - Λn) = (1 / 2) * y := by rw [hy]; ring
    rw [this]
    have h3 : (1 / 2 : ℝ) * y ≤ 2 / Real.pi * y := mul_le_mul_of_nonneg_right h2pi hy0
    linarith

/-- A clock near `A₁ e^f` whose real part is at most `3/2` times `A₁ Re e^f` has cosine at most twice that of `f`. -/
private theorem ftCosW_le_sm {W f : ℂ} {A₁ c : ℝ} (hA₁ : 0 < A₁)
    (hW : ‖W - (A₁ : ℂ) * Complex.exp f‖ ≤ (1 / 32 : ℝ) * ‖(A₁ : ℂ) * Complex.exp f‖)
    (hre : W.re ≤ (3 / 2 : ℝ) * A₁ * (Complex.exp f).re) (hcos : Real.cos f.im ≤ c) (hc : 0 ≤ c) :
    W.re ≤ 2 * c * ‖W‖ := by
  have hnorm : ‖(A₁ : ℂ) * Complex.exp f‖ = A₁ * Real.exp f.re := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₁.le, Complex.norm_exp]
  have hWlow : (31 / 32 : ℝ) * (A₁ * Real.exp f.re) ≤ ‖W‖ := by
    have h := norm_sub_norm_le ((A₁ : ℂ) * Complex.exp f) W
    rw [norm_sub_rev] at h
    rw [hnorm] at h hW
    linarith
  have hexpre : (Complex.exp f).re = Real.exp f.re * Real.cos f.im := Complex.exp_re f
  have hE : 0 < Real.exp f.re := Real.exp_pos _
  have h1 : (Complex.exp f).re ≤ Real.exp f.re * c := by
    rw [hexpre]; exact mul_le_mul_of_nonneg_left hcos hE.le
  have h2 : W.re ≤ (3 / 2 : ℝ) * A₁ * (Real.exp f.re * c) :=
    hre.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h3 : (3 / 2 : ℝ) * A₁ * (Real.exp f.re * c) ≤ 2 * c * ((31 / 32 : ℝ) * (A₁ * Real.exp f.re)) := by
    have : 0 ≤ c * (A₁ * Real.exp f.re) := mul_nonneg hc (by positivity)
    nlinarith
  have h4 : 2 * c * ((31 / 32 : ℝ) * (A₁ * Real.exp f.re)) ≤ 2 * c * ‖W‖ :=
    mul_le_mul_of_nonneg_left hWlow (by positivity)
  linarith

/-- A clock near `A₀ e^g` with real part at least `A₀/2 Re e^g - R₀` has cosine at least `q / 5` when `cos (Im g) ≥ q`
and `R₀ ≤ A₀/4 e^{Re g} q`. -/
private theorem ftCosL_ge_sm {L g : ℂ} {A₀ q R₀ : ℝ} (hA₀ : 0 < A₀)
    (hL : ‖L - (A₀ : ℂ) * Complex.exp g‖ ≤ (1 / 32 : ℝ) * ‖(A₀ : ℂ) * Complex.exp g‖)
    (hre : A₀ / 2 * (Complex.exp g).re - R₀ ≤ L.re) (hcos : q ≤ Real.cos g.im)
    (hR₀ : R₀ ≤ A₀ / 4 * Real.exp g.re * q) (hq : 0 ≤ q) :
    q * ‖L‖ ≤ 5 * L.re := by
  have hnorm : ‖(A₀ : ℂ) * Complex.exp g‖ = A₀ * Real.exp g.re := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₀.le, Complex.norm_exp]
  have hLup : ‖L‖ ≤ (33 / 32 : ℝ) * (A₀ * Real.exp g.re) := by
    have h := norm_le_insert' L ((A₀ : ℂ) * Complex.exp g)
    rw [hnorm] at h hL
    linarith
  have hexpre : (Complex.exp g).re = Real.exp g.re * Real.cos g.im := Complex.exp_re g
  have hE : 0 < Real.exp g.re := Real.exp_pos _
  have h1 : Real.exp g.re * q ≤ (Complex.exp g).re := by
    rw [hexpre]; exact mul_le_mul_of_nonneg_left hcos hE.le
  have h2 : A₀ / 4 * Real.exp g.re * q ≤ L.re := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ A₀ / 2)
    nlinarith
  have h3 : q * ‖L‖ ≤ q * ((33 / 32 : ℝ) * (A₀ * Real.exp g.re)) := mul_le_mul_of_nonneg_left hLup hq
  have h4 : 0 ≤ q * (A₀ * Real.exp g.re) := mul_nonneg hq (by positivity)
  nlinarith

/-- The cosine gap from the two cosine bounds. -/
private theorem ftGap_final_sm {L W : ℂ} {K₁ η c q : ℝ} (hK : 0 ≤ K₁) (hη : 0 ≤ η)
    (hW : W.re ≤ 2 * c * ‖W‖) (hL : q * ‖L‖ ≤ 5 * L.re) (hcq : 10 * K₁ * c ≤ η * q) :
    K₁ * ‖L‖ * W.re ≤ η * ‖W‖ * L.re := by
  have hL0 := norm_nonneg L
  have hW0 := norm_nonneg W
  have h1 : K₁ * ‖L‖ * W.re ≤ K₁ * ‖L‖ * (2 * c * ‖W‖) :=
    mul_le_mul_of_nonneg_left hW (mul_nonneg hK hL0)
  have h2 : K₁ * ‖L‖ * (2 * c * ‖W‖) = (10 * K₁ * c) * (‖L‖ * ‖W‖) / 5 := by ring
  have h3 : (10 * K₁ * c) * (‖L‖ * ‖W‖) ≤ (η * q) * (‖L‖ * ‖W‖) :=
    mul_le_mul_of_nonneg_right hcq (mul_nonneg hL0 hW0)
  have h4 : (η * q) * (‖L‖ * ‖W‖) = (η * ‖W‖) * (q * ‖L‖) := by ring
  have h5 : (η * ‖W‖) * (q * ‖L‖) ≤ (η * ‖W‖) * (5 * L.re) :=
    mul_le_mul_of_nonneg_left hL (mul_nonneg hη hW0)
  nlinarith

/-- The arithmetic of the non-straight case: the rate gap pays the cosine bound of `W`, and the cosine lower bound of
`L` is at least `1 / (4 Λ_n)`. -/
private theorem ftNonStraight_q_sm {v Λi Λn K' E' η εi : ℝ} (hη : 0 < η) (hΛn : 0 < Λn) (hΛ : Λn < Λi)
    (hvΛn : 4 * Real.pi / 15 < |v| * Λn) (hgap : 1 + 100 * K' * E' / η ≤ Λi - Λn)
    (hε : εi ≤ E') (hK' : 0 ≤ K') (hE' : 0 ≤ E') :
    10 * K' * (2 * εi / Λi) ≤ η * ((3 / 8 : ℝ) * |v| * (Λi - Λn)) ∧
      1 / (5 * Λn) ≤ (3 / 8 : ℝ) * |v| * (Λi - Λn) := by
  have hΛi : 0 < Λi := hΛn.trans hΛ
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hv0 : 0 ≤ |v| := abs_nonneg v
  have hvi : 4 * Real.pi / 15 ≤ |v| * Λi :=
    hvΛn.le.trans (mul_le_mul_of_nonneg_left hΛ.le hv0)
  have h08 : (8 / 15 : ℝ) ≤ |v| * Λi := by linarith
  have hE80 : 100 * K' * E' / η ≤ Λi - Λn := by linarith
  have hE80' : 100 * K' * E' ≤ η * (Λi - Λn) := by
    have := (div_le_iff₀ hη).mp hE80; linarith
  have hgap1 : 1 ≤ Λi - Λn := by
    have : 0 ≤ 100 * K' * E' / η := by positivity
    linarith
  constructor
  · rw [show 10 * K' * (2 * εi / Λi) = 20 * K' * εi / Λi by ring, div_le_iff₀ hΛi]
    have h1 : 20 * K' * εi ≤ 20 * K' * E' := by nlinarith
    have h2 : η * ((3 / 8 : ℝ) * |v| * (Λi - Λn)) * Λi = (3 / 8 : ℝ) * η * (|v| * Λi) * (Λi - Λn) := by ring
    rw [h2]
    have h3 : (3 / 8 : ℝ) * η * (8 / 15) * (Λi - Λn) ≤ (3 / 8 : ℝ) * η * (|v| * Λi) * (Λi - Λn) := by
      have hgp : 0 ≤ Λi - Λn := by linarith
      have := mul_le_mul_of_nonneg_right h08 (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 / 8 * η) hgp)
      nlinarith
    nlinarith
  · have hvn : 4 * Real.pi / 15 / Λn < |v| := (div_lt_iff₀ hΛn).mpr hvΛn
    have h1 : 1 / (5 * Λn) ≤ (3 / 8 : ℝ) * (4 * Real.pi / 15 / Λn) := by
      rw [show (3 / 8 : ℝ) * (4 * Real.pi / 15 / Λn) = (Real.pi / 10) / Λn by ring,
        show 1 / (5 * Λn) = (1 / 5) / Λn by ring]
      exact div_le_div_of_nonneg_right (by linarith) hΛn.le
    have h2 : (3 / 8 : ℝ) * (4 * Real.pi / 15 / Λn) ≤ (3 / 8 : ℝ) * |v| := by linarith
    have h3 : (3 / 8 : ℝ) * |v| ≤ (3 / 8 : ℝ) * |v| * (Λi - Λn) := by
      have := mul_le_mul_of_nonneg_left hgap1 (by positivity : (0 : ℝ) ≤ 3 / 8 * |v|)
      linarith
    linarith

/-- The logarithmic sizes of the clocks are paid by the real part of `W`. -/
private theorem ftLogs_le_re_sm {ℓ K' Clog A₁ Wre : ℝ} {p : ℕ} (hℓ : 1 ≤ ℓ) (hK' : 0 ≤ K') (hClog : 0 ≤ Clog)
    (hA₁ : 0 < A₁)
    (hexp : 4 * K' * (2 + Clog) * 2 ^ p / A₁ * ℓ ^ (p + 1) ≤ Real.exp ℓ)
    (hW : A₁ * Real.exp ℓ ≤ 4 * (1 + ℓ) ^ p * Wre) :
    K' * (2 * ℓ + Clog) ≤ Wre := by
  have hpow : (1 + ℓ) ^ p ≤ (2 * ℓ) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
  have hpow' : (2 * ℓ) ^ p = 2 ^ p * ℓ ^ p := mul_pow 2 ℓ p
  have hlin : 2 * ℓ + Clog ≤ (2 + Clog) * ℓ := by nlinarith
  have hden : 0 < 4 * (1 + ℓ) ^ p := by positivity
  have hℓp : 0 ≤ ℓ ^ p := by positivity
  have h1 : K' * (2 * ℓ + Clog) * (4 * (1 + ℓ) ^ p) ≤ K' * ((2 + Clog) * ℓ) * (4 * (2 ^ p * ℓ ^ p)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hlin hK') _ (by positivity) (by positivity)
    rw [← hpow']; linarith
  have h2 : K' * ((2 + Clog) * ℓ) * (4 * (2 ^ p * ℓ ^ p)) =
      A₁ * (4 * K' * (2 + Clog) * 2 ^ p / A₁ * ℓ ^ (p + 1)) := by
    field_simp; ring
  have h3 : A₁ * (4 * K' * (2 + Clog) * 2 ^ p / A₁ * ℓ ^ (p + 1)) ≤ A₁ * Real.exp ℓ :=
    mul_le_mul_of_nonneg_left hexp hA₁.le
  have h4 : K' * (2 * ℓ + Clog) * (4 * (1 + ℓ) ^ p) ≤ Wre * (4 * (1 + ℓ) ^ p) := by
    nlinarith
  exact le_of_mul_le_mul_right h4 hden

/-- The exact row tie of the three leading logarithms. -/
private theorem ftLog_tie_sm {P : FreePath F} (B : BandDetermination P) {z : ℂ} (hz : z ∈ B.domain)
    {i nn kk : Fin m} (hi : i ∉ Set.range F.freeNode) (hn : nn ∉ Set.range F.freeNode)
    (hk : kk ∉ Set.range F.freeNode) (htie : F.coefficient i = F.coefficient nn + F.coefficient kk) :
    B.logarithm i z - B.logarithm nn z - B.logarithm kk z =
      B.background z i - B.background z nn - B.background z kk := by
  rw [B.dependency_identity z hz i hi, B.dependency_identity z hz nn hn, B.dependency_identity z hz kk hk, htie]
  simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  ring

/-- The real part of a clock with leading node `lead` from below on the fringe of an earlier band: the later nodes are
small by `later_ratio`. -/
private theorem fringe_clock_re_lower_later_sm {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j lead : Fin m}
    {z : ℂ} (hjl : j < lead) (hz : z ∈ (G.room sign j).fringe)
    {c : Space m} (hlead_pos : 0 < c lead) (hlow : ∀ l, l < lead → c l = 0)
    (herr : G.error.value z.re * (∑ q : Fin m, |c q|) ≤ c lead / 2)
    {rem : ℂ} {R₀ : ℝ} (hrem : ‖rem‖ ≤ R₀) :
    c lead / 2 * ((G.determination sign j).scale lead z).re - R₀ ≤
      (∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z + rem).re := by
  classical
  let Z : Fin m → ℂ := fun l => (G.determination sign j).scale l z
  have hz_dom : z ∈ (G.room sign j).domain :=
    (BandRoom.fringe_subset_belowSide _).trans (BandRoom.belowSide_subset_domain _) hz
  have hZre_nn : ∀ l, j ≤ l → 0 ≤ (Z l).re := by
    intro l hl
    have href := G.reference_positive sign j l z.re hz_dom.1
    have hden : 0 < (1 + P.referenceLog l z.re) ^ G.bufferPower := pow_pos (by linarith) _
    exact (div_pos (Real.exp_pos _) hden).le.trans (G.retained_buffer sign j l z hl hz_dom)
  have herr0 : 0 ≤ G.error.value z.re := G.error.nonnegative _
  have hlead_nn : 0 ≤ (Z lead).re := hZre_nn lead hjl.le
  have hterm : ∀ l ∈ Finset.univ.filter (lead < ·),
      -(|c l| * (G.error.value z.re * (Z lead).re)) ≤ ((c l : ℂ) * Z l).re := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hlat : (Z l).re ≤ G.error.value z.re * (Z lead).re := G.later_ratio sign j lead l z hjl hl hz
    have hnn : 0 ≤ (Z l).re := hZre_nn l (hjl.le.trans hl.le)
    rw [Complex.re_ofReal_mul]
    have h1 : -|c l| * (Z l).re ≤ c l * (Z l).re :=
      mul_le_mul_of_nonneg_right (neg_abs_le _) hnn
    have h2 : |c l| * (Z l).re ≤ |c l| * (G.error.value z.re * (Z lead).re) :=
      mul_le_mul_of_nonneg_left hlat (abs_nonneg _)
    linarith
  have hsum_le : ∑ l ∈ Finset.univ.filter (lead < ·), |c l| * (G.error.value z.re * (Z lead).re) ≤
      (∑ q : Fin m, |c q|) * (G.error.value z.re * (Z lead).re) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_univ_sum_of_nonneg (fun l => mul_nonneg (abs_nonneg _) (mul_nonneg herr0 hlead_nn))
  have hsum_re : -((∑ q : Fin m, |c q|) * (G.error.value z.re * (Z lead).re)) ≤
      (∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l).re := by
    rw [Complex.re_sum]
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_neg_distrib] at this
    linarith
  have hprod : (∑ q : Fin m, |c q|) * (G.error.value z.re * (Z lead).re) ≤ c lead / 2 * (Z lead).re := by
    have := mul_le_mul_of_nonneg_right herr hlead_nn
    nlinarith
  have hrem_re : -R₀ ≤ rem.re := (neg_le_neg hrem).trans (neg_le_of_abs_le (Complex.abs_re_le_norm rem))
  have hsplit := sum_leading_split_local_sm c lead hlow Z
  change c lead / 2 * (Z lead).re - R₀ ≤ (∑ l : Fin m, (c l : ℂ) * Z l + rem).re
  rw [hsplit, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul]
  nlinarith

/-- The real part of a clock from above by its leading and later real parts. -/
private theorem ftSum_re_le_sm (c : Space m) (lead : Fin m) (hlow : ∀ l, l < lead → c l = 0) (Z : Fin m → ℂ)
    {rem : ℂ} {R₀ : ℝ} (hrem : ‖rem‖ ≤ R₀) (hZ : ∀ l, lead < l → 0 ≤ (Z l).re) :
    (∑ l : Fin m, (c l : ℂ) * Z l + rem).re ≤
      c lead * (Z lead).re + ∑ l ∈ Finset.univ.filter (lead < ·), |c l| * (Z l).re + R₀ := by
  classical
  have hsplit := sum_leading_split_local_sm c lead hlow Z
  rw [hsplit, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
  have h1 : ∑ l ∈ Finset.univ.filter (lead < ·), ((c l : ℂ) * Z l).re ≤
      ∑ l ∈ Finset.univ.filter (lead < ·), |c l| * (Z l).re := by
    apply Finset.sum_le_sum
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (hZ l hl)
  have h2 : rem.re ≤ R₀ := (Complex.re_le_norm rem).trans hrem
  linarith



/-! ### Library part QC: the cosine gap at the far fringe -/

/-- Off the straight sector the two leading phases differ by at most sixty degrees. -/
private theorem ftPhase_half_sm {s v θi θn Λi Λn e : ℝ} (hs : s = 1 ∨ s = -1) (hsv : 0 < s * v)
    (hΛn : 0 < Λn) (hΛ : Λn < Λi) (he : e ≤ 1 / 4)
    (hn : |θn - v * Λn| ≤ e * |v| * Λn)
    (hg : |(θi - θn) - v * (Λi - Λn)| ≤ e * |v| * (Λi - Λn))
    (hpi : |θi| < Real.pi / 2) (hvΛn : 4 * Real.pi / 15 < |v| * Λn) :
    1 / 2 ≤ Real.cos (θi - θn) := by
  have hv : |v| = s * v := by
    rcases hs with rfl | rfl
    · rw [one_mul] at hsv ⊢; exact abs_of_pos hsv
    · have : v < 0 := by linarith
      rw [abs_of_neg this]; ring
  have hsabs : ∀ x : ℝ, |s * x| = |x| := by
    intro x; rcases hs with rfl | rfl <;> simp
  have hslow : ∀ x : ℝ, -|x| ≤ s * x := by
    intro x; have := neg_abs_le (s * x); rw [hsabs] at this; exact this
  have hsup : ∀ x : ℝ, s * x ≤ |x| := by
    intro x; have := le_abs_self (s * x); rw [hsabs] at this; exact this
  have hcos_s : ∀ x : ℝ, Real.cos (s * x) = Real.cos x := by
    intro x; rcases hs with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  have hvpos : 0 < |v| := by rw [hv]; exact hsv
  have hgap0 : 0 < Λi - Λn := by linarith
  have hxn : (3 / 4 : ℝ) * |v| * Λn ≤ s * θn := by
    have h1 := hslow (θn - v * Λn)
    have h2 : s * θn = s * (θn - v * Λn) + (s * v) * Λn := by ring
    have h3 : e * |v| * Λn ≤ (1 / 4) * |v| * Λn :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hvpos.le) hΛn.le
    rw [h2, ← hv]; linarith
  have hxd : (3 / 4 : ℝ) * |v| * (Λi - Λn) ≤ s * θi - s * θn := by
    have h1 := hslow ((θi - θn) - v * (Λi - Λn))
    have h2 : s * θi - s * θn = s * ((θi - θn) - v * (Λi - Λn)) + (s * v) * (Λi - Λn) := by ring
    have h3 : e * |v| * (Λi - Λn) ≤ (1 / 4) * |v| * (Λi - Λn) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hvpos.le) hgap0.le
    rw [h2, ← hv]; linarith
  have hxi_up : s * θi < Real.pi / 2 := (hsup θi).trans_lt hpi
  have hd0 : 0 ≤ s * θi - s * θn := le_trans (by positivity) hxd
  have hd_up : s * θi - s * θn ≤ Real.pi / 3 := by
    have : (3 / 4 : ℝ) * (4 * Real.pi / 15) ≤ (3 / 4 : ℝ) * |v| * Λn := by
      have := mul_le_mul_of_nonneg_left hvΛn.le (by norm_num : (0 : ℝ) ≤ 3 / 4); linarith
    have hpi0 := Real.pi_pos
    linarith
  rw [← hcos_s (θi - θn), mul_sub, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hd0 (by linarith [Real.pi_pos]) hd_up

/-- The clock facts at a far fringe point of the leading band: the two clocks lie within a right angle and a quarter,
the cosine of `W` is at most `η / K₁` times that of `L`, the ratio is large and comparable to the bin modulus, and the
logarithmic sizes of the clocks are paid by `Re W`. Source: `08-mixed.tex:100–160,918–1006`. -/
private def SmallFringeClocks {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {Gt : MixedTreeCoefficients S} (κ : MixedSmallConstants g Gt) (K₁ η : ℝ) (x : ComplexSpace (n + k)) : Prop :=
  -(‖((fastChartData A).point x).1.1‖ * ‖((fastChartData A).point x).1.2‖ / 4) ≤
      (((fastChartData A).point x).1.1 * (starRingEnd ℂ) ((fastChartData A).point x).1.2).re ∧
    K₁ * ‖((fastChartData A).point x).1.2‖ * ((fastChartData A).point x).1.1.re ≤
      η * ‖((fastChartData A).point x).1.1‖ * ((fastChartData A).point x).1.2.re ∧
    K₁ ≤ ‖((fastChartData A).point x).1.1 / ((fastChartData A).point x).1.2‖ ∧
    K₁ * (Real.log (2 + ‖((fastChartData A).point x).1.1 / ((fastChartData A).point x).1.2‖) +
        Real.log (2 + ‖((fastChartData A).point x).1.2‖)) ≤ ((fastChartData A).point x).1.1.re ∧
    (31 / 33 : ℝ) * (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-(3 * κ.backgroundBound)) *
        binModulus (fastExtension D) g.ratioNode x ≤
      ‖((fastChartData A).point x).1.1 / ((fastChartData A).point x).1.2‖ ∧
    ‖((fastChartData A).point x).1.1 / ((fastChartData A).point x).1.2‖ ≤
      (33 / 31 : ℝ) * (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (3 * κ.backgroundBound) *
        binModulus (fastExtension D) g.ratioNode x ∧
    (‖((fastChartData A).point x).1.2‖ < (5 / 2 : ℝ) * ((fastChartData A).point x).1.2.re ∨
      ‖((fastChartData A).point x).1.1‖ * ‖((fastChartData A).point x).1.2‖ / 4 ≤
        (((fastChartData A).point x).1.1 * (starRingEnd ℂ) ((fastChartData A).point x).1.2).re)

set_option maxHeartbeats 4000000 in
/-- The fringe cosine gap: far ready fringe points of the leading band satisfy the clock facts `SmallFringeClocks` for
any fixed `K₁` and `η > 0`. Source: `08-mixed.tex:146–149,995–1001` (eq. mixed-cos-gap). -/
private theorem smallFringe_clock_gap {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {Gt : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g Gt) (K₁ η : ℝ) (hη : 0 < η) :
    ∀ (W : PacketRequest m n k b),
      2 + fastExtraWeight g ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus),
          ∃ (H : RateThreshold m),
            (∀ e ∈ H.comparisons, ChartComparison e) ∧
              ∀ (T : PacketTest F n b W),
                (∀ (sign : Bool) (j : Fin m), ∀ z ∈ (T.geometry.room sign j).domain, T.ordinary.value z ∈ κ.box) →
                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                    T.geometry.constant ≤ M →
                      T.geometry.bufferPower ≤ p →
                        T.geometry.polylogPower ≤ p →
                          (∀ (u : ℝ), T.geometry.error.value u ≤ ε.value u) →
                            ∀ (sign : Bool) (z : ℂ),
                              z ∈ (T.geometry.room sign (g.leadingNode 0)).fringe → H.Ready T.path z.re →
                                SmallFringeClocks g κ K₁ η (T.input z) := by
  intro W hw_extra M p ε
  let i : Fin m := g.leadingNode 0
  let n₀ : Fin m := g.leadingNode 1
  let kk : Fin m := g.ratioNode
  have hm : 0 < m := i.pos
  let last : Fin m := ⟨m - 1, by omega⟩
  have hi_lt_n : i < n₀ := by
    simpa [i, n₀, otherMixedClock] using g.dominant_earlier
  have hi_lt_k : i < kk := g.leading_lt_ratio
  let c₀ : Space m := g.clockRow 1
  let c₁ : Space m := g.clockRow 0
  let A₀ : ℝ := c₀ n₀
  let A₁ : ℝ := c₁ i
  have hA₀_pos : 0 < A₀ := g.leading_pos 1
  have hA₁_pos : 0 < A₁ := g.leading_pos 0
  have hlow₀ : ∀ l, l < n₀ → c₀ l = 0 := g.leading_before 1
  have hlow₁ : ∀ l, l < i → c₁ l = 0 := g.leading_before 0
  obtain ⟨R₀, hR₀1, hR₀⟩ := exists_clock_box_bound_local_sm κ
  let M' : ℝ := max M 1
  have hM'1 : 1 ≤ M' := le_max_right M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos hM'1
  let K' : ℝ := max K₁ 1
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hK₁K' : K₁ ≤ K' := le_max_left _ _
  let E' : ℝ := max (W.maximumJoinEpsilon i) 1
  have hE'1 : 1 ≤ E' := le_max_right _ _
  let Bk : ℝ := κ.backgroundBound
  let Sc₀ : ℝ := ∑ q : Fin m, |c₀ q|
  have hSc₀ : 0 ≤ Sc₀ := Finset.sum_nonneg (fun q _ => abs_nonneg _)
  let e₀ : ℝ := min (1 / 4) (A₀ / (2 * (1 + Sc₀)))
  have he₀_pos : 0 < e₀ := lt_min (by norm_num) (by positivity)
  have hvanishing : ∀ᶠ u : ℝ in atTop, ε.value u < e₀ :=
    ε.tends_zero.eventually (isOpen_Iio.mem_nhds he₀_pos)
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hvanishing
  obtain ⟨H_dom, hH_dom_chart, hH_dom⟩ :=
    chart_primary_dominance (n := n) (k := k) (b := b) (C := D) c₁ i hA₁_pos hlow₁ M' p ε
  let g₀ : ℝ := 2 + Real.log (max 1 (64 * (∑ q : Fin m, |c₀ q|) / A₀))
  let g₁b : ℝ := 2 + Real.log (max 1 (64 * (∑ q : Fin m, |c₁ q|) / A₁))
  let g₁ : ℝ := max g₁b (M' * (1 + 100 * K' * E' / η) + 2)
  let H_gap₀ : RateThreshold m := ⟨laterGapComparisons_local_sm m n₀ g₀⟩
  let H_gap₁ : RateThreshold m := ⟨laterGapComparisons_local_sm m i g₁⟩
  obtain ⟨x_buf, _, hx_buf⟩ := exp_div_one_add_pow_eventually_ge_local'_sm p (4 * R₀ / A₁)
  let Cc : ℝ := (33 / 31 : ℝ) * (A₁ / A₀) * Real.exp (3 * Bk)
  have hBk0 : 0 ≤ Bk := by
    have := κ.box_background _ κ.germ_mem_box i
    exact (norm_nonneg _).trans this
  have hCc_pos : 0 < Cc := by positivity
  let Clog : ℝ := Real.log (2 + Cc * Real.exp 1) + Real.log (2 + 2 * A₀ * Real.exp 1)
  have hClog0 : 0 ≤ Clog := by
    have h1 : 0 ≤ Real.log (2 + Cc * Real.exp 1) := Real.log_nonneg (by
      have : 0 < Cc * Real.exp 1 := by positivity
      linarith)
    have h2 : 0 ≤ Real.log (2 + 2 * A₀ * Real.exp 1) := Real.log_nonneg (by
      have : 0 < 2 * A₀ * Real.exp 1 := by positivity
      linarith)
    linarith
  obtain ⟨x_W, _, hx_W⟩ := exp_ge_mul_pow_eventually_local_sm (p + 1) (4 * K' * (2 + Clog) * 2 ^ p / A₁)
  obtain ⟨x_R, _, hx_R⟩ := exp_ge_mul_pow_eventually_local_sm (p + 1) (20 * Real.exp 1 * R₀ * M' / A₀)
  let x_i : ℝ := max (max (1 + Real.log (max 1 (64 * R₀ / A₁))) x_buf)
    (max x_W (10 * K' * E' * M' / η))
  let x_n : ℝ := max (1 + Real.log (max 1 (64 * R₀ / A₀))) x_R
  let x_k : ℝ := 1 + Real.log (max 1 (K' * ((33 / 31 : ℝ) * (A₀ / A₁) * Real.exp (3 * Bk))))
  let H_logs : RateThreshold m :=
    ⟨[(RateExpression.logarithm last, Real.exp u₀),
      (RateExpression.logarithm i, x_i),
      (RateExpression.logarithm n₀, x_n),
      (RateExpression.logarithm kk, x_k)]⟩
  have hH_logs_chart : ∀ e ∈ H_logs.comparisons, ChartComparison e := by
    intro e he
    simp only [H_logs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨last, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨n₀, rfl⟩
    · exact Or.inl ⟨kk, rfl⟩
  refine ⟨thresholdJoin H_dom (thresholdJoin H_gap₀ (thresholdJoin H_gap₁ H_logs)),
    thresholdJoin_comparisons hH_dom_chart
      (thresholdJoin_comparisons laterGapComparisons_chart_local_sm
        (thresholdJoin_comparisons laterGapComparisons_chart_local_sm hH_logs_chart)), ?_⟩
  intro T hbox hrooms hM hbuf hpoly herr sign z hzf hready
  simp only [ready_thresholdJoin] at hready
  rcases hready with ⟨hr_dom, hr_gap₀, hr_gap₁, hr_logs⟩
  have hz : z ∈ (T.geometry.room sign i).domain :=
    (BandRoom.fringe_subset_belowSide _).trans (BandRoom.belowSide_subset_domain _) hzf
  let G := T.geometry
  let B := G.determination sign i
  let u := z.re
  have hji : i ≤ i := le_rfl
  have hjn : i ≤ n₀ := hi_lt_n.le
  have hjk : i ≤ kk := hi_lt_k.le
  have hroomstart : (G.room sign i).start < u := hz.1
  have hcommon : G.commonStart < u := by
    rw [← G.common_start sign i]
    exact hroomstart
  have hpathstart : T.path.start < u := lt_of_le_of_lt G.path_start hcommon
  have hready_last : Real.exp u₀ ≤ T.path.referenceLog last u :=
    hr_logs (RateExpression.logarithm last, Real.exp u₀) (by simp [H_logs])
  have hlast_eq : T.path.smallestNode = last := by
    apply Fin.ext
    have := T.path.smallest_last
    dsimp [last]
    omega
  rw [← hlast_eq, T.path.smallest_log u hpathstart] at hready_last
  have hu₀_le : u₀ ≤ u := Real.exp_le_exp.mp hready_last
  have herror_e₀ : G.error.value u ≤ e₀ := (herr u).trans (hu₀ u hu₀_le).le
  have herror_quarter : G.error.value u ≤ (1 / 4 : ℝ) := herror_e₀.trans (min_le_left _ _)
  have herror_one : G.error.value u ≤ 1 := herror_quarter.trans (by norm_num)
  have herror0 : 0 ≤ G.error.value u := G.error.nonnegative _
  have hready_i : x_i ≤ T.path.referenceLog i u :=
    hr_logs (RateExpression.logarithm i, x_i) (by simp [H_logs])
  have hready_n : x_n ≤ T.path.referenceLog n₀ u :=
    hr_logs (RateExpression.logarithm n₀, x_n) (by simp [H_logs])
  have hready_k : x_k ≤ T.path.referenceLog kk u :=
    hr_logs (RateExpression.logarithm kk, x_k) (by simp [H_logs])
  have hgap₀ := ready_laterGapComparisons_local_sm hr_gap₀
  have hgap₁ := ready_laterGapComparisons_local_sm hr_gap₁
  have hgap₁b : ∀ l : Fin m, i < l → g₁b ≤ T.path.referenceLog i u - T.path.referenceLog l u :=
    fun l hl => (le_max_left _ _).trans (hgap₁ l hl)
  let L_clk : ℂ := ((fastChartData A).point (T.input z)).1.2
  let W_clk : ℂ := ((fastChartData A).point (T.input z)).1.1
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  have hbg : ∀ l, B.background z l = (fastExtension D).background (T.ordinary.value z) l :=
    hrooms.1 sign i z hz
  have hscale_eq : ∀ l, flagScales (fastExtension D) (T.input z) l = B.scale l z :=
    fun l => flagScales_input_eq_scale (fastExtension D) T hz hbg l
  let rem₀ : ℂ := ((fastChartData A).clock 1).value (T.ordinary.value z)
  let rem₁ : ℂ := ((fastChartData A).clock 0).value (T.ordinary.value z)
  have hL_clk_eq : L_clk = ∑ l : Fin m, (c₀ l : ℂ) * B.scale l z + rem₀ := by
    dsimp [L_clk, MixedChartData.point, flagComplexClock, rem₀]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 1, hscale_eq l]
    rfl
  have hW_clk_eq : W_clk = ∑ l : Fin m, (c₁ l : ℂ) * B.scale l z + rem₁ := by
    dsimp [W_clk, MixedChartData.point, flagComplexClock, rem₁]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 0, hscale_eq l]
    rfl
  have hw_box : T.ordinary.value z ∈ κ.box := hbox sign i z hz
  have hw_cb2 : T.ordinary.value z ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_sub hw_box).2)
  have hrem₀_norm : ‖rem₀‖ ≤ R₀ := hR₀ _ hw_cb2 1
  have hrem₁_norm : ‖rem₁‖ ≤ R₀ := hR₀ _ hw_cb2 0
  have hxi_norm : 1 + Real.log (max 1 (64 * R₀ / A₁)) ≤ T.path.referenceLog i u :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hready_i
  have hxn_norm : 1 + Real.log (max 1 (64 * R₀ / A₀)) ≤ T.path.referenceLog n₀ u :=
    (le_max_left _ _).trans hready_n
  have hL_approx : ‖L_clk - (A₀ : ℂ) * B.scale n₀ z‖ ≤
      (1 / 32 : ℝ) * ‖(A₀ : ℂ) * B.scale n₀ z‖ := by
    rw [hL_clk_eq]
    exact clock_norm_approx_local_sm G hjn hz herror_one hA₀_pos hlow₀ hrem₀_norm hxn_norm hgap₀
  have hW_approx : ‖W_clk - (A₁ : ℂ) * B.scale i z‖ ≤
      (1 / 32 : ℝ) * ‖(A₁ : ℂ) * B.scale i z‖ := by
    rw [hW_clk_eq]
    exact clock_norm_approx_local_sm G hji hz herror_one hA₁_pos hlow₁ hrem₁_norm hxi_norm hgap₁b
  -- reference logarithms and rates
  have href_i : 1 < T.path.referenceLog i u := G.reference_positive sign i i u hroomstart
  have href_n : 1 < T.path.referenceLog n₀ u := G.reference_positive sign i n₀ u hroomstart
  have href_k : 1 < T.path.referenceLog kk u := G.reference_positive sign i kk u hroomstart
  have hΛn_pos : 0 < T.path.rate n₀ u :=
    lt_of_lt_of_le (div_pos (by linarith) G.constant_positive)
      (G.real_rate_bounds sign i n₀ u hroomstart).1
  have hΛ_lt : T.path.rate n₀ u < T.path.rate i u :=
    G.real_rate_order sign i i n₀ u hroomstart hi_lt_n
  have hΛi_pos : 0 < T.path.rate i u := lt_trans hΛn_pos hΛ_lt
  have hM_le : G.constant ≤ M' := hM.trans (le_max_left M 1)
  -- the phases
  have hθi : (B.logarithm i z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    retained_phase_principal_on_band_sm G hji hz herror_quarter
  have hθn : (B.logarithm n₀ z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    retained_phase_principal_on_band_sm G hjn hz herror_quarter
  have habs_of_Ioo : ∀ θ : ℝ, θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) → |θ| < Real.pi / 2 :=
    fun θ hθ => abs_lt.mpr hθ
  have hsign : lateralSign sign = 1 ∨ lateralSign sign = -1 := by
    cases sign <;> simp [lateralSign]
  have hsv : 0 < lateralSign sign * z.im := by
    have h1 : (G.room sign i).good z.re - (G.room sign i).collarWidth z.re < signedHeight sign z := hzf.2.1
    have h2 := (G.room sign i).collar_small z.re hroomstart
    change 0 < signedHeight sign z
    linarith [h2.1, h2.2]
  have hphase := ftPhase_gap_sm hsign hsv hΛn_pos hΛ_lt herror0 herror_quarter
    (G.angular_imaginary sign i i z hji hz) (G.angular_imaginary sign i n₀ z hjn hz)
    (by have h := G.angular_gap sign i i n₀ z hji hi_lt_n hz; rw [Complex.sub_im] at h; exact h)
    (habs_of_Ioo _ hθi) (habs_of_Ioo _ hθn)
  obtain ⟨hcos_diff, hcos_n⟩ := hphase
  -- fact 1: the half-plane product
  have hfact1 : -(‖W_clk‖ * ‖L_clk‖ / 4) ≤ (W_clk * (starRingEnd ℂ) L_clk).re :=
    neg_quarter_le_re_mul_conj_of_near_exp hA₁_pos hA₀_pos hW_approx hL_approx hcos_diff
  -- the tie and the ratio modulus
  have hz_det : z ∈ B.domain := G.domain_inside sign i hz
  have htie := ftLog_tie_sm B hz_det (g.leading_dependent 0) (g.leading_dependent 1) g.ratio_dependent
    g.log_row_tie
  have hbgB : ∀ l, ‖B.background z l‖ ≤ Bk := fun l => by
    rw [hbg l]; exact κ.box_background _ hw_box l
  have htie_re : |(B.logarithm i z - B.logarithm n₀ z - B.logarithm kk z).re| ≤ 3 * Bk := by
    rw [htie]
    refine (Complex.abs_re_le_norm _).trans ?_
    have h1 := norm_sub_le (B.background z i - B.background z n₀) (B.background z kk)
    have h2 := norm_sub_le (B.background z i) (B.background z n₀)
    linarith [hbgB i, hbgB n₀, hbgB kk]
  have hratio := norm_div_near_exp_bounds hA₁_pos hA₀_pos hW_approx hL_approx htie_re
  have hbinmod : binModulus (fastExtension D) g.ratioNode (T.input z) = Real.exp (B.logarithm kk z).re := by
    show ‖flagScales (fastExtension D) (T.input z) kk‖ = _
    rw [hscale_eq kk]
    show ‖Complex.exp (B.logarithm kk z)‖ = _
    rw [Complex.norm_exp]
  have hA_eq₁ : A₁ = g.leadingCoeff 0 := rfl
  have hA_eq₀ : A₀ = g.leadingCoeff 1 := rfl
  -- angular-real bounds
  have hre_i_upper : (B.logarithm i z).re ≤ T.path.referenceLog i u + 1 := by
    have := (abs_le.mp (G.angular_real sign i i z hji hz)).2
    linarith
  have hre_n_lower : T.path.referenceLog n₀ u - 1 ≤ (B.logarithm n₀ z).re := by
    have := (abs_le.mp (G.angular_real sign i n₀ z hjn hz)).1
    linarith
  have hre_n_upper : (B.logarithm n₀ z).re ≤ T.path.referenceLog n₀ u + 1 := by
    have := (abs_le.mp (G.angular_real sign i n₀ z hjn hz)).2
    linarith
  have hre_k_lower : T.path.referenceLog kk u - 1 ≤ (B.logarithm kk z).re := by
    have := (abs_le.mp (G.angular_real sign i kk z hjk hz)).1
    linarith
  have hre_k_upper : (B.logarithm kk z).re ≤ T.path.referenceLog kk u + 1 := by
    have := (abs_le.mp (G.angular_real sign i kk z hjk hz)).2
    linarith
  have hgap_ik : 0 ≤ T.path.referenceLog i u - T.path.referenceLog kk u := by
    have := hgap₁b kk hi_lt_k
    have : 0 ≤ g₁b := by
      have : 0 ≤ Real.log (max 1 (64 * (∑ q : Fin m, |c₁ q|) / A₁)) := Real.log_nonneg (le_max_left _ _)
      linarith
    linarith
  have hgap_in : 0 ≤ T.path.referenceLog i u - T.path.referenceLog n₀ u := by
    have := hgap₁b n₀ hi_lt_n
    have : 0 ≤ g₁b := by
      have : 0 ≤ Real.log (max 1 (64 * (∑ q : Fin m, |c₁ q|) / A₁)) := Real.log_nonneg (le_max_left _ _)
      linarith
    linarith
  -- fact 3: the ratio is large
  have hfact3 : K₁ ≤ ‖W_clk / L_clk‖ := by
    have hmax_pos : 0 < max 1 (K' * ((33 / 31 : ℝ) * (A₀ / A₁) * Real.exp (3 * Bk))) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    have hk_exp : K' * ((33 / 31 : ℝ) * (A₀ / A₁) * Real.exp (3 * Bk)) ≤
        Real.exp (B.logarithm kk z).re := by
      refine (le_max_right 1 _).trans ?_
      rw [← Real.exp_log hmax_pos]
      exact Real.exp_le_exp.mpr (by dsimp [x_k] at hready_k; linarith)
    have hlow := hratio.1
    have hkey : K' ≤ (31 / 33 : ℝ) * (A₁ / A₀) * Real.exp (-(3 * Bk)) * Real.exp (B.logarithm kk z).re := by
      have hpos : 0 < (31 / 33 : ℝ) * (A₁ / A₀) * Real.exp (-(3 * Bk)) := by positivity
      have h1 : (31 / 33 : ℝ) * (A₁ / A₀) * Real.exp (-(3 * Bk)) *
          (K' * ((33 / 31 : ℝ) * (A₀ / A₁) * Real.exp (3 * Bk))) = K' := by
        have hE := Real.exp_pos (3 * Bk)
        rw [Real.exp_neg]
        first | (field_simp; done) | (field_simp; ring)
      calc K' = _ := h1.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hk_exp hpos.le
    linarith
  -- the real part of W from below (dominance) and the buffer
  have hside_w : 2 + 4 * ∑ l : Fin m, |if l = i then 0 else c₁ l / c₁ i| ≤ G.sideWeight := by
    have hextra := charge_sideWeight_le_fastExtraWeight_local_sm g
    linarith [hw_extra, T.side_weight_guard]
  have hdom_i : c₁ i / 2 * (B.scale i z).re ≤
      (∑ l : Fin m, (c₁ l : ℂ) * B.scale l z).re :=
    hH_dom ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside_w hM_le
      hbuf hpoly herr sign i z hji hz hr_dom
  let ℓ_i : ℝ := T.path.referenceLog i u
  have hxbuf_le : x_buf ≤ ℓ_i := ((le_max_right _ _).trans (le_max_left _ _)).trans hready_i
  have hbuf_pow_le : (1 + ℓ_i) ^ G.bufferPower ≤ (1 + ℓ_i) ^ p :=
    pow_le_pow_right₀ (by linarith [href_i]) hbuf
  have hscale_i_buf : Real.exp ℓ_i / (1 + ℓ_i) ^ p ≤ (B.scale i z).re := by
    have hden_pos : 0 < (1 + ℓ_i) ^ G.bufferPower := pow_pos (by linarith [href_i]) _
    calc
      Real.exp ℓ_i / (1 + ℓ_i) ^ p ≤ Real.exp ℓ_i / (1 + ℓ_i) ^ G.bufferPower :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hbuf_pow_le
      _ = T.path.scale i u / (1 + ℓ_i) ^ G.bufferPower := rfl
      _ ≤ (B.scale i z).re := G.retained_buffer sign i i z hji hz
  have hR₀_le_scale : 4 * R₀ / A₁ ≤ (B.scale i z).re :=
    (hx_buf ℓ_i hxbuf_le).trans hscale_i_buf
  have hR₀_quarter : R₀ ≤ A₁ / 4 * (B.scale i z).re := by
    have := (div_le_iff₀ hA₁_pos).mp hR₀_le_scale
    linarith
  have hW_re_lower : A₁ / 4 * (B.scale i z).re ≤ W_clk.re := by
    have hrem₁_re : -R₀ ≤ rem₁.re :=
      (neg_le_neg hrem₁_norm).trans (neg_le_of_abs_le (Complex.abs_re_le_norm rem₁))
    have hW_re_eq : W_clk.re = (∑ l : Fin m, (c₁ l : ℂ) * B.scale l z).re + rem₁.re := by
      rw [hW_clk_eq, Complex.add_re]
    have hc₁_eq : c₁ i = A₁ := rfl
    linarith [hdom_i, hrem₁_re, hR₀_quarter, hc₁_eq]
  have hA₁_exp_le : A₁ * Real.exp ℓ_i ≤ 4 * (1 + ℓ_i) ^ p * W_clk.re := by
    have hden_pos : 0 < (1 + ℓ_i) ^ p := pow_pos (by linarith [href_i]) _
    have h1 : A₁ / 4 * (Real.exp ℓ_i / (1 + ℓ_i) ^ p) ≤ W_clk.re :=
      (mul_le_mul_of_nonneg_left hscale_i_buf (by positivity)).trans hW_re_lower
    have h2 : A₁ / 4 * (Real.exp ℓ_i / (1 + ℓ_i) ^ p) * (1 + ℓ_i) ^ p = A₁ / 4 * Real.exp ℓ_i := by
      first | (field_simp; done) | (field_simp; ring)
    have h3 := mul_le_mul_of_nonneg_right h1 hden_pos.le
    rw [h2] at h3
    linarith
  have hWre_nn : 0 ≤ W_clk.re := by
    have : 0 ≤ (B.scale i z).re := (div_pos (Real.exp_pos ℓ_i)
      (pow_pos (by linarith [href_i] : (0 : ℝ) < 1 + ℓ_i) p)).le.trans hscale_i_buf
    exact (mul_nonneg (by positivity) this).trans hW_re_lower
  -- fact 4: the logarithmic sizes
  have hfact4 : K₁ * (Real.log (2 + ‖W_clk / L_clk‖) + Real.log (2 + ‖L_clk‖)) ≤ W_clk.re := by
    have hE1 : 1 ≤ Real.exp ℓ_i := Real.one_le_exp (by linarith [href_i])
    have hc_up : ‖W_clk / L_clk‖ ≤ Cc * Real.exp 1 * Real.exp ℓ_i := by
      have h1 := hratio.2
      have h2 : Real.exp (B.logarithm kk z).re ≤ Real.exp 1 * Real.exp ℓ_i := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc ‖W_clk / L_clk‖ ≤ _ := h1
        _ ≤ (33 / 31 : ℝ) * (A₁ / A₀) * Real.exp (3 * Bk) * (Real.exp 1 * Real.exp ℓ_i) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Cc * Real.exp 1 * Real.exp ℓ_i := by dsimp [Cc]; ring
    have hL_up : ‖L_clk‖ ≤ 2 * A₀ * Real.exp 1 * Real.exp ℓ_i := by
      have hnorm : ‖(A₀ : ℂ) * B.scale n₀ z‖ = A₀ * Real.exp (B.logarithm n₀ z).re := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₀_pos.le]
        simp [B, BandDetermination.scale, Complex.norm_exp]
      have h1 := norm_le_insert' L_clk ((A₀ : ℂ) * B.scale n₀ z)
      have hLa := hL_approx
      rw [hnorm] at h1 hLa
      have h2 : Real.exp (B.logarithm n₀ z).re ≤ Real.exp 1 * Real.exp ℓ_i := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [ℓ_i]; linarith)
      have h4 : A₀ * Real.exp (B.logarithm n₀ z).re ≤ A₀ * (Real.exp 1 * Real.exp ℓ_i) :=
        mul_le_mul_of_nonneg_left h2 hA₀_pos.le
      have h5 : 0 ≤ A₀ * (Real.exp 1 * Real.exp ℓ_i) := by positivity
      linarith
    have hlogc : Real.log (2 + ‖W_clk / L_clk‖) ≤ Real.log (2 + Cc * Real.exp 1) + ℓ_i := by
      rw [← Real.log_exp ℓ_i, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      apply Real.log_le_log (by positivity)
      have he : (2 + Cc * Real.exp 1) * Real.exp ℓ_i = 2 * Real.exp ℓ_i + Cc * Real.exp 1 * Real.exp ℓ_i := by ring
      rw [he]; linarith
    have hlogL : Real.log (2 + ‖L_clk‖) ≤ Real.log (2 + 2 * A₀ * Real.exp 1) + ℓ_i := by
      rw [← Real.log_exp ℓ_i, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      apply Real.log_le_log (by positivity)
      have he : (2 + 2 * A₀ * Real.exp 1) * Real.exp ℓ_i = 2 * Real.exp ℓ_i + 2 * A₀ * Real.exp 1 * Real.exp ℓ_i := by ring
      rw [he]; linarith
    have hxW : x_W ≤ ℓ_i := ((le_max_left _ _).trans (le_max_right _ _)).trans hready_i
    have hmain := ftLogs_le_re_sm (le_of_lt href_i) (by linarith : (0 : ℝ) ≤ K') hClog0 hA₁_pos
      (hx_W ℓ_i hxW) hA₁_exp_le
    have hsum_le : Real.log (2 + ‖W_clk / L_clk‖) + Real.log (2 + ‖L_clk‖) ≤ 2 * ℓ_i + Clog := by
      dsimp [Clog]; linarith
    have hsum_nn : 0 ≤ Real.log (2 + ‖W_clk / L_clk‖) + Real.log (2 + ‖L_clk‖) := by
      have h1 : 0 ≤ Real.log (2 + ‖W_clk / L_clk‖) := Real.log_nonneg (by linarith [norm_nonneg (W_clk / L_clk)])
      have h2 : 0 ≤ Real.log (2 + ‖L_clk‖) := Real.log_nonneg (by linarith [norm_nonneg L_clk])
      linarith
    rcases le_or_gt K₁ 0 with hK0 | hK0
    · have : K₁ * (Real.log (2 + ‖W_clk / L_clk‖) + Real.log (2 + ‖L_clk‖)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hK0 hsum_nn
      linarith
    · calc K₁ * (Real.log (2 + ‖W_clk / L_clk‖) + Real.log (2 + ‖L_clk‖)) ≤ K' * (2 * ℓ_i + Clog) :=
            mul_le_mul hK₁K' hsum_le hsum_nn (by linarith)
        _ ≤ W_clk.re := hmain
  -- the cosine of W
  have hcos_i : Real.cos (B.logarithm i z).im ≤ 2 * G.epsilon i / T.path.rate i u :=
    fringe_cos_phase_le G hzf herror_quarter hθi
  have hεi_pos : 0 < G.epsilon i := G.epsilon_positive i
  have hεi_le : G.epsilon i ≤ E' := (T.join_epsilon_guard i).trans (le_max_left _ _)
  have hW_re_upper : W_clk.re ≤ (3 / 2 : ℝ) * A₁ * (B.scale i z).re := by
    have hZnn : ∀ l, i < l → 0 ≤ (B.scale l z).re := by
      intro l hl
      have href := G.reference_positive sign i l u hroomstart
      have hden : 0 < (1 + T.path.referenceLog l u) ^ G.bufferPower := pow_pos (by linarith) _
      exact (div_pos (Real.exp_pos _) hden).le.trans (G.retained_buffer sign i l z hl.le hz)
    have h1 := ftSum_re_le_sm c₁ i hlow₁ (fun l => B.scale l z) hrem₁_norm hZnn
    have hW1 : max 1 (1 / 1) * (2 + fastExtraWeight g) ≤ W.minimumSideWeight := by
      simpa using hw_extra
    have h2 := fastSideWeight_later_scales_bound_sm g one_pos one_pos hW1 T hzf hbg
    simp only [hscale_eq] at h2
    have h2' : ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |c₁ l| * (B.scale l z).re ≤
        1 / (4 * 1) * A₁ * (B.scale i z).re := h2
    have h1' : W_clk.re ≤ A₁ * (B.scale i z).re +
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |c₁ l| * (B.scale l z).re + R₀ := by
      rw [hW_clk_eq]; exact h1
    linarith
  have hcW : W_clk.re ≤ 2 * (2 * G.epsilon i / T.path.rate i u) * ‖W_clk‖ :=
    ftCosW_le_sm hA₁_pos hW_approx hW_re_upper hcos_i (by positivity)
  have hang_n : |(B.logarithm n₀ z).im - z.im * T.path.rate n₀ u| ≤
      (1 / 4 : ℝ) * |z.im| * T.path.rate n₀ u := by
    have h := G.angular_imaginary sign i n₀ z hjn hz
    calc
      |(B.logarithm n₀ z).im - z.im * T.path.rate n₀ u| ≤
          G.error.value u * |z.im| * T.path.rate n₀ u := h
      _ = G.error.value u * (|z.im| * T.path.rate n₀ u) := by ring
      _ ≤ (1 / 4 : ℝ) * (|z.im| * T.path.rate n₀ u) :=
        mul_le_mul_of_nonneg_right herror_quarter (mul_nonneg (abs_nonneg _) hΛn_pos.le)
      _ = (1 / 4 : ℝ) * |z.im| * T.path.rate n₀ u := by ring
  have hang_i : |(B.logarithm i z).im - z.im * T.path.rate i u| ≤
      (1 / 4 : ℝ) * |z.im| * T.path.rate i u := by
    have h := G.angular_imaginary sign i i z hji hz
    calc
      |(B.logarithm i z).im - z.im * T.path.rate i u| ≤
          G.error.value u * |z.im| * T.path.rate i u := h
      _ = G.error.value u * (|z.im| * T.path.rate i u) := by ring
      _ ≤ (1 / 4 : ℝ) * (|z.im| * T.path.rate i u) :=
        mul_le_mul_of_nonneg_right herror_quarter (mul_nonneg (abs_nonneg _) hΛi_pos.le)
      _ = (1 / 4 : ℝ) * |z.im| * T.path.rate i u := by ring
  -- fact 7: off the straight sector the clocks are within sixty degrees
  have hfact7 : ‖L_clk‖ < (5 / 2 : ℝ) * L_clk.re ∨
      ‖W_clk‖ * ‖L_clk‖ / 4 ≤ (W_clk * (starRingEnd ℂ) L_clk).re := by
    by_cases hstraight : ‖L_clk‖ < (5 / 2 : ℝ) * L_clk.re
    · exact Or.inl hstraight
    · right
      obtain ⟨hvΛ_lower, _⟩ :=
        not_straight_phase_and_angle_strong_sm hA₁_pos hA₀_pos hW_approx hL_approx
          (le_of_not_gt hstraight) hθi hθn hΛn_pos hΛ_lt hang_n hang_i
      have hhalf := ftPhase_half_sm hsign hsv hΛn_pos hΛ_lt herror_quarter
        (G.angular_imaginary sign i n₀ z hjn hz)
        (by have h := G.angular_gap sign i i n₀ z hji hi_lt_n hz; rw [Complex.sub_im] at h; exact h)
        (habs_of_Ioo _ hθi) hvΛ_lower
      exact quarter_le_re_mul_conj_of_near_exp hA₁_pos hA₀_pos hW_approx hL_approx hhalf
  -- fact 2: the cosine gap
  have hfact2 : K₁ * ‖L_clk‖ * W_clk.re ≤ η * ‖W_clk‖ * L_clk.re := by
    have hK'case : K' * ‖L_clk‖ * W_clk.re ≤ η * ‖W_clk‖ * L_clk.re := by
      by_cases hstraight : ‖L_clk‖ < (5 / 2 : ℝ) * L_clk.re
      · have hq : (2 : ℝ) * ‖L_clk‖ ≤ 5 * L_clk.re := by linarith
        refine ftGap_final_sm (by linarith) hη.le hcW hq ?_
        -- Λ_i ≥ 10 K' E' / η
        have hxΛ : 10 * K' * E' * M' / η ≤ ℓ_i := ((le_max_right _ _).trans (le_max_right _ _)).trans hready_i
        have hrb := (G.real_rate_bounds sign i i u hroomstart).1
        have hΛi_ge : ℓ_i / M' ≤ T.path.rate i u :=
          (div_le_div_of_nonneg_left (by linarith [href_i]) G.constant_positive hM_le).trans hrb
        have hΛi_ge' : 10 * K' * E' / η ≤ T.path.rate i u := by
          refine le_trans ?_ hΛi_ge
          rw [le_div_iff₀ hM'_pos]
          have : 10 * K' * E' / η * M' = 10 * K' * E' * M' / η := by ring
          linarith
        rw [show 10 * K' * (2 * G.epsilon i / T.path.rate i u) = 20 * K' * G.epsilon i / T.path.rate i u by ring,
          div_le_iff₀ hΛi_pos]
        have h1 : 20 * K' * G.epsilon i ≤ 20 * K' * E' := mul_le_mul_of_nonneg_left hεi_le (by linarith)
        have h2 : 10 * K' * E' ≤ η * T.path.rate i u := by
          have := (div_le_iff₀ hη).mp hΛi_ge'; linarith
        linarith
      · have hnot_straight : (5 / 2 : ℝ) * L_clk.re ≤ ‖L_clk‖ := le_of_not_gt hstraight
        obtain ⟨hvΛ_lower, _⟩ :=
          not_straight_phase_and_angle_strong_sm hA₁_pos hA₀_pos hW_approx hL_approx
            hnot_straight hθi hθn hΛn_pos hΛ_lt hang_n hang_i
        -- the rate gap
        have hgapΛ : 1 + 100 * K' * E' / η ≤ T.path.rate i u - T.path.rate n₀ u := by
          have hrg := (G.real_gap_bounds sign i i n₀ u hroomstart hi_lt_n).1
          have hg1 : M' * (1 + 100 * K' * E' / η) + 2 ≤ ℓ_i - T.path.referenceLog n₀ u :=
            (le_max_right _ _).trans (hgap₁ n₀ hi_lt_n)
          have hpos : 0 ≤ ℓ_i - T.path.referenceLog n₀ u := by linarith [hgap_in]
          have h1 : (ℓ_i - T.path.referenceLog n₀ u) / M' ≤ T.path.rate i u - T.path.rate n₀ u :=
            (div_le_div_of_nonneg_left hpos G.constant_positive hM_le).trans hrg
          have h2 : 1 + 100 * K' * E' / η ≤ (ℓ_i - T.path.referenceLog n₀ u) / M' := by
            rw [le_div_iff₀ hM'_pos]; linarith
          linarith
        obtain ⟨hcq, hq_low⟩ := ftNonStraight_q_sm hη hΛn_pos hΛ_lt hvΛ_lower hgapΛ hεi_le
          (by linarith) (by linarith)
        set q : ℝ := (3 / 8 : ℝ) * |z.im| * (T.path.rate i u - T.path.rate n₀ u) with hq_def
        have hq0 : 0 ≤ q := le_trans (div_nonneg zero_le_one (by linarith)) hq_low
        -- the real part of L from below
        have herr₀ : G.error.value z.re * (∑ q : Fin m, |c₀ q|) ≤ c₀ n₀ / 2 := by
          have h1 : G.error.value u ≤ A₀ / (2 * (1 + Sc₀)) := herror_e₀.trans (min_le_right _ _)
          have h2 : G.error.value u * Sc₀ ≤ A₀ / (2 * (1 + Sc₀)) * Sc₀ :=
            mul_le_mul_of_nonneg_right h1 hSc₀
          have h3 : A₀ / (2 * (1 + Sc₀)) * Sc₀ ≤ A₀ / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          change G.error.value u * Sc₀ ≤ A₀ / 2
          linarith
        have hLre : A₀ / 2 * (B.scale n₀ z).re - R₀ ≤ L_clk.re := by
          have h := fringe_clock_re_lower_later_sm G hi_lt_n hzf hA₀_pos hlow₀ herr₀ hrem₀_norm
          rw [hL_clk_eq]; exact h
        have hR₀q : R₀ ≤ A₀ / 4 * Real.exp (B.logarithm n₀ z).re * q := by
          have hΛn_le : T.path.rate n₀ u ≤ M' * T.path.referenceLog n₀ u ^ (p + 1) := by
            have hrb := (G.real_rate_bounds sign i n₀ u hroomstart).2
            have hlog_pos : 0 < Real.log (T.path.referenceLog n₀ u) := Real.log_pos href_n
            have hpow1 : (1 + Real.log (T.path.referenceLog n₀ u)) ^ G.polylogPower ≤
                (1 + Real.log (T.path.referenceLog n₀ u)) ^ p := pow_le_pow_right₀ (by linarith) hpoly
            have hlog_le : 1 + Real.log (T.path.referenceLog n₀ u) ≤ T.path.referenceLog n₀ u := by
              linarith [Real.log_le_sub_one_of_pos (show 0 < T.path.referenceLog n₀ u by linarith)]
            have hpow2 : (1 + Real.log (T.path.referenceLog n₀ u)) ^ p ≤ T.path.referenceLog n₀ u ^ p :=
              pow_le_pow_left₀ (by linarith) hlog_le p
            calc
              T.path.rate n₀ u ≤ G.constant * T.path.referenceLog n₀ u *
                  (1 + Real.log (T.path.referenceLog n₀ u)) ^ G.polylogPower := hrb
              _ ≤ M' * T.path.referenceLog n₀ u * (1 + Real.log (T.path.referenceLog n₀ u)) ^ G.polylogPower := by
                gcongr
              _ ≤ M' * T.path.referenceLog n₀ u * T.path.referenceLog n₀ u ^ p :=
                mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (by positivity)
              _ = M' * T.path.referenceLog n₀ u ^ (p + 1) := by rw [pow_succ']; ring
          have hxR : x_R ≤ T.path.referenceLog n₀ u := (le_max_right _ _).trans hready_n
          have hR := hx_R _ hxR
          have hexpn : Real.exp (T.path.referenceLog n₀ u) ≤ Real.exp 1 * Real.exp (B.logarithm n₀ z).re := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          -- 16 R₀ Λ_n ≤ A₀ e^{ρ_n}
          have h16 : 20 * R₀ * T.path.rate n₀ u ≤ A₀ * Real.exp (B.logarithm n₀ z).re := by
            have h1 : 20 * R₀ * T.path.rate n₀ u ≤ 20 * R₀ * (M' * T.path.referenceLog n₀ u ^ (p + 1)) :=
              mul_le_mul_of_nonneg_left hΛn_le (by positivity)
            have h2 : 20 * R₀ * (M' * T.path.referenceLog n₀ u ^ (p + 1)) =
                A₀ / Real.exp 1 * (20 * Real.exp 1 * R₀ * M' / A₀ * T.path.referenceLog n₀ u ^ (p + 1)) := by
              have := Real.exp_pos 1
              first | (field_simp; done) | (field_simp; ring)
            have h3 : A₀ / Real.exp 1 * (20 * Real.exp 1 * R₀ * M' / A₀ * T.path.referenceLog n₀ u ^ (p + 1)) ≤
                A₀ / Real.exp 1 * Real.exp (T.path.referenceLog n₀ u) :=
              mul_le_mul_of_nonneg_left hR (by positivity)
            have h4 : A₀ / Real.exp 1 * Real.exp (T.path.referenceLog n₀ u) ≤
                A₀ / Real.exp 1 * (Real.exp 1 * Real.exp (B.logarithm n₀ z).re) :=
              mul_le_mul_of_nonneg_left hexpn (by positivity)
            have h5 : A₀ / Real.exp 1 * (Real.exp 1 * Real.exp (B.logarithm n₀ z).re) =
                A₀ * Real.exp (B.logarithm n₀ z).re := by
              have := Real.exp_pos 1
              first | (field_simp; done) | (field_simp; ring)
            linarith
          have hq1 : 1 / (5 * T.path.rate n₀ u) ≤ q := hq_low
          have hstep : R₀ ≤ A₀ / 4 * Real.exp (B.logarithm n₀ z).re * (1 / (5 * T.path.rate n₀ u)) := by
            have he : A₀ / 4 * Real.exp (B.logarithm n₀ z).re * (1 / (5 * T.path.rate n₀ u)) =
                A₀ * Real.exp (B.logarithm n₀ z).re / (20 * T.path.rate n₀ u) := by ring
            rw [he, le_div_iff₀ (by linarith)]
            linarith
          exact hstep.trans (mul_le_mul_of_nonneg_left hq1 (by positivity))
        have hcL : q * ‖L_clk‖ ≤ 5 * L_clk.re :=
          ftCosL_ge_sm hA₀_pos hL_approx hLre hcos_n hR₀q hq0
        exact ftGap_final_sm (by linarith) hη.le hcW hcL hcq
    have hLn : 0 ≤ ‖L_clk‖ * W_clk.re := mul_nonneg (norm_nonneg _) hWre_nn
    calc K₁ * ‖L_clk‖ * W_clk.re = K₁ * (‖L_clk‖ * W_clk.re) := by ring
      _ ≤ K' * (‖L_clk‖ * W_clk.re) := mul_le_mul_of_nonneg_right hK₁K' hLn
      _ = K' * ‖L_clk‖ * W_clk.re := by ring
      _ ≤ _ := hK'case
  -- assemble
  refine ⟨hfact1, hfact2, hfact3, hfact4, ?_, ?_, hfact7⟩
  · rw [hbinmod]; exact hratio.1
  · rw [hbinmod]; exact hratio.2



/-! ### Library part QD: the transition at points near a fringe clock pair -/

end SmallFringeLibrary

section SmallBallLibrary

/-! ### Library part UB: ball motion, the bin range and the cover clocks (mirrors of leaf 1 and of
`fastCentral_cover_clocks`, dominance 0) -/

private theorem flagScaleVector_fixed_smb (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  classical
  unfold flagScaleVector
  funext i
  let T := flagScaleStep F B X
  have hcoord : ∀ μ v, ∀ hv : v < m, m - v = μ → ∀ d, μ ≤ d →
      (T^[d] 0) ⟨v, hv⟩ = (T^[d + 1] 0) ⟨v, hv⟩ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro v hv hmeasure d hd
      cases d with
      | zero => omega
      | succ d' =>
        rw [Function.iterate_succ_apply' T d' 0,
          Function.iterate_succ_apply' T (d' + 1) 0]
        by_cases hfree : (⟨v, hv⟩ : Fin m) ∈ Set.range F.freeNode
        · simp [T, flagScaleStep, hfree]
        · have hsum :
            (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d'] 0) j)) =
              (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d' + 1] 0) j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient ⟨v, hv⟩ j = 0
            · simp [hzero]
            · have hlt : v < j.val := by
                by_contra hn
                have hle : j.val ≤ v := Nat.le_of_not_gt hn
                have htri := F.triangular ⟨v, hv⟩ j (Fin.le_iff_val_le_val.mpr hle)
                exact hzero htri
              have hmeasure' : m - j.val < μ := by omega
              have hstep : m - j.val ≤ d' := by omega
              have hrec := ih (m - j.val) hmeasure' j.val j.isLt rfl d' hstep
              rw [hrec]
          simp [T, flagScaleStep, hfree, hsum]
  have hstable := hcoord (m - i.val) i.val i.isLt rfl m (by omega)
  rw [Function.iterate_succ_apply' T m 0] at hstable
  exact hstable.symm

private theorem flagScales_dependent_eq_smb {E : FlagChartExtension D} (x : ComplexSpace (n + k))
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i =
      Complex.exp (∑ l, (F.coefficient i l : ℂ) * flagScales E x l +
        E.background (complexOrdinaryPart x) i) := by
  have hfixed := congrFun (flagScaleVector_fixed_smb F (E.background (complexOrdinaryPart x))
    (complexFreePart x)) i
  simpa [flagScales, flagScaleStep, hi] using hfixed.symm

private theorem fastTransition_binModulus_mem_binRange_smb {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {x₀ x : ComplexSpace (n + k)} {p : ℤ} {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀)
    (hεlog : (1 + ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ ≤ Real.log 2)
    (hB : ‖(fastExtension D).background (complexOrdinaryPart x) g.ratioNode -
        (fastExtension D).background (complexOrdinaryPart x₀) g.ratioNode‖ ≤ ε₀)
    (hZ : ∀ l : Fin m, g.leadingNode 0 ≤ l →
        ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤ ε₀)
    (hbin₀ : binModulus (fastExtension D) g.ratioNode x₀ ∈
        Set.Icc ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p + 1))) :
    binModulus (fastExtension D) g.ratioNode x ∈ binRange p ∧
      (2 : ℝ) ^ (p - 3) < binModulus (fastExtension D) g.ratioNode x ∧
      binModulus (fastExtension D) g.ratioNode x < (2 : ℝ) ^ (p + 3) := by
  classical
  let E := fastExtension D
  let k₀ := g.ratioNode
  let Z := flagScales E x
  let Z₀ := flagScales E x₀
  have hkx : Z k₀ = Complex.exp (∑ l, (F.coefficient k₀ l : ℂ) * Z l +
      E.background (complexOrdinaryPart x) k₀) :=
    flagScales_dependent_eq_smb x g.ratio_dependent
  have hkx₀ : Z₀ k₀ = Complex.exp (∑ l, (F.coefficient k₀ l : ℂ) * Z₀ l +
      E.background (complexOrdinaryPart x₀) k₀) :=
    flagScales_dependent_eq_smb x₀ g.ratio_dependent
  let Δ : ℂ := (∑ l, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)) +
      (E.background (complexOrdinaryPart x) k₀ - E.background (complexOrdinaryPart x₀) k₀)
  have hsum_eq :
      (∑ l, (F.coefficient k₀ l : ℂ) * Z l + E.background (complexOrdinaryPart x) k₀) =
        (∑ l, (F.coefficient k₀ l : ℂ) * Z₀ l + E.background (complexOrdinaryPart x₀) k₀) + Δ := by
    dsimp [Δ]
    have hcongr : ∑ l : Fin m, (F.coefficient k₀ l : ℂ) * Z₀ l +
        ∑ l : Fin m, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l) =
        ∑ l : Fin m, (F.coefficient k₀ l : ℂ) * Z l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    linear_combination -hcongr
  have hZexp : Z k₀ = Z₀ k₀ * Complex.exp Δ := by
    rw [hkx, hkx₀, hsum_eq, Complex.exp_add]
  have hmod_eq : binModulus E k₀ x = binModulus E k₀ x₀ * Real.exp Δ.re := by
    change ‖Z k₀‖ = ‖Z₀ k₀‖ * Real.exp Δ.re
    rw [hZexp, norm_mul, Complex.norm_exp]
  have hterm_le : ∀ l : Fin m,
      ‖(F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ ≤ |F.coefficient k₀ l| * ε₀ := by
    intro l
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hle : l ≤ k₀
    · rw [F.triangular k₀ l hle, abs_zero, zero_mul, zero_mul]
    · have hlt : k₀ < l := not_le.mp hle
      have hlead : g.leadingNode 0 ≤ l := le_of_lt (lt_trans g.leading_lt_ratio hlt)
      exact mul_le_mul_of_nonneg_left (hZ l hlead) (abs_nonneg _)
  have hsum_norm :
      ‖∑ l : Fin m, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ ≤
        (∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ := by
    calc
      ‖∑ l : Fin m, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ ≤
          ∑ l : Fin m, ‖(F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |F.coefficient k₀ l| * ε₀ := Finset.sum_le_sum (fun l _ => hterm_le l)
      _ = (∑ l : Fin m, |F.coefficient k₀ l|) * ε₀ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ := by
        refine mul_le_mul_of_nonneg_right ?_ hε₀
        exact Finset.single_le_sum (f := fun i : Fin m => ∑ l : Fin m, |F.coefficient i l|)
          (fun i _ => Finset.sum_nonneg (fun l _ => abs_nonneg (F.coefficient i l)))
          (Finset.mem_univ k₀)
  have hΔnorm : ‖Δ‖ ≤ Real.log 2 := by
    calc
      ‖Δ‖ ≤ ‖∑ l : Fin m, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ +
          ‖E.background (complexOrdinaryPart x) k₀ - E.background (complexOrdinaryPart x₀) k₀‖ :=
        norm_add_le _ _
      _ ≤ (∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ + ε₀ := add_le_add hsum_norm hB
      _ = (1 + ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ := by ring
      _ ≤ Real.log 2 := hεlog
  have hΔre_abs : |Δ.re| ≤ Real.log 2 := (Complex.abs_re_le_norm Δ).trans hΔnorm
  have hΔre_low : -Real.log 2 ≤ Δ.re := neg_le_of_abs_le hΔre_abs
  have hΔre_high : Δ.re ≤ Real.log 2 := le_of_abs_le hΔre_abs
  have hexp_low : (2 : ℝ)⁻¹ ≤ Real.exp Δ.re := by
    calc
      (2 : ℝ)⁻¹ = (Real.exp (Real.log 2))⁻¹ := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (-Real.log 2) := (Real.exp_neg _).symm
      _ ≤ Real.exp Δ.re := Real.exp_le_exp.mpr hΔre_low
  have hexp_high : Real.exp Δ.re ≤ 2 := by
    calc
      Real.exp Δ.re ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hΔre_high
      _ = 2 := Real.exp_log (by norm_num)
  have ht₀_nonneg : 0 ≤ binModulus E k₀ x₀ := norm_nonneg _
  have hmod_low : (2 : ℝ) ^ (p - 2) ≤ binModulus E k₀ x := by
    have hp : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ (p - 1) * (2 : ℝ)⁻¹ := by
      have : p - 2 = (p - 1) - 1 := by ring
      rw [this, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, div_eq_mul_inv]
    rw [hmod_eq, hp]
    exact mul_le_mul hbin₀.1 hexp_low (by norm_num) ht₀_nonneg
  have hmod_high : binModulus E k₀ x ≤ (2 : ℝ) ^ (p + 2) := by
    have hp : (2 : ℝ) ^ (p + 2) = (2 : ℝ) ^ (p + 1) * 2 := by
      have : p + 2 = (p + 1) + 1 := by ring
      rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rw [hmod_eq, hp]
    exact mul_le_mul hbin₀.2 hexp_high (Real.exp_pos _).le (by positivity)
  have hlt_low : (2 : ℝ) ^ (p - 3) < (2 : ℝ) ^ (p - 2) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hlt_high : (2 : ℝ) ^ (p + 2) < (2 : ℝ) ^ (p + 3) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  exact ⟨⟨hmod_low, hmod_high⟩, lt_of_lt_of_le hlt_low hmod_low, lt_of_le_of_lt hmod_high hlt_high⟩

private theorem fast_clock_decompose_smb {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (c : Fin 2) (x : ComplexSpace (n + k)) :
    flagComplexClock E (A.clockExpression c) (Y.clock c) x =
      (∑ l : Fin m, (g.clockRow c l : ℂ) * flagScales E x l) +
        (Y.clock c).value (complexOrdinaryPart x) := by
  simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
    MixedUnbalancedGeometry.clockRow, g.primary_eq c]

private theorem lipschitz_on_closedBall_two_radius_smb {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {Gt : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g Gt) {f : ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius))) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let center : ComplexSpace n := fun i => (b i : ℂ)
  let U : Set (ComplexSpace n) := Metric.ball center (4 * κ.radius)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center (2 * κ.radius)
  have hrpos : 0 < κ.radius := κ.radius_pos
  have hK_compact : IsCompact Kset := isCompact_closedBall center (2 * κ.radius)
  have hK_nonempty : Kset.Nonempty := ⟨center, Metric.mem_closedBall_self (by positivity)⟩
  have hK_sub : Kset ⊆ U := fun w hw =>
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith))
  have hf_fderiv : ContinuousOn (fderiv ℂ f) U :=
    (hf.contDiffOn_of_completeSpace (n := 1)).continuousOn_fderiv_of_isOpen
      Metric.isOpen_ball le_rfl
  obtain ⟨w₀, _, hw₀⟩ := hK_compact.exists_isMaxOn hK_nonempty (hf_fderiv.mono hK_sub).norm
  refine ⟨‖fderiv ℂ f w₀‖, norm_nonneg _, fun w hw w' hw' => ?_⟩
  exact (convex_closedBall center (2 * κ.radius)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℂ) (fun z hz => (hf z (hK_sub hz)).differentiableAt)
    (fun z hz => hw₀ hz) hw' hw

private theorem exists_background_lipschitz_smb {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {Gt : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g Gt) :
    ∃ L_bg : ℝ, 0 ≤ L_bg ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ∀ l : Fin m,
            ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
              L_bg * ‖w - w'‖ := by
  classical
  have h_each : ∀ l : Fin m, ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
            L * ‖w - w'‖ := by
    intro l
    apply lipschitz_on_closedBall_two_radius_smb κ
    exact ((fastExtension D).background_analytic l).mono
      (fun w hw => (κ.ball_inside hw).1.1.1)
  choose L hL_nonneg hL_lip using h_each
  refine ⟨∑ l : Fin m, L l, Finset.sum_nonneg (fun l _ => hL_nonneg l),
    fun w hw w' hw' l => ?_⟩
  have hle : L l ≤ ∑ i : Fin m, L i :=
    Finset.single_le_sum (fun i _ => hL_nonneg i) (Finset.mem_univ l)
  exact (hL_lip l w hw w' hw').trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private theorem exists_clock_lipschitz_smb {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {Gt : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g Gt) :
    ∃ L_clk : ℝ, 0 ≤ L_clk ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ∀ c : Fin 2,
            ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤
              L_clk * ‖w - w'‖ := by
  have h0 : AnalyticOnNhd ℂ (((fastChartData A).clock 0).value)
      (Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius)) :=
    ((fastChartData A).clock 0).analytic.mono (fun w hw => (κ.ball_inside hw).1.1.2)
  have h1 : AnalyticOnNhd ℂ (((fastChartData A).clock 1).value)
      (Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius)) :=
    ((fastChartData A).clock 1).analytic.mono (fun w hw => (κ.ball_inside hw).1.2)
  obtain ⟨L₀, hL₀, hlip₀⟩ := lipschitz_on_closedBall_two_radius_smb κ h0
  obtain ⟨L₁, hL₁, hlip₁⟩ := lipschitz_on_closedBall_two_radius_smb κ h1
  refine ⟨max L₀ L₁, le_trans hL₀ (le_max_left _ _), fun w hw w' hw' c => ?_⟩
  fin_cases c
  · exact (hlip₀ w hw w' hw').trans
      (mul_le_mul_of_nonneg_right (le_max_left L₀ L₁) (norm_nonneg _))
  · exact (hlip₁ w hw w' hw').trans
      (mul_le_mul_of_nonneg_right (le_max_right L₀ L₁) (norm_nonneg _))

private theorem norm_complexOrdinaryPart_sub_le_smb (x x₀ : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x - x₀))).mpr (fun i => ?_)
  change ‖(x - x₀) (Fin.castAdd k i)‖ ≤ ‖x - x₀‖
  exact norm_le_pi_norm (x - x₀) (Fin.castAdd k i)

private theorem norm_complexFreePart_sub_le_smb (x x₀ : ComplexSpace (n + k)) :
    ∀ l : Fin k, ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ ‖x - x₀‖ := by
  intro l
  change ‖(x - x₀) (Fin.natAdd n l)‖ ≤ ‖x - x₀‖
  exact norm_le_pi_norm (x - x₀) (Fin.natAdd n l)

private theorem fastCentral_ball_motion_scales_smb {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {Gt : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g Gt) {ε_target : ℝ}
    (hε_pos : 0 < ε_target) (hε_le : ε_target ≤ 1) :
    ∃ C₀ ε₀ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ ε₀ ≤ ε_target ∧ ε₀ ≤ κ.radius / 2 ∧
      ∀ Wb : ℝ, 1 ≤ Wb → ∀ x₀ : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
        (∀ l : Fin m, g.leadingNode 0 ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ Wb) →
        ∀ x ∈ Metric.ball x₀ (ε₀ / (C₀ * Wb) ^ (m + 1)),
          ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < κ.radius / 2 ∧
          complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) ∧
          dist ((fastChartData A).point x).1 ((fastChartData A).point x₀).1 < 1 / 2 ∧
          (∀ l : Fin m,
            ‖(fastExtension D).background (complexOrdinaryPart x) l -
              (fastExtension D).background (complexOrdinaryPart x₀) l‖ ≤ ε_target) ∧
          (∀ l : Fin m, g.leadingNode 0 ≤ l →
            ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤ ε_target) := by
  obtain ⟨L_bg, hL_bg, hbg_lip⟩ := exists_background_lipschitz_smb κ
  obtain ⟨L_clk, hL_clk, hclk_lip⟩ := exists_clock_lipschitz_smb κ
  let Sc : ℝ := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|
  have hSc_nonneg : 0 ≤ Sc :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => abs_nonneg _))
  let S_clk : ℝ := (∑ l : Fin m, |g.clockRow 1 l|) + (∑ l : Fin m, |g.clockRow 0 l|) + L_clk
  have hS_clk_nonneg : 0 ≤ S_clk := by
    dsimp [S_clk]
    have h0 : 0 ≤ ∑ l : Fin m, |g.clockRow 1 l| := Finset.sum_nonneg (fun l _ => abs_nonneg _)
    have h1 : 0 ≤ ∑ l : Fin m, |g.clockRow 0 l| := Finset.sum_nonneg (fun l _ => abs_nonneg _)
    linarith
  let ε_clk : ℝ := 1 / (4 * (1 + S_clk))
  have hε_clk_pos : 0 < ε_clk := by dsimp [ε_clk]; positivity
  let ε₀ : ℝ := min ε_clk (min (κ.radius / 2) ε_target)
  let C₀ : ℝ := 4 * (1 + Sc) * (L_bg + 1)
  have hrpos : 0 < κ.radius := κ.radius_pos
  have hε₀_pos : 0 < ε₀ := lt_min hε_clk_pos (lt_min (by positivity) hε_pos)
  have hε₀_clk : ε₀ ≤ ε_clk := min_le_left _ _
  have hε₀_rad : ε₀ ≤ κ.radius / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀_tar : ε₀ ≤ ε_target := (min_le_right _ _).trans (min_le_right _ _)
  have hC₀_1 : 1 ≤ C₀ := by dsimp [C₀]; nlinarith [hSc_nonneg, hL_bg]
  have hC₀_scale : 4 * (1 + Sc) * (L_bg + 1) ≤ C₀ := le_rfl
  refine ⟨C₀, ε₀, hC₀_1, hε₀_pos, hε₀_tar, hε₀_rad,
    fun Wb hWb x₀ hx₀ hsc x hx => ?_⟩
  have hCW_ge_1 : 1 ≤ C₀ * Wb := one_le_mul_of_one_le_of_one_le hC₀_1 hWb
  have hpow_ge_1 : 1 ≤ (C₀ * Wb) ^ (m + 1) := one_le_pow₀ hCW_ge_1
  have hpow_pos : 0 < (C₀ * Wb) ^ (m + 1) := lt_of_lt_of_le zero_lt_one hpow_ge_1
  have hx_norm : ‖x - x₀‖ < ε₀ / (C₀ * Wb) ^ (m + 1) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hrad_div_le : ε₀ / (C₀ * Wb) ^ (m + 1) ≤ ε₀ :=
    div_le_self hε₀_pos.le hpow_ge_1
  have hx_lt_ε₀ : ‖x - x₀‖ < ε₀ := lt_of_lt_of_le hx_norm hrad_div_le
  have hord_diff : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < κ.radius / 2 :=
    (norm_complexOrdinaryPart_sub_le_smb x x₀).trans_lt (hx_lt_ε₀.trans_le hε₀_rad)
  have hord2 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) := by
    rw [Metric.mem_ball]
    calc
      dist (complexOrdinaryPart x) (fun i => (b i : ℂ))
        ≤ dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) +
            dist (complexOrdinaryPart x₀) (fun i => (b i : ℂ)) :=
        dist_triangle _ _ _
      _ = ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
            dist (complexOrdinaryPart x₀) (fun i => (b i : ℂ)) := by rw [dist_eq_norm]
      _ < κ.radius / 2 + κ.radius := add_lt_add hord_diff (Metric.mem_ball.mp hx₀)
      _ < 2 * κ.radius := by linarith
  have hx₀_cb2 : complexOrdinaryPart x₀ ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx₀)
  have hx_cb2 : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall hord2
  let δ : ℝ := (L_bg + 1) * ‖x - x₀‖
  have hδ_nonneg : 0 ≤ δ := by dsimp [δ]; positivity
  have hB_δ : ∀ l : Fin m,
      ‖(fastExtension D).background (complexOrdinaryPart x) l -
        (fastExtension D).background (complexOrdinaryPart x₀) l‖ ≤ δ := by
    intro l
    calc
      ‖(fastExtension D).background (complexOrdinaryPart x) l -
          (fastExtension D).background (complexOrdinaryPart x₀) l‖
        ≤ L_bg * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ :=
        hbg_lip _ hx_cb2 _ hx₀_cb2 l
      _ ≤ (L_bg + 1) * ‖x - x₀‖ := by
        have := norm_complexOrdinaryPart_sub_le_smb x x₀
        nlinarith [norm_nonneg (complexOrdinaryPart x - complexOrdinaryPart x₀)]
  have hX_δ : ∀ l : Fin k, g.leadingNode 0 ≤ F.freeNode l →
      ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ δ := by
    intro l _
    calc
      ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ 1 * ‖x - x₀‖ := by
        simpa using norm_complexFreePart_sub_le_smb x x₀ l
      _ ≤ (L_bg + 1) * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  let Q : ℝ := 4 * (1 + Sc) * Wb
  have hL1_le_CW : L_bg + 1 ≤ C₀ * Wb := by
    have h1 : 1 * (L_bg + 1) ≤ 4 * (1 + Sc) * (L_bg + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L_bg + 1 ≤ C₀ := by linarith [h1, hC₀_scale]
    nlinarith [hWb, hL_bg]
  have hQ_le_CW : Q ≤ C₀ * Wb := by
    dsimp [Q]
    have h1 : 4 * (1 + Sc) * 1 ≤ 4 * (1 + Sc) * (L_bg + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 4 * (1 + Sc) ≤ C₀ := by linarith [h1, hC₀_scale]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hQm_le : (L_bg + 1) * Q ^ m ≤ (C₀ * Wb) ^ (m + 1) := by
    calc
      (L_bg + 1) * Q ^ m ≤ (C₀ * Wb) * (C₀ * Wb) ^ m :=
        mul_le_mul hL1_le_CW (pow_le_pow_left₀ (by dsimp [Q]; positivity) hQ_le_CW m)
          (by dsimp [Q]; positivity) (by positivity)
      _ = (C₀ * Wb) ^ (m + 1) := by rw [pow_succ']
  have hδQ_le_ε₀ : δ * Q ^ m ≤ ε₀ := by
    calc
      δ * Q ^ m = ‖x - x₀‖ * ((L_bg + 1) * Q ^ m) := by dsimp [δ]; ring
      _ ≤ (ε₀ / (C₀ * Wb) ^ (m + 1)) * (C₀ * Wb) ^ (m + 1) :=
        mul_le_mul hx_norm.le hQm_le (by dsimp [Q]; positivity) (by positivity)
      _ = ε₀ := div_mul_cancel₀ ε₀ hpow_pos.ne'
  have hδ_le_ε₀ : δ ≤ ε₀ := by
    have hQ1 : 1 ≤ Q := by dsimp [Q]; nlinarith [hSc_nonneg, hWb]
    have hQm1 : 1 ≤ Q ^ m := one_le_pow₀ hQ1
    calc
      δ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * Q ^ m := mul_le_mul_of_nonneg_left hQm1 hδ_nonneg
      _ ≤ ε₀ := hδQ_le_ε₀
  have hsmall : δ * Q ^ m ≤ 1 := hδQ_le_ε₀.trans (hε₀_tar.trans hε_le)
  have hZ_pert := flagScaleVector_perturb F (g.leadingNode 0) hWb hδ_nonneg hsc hB_δ hX_δ hsmall
  have hclk_each : ∀ c : Fin 2,
      ‖flagComplexClock (fastExtension D) (A.clockExpression c) ((fastChartData A).clock c) x -
        flagComplexClock (fastExtension D) (A.clockExpression c) ((fastChartData A).clock c) x₀‖ <
        1 / 2 := by
    intro c
    have hlead_ge : g.leadingNode 0 ≤ g.leadingNode c := by
      fin_cases c
      · exact le_rfl
      · have hdom : g.leadingNode 0 < g.leadingNode 1 := by
          simpa [otherMixedClock] using g.dominant_earlier
        exact hdom.le
    have hterm : ∀ l : Fin m,
        ‖(g.clockRow c l : ℂ) *
            (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ ≤
          |g.clockRow c l| * ε₀ := by
      intro l
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hlt : l < g.leadingNode c
      · have hzero : g.clockRow c l = 0 := g.leading_before c l hlt
        rw [hzero, abs_zero, zero_mul, zero_mul]
      · have hge : g.leadingNode 0 ≤ l := hlead_ge.trans (le_of_not_gt hlt)
        exact mul_le_mul_of_nonneg_left ((hZ_pert l hge).trans hδQ_le_ε₀) (abs_nonneg _)
    have hsum_le : ‖∑ l : Fin m, (g.clockRow c l : ℂ) *
          (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ ≤
        (∑ l : Fin m, |g.clockRow c l|) * ε₀ := by
      calc
        ‖∑ l : Fin m, (g.clockRow c l : ℂ) *
            (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖
          ≤ ∑ l : Fin m, ‖(g.clockRow c l : ℂ) *
              (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ l : Fin m, |g.clockRow c l| * ε₀ := Finset.sum_le_sum (fun l _ => hterm l)
        _ = (∑ l : Fin m, |g.clockRow c l|) * ε₀ := (Finset.sum_mul _ _ _).symm
    have hrem_le : ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
        ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ ≤ L_clk * ε₀ := by
      calc
        ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
            ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖
          ≤ L_clk * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ :=
          hclk_lip _ hx_cb2 _ hx₀_cb2 c
        _ ≤ L_clk * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_left (norm_complexOrdinaryPart_sub_le_smb x x₀) hL_clk
        _ ≤ L_clk * ε₀ := mul_le_mul_of_nonneg_left hx_lt_ε₀.le hL_clk
    have hsplit : flagComplexClock (fastExtension D) (A.clockExpression c) ((fastChartData A).clock c) x -
        flagComplexClock (fastExtension D) (A.clockExpression c) ((fastChartData A).clock c) x₀ =
        (∑ l : Fin m, (g.clockRow c l : ℂ) *
          (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)) +
        (((fastChartData A).clock c).value (complexOrdinaryPart x) -
          ((fastChartData A).clock c).value (complexOrdinaryPart x₀)) := by
      rw [fast_clock_decompose_smb g (fastChartData A) c x,
        fast_clock_decompose_smb g (fastChartData A) c x₀]
      have hsum_sub : (∑ l : Fin m, (g.clockRow c l : ℂ) * flagScales (fastExtension D) x l) -
          (∑ l : Fin m, (g.clockRow c l : ℂ) * flagScales (fastExtension D) x₀ l) =
          ∑ l : Fin m, (g.clockRow c l : ℂ) *
            (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun l _ => by ring)
      linear_combination hsum_sub
    have hrow_le : ∑ l : Fin m, |g.clockRow c l| ≤
        (∑ l : Fin m, |g.clockRow 1 l|) + (∑ l : Fin m, |g.clockRow 0 l|) := by
      have h0 : 0 ≤ ∑ l : Fin m, |g.clockRow 1 l| := Finset.sum_nonneg (fun l _ => abs_nonneg _)
      have h1 : 0 ≤ ∑ l : Fin m, |g.clockRow 0 l| := Finset.sum_nonneg (fun l _ => abs_nonneg _)
      fin_cases c <;> (dsimp; linarith)
    have hS_pos : 0 < 1 + S_clk := by linarith [hS_clk_nonneg]
    have hε_bound : (1 + S_clk) * ε₀ ≤ 1 / 4 := by
      calc
        (1 + S_clk) * ε₀ ≤ (1 + S_clk) * ε_clk :=
          mul_le_mul_of_nonneg_left hε₀_clk hS_pos.le
        _ = 1 / 4 := by
          dsimp [ε_clk]
          field_simp [hS_pos.ne']
    calc
      ‖flagComplexClock (fastExtension D) (A.clockExpression c) ((fastChartData A).clock c) x -
          flagComplexClock (fastExtension D) (A.clockExpression c) ((fastChartData A).clock c) x₀‖
        ≤ ‖∑ l : Fin m, (g.clockRow c l : ℂ) *
            (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ +
          ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
            ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ := by
        rw [hsplit]; exact norm_add_le _ _
      _ ≤ (∑ l : Fin m, |g.clockRow c l|) * ε₀ + L_clk * ε₀ := add_le_add hsum_le hrem_le
      _ ≤ S_clk * ε₀ := by
        dsimp [S_clk]
        nlinarith [hε₀_pos]
      _ < (1 + S_clk) * ε₀ := by nlinarith [hε₀_pos]
      _ ≤ 1 / 4 := hε_bound
      _ < 1 / 2 := by norm_num
  have hdist_clk : dist ((fastChartData A).point x).1 ((fastChartData A).point x₀).1 < 1 / 2 := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · simpa [dist_eq_norm, MixedChartData.point, otherMixedClock] using hclk_each 0
    · simpa [dist_eq_norm, MixedChartData.point] using hclk_each 1
  refine ⟨hord_diff, hord2, hdist_clk,
    fun l => (hB_δ l).trans (hδ_le_ε₀.trans hε₀_tar),
    fun l hl => (hZ_pert l hl).trans (hδQ_le_ε₀.trans hε₀_tar)⟩

private lemma exp_ge_mul_pow_eventually_smc (q : ℕ) (B : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, B * x ^ q ≤ Real.exp x := by
  have hpow := Real.tendsto_exp_div_pow_atTop q
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (hpow.eventually_ge_atTop B)
  refine ⟨max x₁ 1, le_max_right _ _, fun x hx => ?_⟩
  have hx₁x : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxpow_pos : 0 < x ^ q := pow_pos (by linarith) q
  exact (le_div_iff₀ hxpow_pos).1 (hx₁ x hx₁x)

private lemma fastClock_growth_smc (a b R₀ T₁ K₁ : ℝ) (p : ℕ)
    (ha : 0 < a) (hb : 0 ≤ b) (hR₀ : 1 ≤ R₀) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x ≥ X,
      T₁ < a * Real.exp x / (1 + x) ^ p - R₀ ∧
        max K₁ 0 * (x + Real.log (b + R₀) + 1) < a * Real.exp x / (1 + x) ^ p - R₀ := by
  let Kplus := max K₁ 0
  let B := ((Kplus + 1) * (2 : ℝ) ^ p) / a
  obtain ⟨x₀, hx₀, hlarge⟩ := exp_ge_mul_pow_eventually_smc (p + 1) B
  let X := max x₀ (max 1 (max (T₁ + R₀ + 1)
    (Kplus * (Real.log (b + R₀) + 1) + R₀ + 1)))
  have hBpos : 0 < B := by dsimp [B, Kplus]; positivity
  have hlog_arg : 0 < b + R₀ := by linarith
  have hlog_nonneg : 0 ≤ Real.log (b + R₀) :=
    Real.log_nonneg (by linarith)
  have hX1 : 1 ≤ X := (le_max_left 1 _).trans (le_max_right x₀ _)
  refine ⟨X, hX1, ?_⟩
  intro x hx
  have hx₀x : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_left 1 _).trans ((le_max_right x₀ _).trans hx)
  have hxt : T₁ + R₀ + 1 ≤ x :=
    ((le_max_left _ _).trans (le_max_right 1 _)).trans ((le_max_right x₀ _).trans hx)
  have hxk : Kplus * (Real.log (b + R₀) + 1) + R₀ + 1 ≤ x :=
    ((le_max_right _ _).trans (le_max_right 1 _)).trans ((le_max_right x₀ _).trans hx)
  have hpow_den : (1 + x) ^ p ≤ (2 * x) ^ p :=
    pow_le_pow_left₀ (by linarith) (by linarith) p
  have hratio : B * (x / (2 : ℝ) ^ p) ≤ Real.exp x / (1 + x) ^ p := by
    apply (le_div_iff₀ (pow_pos (by linarith) p)).2
    have hratio_pow : x / (2 : ℝ) ^ p * (1 + x) ^ p ≤ x ^ (p + 1) := by
      calc
        x / (2 : ℝ) ^ p * (1 + x) ^ p ≤ x / (2 : ℝ) ^ p * (2 * x) ^ p :=
          mul_le_mul_of_nonneg_left hpow_den (div_nonneg (by linarith) (by positivity))
        _ = x ^ (p + 1) := by
          rw [mul_pow]
          field_simp
          <;> ring_nf
    calc
      B * (x / (2 : ℝ) ^ p) * (1 + x) ^ p =
          B * (x / (2 : ℝ) ^ p * (1 + x) ^ p) := by ring
      _ ≤ B * x ^ (p + 1) := mul_le_mul_of_nonneg_left hratio_pow hBpos.le
      _ ≤ Real.exp x := hlarge x hx₀x
  have hlinear : (Kplus + 1) * x ≤ a * (Real.exp x / (1 + x) ^ p) := by
    calc
      (Kplus + 1) * x = a * (B * (x / (2 : ℝ) ^ p)) := by
        dsimp [B]
        field_simp [ha.ne']
        <;> ring_nf
      _ ≤ a * (Real.exp x / (1 + x) ^ p) := mul_le_mul_of_nonneg_left hratio ha.le
  have hlinear' : (Kplus + 1) * x ≤ a * Real.exp x / (1 + x) ^ p := by
    calc
      (Kplus + 1) * x ≤ a * (Real.exp x / (1 + x) ^ p) := hlinear
      _ = a * Real.exp x / (1 + x) ^ p := by ring
  have hbase : (Kplus + 1) * x - R₀ ≤ a * Real.exp x / (1 + x) ^ p - R₀ := by
    linarith
  constructor
  · have hle : T₁ + R₀ + 1 ≤ (Kplus + 1) * x := by
      have hK : 1 ≤ Kplus + 1 := by
        have hKplus : 0 ≤ Kplus := by dsimp [Kplus]; exact le_max_right _ _
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ x by linarith)]
    linarith
  · have hle : Kplus * (x + Real.log (b + R₀) + 1) + R₀ + 1 ≤ (Kplus + 1) * x := by
      have hK : 0 ≤ Kplus := by dsimp [Kplus]; exact le_max_right _ _
      nlinarith [hlog_nonneg]
    linarith

private lemma exists_fast_clock_box_bound_smc {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {Gt : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g Gt) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ w ∈ κ.box, ∀ c : Fin 2,
      ‖((fastChartData A).clock c).value w‖ ≤ R₀ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center κ.radius
  have hK_compact : IsCompact Kset := isCompact_closedBall center κ.radius
  have hK_ord : Kset ⊆ (fastChartData A).ordinaryDomain := by
    intro w hw
    apply κ.ball_inside
    exact Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith [κ.radius_pos]))
  have hbound_c : ∀ c : Fin 2, ∃ Bc : ℝ, ∀ w ∈ Kset,
      ‖((fastChartData A).clock c).value w‖ ≤ Bc := by
    intro c
    have hK_dom : Kset ⊆ ((fastChartData A).clock c).domain := by
      intro w hw
      have hord := hK_ord hw
      fin_cases c
      · exact hord.1.1.2
      · exact hord.1.2
    have hcont : ContinuousOn (fun w => ‖((fastChartData A).clock c).value w‖) Kset :=
      (((fastChartData A).clock c).analytic.continuousOn.mono hK_dom).norm
    obtain ⟨w₀, _, hw₀⟩ := hK_compact.exists_isMaxOn ⟨center, Metric.mem_closedBall_self (le_of_lt κ.radius_pos)⟩ hcont
    exact ⟨‖((fastChartData A).clock c).value w₀‖, fun w hw => hw₀ hw⟩
  obtain ⟨B₀, hB₀⟩ := hbound_c 0
  obtain ⟨B₁, hB₁⟩ := hbound_c 1
  refine ⟨max 1 (max B₀ B₁), le_max_left _ _, fun w hw c => ?_⟩
  have hwK : w ∈ Kset := Metric.ball_subset_closedBall (κ.box_sub hw).2
  fin_cases c
  · exact (hB₀ w hwK).trans ((le_max_left B₀ B₁).trans (le_max_right 1 _))
  · exact (hB₁ w hwK).trans ((le_max_right B₀ B₁).trans (le_max_right 1 _))

private def fastLaterGapComparisons_smc (m : ℕ) (i : Fin m) : List (RateExpression m × ℝ) :=
  ((List.finRange m).filter (fun l => decide (i < l))).map (fun l => (gapExpression i l, 0))

private lemma fastLaterGapComparisons_chart_smc {i : Fin m} :
    ∀ e ∈ fastLaterGapComparisons_smc m i, ChartComparison e := by
  intro e he
  simp only [fastLaterGapComparisons_smc, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and] at he
  obtain ⟨l, hil, rfl⟩ := he
  exact Or.inr ⟨i, l, hil, rfl⟩

private lemma fastReady_laterGaps_smc {P : FreePath F} {i : Fin m}
    {u : ℝ} (h : (⟨fastLaterGapComparisons_smc m i⟩ : RateThreshold m).Ready P u) :
    ∀ l : Fin m, i < l → P.referenceLog l u ≤ P.referenceLog i u := by
  intro l hil
  have hmem : (gapExpression i l, 0) ∈ fastLaterGapComparisons_smc m i := by
    simp only [fastLaterGapComparisons_smc, List.mem_map, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and]
    exact ⟨l, hil, rfl⟩
  have heval := h (gapExpression i l, 0) hmem
  change 0 ≤ P.referenceLog i u + -1 * P.referenceLog l u at heval
  linarith

private lemma fastPrimaryNormBound_smc {R : PacketRequest m n k b}
    (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (i : Fin m) (c : Space m) (hlow : ∀ l, l < i → c l = 0)
    (hji : j ≤ i) (hz : z ∈ (T.geometry.room sign j).domain)
    (herr : T.geometry.error.value z.re ≤ 1)
    (hgap : ∀ l, i < l → T.path.referenceLog l z.re ≤ T.path.referenceLog i z.re) :
    ‖∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z‖ ≤
      (∑ l, |c l|) * Real.exp 1 * T.path.scale i z.re := by
  let B := T.geometry.determination sign j
  let x := T.path.referenceLog i z.re
  have hterm : ∀ l : Fin m, ‖(c l : ℂ) * B.scale l z‖ ≤
      |c l| * (Real.exp 1 * T.path.scale i z.re) := by
    intro l
    by_cases hli : l < i
    · simp [hlow l hli]
    · have hil : i ≤ l := le_of_not_gt hli
      have hlog_le : T.path.referenceLog l z.re ≤ x := by
        by_cases hilt : i < l
        · exact hgap l hilt
        · have heq : l = i := Fin.le_antisymm (le_of_not_gt hilt) hil
          subst l
          rfl
      have hangle := T.geometry.angular_real sign j l z (hji.trans hil) hz
      have hre : (B.logarithm l z).re ≤ x + 1 := by
        have h := (abs_le.mp hangle).2
        linarith
      have hscale : ‖B.scale l z‖ ≤ Real.exp 1 * T.path.scale i z.re := by
        calc
          ‖B.scale l z‖ = Real.exp (B.logarithm l z).re := by
            simp [BandDetermination.scale, Complex.norm_exp]
          _ ≤ Real.exp (x + 1) := Real.exp_le_exp.mpr hre
          _ = Real.exp 1 * T.path.scale i z.re := by
            rw [Real.exp_add, FreePath.scale]
            ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hscale (abs_nonneg _)
  calc
    ‖∑ l, (c l : ℂ) * B.scale l z‖ ≤ ∑ l, ‖(c l : ℂ) * B.scale l z‖ := norm_sum_le _ _
    _ ≤ ∑ l, |c l| * (Real.exp 1 * T.path.scale i z.re) := Finset.sum_le_sum (fun l _ => hterm l)
    _ = (∑ l, |c l|) * (Real.exp 1 * T.path.scale i z.re) := by
      rw [Finset.sum_mul]
    _ = (∑ l, |c l|) * Real.exp 1 * T.path.scale i z.re := by ring

private lemma fastClock_growth_conclusion_smc (q : ℂ) (T₁ K₁ x b R₀ : ℝ)
    (hbound : max T₁ 1 < q.re) (hx : 0 ≤ x) (hb : 0 ≤ b) (hR₀ : 1 ≤ R₀)
    (hnorm : ‖q‖ ≤ b * Real.exp x + R₀)
    (hlarge : max K₁ 0 * (x + Real.log (b + R₀) + 1) < q.re) :
    T₁ < q.re ∧ K₁ * (Real.log ‖q‖ + 1) < q.re := by
  have hqnorm_one : 1 < ‖q‖ := by
    calc
      1 < q.re := lt_of_le_of_lt (le_max_right _ _) hbound
      _ ≤ |q.re| := le_abs_self _
      _ ≤ ‖q‖ := Complex.abs_re_le_norm q
  have hnorm_pos : 0 < ‖q‖ := by linarith
  have hlog_pos : 0 < Real.log ‖q‖ := Real.log_pos hqnorm_one
  have hexp_one : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr hx
  have hfactor_pos : 0 < b + R₀ := by linarith
  have hfactor : ‖q‖ ≤ (b + R₀) * Real.exp x := by
    have hR₀_nonneg : 0 ≤ R₀ := by linarith
    have hR₀_mul : R₀ ≤ R₀ * Real.exp x := by
      calc
        R₀ = R₀ * 1 := by ring
        _ ≤ R₀ * Real.exp x := mul_le_mul_of_nonneg_left hexp_one hR₀_nonneg
    calc
      ‖q‖ ≤ b * Real.exp x + R₀ := hnorm
      _ ≤ b * Real.exp x + R₀ * Real.exp x := add_le_add (le_rfl) hR₀_mul
      _ = (b + R₀) * Real.exp x := by ring
  have hlog : Real.log ‖q‖ ≤ x + Real.log (b + R₀) := by
    calc
      Real.log ‖q‖ ≤ Real.log ((b + R₀) * Real.exp x) :=
        Real.log_le_log hnorm_pos hfactor
      _ = x + Real.log (b + R₀) := by
        rw [Real.log_mul (ne_of_gt hfactor_pos) (ne_of_gt (Real.exp_pos x)), Real.log_exp]
        ring
  have hlog_add : 0 < Real.log ‖q‖ + 1 := by linarith
  have hmul₁ : K₁ * (Real.log ‖q‖ + 1) ≤ max K₁ 0 * (Real.log ‖q‖ + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_add.le
  have hmul₂ : max K₁ 0 * (Real.log ‖q‖ + 1) ≤
      max K₁ 0 * (x + Real.log (b + R₀) + 1) := by
    apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
    linarith
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hbound,
    lt_of_le_of_lt (hmul₁.trans hmul₂) hlarge⟩

private lemma fastClockSideWeight_smc {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (c : Fin 2) :
    4 * ∑ l : Fin m, |if l = g.leadingNode c then 0
      else g.clockRow c l / g.clockRow c (g.leadingNode c)| ≤ fastExtraWeight g := by
  classical
  fin_cases c
  · let s : FastSlotIndex g := ⟨.charge, trivial⟩
    have hexp : ∀ l : Fin m,
        fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l = g.clockRow 0 l := by
      intro l
      simp [s, fastSlotExponent, fastChargeWeight, MixedUnbalancedGeometry.clockRow]
    have hterm : ∀ l : Fin m,
        |if l = g.leadingNode 0 then 0 else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
          ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
      intro l
      have hle : |if l = g.leadingNode 0 then 0 else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 (g.leadingNode 0)| := by
        rw [hexp l, hexp (g.leadingNode 0)]
        split_ifs
        · rw [abs_zero]
          positivity
        · rw [abs_div]
      exact hle.trans (Finset.single_le_sum
        (f := fun l' : Fin m =>
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
        (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ _))
    have hsum :
        (∑ l : Fin m, |if l = g.leadingNode 0 then 0
          else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)|) ≤
          ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| :=
      Finset.sum_le_sum (fun l _ => hterm l)
    have hslots :
        (∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|) ≤
          ∑ s' : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'| :=
      Finset.single_le_sum
        (f := fun s' : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'|)
        (fun s' _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ s)
    unfold fastExtraWeight
    exact mul_le_mul_of_nonneg_left (hsum.trans hslots) (by norm_num)
  · let s : FastSlotIndex g := ⟨.shift, trivial⟩
    have hω : (fastOmega S : ℝ) ≠ 0 := (fastOmega_pos S).ne'
    have hexp : ∀ l : Fin m,
        fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l =
          (fastOmega S : ℝ) * g.clockRow 1 l := by
      intro l
      simp [s, fastSlotExponent, MixedUnbalancedGeometry.clockRow, otherMixedClock]
    have hterm : ∀ l : Fin m,
        |if l = g.leadingNode 1 then 0 else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
          ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
      intro l
      have hle : |if l = g.leadingNode 1 then 0 else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 (g.leadingNode 1)| := by
        rw [hexp l, hexp (g.leadingNode 1)]
        split_ifs
        · rw [abs_zero]
          positivity
        · rw [abs_div, abs_mul, abs_mul]
          have hr : |g.clockRow 1 (g.leadingNode 1)| ≠ 0 := abs_ne_zero.mpr (g.leading_pos 1).ne'
          have hw : |(fastOmega S : ℝ)| ≠ 0 := abs_ne_zero.mpr hω
          field_simp [hr, hw] <;> nlinarith
      exact hle.trans (Finset.single_le_sum
        (f := fun l' : Fin m =>
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
        (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ _))
    have hsum :
        (∑ l : Fin m, |if l = g.leadingNode 1 then 0
          else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)|) ≤
          ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| :=
      Finset.sum_le_sum (fun l _ => hterm l)
    have hslots :
        (∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|) ≤
          ∑ s' : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'| :=
      Finset.single_le_sum
        (f := fun s' : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'|)
        (fun s' _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ s)
    unfold fastExtraWeight
    exact mul_le_mul_of_nonneg_left (hsum.trans hslots) (by norm_num)

/- Proof sketch. As `layerClock_sector` (`OneRateLayers/Pending/LayerClockSector.lean`), once for each clock. Ordinary part:
`complexOrdinaryPart (T.input z) = T.ordinary.value z ∈ κ.box ⊆ ball germ κ.radius` (`PacketTest.input`, `Fin.append_left`, `κ.box_sub`).
Clock `j ∈ {0, 1}`: `∑ l, c_l Z_l + Y.clock.value (ordinary)` with `c = (A.primary (g.primaryIndex j)).coefficient` (`g.primary_eq`),
leading node `i_j = g.leadingNode j ≥ g.leadingNode 0 ≥` the band `j`, leading coefficient `> 0` (`g.leading_pos`); take `H₁` from
`chart_primary_dominance` for both primaries, then thresholds on the logarithm of `i_j` and on the smallest node (`ε.tends_zero`) as in
`layerClock_sector`: `Re clock_j ≥ (A_j/2) Re Z_{i_j} - K₀ ≥ (A_j/2) e^{L_{i_j}} / (1 + L_{i_j})^p - K₀` (retained buffer) and
`‖clock_0‖ ≤ (Σ |c_l|) e · e^{L_{i_0}} + K₀`, which give `Re > T₁` and `Re clock_0 > K₁ (log ‖clock_0‖ + 1)` once `L_{i_j}` is large. The
remainder bound `K₀` comes from the clock extensions on the closed doubled chart ball (`κ.ball_inside`, compactness). -/

/-- Up to the leading band, far room points of chart-room tests map to clocks with large real parts and the polygon offset room.
Source: `08-mixed.tex:100–127,209–305`. -/
private theorem fastCentral_cover_clocks_smc {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {Gt : MixedTreeCoefficients S} (κ : MixedSmallConstants g Gt) (T₁ K₁ : ℝ) :
    ∀ (W : PacketRequest m n k b),
      2 + fastExtraWeight g ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus),
          ∃ (H : RateThreshold m),
            (∀ e ∈ H.comparisons, ChartComparison e) ∧
              ∀ (T : PacketTest F n b W),
                (∀ (sign : Bool) (j : Fin m), ∀ z ∈ (T.geometry.room sign j).domain, T.ordinary.value z ∈ κ.box) →
                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                    T.geometry.constant ≤ M →
                      T.geometry.bufferPower ≤ p →
                        T.geometry.polylogPower ≤ p →
                          (∀ (u : ℝ), T.geometry.error.value u ≤ ε.value u) →
                            ∀ (sign : Bool) (j : Fin m) (z : ℂ),
                              j ≤ g.leadingNode 0 →
                                z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
                                  complexOrdinaryPart (T.input z) ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius ∧
                                    T₁ < ((fastChartData A).point (T.input z)).1.2.re ∧
                                    T₁ < ((fastChartData A).point (T.input z)).1.1.re ∧
                                    K₁ * (Real.log ‖((fastChartData A).point (T.input z)).1.2‖ + 1) <
                                      ((fastChartData A).point (T.input z)).1.2.re := by
  intro W hW M p ε
  let i₁ : Fin m := g.leadingNode 0
  let i₀ : Fin m := g.leadingNode 1
  let c₀ : Space m := g.clockRow 1
  let c₁ : Space m := g.clockRow 0
  let A₀ : ℝ := c₀ i₀
  let A₁ : ℝ := c₁ i₁
  have hpos₀ : 0 < A₀ := g.leading_pos 1
  have hpos₁ : 0 < A₁ := g.leading_pos 0
  have hlow₀ : ∀ l, l < i₀ → c₀ l = 0 := g.leading_before 1
  have hlow₁ : ∀ l, l < i₁ → c₁ l = 0 := g.leading_before 0
  have hi₁₀ : i₁ < i₀ := by
    simpa [i₁, i₀, otherMixedClock] using g.dominant_earlier
  have hm : 0 < m := Nat.zero_lt_of_lt i₁.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨R₀, hR₀, hclock_bound⟩ := exists_fast_clock_box_bound_smc κ
  let b₀ : ℝ := (∑ l : Fin m, |c₀ l|) * Real.exp 1
  let b₁ : ℝ := (∑ l : Fin m, |c₁ l|) * Real.exp 1
  have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hb₁ : 0 ≤ b₁ := by dsimp [b₁]; positivity
  obtain ⟨x₀, hx₀, hgrowth₀⟩ := fastClock_growth_smc (A₀ / 2) b₀ R₀ (max T₁ 1) K₁ p
    (by positivity) hb₀ hR₀
  obtain ⟨x₁, hx₁, hgrowth₁⟩ := fastClock_growth_smc (A₁ / 2) b₁ R₀ (max T₁ 1) K₁ p
    (by positivity) hb₁ hR₀
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, ε.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds zero_lt_one))
  obtain ⟨H₀, hH₀, hdom₀⟩ :=
    chart_primary_dominance (C := D) c₀ i₀ hpos₀ hlow₀ M p ε
  obtain ⟨H₁, hH₁, hdom₁⟩ :=
    chart_primary_dominance (C := D) c₁ i₁ hpos₁ hlow₁ M p ε
  let Hlogs : RateThreshold m :=
    ⟨[(.logarithm i₀, x₀), (.logarithm i₁, x₁), (.logarithm last, Real.exp u₁)]⟩
  let Hgap₀ : RateThreshold m := ⟨fastLaterGapComparisons_smc m i₀⟩
  let Hgap₁ : RateThreshold m := ⟨fastLaterGapComparisons_smc m i₁⟩
  let H : RateThreshold m :=
    thresholdJoin H₀ (thresholdJoin H₁ (thresholdJoin Hlogs (thresholdJoin Hgap₀ Hgap₁)))
  have hHlogs : ∀ e ∈ Hlogs.comparisons, ChartComparison e := by
    intro e he
    simp only [Hlogs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl ⟨i₀, rfl⟩
    · exact Or.inl ⟨i₁, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
  have hHchart : ∀ e ∈ H.comparisons, ChartComparison e := by
    exact thresholdJoin_comparisons hH₀
      (thresholdJoin_comparisons hH₁
        (thresholdJoin_comparisons hHlogs
          (thresholdJoin_comparisons fastLaterGapComparisons_chart_smc fastLaterGapComparisons_chart_smc)))
  refine ⟨H, hHchart, ?_⟩
  intro T hbox hrooms hM hbuf hpoly herr sign j z hji hz hr
  let G := T.geometry
  let B := G.determination sign j
  let u := z.re
  have hji₀ : j ≤ i₀ := hji.trans hi₁₀.le
  simp only [H, ready_thresholdJoin] at hr
  rcases hr with ⟨hr₀, hr₁, hrlogs, hrgap₀, hrgap₁⟩
  have hroomstart : (G.room sign j).start < u := hz.1
  have hstart : T.path.start < u := by
    have hcommon : G.commonStart < u := by
      rw [← G.common_start sign j]
      exact hroomstart
    exact lt_of_le_of_lt G.path_start hcommon
  have hready_x₀ : x₀ ≤ T.path.referenceLog i₀ u :=
    hrlogs (.logarithm i₀, x₀) (by simp [Hlogs])
  have hready_x₁ : x₁ ≤ T.path.referenceLog i₁ u :=
    hrlogs (.logarithm i₁, x₁) (by simp [Hlogs])
  have hready_last : Real.exp u₁ ≤ T.path.referenceLog last u :=
    hrlogs (.logarithm last, Real.exp u₁) (by simp [Hlogs])
  have hlast : T.path.smallestNode = last := by
    apply Fin.ext
    simp only [last]
    have hs := T.path.smallest_last
    omega
  rw [← hlast, T.path.smallest_log u hstart, Real.exp_le_exp] at hready_last
  have hu₁_le : u₁ ≤ u := hready_last
  have herr_one : G.error.value u ≤ 1 := (herr u).trans (hu₁ u hu₁_le)
  have hgap₀ : ∀ l, i₀ < l → T.path.referenceLog l u ≤ T.path.referenceLog i₀ u :=
    fastReady_laterGaps_smc hrgap₀
  have hgap₁ : ∀ l, i₁ < l → T.path.referenceLog l u ≤ T.path.referenceLog i₁ u :=
    fastReady_laterGaps_smc hrgap₁
  have hside₀ : 2 + 4 * ∑ l : Fin m, |if l = i₀ then 0 else c₀ l / c₀ i₀| ≤ G.sideWeight := by
    have hratio := fastClockSideWeight_smc g 1
    unfold c₀ i₀
    have h0 :
        2 + 4 * ∑ l : Fin m,
          |if l = g.leadingNode 1 then 0 else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
          2 + fastExtraWeight g := by linarith
    exact h0.trans (hW.trans T.side_weight_guard)
  have hside₁ : 2 + 4 * ∑ l : Fin m, |if l = i₁ then 0 else c₁ l / c₁ i₁| ≤ G.sideWeight := by
    have hratio := fastClockSideWeight_smc g 0
    unfold c₁ i₁
    have h1 :
        2 + 4 * ∑ l : Fin m,
          |if l = g.leadingNode 0 then 0 else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
          2 + fastExtraWeight g := by linarith
    exact h1.trans (hW.trans T.side_weight_guard)
  have hdom₀' := hdom₀ ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside₀ hM
    hbuf hpoly herr sign j z hji₀ hz hr₀
  have hdom₁' := hdom₁ ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside₁ hM
    hbuf hpoly herr sign j z hji hz hr₁
  have hbg : ∀ l, B.background z l = (fastExtension D).background (T.ordinary.value z) l :=
    hrooms.1 sign j z hz
  have hscales : ∀ l, flagScales (fastExtension D) (T.input z) l = B.scale l z :=
    fun l => flagScales_input_eq_scale (fastExtension D) T hz hbg l
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  let q₀ : ℂ := ((fastChartData A).point (T.input z)).1.2
  let q₁ : ℂ := ((fastChartData A).point (T.input z)).1.1
  let rem₀ : ℂ := ((fastChartData A).clock 1).value (T.ordinary.value z)
  let rem₁ : ℂ := ((fastChartData A).clock 0).value (T.ordinary.value z)
  let S₀ : ℂ := ∑ l : Fin m, (c₀ l : ℂ) * B.scale l z
  let S₁ : ℂ := ∑ l : Fin m, (c₁ l : ℂ) * B.scale l z
  have hq₀ : q₀ = S₀ + rem₀ := by
    dsimp [q₀, S₀, MixedChartData.point, flagComplexClock, rem₀]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 1, hscales l]
    rfl
  have hq₁ : q₁ = S₁ + rem₁ := by
    dsimp [q₁, S₁, MixedChartData.point, flagComplexClock, rem₁]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 0, hscales l]
    rfl
  have hwbox : T.ordinary.value z ∈ κ.box := hbox sign j z hz
  have hrem₀_norm : ‖rem₀‖ ≤ R₀ := hclock_bound _ hwbox 1
  have hrem₁_norm : ‖rem₁‖ ≤ R₀ := hclock_bound _ hwbox 0
  let xval₀ := T.path.referenceLog i₀ u
  let xval₁ := T.path.referenceLog i₁ u
  have hxval₀ : 1 ≤ xval₀ := hx₀.trans hready_x₀
  have hxval₁ : 1 ≤ xval₁ := hx₁.trans hready_x₁
  have hpow₀ : (1 + xval₀) ^ G.bufferPower ≤ (1 + xval₀) ^ p :=
    pow_le_pow_right₀ (by linarith) hbuf
  have hpow₁ : (1 + xval₁) ^ G.bufferPower ≤ (1 + xval₁) ^ p :=
    pow_le_pow_right₀ (by linarith) hbuf
  have hscale₀ : Real.exp xval₀ / (1 + xval₀) ^ p ≤ (B.scale i₀ z).re := by
    have hbuf₀ := G.retained_buffer sign j i₀ z hji₀ hz
    have hquot := div_le_div_of_nonneg_left (Real.exp_pos xval₀).le
      (pow_pos (by linarith) _) hpow₀
    have hscale_eq : T.path.scale i₀ u = Real.exp xval₀ := rfl
    rw [hscale_eq] at hbuf₀
    exact hquot.trans hbuf₀
  have hscale₁ : Real.exp xval₁ / (1 + xval₁) ^ p ≤ (B.scale i₁ z).re := by
    have hbuf₁ := G.retained_buffer sign j i₁ z hji hz
    have hquot := div_le_div_of_nonneg_left (Real.exp_pos xval₁).le
      (pow_pos (by linarith) _) hpow₁
    have hscale_eq : T.path.scale i₁ u = Real.exp xval₁ := rfl
    rw [hscale_eq] at hbuf₁
    exact hquot.trans hbuf₁
  have hsum₀_re : (A₀ / 2) * (Real.exp xval₀ / (1 + xval₀) ^ p) ≤ S₀.re := by
    have h1 := mul_le_mul_of_nonneg_left hscale₀ (by positivity : 0 ≤ A₀ / 2)
    exact h1.trans hdom₀'
  have hsum₁_re : (A₁ / 2) * (Real.exp xval₁ / (1 + xval₁) ^ p) ≤ S₁.re := by
    have h1 := mul_le_mul_of_nonneg_left hscale₁ (by positivity : 0 ≤ A₁ / 2)
    exact h1.trans hdom₁'
  have hrem₀_re : -R₀ ≤ rem₀.re :=
    (abs_le.mp ((Complex.abs_re_le_norm rem₀).trans hrem₀_norm)).1
  have hrem₁_re : -R₀ ≤ rem₁.re :=
    (abs_le.mp ((Complex.abs_re_le_norm rem₁).trans hrem₁_norm)).1
  have hq₀_re : (A₀ / 2) * (Real.exp xval₀ / (1 + xval₀) ^ p) - R₀ ≤ q₀.re := by
    rw [hq₀, Complex.add_re]
    linarith
  have hq₁_re : (A₁ / 2) * (Real.exp xval₁ / (1 + xval₁) ^ p) - R₀ ≤ q₁.re := by
    rw [hq₁, Complex.add_re]
    linarith
  have hS₀_norm : ‖S₀‖ ≤ b₀ * Real.exp xval₀ := by
    have h := fastPrimaryNormBound_smc T i₀ c₀ hlow₀ hji₀ hz herr_one hgap₀
    simpa [S₀, b₀, FreePath.scale] using h
  have hS₁_norm : ‖S₁‖ ≤ b₁ * Real.exp xval₁ := by
    have h := fastPrimaryNormBound_smc T i₁ c₁ hlow₁ hji hz herr_one hgap₁
    simpa [S₁, b₁, FreePath.scale] using h
  have hq₀_norm : ‖q₀‖ ≤ b₀ * Real.exp xval₀ + R₀ := by
    rw [hq₀]
    calc
      ‖S₀ + rem₀‖ ≤ ‖S₀‖ + ‖rem₀‖ := norm_add_le _ _
      _ ≤ b₀ * Real.exp xval₀ + R₀ := add_le_add hS₀_norm hrem₀_norm
  have hq₁_norm : ‖q₁‖ ≤ b₁ * Real.exp xval₁ + R₀ := by
    rw [hq₁]
    calc
      ‖S₁ + rem₁‖ ≤ ‖S₁‖ + ‖rem₁‖ := norm_add_le _ _
      _ ≤ b₁ * Real.exp xval₁ + R₀ := add_le_add hS₁_norm hrem₁_norm
  have hgrowth₀_re := (hgrowth₀ xval₀ hready_x₀).1
  have hgrowth₁_re := (hgrowth₁ xval₁ hready_x₁).1
  have hq₀_growth_bound :
      (A₀ / 2) * Real.exp xval₀ / (1 + xval₀) ^ p - R₀ ≤ q₀.re := by
    have h := hq₀_re
    rw [← mul_div_assoc] at h
    exact h
  have hq₁_growth_bound :
      (A₁ / 2) * Real.exp xval₁ / (1 + xval₁) ^ p - R₀ ≤ q₁.re := by
    have h := hq₁_re
    rw [← mul_div_assoc] at h
    exact h
  have hlarge₀ := (hgrowth₀ xval₀ hready_x₀).2.trans_le hq₀_growth_bound
  have hlarge₁ := (hgrowth₁ xval₁ hready_x₁).2.trans_le hq₁_growth_bound
  have hfinish₀ := fastClock_growth_conclusion_smc q₀ T₁ K₁ xval₀ b₀ R₀
    (lt_of_lt_of_le hgrowth₀_re hq₀_growth_bound) (by linarith) hb₀ hR₀ hq₀_norm hlarge₀
  have hfinish₁ := fastClock_growth_conclusion_smc q₁ T₁ K₁ xval₁ b₁ R₀
    (lt_of_lt_of_le hgrowth₁_re hq₁_growth_bound) (by linarith) hb₁ hR₀ hq₁_norm hlarge₁
  refine ⟨?_, hfinish₀.1, hfinish₁.1, hfinish₀.2⟩
  rw [hord_input]
  exact (κ.box_sub hwbox).2


end SmallBallLibrary

section SmallAssembly

/-! ### Library part TF: the side facts at a fringe point -/

/-- At a far fringe point of the leading band of `L`, the depth-scaled side weight makes the real part of `L` at least
`A_L Re Z_i (1 - min(1, ε/N)/4)` minus its ordinary part, and the real part of `W` at most
`A_L σ min(1, ε/N)/64 · Re Z_i` plus its ordinary part. -/
private theorem stSide_centre {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) {W : PacketRequest m n k b}
    (hW : max 1 (N / ε) * (2 + (fastExtraWeight g + smallSlopeWeight g)) ≤ W.minimumSideWeight)
    (T : PacketTest F n b W) {sign : Bool} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign (g.leadingNode 0)).fringe)
    (hbg : ∀ l, (T.geometry.determination sign (g.leadingNode 0)).background z l =
      (fastExtension D).background (T.ordinary.value z) l) :
    0 ≤ (flagScales (fastExtension D) (T.input z) (g.leadingNode 0)).re ∧
    g.leadingCoeff 0 * (flagScales (fastExtension D) (T.input z) (g.leadingNode 0)).re * (1 - min 1 (ε / N) / 4) -
        ‖((fastChartData A).clock 0).value (complexOrdinaryPart (T.input z))‖ ≤
      (((fastChartData A).point (T.input z)).1.1).re ∧
    (((fastChartData A).point (T.input z)).1.2).re ≤
      g.leadingCoeff 0 * mixedSmallSlope S * min 1 (ε / N) / 64 *
          (flagScales (fastExtension D) (T.input z) (g.leadingNode 0)).re +
        ‖((fastChartData A).clock 1).value (complexOrdinaryPart (T.input z))‖ := by
  set i := g.leadingNode 0 with hi
  set Z := flagScales (fastExtension D) (T.input z) with hZ
  have hA : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hσ : 0 < mixedSmallSlope S := by unfold mixedSmallSlope; positivity
  have hmx : 1 ≤ max 1 (N / ε) := le_max_left _ _
  have hmx0 : 0 < max 1 (N / ε) := lt_of_lt_of_le one_pos hmx
  have hEW := fastExtraWeight_nonneg g
  have hSW := smallSlopeWeight_nonneg g
  -- the row of `L`
  have hXL : max 1 (N / ε) * (4 / g.leadingCoeff 0) * ∑ l, |g.clockRow 0 l| ≤ W.minimumSideWeight := by
    have h1 := fastExtraWeight_ge_clockRow_sm g
    have h2 : 4 / g.leadingCoeff 0 * ∑ l, |g.clockRow 0 l| ≤ 2 + (fastExtraWeight g + smallSlopeWeight g) := by
      have : 4 / g.leadingCoeff 0 * ∑ l, |g.clockRow 0 l| = 4 * (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 := by
        ring
      linarith
    calc max 1 (N / ε) * (4 / g.leadingCoeff 0) * ∑ l, |g.clockRow 0 l|
        = max 1 (N / ε) * (4 / g.leadingCoeff 0 * ∑ l, |g.clockRow 0 l|) := by ring
      _ ≤ max 1 (N / ε) * (2 + (fastExtraWeight g + smallSlopeWeight g)) :=
          mul_le_mul_of_nonneg_left h2 hmx0.le
      _ ≤ _ := hW
  obtain ⟨hnn, hrowL⟩ := sideWeight_later_row_le T (fastExtension D) hz hbg (g.clockRow 0)
    (by positivity) hXL
  -- the row of `W`
  have hXW : max 1 (N / ε) * (64 / (g.leadingCoeff 0 * mixedSmallSlope S)) * ∑ l, |g.clockRow 1 l| ≤
      W.minimumSideWeight := by
    have h2 : 64 / (g.leadingCoeff 0 * mixedSmallSlope S) * ∑ l, |g.clockRow 1 l| ≤ smallSlopeWeight g := by
      unfold smallSlopeWeight MixedUnbalancedGeometry.clockRow
      rw [abs_of_pos (mul_pos hA hσ)]
      have hs0 : 0 ≤ ∑ l, |(A.primary (g.primaryIndex 1)).coefficient l| :=
        Finset.sum_nonneg fun l _ => abs_nonneg _
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    calc max 1 (N / ε) * (64 / (g.leadingCoeff 0 * mixedSmallSlope S)) * ∑ l, |g.clockRow 1 l|
        = max 1 (N / ε) * (64 / (g.leadingCoeff 0 * mixedSmallSlope S) * ∑ l, |g.clockRow 1 l|) := by ring
      _ ≤ max 1 (N / ε) * (2 + (fastExtraWeight g + smallSlopeWeight g)) :=
          mul_le_mul_of_nonneg_left (by linarith) hmx0.le
      _ ≤ _ := hW
  obtain ⟨-, hrowW⟩ := sideWeight_later_row_le T (fastExtension D) hz hbg (g.clockRow 1)
    (by positivity) hXW
  obtain ⟨hLre, hWre⟩ := small_clocks_re_bounds g (T.input z) (fun l hl => hnn l hl.le)
  have hZi : 0 ≤ (Z i).re := hnn i le_rfl
  -- `min 1 (ε/N) * max 1 (N/ε) = 1`
  have hmm : min 1 (ε / N) * max 1 (N / ε) = 1 := by
    rcases le_total N ε with h | h
    · have h1 : N / ε ≤ 1 := (div_le_one hε).mpr h
      have h2 : 1 ≤ ε / N := (one_le_div hN).mpr h
      rw [min_eq_left h2, max_eq_left h1]; ring
    · have h1 : 1 ≤ N / ε := (one_le_div hε).mpr h
      have h2 : ε / N ≤ 1 := (div_le_one hN).mpr h
      rw [min_eq_right h2, max_eq_right h1]; field_simp
  have hm0 : 0 ≤ min 1 (ε / N) := le_min zero_le_one (by positivity)
  refine ⟨hZi, ?_, ?_⟩
  · -- `∑_{l>i} |row0| Re Z ≤ A_L min(1, ε/N)/4 · Re Z_i`
    have hL' : ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |g.clockRow 0 l| * (Z l).re ≤
        g.leadingCoeff 0 * min 1 (ε / N) / 4 * (Z i).re := by
      have hfac : 0 ≤ g.leadingCoeff 0 * min 1 (ε / N) / 4 := by positivity
      have := mul_le_mul_of_nonneg_left hrowL hfac
      have e : g.leadingCoeff 0 * min 1 (ε / N) / 4 * (max 1 (N / ε) * (4 / g.leadingCoeff 0) *
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |g.clockRow 0 l| * (Z l).re) =
          (min 1 (ε / N) * max 1 (N / ε)) *
            ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |g.clockRow 0 l| * (Z l).re := by
        field_simp
      rw [e, hmm, one_mul] at this
      exact this
    have e2 : g.leadingCoeff 0 * (Z i).re * (1 - min 1 (ε / N) / 4) =
        g.leadingCoeff 0 * (Z i).re - g.leadingCoeff 0 * min 1 (ε / N) / 4 * (Z i).re := by ring
    rw [e2]; linarith
  · have hW' : ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |g.clockRow 1 l| * (Z l).re ≤
        g.leadingCoeff 0 * mixedSmallSlope S * min 1 (ε / N) / 64 * (Z i).re := by
      have hfac : 0 ≤ g.leadingCoeff 0 * mixedSmallSlope S * min 1 (ε / N) / 64 := by positivity
      have := mul_le_mul_of_nonneg_left hrowW hfac
      have e : g.leadingCoeff 0 * mixedSmallSlope S * min 1 (ε / N) / 64 *
          (max 1 (N / ε) * (64 / (g.leadingCoeff 0 * mixedSmallSlope S)) *
            ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |g.clockRow 1 l| * (Z l).re) =
          (min 1 (ε / N) * max 1 (N / ε)) *
            ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |g.clockRow 1 l| * (Z l).re := by
        field_simp
      rw [e, hmm, one_mul] at this
      exact this
    linarith

/-! ### Library part VA: the upper side fact and the bound at a shifted clock pair -/

/-- At a fringe point of the leading band of `L`, the real part of `L` is at most `2 A_L Re Z_i` plus its ordinary
part. -/
private theorem stSide_upper {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {W : PacketRequest m n k b} (hW : 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight)
    (T : PacketTest F n b W) {sign : Bool} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign (g.leadingNode 0)).fringe)
    (hbg : ∀ l, (T.geometry.determination sign (g.leadingNode 0)).background z l =
      (fastExtension D).background (T.ordinary.value z) l) :
    (((fastChartData A).point (T.input z)).1.1).re ≤
      2 * g.leadingCoeff 0 * (flagScales (fastExtension D) (T.input z) (g.leadingNode 0)).re +
        ‖((fastChartData A).clock 0).value (complexOrdinaryPart (T.input z))‖ := by
  set i := g.leadingNode 0 with hi
  set Z := flagScales (fastExtension D) (T.input z) with hZ
  have hA : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hEW := fastExtraWeight_nonneg g
  have hSW := smallSlopeWeight_nonneg g
  have hXL : (4 / g.leadingCoeff 0) * ∑ l, |g.clockRow 0 l| ≤ W.minimumSideWeight := by
    have h1 := fastExtraWeight_ge_clockRow_sm g
    have e : 4 / g.leadingCoeff 0 * ∑ l, |g.clockRow 0 l| =
        4 * (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 := by ring
    rw [e]; linarith
  obtain ⟨hnn, hrowL⟩ := sideWeight_later_row_le T (fastExtension D) hz hbg (g.clockRow 0)
    (by positivity) hXL
  have hup := small_clock_L_re_upper g (T.input z) (fun l hl => hnn l hl.le)
  have hZi : 0 ≤ (Z i).re := hnn i le_rfl
  have hsum : ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |g.clockRow 0 l| * (Z l).re ≤
      g.leadingCoeff 0 / 4 * (Z i).re := by
    have h4 := mul_le_mul_of_nonneg_left hrowL (by positivity : (0:ℝ) ≤ g.leadingCoeff 0 / 4)
    have e : g.leadingCoeff 0 / 4 * (4 / g.leadingCoeff 0 *
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |g.clockRow 0 l| * (Z l).re) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |g.clockRow 0 l| * (Z l).re := by
      field_simp
    rw [e] at h4; exact h4
  have hAZ : 0 ≤ g.leadingCoeff 0 * (Z i).re := mul_nonneg hA.le hZi
  have e2 : g.leadingCoeff 0 / 4 * (Z i).re = (g.leadingCoeff 0 * (Z i).re) / 4 := by ring
  have e3 : 2 * g.leadingCoeff 0 * (Z i).re = 2 * (g.leadingCoeff 0 * (Z i).re) := by ring
  rw [e2] at hsum; rw [e3]
  linarith

set_option maxHeartbeats 4000000 in
open Classical in
/-- The bound at a shifted clock pair: for a depth `N > 0` and a slack `ε > 0` there are a fringe constant `K₁` and
a constant `Kt` such that, at clocks `(L, W)` within `1` of a center `(L₀, W₀)` with the fringe facts for `K₁`, the
ratio window of the bin `p`, and the side facts at the center (with `Zi = Re Z_i` at the center and `Zx` within `1`
of it), the tree output is within `Kt e^{-(N - ε) A_L Zx}` of the closed-form presentation values below `N`. -/
private theorem stShifted_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) {F : Finset ℝ} {N ε : ℝ}
    (hF : ∀ ν, ν ∈ F ↔ ν ∈ smallChargeSet S ∧ ν < N) (hN : 0 < N) (hε : 0 < ε)
    {cut cb Cb R : ℝ} (hcut : 0 < cut) (hcb : 0 < cb) (hCb : 0 < Cb) (hR : 0 ≤ R) :
    ∃ K₁ Kt : ℝ, 1 ≤ K₁ ∧ 0 ≤ Kt ∧
      ∀ (p : ℕ) (L₀ W₀ L W : ℂ) (pt : MixedCoefficientPoint S) (Zi Zx : ℝ),
        16 ≤ ‖L₀‖ → 16 ≤ ‖W₀‖ → K₁ ≤ L₀.re → 4 ≤ W₀.re →
        -(‖W₀‖ * ‖L₀‖ / 4) ≤ (W₀ * (starRingEnd ℂ) L₀).re →
        K₁ * ‖W₀‖ * L₀.re ≤ ‖L₀‖ * W₀.re →
        K₁ * (Real.log (2 + ‖L₀ / W₀‖) + Real.log (2 + ‖W₀‖)) ≤ L₀.re →
        K₁ ≤ ‖L₀ / W₀‖ → cb * 2 ^ p ≤ ‖L₀ / W₀‖ → ‖L₀ / W₀‖ ≤ Cb * 2 ^ p →
        0 ≤ Zi →
        g.leadingCoeff 0 * Zi * (1 - min 1 (ε / N) / 4) - R ≤ L₀.re →
        W₀.re ≤ g.leadingCoeff 0 * mixedSmallSlope S * min 1 (ε / N) / 64 * Zi + R →
        L₀.re ≤ 2 * g.leadingCoeff 0 * Zi + R →
        |Zx - Zi| ≤ 1 →
        ‖L - L₀‖ ≤ 1 → ‖W - W₀‖ ≤ 1 → 0 ≤ W.re →
        pt ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius) →
        (∀ ν ∈ F, ∀ l ∈ Finset.range (mixedSmallClusterBound S ν),
          Summable (fun i : MixedSmallActualIndex S => if i.1 ≤ fastCutoff cut p then
            mixedSmallActualTerm S ν l i (W / L, (Complex.exp (-((smallOmega S : ℝ) : ℂ) * W), pt)) else 0)) →
        Summable (fun T : OrderedMixedTree S => T.term L W pt) →
        ‖mixedSmallTreeOutput G (L, W) pt - ∑ ν ∈ F, stPres S ν (fastCutoff cut p) L W pt‖ ≤
          Kt * Real.exp (-((N - ε) * g.leadingCoeff 0 * Zx)) := by
  have hmN : 0 < min ε N := lt_min hε hN
  have hδ : 0 < min ε N / 4 := by linarith
  obtain ⟨A₀, θ, K', Kr, Kg, Kl, TL, K, hA₀lo, hA₀hi, hθ0, hθδ, hK'eq, hKr, hKg, hKl, hTL, hmain⟩ :=
    stClock_le G I hF hN hδ hcut hcb hCb
  have hK₀ : 1 ≤ mixedNegativeSlopeConstant S := stK₀_one_le S
  have hσ : 0 < mixedSmallSlope S := by unfold mixedSmallSlope; positivity
  have hK₀σ : mixedNegativeSlopeConstant S * mixedSmallSlope S ≤ 1 / 64 :=
    mixedNegativeSlopeConstant_mul_smallSlope_le S
  have hσ64 : mixedSmallSlope S ≤ 1 / 64 := by
    have := mul_le_mul_of_nonneg_right hK₀ hσ.le
    linarith
  have hq : (1 : ℝ) ≤ (mixedRateDenominator S : ℝ) := by exact_mod_cast I.costs.denominator_positive
  have hAL : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hK'le : (K' : ℝ) ≤ 2 * mixedNegativeSlopeConstant S + 4 := by
    rw [hK'eq]; push_cast
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ mixedNegativeSlopeConstant S)
    linarith
  have hK'0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg _
  have hΛt : 0 ≤ 4 * (mixedNegativeSlopeConstant S * (N + 2) + 9) * (R + 1) * (1 + 4 / min ε N) := by
    have : 0 ≤ 4 / min ε N := by positivity
    have : 0 ≤ mixedNegativeSlopeConstant S * (N + 2) + 9 := by nlinarith
    positivity
  refine ⟨max (max (max Kr (64 * Kg)) (max Kl TL))
      (2 * (4 * (mixedNegativeSlopeConstant S * (N + 2) + 9) * (R + 1) * (1 + 4 / min ε N)) + R + 1),
    |K| * Real.exp (N * (R + 1) + (N + ε) * g.leadingCoeff 0), ?_, by positivity, ?_⟩
  · exact le_trans hKr (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  intro p L₀ W₀ L W pt Zi Zx hL₀16 hW₀16 hL₀re hW₀re h1 h2 h4 h3 h5 h6 hZi hside₀ hside₁ hupper hZx
    hL hW hW0 hpt hsum hsumT
  have hK₁r := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hL₀re
  have hK₁r' : Kr ≤ ‖L₀ / W₀‖ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) h3
  have hK₁g : 64 * Kg ≤ max (max (max Kr (64 * Kg)) (max Kl TL))
      (2 * (4 * (mixedNegativeSlopeConstant S * (N + 2) + 9) * (R + 1) * (1 + 4 / min ε N)) + R + 1) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hK₁l : Kl ≤ max (max (max Kr (64 * Kg)) (max Kl TL))
      (2 * (4 * (mixedNegativeSlopeConstant S * (N + 2) + 9) * (R + 1) * (1 + 4 / min ε N)) + R + 1) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hK₁T : TL ≤ L₀.re :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hL₀re
  have hK₁Λ : 2 * (4 * (mixedNegativeSlopeConstant S * (N + 2) + 9) * (R + 1) * (1 + 4 / min ε N)) + R + 1 ≤
      L₀.re := le_trans (le_max_right _ _) hL₀re
  clear hK₁r
  generalize hK₁def : max (max (max Kr (64 * Kg)) (max Kl TL))
      (2 * (4 * (mixedNegativeSlopeConstant S * (N + 2) + 9) * (R + 1) * (1 + 4 / min ε N)) + R + 1) = K₁
    at hK₁g hK₁l h2 h4
  -- the center facts of the transition
  have hgap : 16 * (4 * Kg) * ‖W₀‖ * L₀.re ≤ ‖L₀‖ * W₀.re := by
    have hWL : 0 ≤ ‖W₀‖ * L₀.re := mul_nonneg (norm_nonneg _) (by linarith)
    have h7 : 64 * Kg * (‖W₀‖ * L₀.re) ≤ K₁ * (‖W₀‖ * L₀.re) := mul_le_mul_of_nonneg_right hK₁g hWL
    have e1 : 16 * (4 * Kg) * ‖W₀‖ * L₀.re = 64 * Kg * (‖W₀‖ * L₀.re) := by ring
    have e2 : K₁ * ‖W₀‖ * L₀.re = K₁ * (‖W₀‖ * L₀.re) := by ring
    linarith
  have hlog : Kl * (Real.log (2 + ‖L₀ / W₀‖) + Real.log (2 + ‖W₀‖)) ≤ L₀.re := by
    have hl0 : 0 ≤ Real.log (2 + ‖L₀ / W₀‖) + Real.log (2 + ‖W₀‖) := by
      have := Real.log_nonneg (by linarith [norm_nonneg (L₀ / W₀)] : (1 : ℝ) ≤ 2 + ‖L₀ / W₀‖)
      have := Real.log_nonneg (by linarith [norm_nonneg W₀] : (1 : ℝ) ≤ 2 + ‖W₀‖)
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hK₁l hl0) h4
  -- the side inequalities at the shifted clocks
  have hLs : L₀.re - 1 ≤ L.re := by
    have := Complex.abs_re_le_norm (L - L₀); rw [Complex.sub_re] at this
    linarith [(abs_le.mp this).1]
  have hWs : W.re ≤ W₀.re + 1 := by
    have := Complex.abs_re_le_norm (W - W₀); rw [Complex.sub_re] at this
    linarith [(abs_le.mp this).2]
  have hΛ : 4 * (mixedNegativeSlopeConstant S * (N + 2) + 9) * (R + 1) * (1 + 4 / min ε N) ≤
      g.leadingCoeff 0 * Zi := by
    have e : 2 * g.leadingCoeff 0 * Zi = 2 * (g.leadingCoeff 0 * Zi) := by ring
    rw [e] at hupper
    linarith
  obtain ⟨hET, hK'W⟩ := small_side_shift hAL hσ hK₀ hK₀σ hσ64 hK'0 hK'le hN hε hq
    hA₀lo hA₀hi hθ0 hθδ hR hZi hΛ hside₀ hside₁ hLs hWs hW0
  have hmain' := hmain p L₀ W₀ L W pt hL hW hL₀16 hW₀16 hK₁T hW₀re h1 hgap hlog
    hK₁r' h5 h6 hET hK'W hpt hsum hsumT
  have hK0 : 0 ≤ K := by
    have hn := norm_nonneg (mixedSmallTreeOutput G (L, W) pt -
      ∑ ν ∈ F, stPres S ν (fastCutoff cut p) L W pt)
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.exp_pos (-((N - 2 * (min ε N / 4)) * L.re)))
    linarith
  refine hmain'.trans ?_
  have hLre0 : 0 ≤ L.re := by linarith
  have hconv := small_depth_convert (Kt := K) hN hε hAL hZi hZx hR hK0 hLre0 (by linarith)
  rw [abs_of_nonneg hK0]
  exact hconv

/-! ### Library part WA: admissibility, the centre margins and the charge-slot inequality -/

/-- A non-real ratio is admissible for the pole lattices of every charge. -/
private theorem stAdm_of_im (S : MixedSpec) (ν : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (smallPoleLattices S ν).Admissible z := by
  refine ⟨|z.im|, abs_pos.mpr hz, fun i q => ?_⟩
  have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have him : ((((smallPoleLattices S ν).multiple i : ℝ) : ℂ) * z -
      ((((smallPoleLattices S ν).offset i + (smallPoleLattices S ν).period i * q : ℝ)) : ℂ)).im =
      ((i.val : ℝ) + 1) * z.im := by
    simp [smallPoleLattices, Complex.mul_im]
  have h1 : |z.im| ≤ ((i.val : ℝ) + 1) * |z.im| :=
    le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  have h2 : ((i.val : ℝ) + 1) * |z.im| = |((i.val : ℝ) + 1) * z.im| := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (i.val : ℝ) + 1)]
  calc |z.im| ≤ |((i.val : ℝ) + 1) * z.im| := h2 ▸ h1
    _ = |((((smallPoleLattices S ν).multiple i : ℝ) : ℂ) * z -
          ((((smallPoleLattices S ν).offset i + (smallPoleLattices S ν).period i * q : ℝ)) : ℂ)).im| := by
        rw [him]
    _ ≤ _ := Complex.abs_im_le_norm _

/-- The logarithmic size of the fringe: `log ‖L‖ ≤ ℓ` and `2 ≤ ℓ` for `ℓ = log (2 + ‖L/W‖) + log (2 + ‖W‖)` when
`‖L/W‖ ≥ 64`. -/
private theorem stLogSize {L W : ℂ} (hW : W ≠ 0) (h64 : 64 ≤ ‖L / W‖) :
    Real.log ‖L‖ ≤ Real.log (2 + ‖L / W‖) + Real.log (2 + ‖W‖) ∧
      2 ≤ Real.log (2 + ‖L / W‖) + Real.log (2 + ‖W‖) := by
  have hWn : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have hLn : 0 < ‖L‖ := by
    have : ‖L / W‖ = ‖L‖ / ‖W‖ := norm_div L W
    rw [this] at h64
    by_contra hneg; push_neg at hneg
    have h0 : ‖L‖ = 0 := le_antisymm hneg (norm_nonneg _)
    rw [h0, zero_div] at h64; linarith
  have hlw : 0 ≤ Real.log (2 + ‖W‖) := Real.log_nonneg (by linarith)
  have hsplit : ‖L‖ = ‖L / W‖ * ‖W‖ := by
    rw [norm_div]; field_simp
  have hle : ‖L‖ ≤ (2 + ‖L / W‖) * (2 + ‖W‖) := by
    rw [hsplit]; nlinarith [norm_nonneg (L / W)]
  have hlog : Real.log ‖L‖ ≤ Real.log ((2 + ‖L / W‖) * (2 + ‖W‖)) :=
    Real.log_le_log hLn hle
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  refine ⟨hlog, ?_⟩
  have h4 : (3 : ℝ) / 4 ≤ Real.log 4 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at this ⊢; linarith
  have h64 : Real.log 64 = 3 * Real.log 4 := by
    rw [show (64 : ℝ) = 4 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hmono : Real.log 64 ≤ Real.log (2 + ‖L / W‖) := Real.log_le_log (by norm_num) (by linarith)
  linarith

/-- The centre margins of `small_clocks_of_center` from the fringe facts with a large constant `K₁` and the side facts. -/
private theorem stCentre_margins {L₀ W₀ : ℂ} {K₁ T K σ A Zi R₁ m : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 64) (hT1 : 1 ≤ T) (hK1 : 1 ≤ K) (hA : 0 < A) (hR₁ : 0 ≤ R₁) (hZi : 0 ≤ Zi)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hK₁a : 64 ≤ K₁) (hK₁b : 2 * T + 2 ≤ K₁) (hK₁c : 8 * K ≤ K₁) (hK₁d : (6 * R₁ + 8) / σ ≤ K₁)
    (hLre : K₁ ≤ L₀.re) (hWre : 2 * T + 2 < W₀.re)
    (f2 : K₁ * ‖W₀‖ * L₀.re ≤ 1 * ‖L₀‖ * W₀.re)
    (f3 : K₁ ≤ ‖L₀ / W₀‖)
    (f4 : K₁ * (Real.log (2 + ‖L₀ / W₀‖) + Real.log (2 + ‖W₀‖)) ≤ L₀.re)
    (hs0 : A * Zi * (1 - m / 4) - R₁ ≤ L₀.re) (hs1 : W₀.re ≤ A * σ * m / 64 * Zi + R₁) :
    64 ≤ ‖L₀‖ ∧ 2 * T + 2 ≤ L₀.re ∧ 2 * K * (Real.log ‖L₀‖ + 2) ≤ L₀.re ∧
      4 * K * (Real.log ‖L₀‖ + 2) * ‖W₀‖ ≤ ‖L₀‖ * W₀.re ∧
      2 * ‖W₀‖ + 4 ≤ σ * ‖L₀‖ ∧ 2 * W₀.re + 4 ≤ σ * L₀.re := by
  have hL₀n : L₀.re ≤ ‖L₀‖ := Complex.re_le_norm L₀
  have hW₀n : W₀.re ≤ ‖W₀‖ := Complex.re_le_norm W₀
  have hW₀ne : W₀ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hWre; linarith
  obtain ⟨hlogL, hℓ2⟩ := stLogSize hW₀ne (by linarith)
  set ℓ := Real.log (2 + ‖L₀ / W₀‖) + Real.log (2 + ‖W₀‖) with hℓ
  have hlog2 : Real.log ‖L₀‖ + 2 ≤ 2 * ℓ := by linarith
  have hKℓ : 4 * K * (Real.log ‖L₀‖ + 2) ≤ L₀.re := by
    have h1 : 4 * K * (Real.log ‖L₀‖ + 2) ≤ 4 * K * (2 * ℓ) :=
      mul_le_mul_of_nonneg_left hlog2 (by linarith)
    have h2 : 8 * K * ℓ ≤ K₁ * ℓ := mul_le_mul_of_nonneg_right hK₁c (by linarith)
    linarith
  have hWpos : 0 < ‖W₀‖ := by linarith
  have hlogL0 : 0 ≤ Real.log ‖L₀‖ := Real.log_nonneg (by linarith)
  have hKx : 0 ≤ K * (Real.log ‖L₀‖ + 2) := mul_nonneg (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1 : 4 * K * (Real.log ‖L₀‖ + 2) * ‖W₀‖ ≤ L₀.re * ‖W₀‖ :=
      mul_le_mul_of_nonneg_right hKℓ hWpos.le
    have h2 : L₀.re * ‖W₀‖ ≤ K₁ * ‖W₀‖ * L₀.re := by
      have h0 : 0 ≤ L₀.re * ‖W₀‖ := mul_nonneg (by linarith) hWpos.le
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ K₁) h0
      linarith
    linarith
  · have hdiv : ‖L₀ / W₀‖ = ‖L₀‖ / ‖W₀‖ := norm_div L₀ W₀
    rw [hdiv, le_div_iff₀ hWpos] at f3
    have hK₁σ : 8 / σ ≤ K₁ := le_trans (div_le_div_of_nonneg_right (by linarith) hσ.le) hK₁d
    have h8 : 8 ≤ σ * K₁ := by rw [div_le_iff₀ hσ] at hK₁σ; linarith
    have h4 : 4 * ‖W₀‖ ≤ σ * ‖L₀‖ := by
      have e1 := mul_le_mul_of_nonneg_left f3 hσ.le
      have e2 := mul_le_mul_of_nonneg_right h8 hWpos.le
      linarith
    have h5 : 8 ≤ σ * ‖L₀‖ := by
      have := mul_le_mul_of_nonneg_left (by linarith : K₁ ≤ ‖L₀‖) hσ.le
      linarith
    linarith
  · have hAZ : A * Zi * (3 / 4) - R₁ ≤ L₀.re := by
      have : A * Zi * (3 / 4) ≤ A * Zi * (1 - m / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA.le hZi)
      linarith
    have hW1 : W₀.re ≤ σ / 64 * (A * Zi) + R₁ := by
      have : A * σ * m / 64 * Zi ≤ σ / 64 * (A * Zi) := by
        have h0 : 0 ≤ A * Zi * σ := by positivity
        have := mul_le_mul_of_nonneg_left hm1 h0
        linarith
      linarith
    have h6 : 6 * R₁ + 8 ≤ σ * K₁ := by rw [div_le_iff₀ hσ] at hK₁d; linarith
    have h7 : σ * K₁ ≤ σ * L₀.re := mul_le_mul_of_nonneg_left hLre hσ.le
    have h8 : σ / 64 * (A * Zi) ≤ σ / 48 * (L₀.re + R₁) := by
      have : A * Zi ≤ 4 / 3 * (L₀.re + R₁) := by linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ σ / 64)
      linarith
    have hsR : σ * R₁ ≤ 1 / 64 * R₁ := mul_le_mul_of_nonneg_right hσ1 hR₁
    linarith

/-- The charge-slot inequality of `small_slot_exponential_le` at one charge, from the side facts, the logarithmic size
of the leading scale and a large real part of `L`. -/
private theorem stCharge_ineq {q K₀ σ A K₁ X R R₁ Pm N Λ Wr lZ cA lL Zi m ν w Pn sω : ℝ}
    (hq : 1 ≤ q) (hK₀ : 0 ≤ K₀) (hK₀σ : K₀ * σ ≤ 1 / 64) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 64) (hA : 0 < A)
    (hR : 0 ≤ R) (hR₁ : 0 ≤ R₁) (hX : 0 ≤ X) (hcA : 0 ≤ cA) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hPn : 0 ≤ Pn) (hPm : Pn ≤ Pm) (hsω : 0 ≤ sω) (hN : 0 ≤ N)
    (hcase : (w = 1 ∧ Pn = 0 ∧ sω = 0) ∨ (w = ν ∧ 1 / q ≤ ν ∧ ν ≤ N ∧ sω ≤ (K₀ + 1) * ν))
    (hZi : 0 ≤ Zi) (hL : A * Zi * (1 - m / 4) - R₁ ≤ Λ) (hW : Wr ≤ A * σ * m / 64 * Zi + R₁)
    (hlZ : lZ ≤ cA + lL) (hlL0 : 0 ≤ lL) (hlL : K₁ * lL ≤ Λ) (hK₁ : 4 * q * Pm ≤ K₁)
    (hΛ : 4 * q * (X + (N + Pm + (K₀ + 1) * N) * R + Pm * cA + (K₀ + 2) * N * R₁ + R + R₁) ≤ Λ) :
    X + (w + Pn + sω) * R + Pn * lZ + sω * Wr ≤ w * Λ := by
  have hq0 : 0 < q := by linarith
  have hPm0 : 0 ≤ Pm := le_trans hPn hPm
  set inner := X + (N + Pm + (K₀ + 1) * N) * R + Pm * cA + (K₀ + 2) * N * R₁ + R + R₁ with hinner
  have hin0 : 0 ≤ inner := by
    have h1 : 0 ≤ (N + Pm + (K₀ + 1) * N) * R := by positivity
    have h2 : 0 ≤ Pm * cA := mul_nonneg hPm0 hcA
    have h3 : 0 ≤ (K₀ + 2) * N * R₁ := by positivity
    linarith
  have hin4 : inner ≤ 4 * q * inner := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 4 * q) hin0
    linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hW' : Wr ≤ σ / 64 * (A * Zi) + R₁ := by
    have : A * σ * m / 64 * Zi ≤ σ / 64 * (A * Zi) := by
      have h0 : 0 ≤ A * Zi * σ := by positivity
      have := mul_le_mul_of_nonneg_left hm1 h0
      linarith
    linarith
  have hAZ : A * Zi ≤ 4 / 3 * (Λ + R₁) := by
    have : A * Zi * (3 / 4) ≤ A * Zi * (1 - m / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA.le hZi)
    linarith
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hνq, hνN, hsν⟩
  · simp only [add_zero, zero_mul, one_mul]
    have h1 : 0 ≤ (N + Pm + (K₀ + 1) * N) * R := by positivity
    have h2 : 0 ≤ Pm * cA := mul_nonneg hPm0 hcA
    have h3 : 0 ≤ (K₀ + 2) * N * R₁ := by positivity
    linarith
  · have hqν : 1 ≤ q * w := by rw [div_le_iff₀ hq0] at hνq; linarith
    have hν0 : 0 ≤ w := (mul_nonneg_iff_of_pos_left hq0).mp (by linarith)
    have hΛq : Λ ≤ q * (w * Λ) := by
      have := mul_le_mul_of_nonneg_right hqν hΛ0
      have e : q * w * Λ = q * (w * Λ) := by ring
      linarith
    have h4in : 4 * inner ≤ w * Λ := by
      have : q * (4 * inner) ≤ q * (w * Λ) := by linarith
      exact le_of_mul_le_mul_left this hq0
    have h4P : 4 * (Pm * lL) ≤ w * Λ := by
      have h1 : 4 * q * Pm * lL ≤ K₁ * lL := mul_le_mul_of_nonneg_right hK₁ hlL0
      have : q * (4 * (Pm * lL)) ≤ q * (w * Λ) := by linarith
      exact le_of_mul_le_mul_left this hq0
    have t1 : (w + Pn + sω) * R ≤ (N + Pm + (K₀ + 1) * N) * R := by
      have : sω ≤ (K₀ + 1) * N := le_trans hsν (mul_le_mul_of_nonneg_left hνN (by linarith))
      exact mul_le_mul_of_nonneg_right (by linarith) hR
    have t2 : Pn * lZ ≤ Pm * cA + Pm * lL := by
      have h1 : Pn * lZ ≤ Pn * (cA + lL) := mul_le_mul_of_nonneg_left hlZ hPn
      have h2 : Pn * (cA + lL) ≤ Pm * (cA + lL) := mul_le_mul_of_nonneg_right hPm (by linarith)
      linarith
    have t4 : sω * Wr ≤ w / 1536 * (Λ + R₁) + (K₀ + 1) * N * R₁ := by
      have h1 : sω * Wr ≤ sω * (σ / 64 * (A * Zi) + R₁) := mul_le_mul_of_nonneg_left hW' hsω
      have h2 : σ / 64 * (A * Zi) ≤ σ / 48 * (Λ + R₁) := by
        have := mul_le_mul_of_nonneg_left hAZ (by positivity : (0 : ℝ) ≤ σ / 64)
        linarith
      have h3 : sω * (σ / 64 * (A * Zi)) ≤ sω * (σ / 48 * (Λ + R₁)) := mul_le_mul_of_nonneg_left h2 hsω
      have hK₁σ : (K₀ + 1) * σ ≤ 1 / 32 := by linarith
      have h4 : sω * σ ≤ w / 32 := by
        have h1 := mul_le_mul_of_nonneg_right hsν hσ.le
        have h2 := mul_le_mul_of_nonneg_left hK₁σ hν0
        have e : (K₀ + 1) * w * σ = w * ((K₀ + 1) * σ) := by ring
        linarith
      have h5 : sω * (σ / 48 * (Λ + R₁)) ≤ w / 1536 * (Λ + R₁) := by
        have hΛR : 0 ≤ Λ + R₁ := by linarith
        have := mul_le_mul_of_nonneg_right h4 hΛR
        have e1 : sω * (σ / 48 * (Λ + R₁)) = sω * σ * (Λ + R₁) / 48 := by ring
        have e2 : w / 1536 * (Λ + R₁) = w / 32 * (Λ + R₁) / 48 := by ring
        linarith
      have h6 : sω * R₁ ≤ (K₀ + 1) * N * R₁ := by
        have : sω ≤ (K₀ + 1) * N := le_trans hsν (mul_le_mul_of_nonneg_left hνN (by linarith))
        exact mul_le_mul_of_nonneg_right this hR₁
      have e : sω * (σ / 64 * (A * Zi) + R₁) = sω * (σ / 64 * (A * Zi)) + sω * R₁ := by ring
      linarith
    have hwR : w / 1536 * R₁ ≤ N * R₁ := by
      have : w / 1536 ≤ N := by linarith
      exact mul_le_mul_of_nonneg_right this hR₁
    have hin' : X + (N + Pm + (K₀ + 1) * N) * R + Pm * cA + (K₀ + 1) * N * R₁ + N * R₁ ≤ inner := by
      have : (K₀ + 1) * N * R₁ + N * R₁ = (K₀ + 2) * N * R₁ := by ring
      linarith
    linarith

/-! ### Library part WB: the ratio clauses of the rooms and the damping slot -/

/-- The retained-ratio clauses of the rooms at clocks with the clock facts of `small_clock_facts_of_near`: nonzero
clocks, a small non-real inverse ratio, a non-real ratio, and the slope budget of the bin for every slope shift up to
`q K₀ N + 1`. -/
private theorem stRatio_room {L₀ W₀ L W : ℂ} {q cut cb K₁ N K₀ rr : ℝ} {pn : ℕ} (hq : 1 ≤ q) (hcut0 : 0 ≤ cut)
    (hcb : 0 < cb) (hcutcb : 16 * cut ≤ q * cb) (hK₀N : 0 ≤ K₀ * N) (hK₁ : 32 * (2 + q * K₀ * N) ≤ q * K₁)
    (hK₁0 : 0 < K₁) (hrr : 2 < rr * K₁) (hW₀ : W₀ ≠ 0)
    (hK₁L : K₁ ≤ ‖L₀ / W₀‖) (hlo : cb * 2 ^ pn ≤ ‖L₀ / W₀‖)
    (h1 : -‖W / L‖ / 2 < (W / L).re) (h2 : ‖W / L‖ ≤ 2 * ‖W₀‖ / ‖L₀‖) (h3 : 3 ≤ L.re) (h4 : 3 ≤ W.re)
    (h6 : ‖W / L‖ * W.re / (2 * ‖W‖) ≤ |(W / L).im|) :
    L ≠ 0 ∧ W ≠ 0 ∧ ‖W / L‖ < rr ∧ (W / L).im ≠ 0 ∧ (L / W).im ≠ 0 ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ q * K₀ * N + 1 →
        4 * ((fastCutoff cut (pn : ℤ) : ℝ) + s) * ‖W / L‖ < q := by
  have hL : L ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at h3; linarith
  have hW : W ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at h4; linarith
  have hρ0 : 0 < ‖L₀ / W₀‖ := lt_of_lt_of_le hK₁0 hK₁L
  have hL₀ : L₀ ≠ 0 := by
    intro h0; rw [h0, zero_div, norm_zero] at hρ0; exact lt_irrefl _ hρ0
  have hL₀n : 0 < ‖L₀‖ := norm_pos_iff.mpr hL₀
  have hW₀n : 0 < ‖W₀‖ := norm_pos_iff.mpr hW₀
  have hratio : 2 * ‖W₀‖ / ‖L₀‖ = 2 / ‖L₀ / W₀‖ := by
    rw [norm_div]; field_simp
  rw [hratio] at h2
  have hh0 : 0 < ‖W / L‖ := norm_pos_iff.mpr (div_ne_zero hW hL)
  have hWn : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have him : (W / L).im ≠ 0 := by
    have : 0 < ‖W / L‖ * W.re / (2 * ‖W‖) := by
      have : 0 < W.re := by linarith
      positivity
    intro h0; rw [h0, abs_zero] at h6; linarith
  have him' : (L / W).im ≠ 0 := by
    rw [← inv_div, Complex.inv_im]
    have hns : 0 < Complex.normSq (W / L) := Complex.normSq_pos.mpr (div_ne_zero hW hL)
    intro h0
    rw [neg_div, neg_eq_zero, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact him h0
    · exact (ne_of_gt hns) h0
  have h2' : ‖W / L‖ * ‖L₀ / W₀‖ ≤ 2 := by
    rw [le_div_iff₀ hρ0] at h2; exact h2
  refine ⟨hL, hW, ?_, him, him', ?_⟩
  · have : ‖W / L‖ * K₁ ≤ 2 := le_trans (mul_le_mul_of_nonneg_left hK₁L hh0.le) h2'
    nlinarith
  · intro s hs0 hs
    have hM : (fastCutoff cut (pn : ℤ) : ℝ) ≤ cut * 2 ^ pn + 1 := by
      unfold fastCutoff
      push_cast
      rw [zpow_natCast]
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ cut * 2 ^ pn)
      linarith
    have hM0 : (0 : ℝ) ≤ fastCutoff cut (pn : ℤ) := Nat.cast_nonneg _
    have hp0 : (0 : ℝ) < 2 ^ pn := by positivity
    -- 8 cut 2^p ‖h‖ ≤ q/2 and 8 (1 + s) ‖h‖ ≤ q/4
    have hA : 4 * (cut * 2 ^ pn) * ‖W / L‖ ≤ q / 2 := by
      have e1 : cut * 2 ^ pn * (‖W / L‖ * ‖L₀ / W₀‖) ≤ cut * 2 ^ pn * 2 :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
      have e2 := mul_le_mul_of_nonneg_right hlo hh0.le
      have e3 : 4 * cut * (cb * 2 ^ pn * ‖W / L‖) ≤ 4 * cut * (‖L₀ / W₀‖ * ‖W / L‖) :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      have e4 := mul_le_mul_of_nonneg_left h2' (by positivity : (0 : ℝ) ≤ 4 * cut)
      have e5 : cb * (4 * (cut * 2 ^ pn) * ‖W / L‖) ≤ cb * (q / 2) := by linarith
      exact le_of_mul_le_mul_left e5 hcb
    have hB : 4 * (1 + s) * ‖W / L‖ ≤ q / 4 := by
      have e1 : (1 + s) * (‖W / L‖ * K₁) ≤ (1 + s) * 2 :=
        mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hK₁L hh0.le) h2') (by linarith)
      have e2 : q * (4 * (1 + s) * ‖W / L‖) * K₁ ≤ q * 8 * (1 + s) := by nlinarith
      have e3 : 32 * (1 + s) ≤ q * K₁ := by nlinarith
      have e4 : K₁ * (q * (4 * (1 + s) * ‖W / L‖)) ≤ K₁ * (q * (q / 4)) := by nlinarith
      have e5 := le_of_mul_le_mul_left e4 hK₁0
      have hq0 : 0 < q := by linarith
      have e6 : q * (4 * (1 + s) * ‖W / L‖) ≤ q * (q / 4) := e5
      exact le_of_mul_le_mul_left e6 hq0
    have : 4 * ((fastCutoff cut (pn : ℤ) : ℝ) + s) * ‖W / L‖ ≤
        4 * (cut * 2 ^ pn) * ‖W / L‖ + 4 * (1 + s) * ‖W / L‖ := by
      have := mul_le_mul_of_nonneg_right hM hh0.le
      nlinarith
    linarith

/-- The damping-slot inequality of `small_slot_exponential_le` from `A_W ‖Z_n‖ ≤ 2 ‖W‖` and `Kc (log ‖W‖ + 1) < Re W`. -/
private theorem stW_slot {Wc : ℂ} {Zn : ℂ} {AW ω X R Kc : ℝ} (hAW : 0 < AW) (hω : 0 < ω) (hX : 0 ≤ X) (hR : 0 ≤ R)
    (hZn : Zn ≠ 0) (hle : AW * ‖Zn‖ ≤ 2 * ‖Wc‖) (hW1 : 1 ≤ ‖Wc‖)
    (hKc : (X + (ω + 1) * R + |Real.log 2 - Real.log AW| + 1) / ω ≤ Kc)
    (hcov : Kc * (Real.log ‖Wc‖ + 1) < Wc.re) :
    X + (ω + 1) * R + Real.log ‖Zn‖ ≤ ω * Wc.re := by
  have hZn0 : 0 < ‖Zn‖ := norm_pos_iff.mpr hZn
  have hWc0 : 0 < ‖Wc‖ := by linarith
  have hlogZ : Real.log ‖Zn‖ ≤ Real.log 2 - Real.log AW + Real.log ‖Wc‖ := by
    have h1 : ‖Zn‖ ≤ 2 * ‖Wc‖ / AW := by rw [le_div_iff₀ hAW]; linarith
    have h2 := Real.log_le_log hZn0 h1
    rw [Real.log_div (by positivity) hAW.ne', Real.log_mul (by norm_num) hWc0.ne'] at h2
    linarith
  have hlw : 0 ≤ Real.log ‖Wc‖ := Real.log_nonneg hW1
  set c₁ := X + (ω + 1) * R + |Real.log 2 - Real.log AW| with hc₁
  have hc₁0 : 0 ≤ c₁ := by
    have : 0 ≤ (ω + 1) * R := by positivity
    have := abs_nonneg (Real.log 2 - Real.log AW)
    linarith
  have hKc' : c₁ + 1 ≤ ω * Kc := by
    rw [div_le_iff₀ hω] at hKc; linarith
  have h3 : (c₁ + 1) * (Real.log ‖Wc‖ + 1) ≤ ω * Kc * (Real.log ‖Wc‖ + 1) :=
    mul_le_mul_of_nonneg_right hKc' (by linarith)
  have h4 : ω * (Kc * (Real.log ‖Wc‖ + 1)) ≤ ω * Wc.re := mul_le_mul_of_nonneg_left hcov.le hω.le
  have h5 : c₁ + Real.log ‖Wc‖ ≤ (c₁ + 1) * (Real.log ‖Wc‖ + 1) := by nlinarith
  have habs := le_abs_self (Real.log 2 - Real.log AW)
  nlinarith

/-- The real part of the conjugate product is symmetric. -/
private theorem stRe_mul_conj_comm (L W : ℂ) :
    (L * (starRingEnd ℂ) W).re = (W * (starRingEnd ℂ) L).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Shifted coefficient points of the inner box lie in the doubled box. -/
private theorem stBox_shift {S : MixedSpec} {a i p ρ : ℝ} {x y : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S a i p) (hy : ‖y‖ < ρ) (hρ : ρ ≤ min a (min i p)) :
    x + y ∈ mixedCoefficientBox S (2 * a) (2 * i) (2 * p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have ha : ρ ≤ a := hρ.trans (min_le_left _ _)
  have hi : ρ ≤ i := hρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hp : ρ ≤ p := hρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have n1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have n2 : ‖y.2.1‖ ≤ ‖y‖ := (norm_fst_le y.2).trans (norm_snd_le y)
  have n3 : ‖y.2.2.1‖ ≤ ‖y‖ := ((norm_fst_le y.2.2).trans (norm_snd_le y.2)).trans (norm_snd_le y)
  have n4 : ‖y.2.2.2‖ ≤ ‖y‖ := ((norm_snd_le y.2.2).trans (norm_snd_le y.2)).trans (norm_snd_le y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ‖(x + y).1‖ ≤ ‖x.1‖ + ‖y.1‖ := norm_add_le _ _
      _ < 2 * a := by linarith
  · calc ‖(x + y).2.1‖ ≤ ‖x.2.1‖ + ‖y.2.1‖ := norm_add_le _ _
      _ < 2 * a := by linarith
  · have e : (x + y).2.2.1 - (S.stateCenter : ℂ) = (x.2.2.1 - (S.stateCenter : ℂ)) + y.2.2.1 := by
      simp only [Prod.snd_add, Prod.fst_add]; ring
    calc ‖(x + y).2.2.1 - (S.stateCenter : ℂ)‖ ≤ ‖x.2.2.1 - (S.stateCenter : ℂ)‖ + ‖y.2.2.1‖ := by
          rw [e]; exact norm_add_le _ _
      _ < 2 * i := by linarith
  · have e : (x + y).2.2.2 - complexify S.parameterCenter = (x.2.2.2 - complexify S.parameterCenter) + y.2.2.2 := by
      simp only [Prod.snd_add]; abel
    calc ‖(x + y).2.2.2 - complexify S.parameterCenter‖ ≤
          ‖x.2.2.2 - complexify S.parameterCenter‖ + ‖y.2.2.2‖ := by rw [e]; exact norm_add_le _ _
      _ < 2 * p := by linarith

/-- The doubled box lies in the box with four times the radii. -/
private theorem stBox_mono {S : MixedSpec} {a i p : ℝ} (ha : 0 ≤ a) (hi : 0 ≤ i) (hp : 0 ≤ p)
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedCoefficientBox S (2 * a) (2 * i) (2 * p)) :
    x ∈ mixedCoefficientBox S (4 * a) (4 * i) (4 * p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩


/-! ### Library part WC: the assembly on the balls -/

/-- `log ‖Z‖ ≤ |log 2 - log A| + log ‖V‖` from `A ‖Z‖ ≤ 2 ‖V‖`. -/
private theorem stLog_le {Z V : ℂ} {A : ℝ} (hA : 0 < A) (hZ : Z ≠ 0) (hV : V ≠ 0) (hle : A * ‖Z‖ ≤ 2 * ‖V‖) :
    Real.log ‖Z‖ ≤ |Real.log 2 - Real.log A| + Real.log ‖V‖ := by
  have hZ0 : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
  have hV0 : 0 < ‖V‖ := norm_pos_iff.mpr hV
  have h1 : ‖Z‖ ≤ 2 * ‖V‖ / A := by rw [le_div_iff₀ hA]; linarith
  have h2 := Real.log_le_log hZ0 h1
  rw [Real.log_div (by positivity) hA.ne', Real.log_mul (by norm_num) hV0.ne'] at h2
  have := le_abs_self (Real.log 2 - Real.log A)
  linarith

/-- The charge facts used by the slot inequality: at charge zero the weight is one and the lead power and the slope
shift vanish; at a positive lattice charge `ν ≤ N` the weight is `ν ≥ 1/q` and the slope shift times `ω` is at most
`(K₀ + 1) ν`. -/
private theorem stCharge_case (S : MixedSpec) {ν N : ℝ} (hν : 0 ≤ ν) (hνN : ν ≤ N)
    (hlat : ∃ k : ℕ, ν = (k : ℝ) / (mixedRateDenominator S : ℝ)) (hq : (1 : ℝ) ≤ (mixedRateDenominator S : ℝ)) :
    (fastChargeWeight ν = 1 ∧ (smallLeadPower S ν : ℝ) = 0 ∧
        (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) = 0) ∨
      (fastChargeWeight ν = ν ∧ 1 / (mixedRateDenominator S : ℝ) ≤ ν ∧ ν ≤ N ∧
        (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) ≤ (mixedNegativeSlopeConstant S + 1) * ν) := by
  have hq0 : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by linarith
  have hω : ((smallOmega S : ℚ) : ℝ) = 1 / (mixedRateDenominator S : ℝ) := by
    simp [smallOmega]
  by_cases h0 : ν = 0
  · subst h0
    left
    have hcb : mixedSmallClusterBound S 0 = 1 := by simp [mixedSmallClusterBound]
    have hs0 : mixedSmallInverseShift S 0 = 0 := by simp [mixedSmallInverseShift]
    have hP0 : smallLeadPower S 0 = 0 := by simp [smallLeadPower, hcb, hs0]
    have hσ0 : mixedSmallSlopeShift S 0 = 0 := by simp [mixedSmallSlopeShift]
    refine ⟨by simp [fastChargeWeight], by simp [hP0], by simp [hσ0]⟩
  · right
    obtain ⟨kk, hk⟩ := hlat
    have hkk : kk ≠ 0 := by
      rintro rfl; apply h0; rw [hk]; simp
    have hk1 : (1 : ℝ) ≤ kk := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hkk
    have hνq : 1 / (mixedRateDenominator S : ℝ) ≤ ν := by
      rw [hk]; exact div_le_div_of_nonneg_right hk1 hq0.le
    refine ⟨by simp [fastChargeWeight, h0], hνq, hνN, ?_⟩
    have hK₀ : 0 ≤ mixedNegativeSlopeConstant S := le_trans zero_le_one (stK₀_one_le S)
    have hc := Nat.ceil_lt_add_one
      (by positivity : (0 : ℝ) ≤ (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * ν)
    have hs : (mixedSmallSlopeShift S ν : ℝ) ≤
        (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * ν + 1 := by
      unfold mixedSmallSlopeShift; linarith
    have hω' : (smallOmega S : ℝ) = 1 / (mixedRateDenominator S : ℝ) := hω
    rw [hω']
    have hνq' : 1 ≤ (mixedRateDenominator S : ℝ) * ν := by
      rw [div_le_iff₀ hq0] at hνq; linarith
    rw [mul_one_div, div_le_iff₀ hq0]
    nlinarith

/-- The finite sum of the shifted presentation values below `N` is the sum of the closed-form values. -/
private theorem stFinsum_eq {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ε ε' N : ℝ) (Fs : Finset ℝ) (hFiff : ∀ ν, ν ∈ Fs ↔ ν ∈ smallChargeSet S ∧ ν < N)
    (hF0 : ∀ ν ∈ Fs, 0 ≤ ν) (p : ℤ) (x : ComplexSpace (n + k)) (v : (ℂ × ℂ) × MixedCoefficientPoint S) :
    ∑ᶠ (ν : ℝ) (_ : ν ∈ {ν : ℝ | ν ∈ smallChargeSet S ∧ ν < N}),
        (if hν : 0 ≤ ν then
          smallValueShift g (fastChartData A) ε ε' ν false p ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x) v
        else 0) =
      ∑ ν ∈ Fs, stPres S ν (fastCutoff ε p) ((fastChartData A).point x + v).1.1
        ((fastChartData A).point x + v).1.2 ((fastChartData A).point x + v).2 := by
  have hset : {ν : ℝ | ν ∈ smallChargeSet S ∧ ν < N} = ↑Fs := by
    ext ν; simp [hFiff]
  rw [hset, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl (fun ν hν => ?_)
  rw [dif_pos (hF0 ν hν), smallValueShift_pointAt_zero_eq g ε ε' ν (hF0 ν hν) ((hFiff ν).mp hν).1 p x v]
  rfl


set_option maxHeartbeats 8000000 in
open Classical in
/-- The shifted transition on the balls, for every depth, under the box bound `|Im B_W| ≤ 1/8` of the ordinary part of
`W` (the polygon margin). -/
private theorem smallShiftedTransitionBalls_of_im {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G)
    (hbox : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedSmallInnerBox G)
    (hIm : ∀ w ∈ κ.box, |(((fastChartData A).clock 1).value w).im| ≤ 1 / 8)
    (N ε : ℝ) (hε : 0 < ε) : ∃ K₁ ρ : ℝ, 0 < ρ ∧ SmallShiftedTransitionBalls P g I κ N ε K₁ ρ := by
  -- the charges below `N`
  obtain ⟨hlat, hfin⟩ := smallChargeSet_lattice I.costs
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset ℝ, Fs = (hfin N).toFinset := ⟨_, rfl⟩
  have hFiff : ∀ ν, ν ∈ Fs ↔ ν ∈ smallChargeSet S ∧ ν < N := fun ν => by simp [hFs]
  have hF0 : ∀ ν ∈ Fs, 0 ≤ ν := by
    intro ν hν
    obtain ⟨kk, hk⟩ := hlat ν ((hFiff ν).mp hν).1
    rw [hk]; positivity
  have hq1 : (1 : ℝ) ≤ (mixedRateDenominator S : ℝ) := by exact_mod_cast I.costs.denominator_positive
  have hq0 : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by linarith
  have hωq : ((smallOmega S : ℚ) : ℝ) = 1 / (mixedRateDenominator S : ℝ) := by simp [smallOmega]
  have hω : (0 : ℝ) < (smallOmega S : ℝ) := by rw [hωq]; positivity
  have hK₀1 : 1 ≤ mixedNegativeSlopeConstant S := stK₀_one_le S
  have hσ : 0 < mixedSmallSlope S := by unfold mixedSmallSlope; positivity
  have hK₀σ : mixedNegativeSlopeConstant S * mixedSmallSlope S ≤ 1 / 64 :=
    mixedNegativeSlopeConstant_mul_smallSlope_le S
  have hσ64 : mixedSmallSlope S ≤ 1 / 64 := by
    have := mul_le_mul_of_nonneg_right hK₀1 hσ.le
    linarith
  have hAL : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hAW : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hin : g.leadingNode 0 < g.leadingNode 1 := by
    simpa [otherMixedClock] using g.dominant_earlier
  -- bounds of the ordinary parts
  obtain ⟨R₀, hR₀1, hR₀⟩ := exists_clock_box_bound_local_sm κ
  have hBk0 : 0 ≤ κ.backgroundBound :=
    (norm_nonneg _).trans (κ.box_background _ κ.germ_mem_box (g.leadingNode 0))
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = max R₀ κ.backgroundBound := ⟨_, rfl⟩
  have hRR₀ : R₀ ≤ R := hRdef ▸ le_max_left _ _
  have hRBk : κ.backgroundBound ≤ R := hRdef ▸ le_max_right _ _
  have hR0 : 0 ≤ R := by linarith
  -- the depth of the side facts
  obtain ⟨Np, hNpdef⟩ : ∃ Np : ℝ, Np = if 0 < N then N else ε := ⟨_, rfl⟩
  have hNp : 0 < Np := by rw [hNpdef]; split_ifs with h; exacts [h, hε]
  have hNpN : 0 < N → Np = N := fun h => by rw [hNpdef, if_pos h]
  have hside_w : ∀ (W : PacketRequest m n k b),
      max 1 (N / ε) * (2 + (fastExtraWeight g + smallSlopeWeight g)) ≤ W.minimumSideWeight →
      max 1 (Np / ε) * (2 + (fastExtraWeight g + smallSlopeWeight g)) ≤ W.minimumSideWeight := by
    intro W hW
    by_cases h : 0 < N
    · rw [hNpN h]; exact hW
    · have hNp' : Np = ε := by rw [hNpdef, if_neg h]
      rw [hNp', div_self hε.ne', max_self]
      have h0 : 0 ≤ 2 + (fastExtraWeight g + smallSlopeWeight g) := by
        linarith [fastExtraWeight_nonneg g, smallSlopeWeight_nonneg g]
      have := mul_le_mul_of_nonneg_right (le_max_left 1 (N / ε)) h0
      exact this.trans hW
  -- the bin window
  obtain ⟨cb, hcbdef⟩ : ∃ cb : ℝ, cb = (31 / 33 : ℝ) * (g.leadingCoeff 0 / g.leadingCoeff 1) *
      Real.exp (-(3 * κ.backgroundBound)) / 2 := ⟨_, rfl⟩
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = (33 / 31 : ℝ) * (g.leadingCoeff 0 / g.leadingCoeff 1) *
      Real.exp (3 * κ.backgroundBound) * 2 := ⟨_, rfl⟩
  have hcb : 0 < cb := by rw [hcbdef]; positivity
  have hCb : 0 < Cb := by rw [hCbdef]; positivity
  have hcutcb : 16 * κ.cutoff ≤ (mixedRateDenominator S : ℝ) * cb := by
    have h1 := κ.cutoff_small
    rw [neg_mul] at h1
    have h2 : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-(3 * κ.backgroundBound)) := by positivity
    have h3 : cb = (31 / 66 : ℝ) * (g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-(3 * κ.backgroundBound))) := by
      rw [hcbdef]; ring
    have h4 : cb ≤ (mixedRateDenominator S : ℝ) * cb := by
      have := mul_le_mul_of_nonneg_right hq1 hcb.le
      linarith
    linarith
  -- the transition constants (used for `N > 0`)
  obtain ⟨K₁s, Kt, hK₁s, hKt, hmain⟩ : ∃ K₁s Kt : ℝ, 1 ≤ K₁s ∧ 0 ≤ Kt ∧
      (0 < N → ∀ (p : ℕ) (L₀ W₀ L W : ℂ) (pt : MixedCoefficientPoint S) (Zi Zx : ℝ),
        16 ≤ ‖L₀‖ → 16 ≤ ‖W₀‖ → K₁s ≤ L₀.re → 4 ≤ W₀.re →
        -(‖W₀‖ * ‖L₀‖ / 4) ≤ (W₀ * (starRingEnd ℂ) L₀).re →
        K₁s * ‖W₀‖ * L₀.re ≤ ‖L₀‖ * W₀.re →
        K₁s * (Real.log (2 + ‖L₀ / W₀‖) + Real.log (2 + ‖W₀‖)) ≤ L₀.re →
        K₁s ≤ ‖L₀ / W₀‖ → cb * 2 ^ p ≤ ‖L₀ / W₀‖ → ‖L₀ / W₀‖ ≤ Cb * 2 ^ p →
        0 ≤ Zi →
        g.leadingCoeff 0 * Zi * (1 - min 1 (ε / N) / 4) - R ≤ L₀.re →
        W₀.re ≤ g.leadingCoeff 0 * mixedSmallSlope S * min 1 (ε / N) / 64 * Zi + R →
        L₀.re ≤ 2 * g.leadingCoeff 0 * Zi + R →
        |Zx - Zi| ≤ 1 →
        ‖L - L₀‖ ≤ 1 → ‖W - W₀‖ ≤ 1 → 0 ≤ W.re →
        pt ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius) →
        (∀ ν ∈ Fs, ∀ l ∈ Finset.range (mixedSmallClusterBound S ν),
          Summable (fun i : MixedSmallActualIndex S => if i.1 ≤ fastCutoff κ.cutoff p then
            mixedSmallActualTerm S ν l i (W / L, (Complex.exp (-((smallOmega S : ℝ) : ℂ) * W), pt)) else 0)) →
        Summable (fun T : OrderedMixedTree S => T.term L W pt) →
        ‖mixedSmallTreeOutput G (L, W) pt - ∑ ν ∈ Fs, stPres S ν (fastCutoff κ.cutoff p) L W pt‖ ≤
          Kt * Real.exp (-((N - ε) * g.leadingCoeff 0 * Zx))) := by
    by_cases hN : 0 < N
    · obtain ⟨a1, a2, a3, a4, a5⟩ := stShifted_le g G I hFiff hN hε κ.cutoff_pos hcb hCb hR0
      exact ⟨a1, a2, a3, a4, fun _ => a5⟩
    · exact ⟨1, 0, le_rfl, le_rfl, fun h => absurd h hN⟩
  -- the slot constants
  obtain ⟨K₂f, hK₂f⟩ : ∃ K₂f : ℝ → ℝ, ∀ ν (hν : 0 ≤ ν), 1 ≤ K₂f ν ∧ ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) →
      (∀ l : Fin m, g.leadingNode 0 ≤ l →
        ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤ 1) →
      ∀ s : FastSlotIndex g,
        ‖((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1 (fastSlotEquiv g s)‖ ≤
          K₂f ν * ‖Complex.exp (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) *
            flagScales (fastExtension D) x₀ l)‖ := by
    refine ⟨fun ν => if hν : 0 ≤ ν then Classical.choose (small_slot_ball_bound g κ ν hν) else 1,
      fun ν hν => ?_⟩
    simp only [dif_pos hν]
    exact Classical.choose_spec (small_slot_ball_bound g κ ν hν)
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = ∑ ν ∈ Fs, |Real.log (2 * K₂f ν / κ.slot)| := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hXdef]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hXν : ∀ ν ∈ Fs, Real.log (2 * K₂f ν / κ.slot) ≤ X := by
    intro ν hν
    rw [hXdef]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun ν => |Real.log (2 * K₂f ν / κ.slot)|) (fun _ _ => abs_nonneg _) hν)
  obtain ⟨Pm, hPmdef⟩ : ∃ Pm : ℝ, Pm = ∑ ν ∈ Fs, (smallLeadPower S ν : ℝ) := ⟨_, rfl⟩
  have hPm : ∀ ν ∈ Fs, (smallLeadPower S ν : ℝ) ≤ Pm := by
    intro ν hν
    rw [hPmdef]
    exact Finset.single_le_sum (f := fun ν => (smallLeadPower S ν : ℝ)) (fun _ _ => Nat.cast_nonneg _) hν
  have hPm0 : 0 ≤ Pm := by rw [hPmdef]; exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  obtain ⟨Nn, hNndef⟩ : ∃ Nn : ℝ, Nn = max N 0 := ⟨_, rfl⟩
  have hNn0 : 0 ≤ Nn := hNndef ▸ le_max_right _ _
  have hNNn : N ≤ Nn := hNndef ▸ le_max_left _ _
  obtain ⟨cA, hcAdef⟩ : ∃ cA : ℝ, cA = |Real.log 2 - Real.log (g.leadingCoeff 0)| := ⟨_, rfl⟩
  have hcA0 : 0 ≤ cA := hcAdef ▸ abs_nonneg _
  obtain ⟨inn, hinndef⟩ : ∃ inn : ℝ, inn = X + (Nn + Pm + (mixedNegativeSlopeConstant S + 1) * Nn) * R + Pm * cA +
      (mixedNegativeSlopeConstant S + 2) * Nn * R + R + R := ⟨_, rfl⟩
  have hinn0 : 0 ≤ inn := by
    rw [hinndef]
    have : 0 ≤ (Nn + Pm + (mixedNegativeSlopeConstant S + 1) * Nn) * R := by positivity
    have : 0 ≤ Pm * cA := mul_nonneg hPm0 hcA0
    have : 0 ≤ (mixedNegativeSlopeConstant S + 2) * Nn * R := by positivity
    linarith
  obtain ⟨Kc, hKcdef⟩ : ∃ Kc : ℝ, Kc = (X + ((smallOmega S : ℝ) + 1) * R +
      |Real.log 2 - Real.log (g.leadingCoeff 1)| + 1) / (smallOmega S : ℝ) + 1 := ⟨_, rfl⟩
  have hKc : (X + ((smallOmega S : ℝ) + 1) * R + |Real.log 2 - Real.log (g.leadingCoeff 1)| + 1) /
      (smallOmega S : ℝ) ≤ Kc := by rw [hKcdef]; linarith
  have hKc1 : 1 ≤ Kc := by
    rw [hKcdef]
    have : 0 ≤ (X + ((smallOmega S : ℝ) + 1) * R + |Real.log 2 - Real.log (g.leadingCoeff 1)| + 1) /
      (smallOmega S : ℝ) := by
      have : 0 ≤ ((smallOmega S : ℝ) + 1) * R := by positivity
      have := abs_nonneg (Real.log 2 - Real.log (g.leadingCoeff 1))
      positivity
    linarith
  have hrr : 0 < mixedRetainedRadius S := by unfold mixedRetainedRadius; positivity
  -- the fringe constant
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : ℝ, K₁ = K₁s + 64 + (2 * P.threshold + 2) + 8 * P.offset +
      (6 * R + 8) / mixedSmallSlope S + 4 * (mixedRateDenominator S : ℝ) * Pm +
      4 * (mixedRateDenominator S : ℝ) * inn + (2 * g.leadingCoeff 0 + R) +
      32 * (2 + (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * Nn) / (mixedRateDenominator S : ℝ) +
      3 / mixedRetainedRadius S + Cb := ⟨_, rfl⟩
  have hT1 : 1 ≤ P.threshold := by linarith [P.threshold_large, P.offset_large]
  have hK1 : 1 ≤ P.offset := P.offset_large
  have t1 : 0 ≤ (6 * R + 8) / mixedSmallSlope S := by positivity
  have t2 : 0 ≤ 4 * (mixedRateDenominator S : ℝ) * Pm := by positivity
  have t3 : 0 ≤ 4 * (mixedRateDenominator S : ℝ) * inn := by positivity
  have t4 : 0 ≤ 32 * (2 + (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * Nn) /
      (mixedRateDenominator S : ℝ) := by
    have : 0 ≤ mixedNegativeSlopeConstant S := by linarith
    positivity
  have t5 : 0 ≤ 3 / mixedRetainedRadius S := by positivity
  have hK₁a : K₁s ≤ K₁ := by rw [hK₁def]; linarith
  have hK₁b : 64 ≤ K₁ := by rw [hK₁def]; linarith
  have hK₁c : 2 * P.threshold + 2 ≤ K₁ := by rw [hK₁def]; linarith
  have hK₁d : 8 * P.offset ≤ K₁ := by rw [hK₁def]; linarith
  have hK₁e : (6 * R + 8) / mixedSmallSlope S ≤ K₁ := by rw [hK₁def]; linarith
  have hK₁f : 4 * (mixedRateDenominator S : ℝ) * Pm ≤ K₁ := by rw [hK₁def]; linarith
  have hK₁g : 4 * (mixedRateDenominator S : ℝ) * inn ≤ K₁ := by rw [hK₁def]; linarith
  have hK₁h : 2 * g.leadingCoeff 0 + R ≤ K₁ := by rw [hK₁def]; linarith
  have hK₁i : 32 * (2 + (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * Nn) ≤
      (mixedRateDenominator S : ℝ) * K₁ := by
    have : 32 * (2 + (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * Nn) /
        (mixedRateDenominator S : ℝ) ≤ K₁ := by rw [hK₁def]; linarith
    rw [div_le_iff₀ hq0] at this; linarith
  have hK₁j : 2 < mixedRetainedRadius S * K₁ := by
    have : 3 / mixedRetainedRadius S ≤ K₁ := by rw [hK₁def]; linarith
    rw [div_le_iff₀ hrr] at this; linarith
  have hK₁k : Cb ≤ K₁ := by rw [hK₁def]; linarith
  have hK₁0 : 0 < K₁ := by linarith
  -- the radius of the shifts
  obtain ⟨Mω, hMωdef⟩ : ∃ Mω : ℝ, Mω = Nn + 2 + (smallOmega S : ℝ) *
      (2 + (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * Nn) := ⟨_, rfl⟩
  have hMω : 0 < Mω := by
    rw [hMωdef]
    have : 0 ≤ mixedNegativeSlopeConstant S := by linarith
    positivity
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (1 / 4) (min (min G.amplitude (min G.inputRadius G.parameterRadius))
      (min (min G.amplitude (min G.inputRadius G.parameterRadius) / (64 * mixedContourBase (mixedRoomData S)))
        (Real.log 2 / Mω))) := ⟨_, rfl⟩
  have hmin0 : 0 < min G.amplitude (min G.inputRadius G.parameterRadius) :=
    lt_min G.amplitude_positive (lt_min G.input_positive G.parameter_positive)
  have hcbase : 1 ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact lt_min (by norm_num) (lt_min hmin0 (lt_min (div_pos hmin0 (by positivity))
      (div_pos (Real.log_pos (by norm_num)) hMω)))
  have hρ4 : ρ ≤ 1 / 4 := by rw [hρdef]; exact min_le_left _ _
  have hρbox : ρ ≤ min G.amplitude (min G.inputRadius G.parameterRadius) := by
    rw [hρdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρcoef : ρ ≤ min G.amplitude (min G.inputRadius G.parameterRadius) /
      (64 * mixedContourBase (mixedRoomData S)) := by
    rw [hρdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρlog : ρ ≤ Real.log 2 / Mω := by
    rw [hρdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hK₀0 : 0 ≤ mixedNegativeSlopeConstant S := by linarith
  have hK₀N : 0 ≤ mixedNegativeSlopeConstant S * Nn := mul_nonneg hK₀0 hNn0
  have hsν : ∀ ν ∈ Fs, (mixedSmallSlopeShift S ν : ℝ) ≤
      (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * Nn + 1 := by
    intro ν hν
    have hν0 := hF0 ν hν
    have hνN : ν ≤ Nn := le_trans ((hFiff ν).mp hν).2.le hNNn
    have hc := Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg hq0.le hK₀0) hν0)
    have : (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * ν ≤
        (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * Nn :=
      mul_le_mul_of_nonneg_left hνN (mul_nonneg hq0.le hK₀0)
    unfold mixedSmallSlopeShift; linarith
  have hρslot : ∀ ν ∈ Fs, (1 + ρ) * Real.exp ((Nn + 1 + 1 + (smallOmega S : ℝ) *
      (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) ≤ 3 := by
    intro ν hν
    obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = (Nn + 1 + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) :=
      ⟨_, rfl⟩
    rw [← hedef]
    have h1 : e ≤ Mω := by
      rw [hedef, hMωdef]
      have := mul_le_mul_of_nonneg_left (by linarith [hsν ν hν] : 1 + (mixedSmallSlopeShift S ν : ℝ) ≤
        2 + (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * Nn) hω.le
      linarith
    have h2 : e * ρ ≤ Real.log 2 := by
      have := mul_le_mul_of_nonneg_right h1 hρ0.le
      have h3 : Mω * ρ ≤ Real.log 2 := by rw [le_div_iff₀ hMω] at hρlog; linarith
      linarith
    have h3 : Real.exp (e * ρ) ≤ 2 := (Real.exp_le_exp.mpr h2).trans (Real.exp_log (by norm_num)).le
    have h4 : 0 ≤ Real.exp (e * ρ) := (Real.exp_pos _).le
    have h5 : (1 + ρ) * Real.exp (e * ρ) ≤ (5 / 4) * 2 := mul_le_mul (by linarith) h3 h4 (by norm_num)
    linarith
  -- the motion of the balls
  obtain ⟨Sc, hScdef⟩ : ∃ Sc : ℝ, Sc = ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l| := ⟨_, rfl⟩
  have hSc0 : 0 ≤ Sc := by
    rw [hScdef]; exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => abs_nonneg _))
  obtain ⟨εt, hεtdef⟩ : ∃ εt : ℝ, εt = min 1 (Real.log 2 / (1 + Sc)) := ⟨_, rfl⟩
  have hεt0 : 0 < εt := by
    rw [hεtdef]; exact lt_min one_pos (div_pos (Real.log_pos (by norm_num)) (by linarith))
  have hεt1 : εt ≤ 1 := by rw [hεtdef]; exact min_le_left _ _
  have hεtlog : (1 + ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * εt ≤ Real.log 2 := by
    have h1 : εt ≤ Real.log 2 / (1 + Sc) := by rw [hεtdef]; exact min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    rw [← hScdef]; linarith
  obtain ⟨C₀, ε₀, hC₀, hε₀, -, -, hmove⟩ := fastCentral_ball_motion_scales_smb g κ hεt0 hεt1
  refine ⟨max Kt (max P.outputBound 0), ρ, hρ0, C₀, ε₀, hC₀, hε₀, ?_⟩
  intro W hW_side M pw εm
  have hW_base : 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight := by
    have h0 : 0 ≤ 2 + (fastExtraWeight g + smallSlopeWeight g) := by
      linarith [fastExtraWeight_nonneg g, smallSlopeWeight_nonneg g]
    have := mul_le_mul_of_nonneg_right (le_max_left 1 (N / ε)) h0
    linarith
  have hW_base' : 2 + fastExtraWeight g ≤ W.minimumSideWeight := by linarith [smallSlopeWeight_nonneg g]
  obtain ⟨Hf, hHf, hf⟩ := smallFringe_clock_gap g κ K₁ 1 one_pos W hW_base' M pw εm
  obtain ⟨H₁, hH₁, h₁⟩ := fastCentral_cover_clocks_smc g κ (2 * P.threshold + 2) Kc W hW_base' M pw εm
  obtain ⟨H₂, hH₂, h₂⟩ := small_polygon_margin g κ hIm W hW_base M pw εm
  obtain ⟨H₃, hH₃, h₃⟩ := small_slot_scales_of_room g κ (X + 2 * R) W M pw εm
  refine ⟨thresholdJoin Hf (thresholdJoin H₁ (thresholdJoin H₂ H₃)),
    thresholdJoin_comparisons hHf (thresholdJoin_comparisons hH₁ (thresholdJoin_comparisons hH₂ hH₃)), ?_⟩
  intro T hT_box hT_rooms hT_M hT_buf hT_poly hT_err sign z hz hready p Wb hWb hbin₀ hsc x hx
  simp only [ready_thresholdJoin] at hready
  obtain ⟨hrf, hr₁, hr₂, hr₃⟩ := hready
  have hz_dom : z ∈ (T.geometry.room sign (g.leadingNode 0)).domain := hz.1
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := hf T hT_box hT_rooms hT_M hT_buf hT_poly hT_err sign z hz hrf
  obtain ⟨hord_z, hWre_z, -, hKc_z⟩ :=
    h₁ T hT_box hT_rooms hT_M hT_buf hT_poly hT_err sign (g.leadingNode 0) z le_rfl hz_dom hr₁
  have hpol := h₂ T hT_box hT_rooms hT_M hT_buf hT_poly hT_err sign z hz hr₂
  obtain ⟨hne, hbig, hgap, hZn, hZi'⟩ := h₃ T hT_box hT_rooms hT_M hT_buf hT_poly hT_err sign z hz_dom hr₃
  set x₀ := T.input z with hx₀
  set L₀ : ℂ := ((fastChartData A).point x₀).1.1 with hL₀def
  set W₀ : ℂ := ((fastChartData A).point x₀).1.2 with hW₀def
  set Zi : ℝ := (flagScales (fastExtension D) x₀ (g.leadingNode 0)).re with hZidef
  have hbg : ∀ l, (T.geometry.determination sign (g.leadingNode 0)).background z l =
      (fastExtension D).background (T.ordinary.value z) l := hT_rooms.1 sign (g.leadingNode 0) z hz_dom
  obtain ⟨hZi0, hsideL, hsideW⟩ := stSide_centre g hNp hε (hside_w W hW_side) T hz hbg
  have hupper := stSide_upper g hW_base T hz hbg
  have hord_input : complexOrdinaryPart x₀ = T.ordinary.value z := by
    funext q; dsimp [complexOrdinaryPart, x₀, PacketTest.input]; exact Fin.append_left _ _ q
  have hw₀_box : complexOrdinaryPart x₀ ∈ κ.box := by rw [hord_input]; exact hT_box sign _ z hz_dom
  have hw₀_half : complexOrdinaryPart x₀ ∈ Metric.ball (fun j => (b j : ℂ)) (κ.radius / 2) :=
    κ.box_inner hw₀_box
  have hw₀_cb : complexOrdinaryPart x₀ ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hw₀_half)
  have hc0 : ‖((fastChartData A).clock 0).value (complexOrdinaryPart x₀)‖ ≤ R := (hR₀ _ hw₀_cb 0).trans hRR₀
  have hc1 : ‖((fastChartData A).clock 1).value (complexOrdinaryPart x₀)‖ ≤ R := (hR₀ _ hw₀_cb 1).trans hRR₀
  -- the centre clocks
  have hW₀re : 2 * P.threshold + 2 < W₀.re := hWre_z
  have hW₀n : W₀.re ≤ ‖W₀‖ := Complex.re_le_norm W₀
  have hL₀n : L₀.re ≤ ‖L₀‖ := Complex.re_le_norm L₀
  have hW₀ne : W₀ ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hW₀re; linarith
  have h64 : 64 ≤ ‖L₀ / W₀‖ := le_trans hK₁b f3
  obtain ⟨hlogL, hℓ2⟩ := stLogSize hW₀ne h64
  have hL₀K : K₁ ≤ L₀.re := by
    have := mul_le_mul_of_nonneg_left hℓ2 hK₁0.le
    linarith
  have hL₀ne : L₀ ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hL₀K; linarith
  have hm0 : 0 ≤ min 1 (ε / Np) := le_min zero_le_one (div_nonneg hε.le hNp.le)
  have hm1 : min 1 (ε / Np) ≤ 1 := min_le_left _ _
  obtain ⟨hm64, h2T, hKlog, hdamp, hWn, hWr⟩ := stCentre_margins (L₀ := L₀) (W₀ := W₀) (K₁ := K₁)
    (T := P.threshold) (K := P.offset) (σ := mixedSmallSlope S) (A := g.leadingCoeff 0) (Zi := Zi) (R₁ := R)
    (m := min 1 (ε / Np)) hσ hσ64 hT1 hK1 hAL hR0 hZi0 hm0 hm1
    hK₁b hK₁c hK₁d hK₁e hL₀K hW₀re f2 f3 f4 (by linarith) (by linarith)
  have hσ1 : mixedSmallSlope S ≤ 1 := by linarith
  have hcc := fun (L W : ℂ) => small_clocks_of_center (S := S) (T := P.threshold) (K := P.offset)
    (L₀ := L₀) (W₀ := W₀) (L := L) (W := W) hσ1 hT1 hK1 hm64 h2T hW₀re.le hKlog hpol hdamp hWn hWr
  have hT132 : 132 ≤ P.threshold := by linarith [P.threshold_large, P.offset_large]
  have hL₀16 : 16 ≤ ‖L₀‖ := by linarith
  have hW₀16 : 16 ≤ ‖W₀‖ := by linarith
  have hf1 : -(‖W₀‖ * ‖L₀‖ / 4) ≤ (W₀ * (starRingEnd ℂ) L₀).re := by
    rw [← stRe_mul_conj_comm]; linarith [f1]
  have hgap64 : 16 * (4 * 1) * ‖W₀‖ * L₀.re ≤ ‖L₀‖ * W₀.re := by
    have h0 : 0 ≤ ‖W₀‖ * L₀.re := mul_nonneg (norm_nonneg _) (by linarith)
    have := mul_le_mul_of_nonneg_right hK₁b h0
    linarith
  have hℓ0 : 0 ≤ Real.log (2 + ‖L₀ / W₀‖) + Real.log (2 + ‖W₀‖) := by linarith
  have hlog1 : 1 * (Real.log (2 + ‖L₀ / W₀‖) + Real.log (2 + ‖W₀‖)) ≤ L₀.re := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ K₁) hℓ0
    linarith
  -- the motion to the ball point
  obtain ⟨hord_diff, hord2, hdist, hB_diff, hZ_diff⟩ := hmove Wb hWb x₀ hord_z hsc x hx
  have hxb : complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) κ.radius := by
    rw [Metric.mem_ball] at hw₀_half ⊢
    calc dist (complexOrdinaryPart x) (fun j => (b j : ℂ)) ≤
          dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) + dist (complexOrdinaryPart x₀) (fun j => (b j : ℂ)) :=
          dist_triangle _ _ _
      _ < κ.radius / 2 + κ.radius / 2 := by rw [dist_eq_norm]; exact add_lt_add hord_diff hw₀_half
      _ = κ.radius := by ring
  have hxb4 : complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxb
  have hxcb : complexOrdinaryPart x ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall hord2
  set Lx : ℂ := ((fastChartData A).point x).1.1 with hLxdef
  set Wx : ℂ := ((fastChartData A).point x).1.2 with hWxdef
  rw [Prod.dist_eq] at hdist
  have hLd : ‖Lx - L₀‖ < 1 / 2 := by rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_left _ _) hdist
  have hWd : ‖Wx - W₀‖ < 1 / 2 := by rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_right _ _) hdist
  have hbinx := (fastTransition_binModulus_mem_binRange_smb g hεt0.le hεtlog (hB_diff g.ratioNode) hZ_diff hbin₀).1
  -- the bin index is nonnegative
  obtain ⟨hbl, hbu⟩ := hbin₀
  have hlo' : cb * (2 : ℝ) ^ p ≤ ‖L₀ / W₀‖ := by
    have e : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p / 2 := by rw [zpow_sub_one₀ two_ne_zero]; ring
    rw [e] at hbl
    have := mul_le_mul_of_nonneg_left hbl (by positivity : (0 : ℝ) ≤ (31 / 33 : ℝ) *
      (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-(3 * κ.backgroundBound)))
    rw [hcbdef]; linarith
  have hhi' : ‖L₀ / W₀‖ ≤ Cb * (2 : ℝ) ^ p := by
    have e : (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ p * 2 := by rw [zpow_add_one₀ two_ne_zero]
    rw [e] at hbu
    have := mul_le_mul_of_nonneg_left hbu (by positivity : (0 : ℝ) ≤ (33 / 31 : ℝ) *
      (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (3 * κ.backgroundBound))
    rw [hCbdef]; linarith
  have hp0 : 0 ≤ p := by
    by_contra hneg; push_neg at hneg
    have h1 : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rw [h2] at h1
    have h3 : K₁ ≤ Cb * (2 : ℝ) ^ p := le_trans f3 hhi'
    have h4 : Cb * (2 : ℝ) ^ p ≤ Cb * (1 / 2) := mul_le_mul_of_nonneg_left h1 hCb.le
    linarith
  obtain ⟨pn, rfl⟩ : ∃ pn : ℕ, p = (pn : ℤ) := ⟨p.toNat, (Int.toNat_of_nonneg hp0).symm⟩
  rw [zpow_natCast] at hlo' hhi'
  -- the clock facts at the ball point
  obtain ⟨cx1, cx2, cx3, cx4, -, cx6, -⟩ := small_clock_facts_of_near (L := Lx) (W := Wx) (Kg := 1) (Kl := 1)
    le_rfl le_rfl (hLd.le.trans (by norm_num)) (hWd.le.trans (by norm_num)) hL₀16 hW₀16 (by linarith)
    (by linarith) hf1 hgap64 hlog1
  obtain ⟨hLx0, hWx0, hnormx, -, himx', hbudx⟩ := stRatio_room (pn := pn) hq1 κ.cutoff_pos.le hcb hcutcb
    hK₀N hK₁i hK₁0 hK₁j hW₀ne f3 hlo' cx1 cx2 cx3 cx4 cx6
  -- the slots at the ball point
  have hslot : ∀ ν (hν : 0 ≤ ν), ν ∈ Fs →
      ∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1 t‖ ≤ κ.slot / 2 := by
    intro ν hν hνF t
    obtain ⟨s, rfl⟩ := (fastSlotEquiv g).surjective t
    obtain ⟨hK₂1, hK₂⟩ := hK₂f ν hν
    have hcase := stCharge_case S hν (le_trans ((hFiff ν).mp hνF).2.le hNNn)
      (hlat ν ((hFiff ν).mp hνF).1) hq1
    have hlZ : Real.log ‖flagScales (fastExtension D) x₀ (g.leadingNode 0)‖ ≤ cA + Real.log ‖L₀‖ := by
      rw [hcAdef]; exact stLog_le hAL (hne _ le_rfl) hL₀ne hZi'
    have hlL0 : 0 ≤ Real.log ‖L₀‖ := Real.log_nonneg (by linarith)
    have hlL : K₁ * Real.log ‖L₀‖ ≤ L₀.re := by
      have := mul_le_mul_of_nonneg_left hlogL hK₁0.le
      linarith
    have hΛ : 4 * (mixedRateDenominator S : ℝ) * (X + (Nn + Pm + (mixedNegativeSlopeConstant S + 1) * Nn) * R +
        Pm * cA + (mixedNegativeSlopeConstant S + 2) * Nn * R + R + R) ≤ L₀.re := by
      rw [← hinndef]; linarith
    have hL := stCharge_ineq (q := (mixedRateDenominator S : ℝ)) (K₀ := mixedNegativeSlopeConstant S)
      (σ := mixedSmallSlope S) (A := g.leadingCoeff 0) (K₁ := K₁) (X := X) (R := R) (R₁ := R) (Pm := Pm)
      (N := Nn) (Λ := L₀.re) (Wr := W₀.re) (lZ := Real.log ‖flagScales (fastExtension D) x₀ (g.leadingNode 0)‖)
      (cA := cA) (lL := Real.log ‖L₀‖) (Zi := Zi) (m := min 1 (ε / Np)) (ν := ν)
      hq1 hK₀0 hK₀σ hσ hσ64 hAL hR0 hR0 hX0 hcA0 hm0 hm1 (Nat.cast_nonneg _) (hPm ν hνF)
      (mul_nonneg (Nat.cast_nonneg _) hω.le) hNn0 hcase hZi0 (by linarith) (by linarith) hlZ hlL0 hlL hK₁f hΛ
    have hexp := small_slot_exponential_le g ν hν x₀ hX0 hR0
      (fun l => (κ.box_background _ hw₀_box l).trans hRBk)
      (fun c => (hR₀ _ hw₀_cb c).trans hRR₀)
      hne
      (fun l hl => le_trans (by linarith) (hbig l hl))
      hgap
      (stW_slot hAW hω hX0 hR0 (hne _ hin.le) hZn (by linarith) hKc hKc_z)
      hL
    have hball := hK₂ x₀ x hxcb (fun l hl => (hZ_diff l hl).trans hεt1) s
    have he := hexp s
    have hX' := hXν ν hνF
    have hslotpos := κ.slot_pos
    have h1 : Real.exp (-X) ≤ κ.slot / (2 * K₂f ν) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      calc 2 * K₂f ν / κ.slot = Real.exp (Real.log (2 * K₂f ν / κ.slot)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp X := Real.exp_le_exp.mpr hX'
    calc ‖((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1 (fastSlotEquiv g s)‖ ≤
          K₂f ν * ‖Complex.exp (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) *
            flagScales (fastExtension D) x₀ l)‖ := hball
      _ ≤ K₂f ν * Real.exp (-X) := mul_le_mul_of_nonneg_left he (by linarith)
      _ ≤ K₂f ν * (κ.slot / (2 * K₂f ν)) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = κ.slot / 2 := by field_simp
  -- the base point
  have hbase : x ∈ smallExpansionBase P g I κ [] N (pn : ℤ) := by
    refine ⟨⟨hxb, (hcc Lx Wx).1 hLd hWd⟩, hbinx, fun ν hν hνS hνN => ?_⟩
    have hνF : ν ∈ Fs := (hFiff ν).mpr ⟨hνS, hνN⟩
    exact ⟨κ.ball_inside hxb4, small_presRoom_zero_of_ball g κ hν (pn : ℤ) hxb (hslot ν hν hνF) hLx0 hWx0
      hnormx cx1 (hbudx _ (Nat.cast_nonneg _) (hsν ν hνF)) (stAdm_of_im S ν himx')⟩
  refine ⟨hbase, fun v hv => ?_⟩
  -- the shifted clocks
  have hv1 : ‖v.1.1‖ < 1 / 4 :=
    lt_of_le_of_lt ((norm_fst_le v.1).trans (norm_fst_le v)) (lt_of_lt_of_le hv hρ4)
  have hv2 : ‖v.1.2‖ < 1 / 4 :=
    lt_of_le_of_lt ((norm_snd_le v.1).trans (norm_fst_le v)) (lt_of_lt_of_le hv hρ4)
  set L' : ℂ := ((fastChartData A).point x + v).1.1 with hL'def
  set W' : ℂ := ((fastChartData A).point x + v).1.2 with hW'def
  have hL'd : ‖L' - L₀‖ ≤ 1 := by
    have e : L' - L₀ = (Lx - L₀) + v.1.1 := by rw [hL'def, hLxdef]; simp only [Prod.fst_add]; ring
    rw [e]; have := norm_add_le (Lx - L₀) v.1.1; linarith
  have hW'd : ‖W' - W₀‖ ≤ 1 := by
    have e : W' - W₀ = (Wx - W₀) + v.1.2 := by rw [hW'def, hWxdef]; simp only [Prod.fst_add, Prod.snd_add]; ring
    rw [e]; have := norm_add_le (Wx - W₀) v.1.2; linarith
  have hclk' : ((fastChartData A).point x + v).1 ∈ mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 :=
    (hcc L' W').2 hL'd hW'd
  have hpt' : ((fastChartData A).point x + v).2 ∈ mixedSmallOuterBox G := by
    have h1 := hbox _ hord2
    unfold mixedSmallInnerBox at h1
    unfold mixedSmallOuterBox
    exact stBox_shift h1 (lt_of_le_of_lt (norm_snd_le v) hv) hρbox
  obtain ⟨cy1, cy2, cy3, cy4, -, cy6, -⟩ := small_clock_facts_of_near (L := L') (W := W') (Kg := 1) (Kl := 1)
    le_rfl le_rfl hL'd hW'd hL₀16 hW₀16 (by linarith) (by linarith) hf1 hgap64 hlog1
  obtain ⟨hL'0, hW'0, hnormy, -, himy', hbudy⟩ := stRatio_room (pn := pn) hq1 κ.cutoff_pos.le hcb hcutcb
    hK₀N hK₁i hK₁0 hK₁j hW₀ne f3 hlo' cy1 cy2 cy3 cy4 cy6
  have hroomy : ∀ ν (hν : 0 ≤ ν), ν ∈ Fs →
      ((smallSlotShift g ν v.1 ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1,
          ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).2),
        fastCoefficientPoint (fastChartData A) ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).2 + v.2) ∈
        smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (pn : ℤ) := by
    intro ν hν hνF
    have hνN : ν ≤ Nn + 1 := by linarith [((hFiff ν).mp hνF).2, hNNn]
    exact small_jointWideRoom_shift_of_ball g κ hν hνN (by linarith) hρ0.le (pn : ℤ) (hρslot ν hνF) hρcoef
      hv.le hxb (hslot ν hν hνF) hL'0 hW'0 hnormy cy1 (hbudy _ (Nat.cast_nonneg _) (hsν ν hνF))
      (stAdm_of_im S ν himy')
  refine ⟨⟨hclk', hpt'⟩, fun ν hν hνS hνN => hroomy ν hν ((hFiff ν).mpr ⟨hνS, hνN⟩), ?_⟩
  rw [stFinsum_eq g κ.cutoff κ.gevrey N Fs hFiff hF0 (pn : ℤ) x v]
  have hZx : |(flagScales (fastExtension D) x (g.leadingNode 0)).re - Zi| ≤ 1 := by
    have := (Complex.abs_re_le_norm _).trans ((hZ_diff _ le_rfl).trans hεt1)
    rwa [Complex.sub_re] at this
  have hZi1 : 1 ≤ Zi := by
    by_contra hlt; push_neg at hlt
    have := mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 2 * g.leadingCoeff 0)
    linarith
  have hZx0 : 0 ≤ (flagScales (fastExtension D) x (g.leadingNode 0)).re := by
    linarith [(abs_le.mp hZx).1]
  by_cases hN : 0 < N
  · have hNpe := hNpN hN
    rw [hNpe] at hsideL hsideW
    have hsum : ∀ ν ∈ Fs, ∀ l ∈ Finset.range (mixedSmallClusterBound S ν),
        Summable (fun i : MixedSmallActualIndex S => if i.1 ≤ fastCutoff κ.cutoff (pn : ℤ) then
          mixedSmallActualTerm S ν l i (W' / L', (Complex.exp (-((smallOmega S : ℝ) : ℂ) * W'),
            ((fastChartData A).point x + v).2)) else 0) := by
      intro ν hνF l _
      have hν := hF0 ν hνF
      have hs := smallRetainedSum_summable G g I κ (fastChartData A) ν (pn : ℤ) l hν (hroomy ν hν hνF)
      obtain ⟨hh, hD, hpt⟩ := small_shifted_slots_eq g ν hν x v
      dsimp only at hs
      rw [hh, hD, hpt] at hs
      exact hs
    have hsumT : Summable (fun T : OrderedMixedTree S => T.term L' W' ((fastChartData A).point x + v).2) :=
      P.summable _ ⟨hclk', hpt'⟩
    have f2' : K₁s * ‖W₀‖ * L₀.re ≤ ‖L₀‖ * W₀.re := by
      have h0 : 0 ≤ ‖W₀‖ * L₀.re := mul_nonneg (norm_nonneg _) (by linarith)
      have := mul_le_mul_of_nonneg_right hK₁a h0
      linarith
    have f4' : K₁s * (Real.log (2 + ‖L₀ / W₀‖) + Real.log (2 + ‖W₀‖)) ≤ L₀.re := by
      have := mul_le_mul_of_nonneg_right hK₁a hℓ0
      linarith
    have hpt4 : ((fastChartData A).point x + v).2 ∈
        mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius) := by
      have h := hpt'
      unfold mixedSmallOuterBox at h
      exact stBox_mono G.amplitude_positive.le G.input_positive.le G.parameter_positive.le h
    have hb := hmain hN pn L₀ W₀ L' W' ((fastChartData A).point x + v).2 Zi
      (flagScales (fastExtension D) x (g.leadingNode 0)).re hL₀16 hW₀16 (by linarith) (by linarith) hf1 f2' f4'
      (le_trans hK₁a f3) hlo' hhi' hZi0 (by linarith) (by linarith) (by linarith) hZx hL'd hW'd (by linarith)
      hpt4 hsum hsumT
    refine le_trans hb ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hFe : Fs = ∅ := by
      ext ν
      simp only [Finset.notMem_empty, iff_false]
      intro hνF
      have h1 := ((hFiff ν).mp hνF).2
      have h2 := hF0 ν hνF
      exact hN (by linarith)
    rw [hFe, Finset.sum_empty, sub_zero]
    have hout := P.output_bounded _ hclk' _ hpt'
    have hexp1 : 1 ≤ Real.exp (-((N - ε) * g.leadingCoeff 0 *
        (flagScales (fastExtension D) x (g.leadingNode 0)).re)) := by
      apply Real.one_le_exp
      have h0 : 0 ≤ (ε - N) * g.leadingCoeff 0 * (flagScales (fastExtension D) x (g.leadingNode 0)).re := by
        have : 0 ≤ ε - N := by linarith
        positivity
      linarith
    have hK0 : 0 ≤ max Kt (max P.outputBound 0) := (le_max_right _ _).trans (le_max_right _ _)
    calc ‖Function.uncurry (mixedSmallTreeOutput G) ((fastChartData A).point x + v)‖ ≤ P.outputBound := hout
      _ ≤ max Kt (max P.outputBound 0) := (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ max Kt (max P.outputBound 0) * Real.exp (-((N - ε) * g.leadingCoeff 0 *
            (flagScales (fastExtension D) x (g.leadingNode 0)).re)) := le_mul_of_one_le_right hK0 hexp1


end SmallAssembly

/-- The leading transition of the small-slope expansion on balls about far fringe points.
Source: `08-mixed.tex:677–690,1216–1222`; `02-flags.tex:602–618`. -/
theorem smallCentral_transition {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a))
    (hbox : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedSmallInnerBox G)
    (N ε : ℝ) (hε : 0 < ε) : ∃ K₁ : ℝ, SmallTransitionBalls P g I κ word N ε K₁ := by
  -- The polygon margin at far fringe points needs the imaginary part of the ordinary part of `W` to be at most `1/8`
  -- on the box; the field `clock_im_small` gives it.
  have hIm : ∀ w ∈ κ.box, |(((fastChartData A).clock 1).value w).im| ≤ 1 / 8 := fun w hw =>
    κ.clock_im_small w hw 1
  obtain ⟨K₁, ρ, hρ, hT⟩ := smallShiftedTransitionBalls_of_im P g I κ hbox hIm N ε hε
  exact smallTransitionBalls_of_shifted P g I κ word N ε K₁ ρ hρ hT

end Hilbert16.MixedLayers
