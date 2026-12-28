import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.NumericalRawSourceLoss
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.CentralAnalyticOuter
import Hilbert16.OneRateLayers.Pending.ChartDefectDomain
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.DependentRowCutoffFirstJet
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.LayerCentralAnalytic
import Hilbert16.OneRateLayers.Pending.LayerJetGevreyWide
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.LayerPrefixLateAnalytic
import Hilbert16.OneRateLayers.Pending.ProportionPos
import Hilbert16.OneRateLayers.Pending.SourceLoss.CostLarge
import Hilbert16.OneRateLayers.Pending.SourceLoss.NormalizationLoss
import Hilbert16.OneRateLayers.Pending.SourceLoss.RawLoss
import Hilbert16.OneRateLayers.Pending.SourceLoss.RuleLoss
import Hilbert16.OneRateLayers.Pending.SourceLoss.ScaleLossAllRooms
import Hilbert16.OneRateLayers.Pending.WeightedDefect
import Hilbert16.Retest.FormalArray
/-!
# Raw source bounds of a one-rate layer jet
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/- ## The fixed-point identities of the triangular scale system

The same induction as for the logarithm vector (`FlagLogFree`, `FlagLogDependent`):
free nodes take the free coordinates, dependent nodes satisfy the exact
triangular formula, and the `m`-th iterate is stable. -/

/-- Free nodes of the triangular scale system take the given free coordinates. -/
private theorem flagScaleStep_free (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (L : Fin m → ℂ) (l : Fin k) :
    flagScaleStep F B X L (F.freeNode l) = X l := by
  have hmem : F.freeNode l ∈ Set.range F.freeNode := ⟨l, rfl⟩
  rw [flagScaleStep, dif_pos hmem]
  congr 1
  apply F.freeNode.injective
  exact Classical.choose_spec hmem

/-- The scale iterates are stable from node `m - d` on after `d` steps. -/
private theorem flagScaleStep_iterate_stable (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero => intro i _; omega
  | succ d ih =>
      intro i _
      let T := flagScaleStep F B X
      have ih' : ∀ j : Fin m, m - d ≤ j.val → (T^[d + 1] 0) j = (T^[d] 0) j := ih
      have hleft : (T^[d + 1 + 1] 0) i = flagScaleStep F B X (T^[d + 1] 0) i :=
        congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = flagScaleStep F B X (T^[d] 0) i :=
        congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dif_neg hfree]
        refine congrArg Complex.exp (congrArg (fun z : ℂ => z + B i) ?_)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · simp [F.triangular i j hji]
        · have hval : i.val < j.val := by
            simpa only [Fin.lt_def] using lt_of_not_ge hji
          rw [ih' j (by omega)]

/-- Free entries of the scale vector are the free coordinates. -/
private theorem flagScaleVector_free (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (l : Fin k) :
    flagScaleVector F B X (F.freeNode l) = X l := by
  have hstep (L : Fin m → ℂ) : flagScaleStep F B X L (F.freeNode l) = X l :=
    flagScaleStep_free F B X L l
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le (F.freeNode l).val) (F.freeNode l).isLt
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  change (flagScaleStep F B X)^[m' + 1] 0 (F.freeNode l) = X l
  rw [Function.iterate_succ_apply']
  exact hstep ((flagScaleStep F B X)^[m'] 0)

/-- Dependent entries of the scale vector satisfy the exact triangular formula. -/
private theorem flagScaleVector_dependent (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := fun j =>
    flagScaleStep_iterate_stable F B X m j (by simp)
  have hfixed : flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dif_neg hi] using hcoord.symm

/- ## The flag scales at a test input are the band determination's scales

The core's band backgrounds are the chart backgrounds at the ordinary part
(`flagBackgroundRaw_zero`), and both the scale vector at the input and the
determination's exponentials solve the same triangular system with the same
free coordinates, so they agree by induction along the triangular order. -/

/-- The core's band background at zero prefixes is the chart background at
the ordinary part. -/
private theorem layerCore_background_value (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (sign : Bool) (j : Fin m) (l : Fin m)
    (r : ((layerCore X C hC A word).background sign j l).Representative)
    (x : ComplexSpace (n + k)) :
    ((layerCore X C hC A word).background sign j l).value r x =
      (layerChartExtension A).background (complexOrdinaryPart x) l := by
  show (if ((⟨j.castSucc, (0 : Space j.val)⟩ : PacketLabel m).2 = 0)
      then (layerChartExtension A).background (complexOrdinaryPart x) l else 0) = _
  rw [if_pos (rfl : ((⟨j.castSucc, (0 : Space j.val)⟩ : PacketLabel m).2 = 0))]

/-- The band determination's background at a room point is the chart
background at the test's ordinary value. -/
private theorem layerDet_background (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) (i : ι) (sign : Bool) (j : Fin m) (l : Fin m) {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room sign j).domain) :
    ((T.test i).geometry.determination sign j).background z l =
      (layerChartExtension A).background ((T.test i).ordinary.value z) l := by
  rw [← (E' i).background_identity sign j l z hz]
  obtain ⟨W, r, hW, hzW, -, hrep⟩ := ((E' i).background sign j l).locally_represented z hz
  have hzW' : z ∈ W ∩ ((T.test i).geometry.room sign j).domain := ⟨hzW, hz⟩
  have hjet := (hrep z hzW').2 []
  rw [hjet]
  simp only [complexIndependentJet]
  rw [layerCore_background_value X C hC A word sign j l r ((T.test i).input z)]
  congr 2
  funext t
  simp [PacketTest.input, complexOrdinaryPart, Fin.append]

/-- Every complex flag scale at a test input agrees with the band
determination's scale at that room point. -/
private theorem layer_flagScales_input (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room sign j).domain) :
    ∀ l : Fin m, flagScales (layerChartExtension A) ((T.test i).input z) l =
      ((T.test i).geometry.determination sign j).scale l z := by
  have hdom : z ∈ ((T.test i).geometry.determination sign j).domain :=
    (T.test i).geometry.domain_inside sign j hz
  have hord : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
    funext t
    simp [PacketTest.input, complexOrdinaryPart, Fin.append]
  intro l
  have key : ∀ d : ℕ, ∀ l : Fin m, m - l.val ≤ d →
      flagScales (layerChartExtension A) ((T.test i).input z) l =
        ((T.test i).geometry.determination sign j).scale l z := by
    intro d
    induction d with
    | zero =>
        intro l hl
        omega
    | succ d ih =>
        intro l hl
        by_cases hfree : l ∈ Set.range F.freeNode
        · obtain ⟨t, rfl⟩ := hfree
          simp only [flagScales, BandDetermination.scale]
          rw [flagScaleVector_free]
          rw [(T.test i).geometry.determination sign j |>.free_identity z hdom t]
          simp [PacketTest.input, complexFreePart, Fin.append]
        · have hdep := (T.test i).geometry.determination sign j |>.dependency_identity z hdom l hfree
          simp only [flagScales, BandDetermination.scale] at hdep ⊢
          rw [flagScaleVector_dependent F _ _ hfree, hdep]
          rw [layerDet_background X C hC A word R' T seed E' hE i sign j l hz, ← hord]
          refine congrArg Complex.exp (congrArg (fun w : ℂ => w +
              (layerChartExtension A).background (complexOrdinaryPart ((T.test i).input z)) l) ?_)
          have ih2 : ∀ j' : Fin m, m - j'.val ≤ d →
              flagScaleVector F ((layerChartExtension A).background (complexOrdinaryPart ((T.test i).input z)))
                (complexFreePart ((T.test i).input z)) j' =
                Complex.exp (((T.test i).geometry.determination sign j).logarithm j' z) := ih
          apply Finset.sum_congr rfl
          intro j' _
          by_cases hle : j' ≤ l
          · simp [F.triangular l j' hle]
          · have hlt : l < j' := lt_of_not_ge hle
            have hle' : m - j'.val ≤ d := by
              have hval : l.val < j'.val := by simpa only [Fin.lt_def] using hlt
              omega
            rw [ih2 j' hle']
  exact key (m - l.val) l le_rfl

/- ## The raw functions of the layer core by label class

Unfold `layerCore` to `layerRaw` on the atlas chart data and split the same
branches: the root and the bands up to the leading node are the central
function, absent labels are zero, terminal labels are ordinary coefficients,
and the bands after the leading node carry the prefix functions. -/

/-- The raw functions of the layer core are those of the layer raw jet on the
atlas chart data. -/
private theorem layerCore_raw_eq (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (sign : Bool) (α : PacketLabel m) :
    (layerCore X C hC A word).raw sign α =
      layerRaw Φ (layerChartData A) word (layerTree X C A word)
        (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
          (layerPrefixSmooth_chartData X C word A)) sign α := rfl

/-- After the first index of the inverse leading clock the prefix function is a
finite sum of first-index extractions, hence holomorphic on the prefix domain.
Sketch: for `layerInverseIndex A < j` the band weight is `1` (`layerBandWeight`,
`if_neg`), so the value is `∑' d, extract_d`. The matching set of the layer
presentation does not depend on `κ, d` and is finite
(`FlagPresentation.matches_finite`, in closure); every summand of the degree-`d`
value carries the factor `y.1 2 ^ d` while at `pointAt j x` the `h₀` argument
`y.1 2` vanishes (its shift exponent `F.coefficient (layerLeadNode A)` has first
index `layerInverseIndex A < j`, so the argument is early and `y.1 2 = 0`), so
the Taylor coefficient of every matching order `β` with `β 2 < d` vanishes
(Leibniz rule for `iteratedFDeriv` along `multiIndexList β`), `extract_d x = 0`
(`FlagPresentation.extract_eq_sum`, in closure) for `d` beyond the largest
matching `β 2`, and `tsum_eq_sum` gives a finite sum of holomorphic
extractions; transport through the branch `dite` of `layerPrefixRaw` at the
negative case (`¬ α.1.val ≤ (layerLeadNode A).val` holds since
`(layerLeadNode A).val < j.val`). -/
private theorem layerPrefixRaw_late_analytic (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D)
    (word : List (Fin a)) {j : Fin m} {α : Space j.val} (sign : Bool)
    (hlate : layerInverseIndex A < j.val) :
    ∀ r : (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).Representative,
      AnalyticOnNhd ℂ
        (LiftedFunction.value (layerPrefixRaw X C hC A word (layerChartExtension A)
          (layerChartData A) (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩) r)
        (LiftedFunction.domain (layerPrefixRaw X C hC A word (layerChartExtension A)
          (layerChartData A) (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩) r) := by
  exact layerPrefixRaw_late_analytic_on_domain X C hC A word sign hlate

/-- The root label carries the central function, which is holomorphic. -/
private theorem layerCore_raw_analytic_root (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {j : Fin m} {α : Space j.val} (sign : Bool) (hj : j.val = 0)
    (r : ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).Representative) :
    AnalyticOnNhd ℂ (LiftedFunction.value ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩) r)
      (LiftedFunction.domain ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩) r) := by
  have hid : (layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      layerCentral Φ (layerChartData A) word := by
    rw [layerCore_raw_eq]
    unfold layerRaw
    rw [if_pos (Fin.ext (show j.castSucc.val = (0 : Fin (m + 1)).val by
      simpa [Fin.val_castSucc] using hj))]
  have hall : ∀ s : LiftedFunction (FlagLift F) (n + k), s = layerCentral Φ (layerChartData A) word →
      ∀ r : s.Representative, AnalyticOnNhd ℂ (LiftedFunction.value s r)
        (LiftedFunction.domain s r) := by
    intro s hs r
    subst hs
    exact analyticOnNhd_layerCentral Φ (layerChartData A) word
  exact hall _ hid r

/-- An absent label carries the zero function. -/
private theorem layerCore_raw_analytic_absent (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D)
    (word : List (Fin a)) {j : Fin m} {α : Space j.val} (sign : Bool) (hj : j.val ≠ 0)
    (habs : labelAbsent (layerTree X C A word) sign ⟨j.castSucc, α⟩)
    (r : ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).Representative) :
    AnalyticOnNhd ℂ (LiftedFunction.value ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩) r)
      (LiftedFunction.domain ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩) r) := by
  have hne : ((⟨j.castSucc, α⟩ : PacketLabel m).1) ≠ 0 := by
    intro h
    have h' : j.castSucc = (0 : Fin (m + 1)) := h
    exact hj (by
      have hv := congrArg Fin.val h'
      simpa [Fin.val_castSucc] using hv)
  have hid : (layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      zeroLifted (FlagLift F) (n + k) := by
    rw [layerCore_raw_eq]
    unfold layerRaw
    rw [if_neg hne, if_pos habs]
  have hall : ∀ s : LiftedFunction (FlagLift F) (n + k), s = zeroLifted (FlagLift F) (n + k) →
      ∀ r : s.Representative, AnalyticOnNhd ℂ (LiftedFunction.value s r)
        (LiftedFunction.domain s r) := by
    intro s hs r
    subst hs
    exact analyticOnNhd_const
  exact hall _ hid r

/-- A present label up to the leading node carries the central function. -/
private theorem layerCore_raw_analytic_central (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D)
    (word : List (Fin a)) {j : Fin m} {α : Space j.val} (sign : Bool) (hj : j.val ≠ 0)
    (habs : ¬ labelAbsent (layerTree X C A word) sign ⟨j.castSucc, α⟩)
    (hcentral : j.val ≤ (layerLeadNode A).val)
    (r : ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).Representative) :
    AnalyticOnNhd ℂ (LiftedFunction.value ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩) r)
      (LiftedFunction.domain ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩) r) := by
  have hne : ((⟨j.castSucc, α⟩ : PacketLabel m).1) ≠ 0 := by
    intro h
    have h' : j.castSucc = (0 : Fin (m + 1)) := h
    exact hj (by
      have hv := congrArg Fin.val h'
      simpa [Fin.val_castSucc] using hv)
  have hleaf' : ((⟨j.castSucc, α⟩ : PacketLabel m).1) ≠ Fin.last m := by
    intro h
    have h' : j.castSucc = Fin.last m := h
    have hv := congrArg Fin.val h'
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    omega
  have hcentral' : ((⟨j.castSucc, α⟩ : PacketLabel m).1).val ≤ (layerLeadNode A).val :=
      hcentral
  have hid : (layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      layerCentral Φ (layerChartData A) word := by
    rw [layerCore_raw_eq]
    unfold layerRaw layerPrefixRaw
    rw [if_neg hne, if_neg habs, dif_neg hleaf', dif_pos hcentral']
  have hall : ∀ s : LiftedFunction (FlagLift F) (n + k), s = layerCentral Φ (layerChartData A) word →
      ∀ r : s.Representative, AnalyticOnNhd ℂ (LiftedFunction.value s r)
        (LiftedFunction.domain s r) := by
    intro s hs r
    subst hs
    exact analyticOnNhd_layerCentral Φ (layerChartData A) word
  exact hall _ hid r

/-- A present label after the first index of the inverse leading clock carries a
finite holomorphic sum. -/
private theorem layerCore_raw_analytic_late (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D)
    (word : List (Fin a)) {j : Fin m} {α : Space j.val} (sign : Bool) (hj : j.val ≠ 0)
    (habs : ¬ labelAbsent (layerTree X C A word) sign ⟨j.castSucc, α⟩)
    (hcentral : ¬ j.val ≤ (layerLeadNode A).val)
    (hlate : layerInverseIndex A < j.val)
    (r : ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).Representative) :
    AnalyticOnNhd ℂ (LiftedFunction.value ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩) r)
      (LiftedFunction.domain ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩) r) := by
  have hne : ((⟨j.castSucc, α⟩ : PacketLabel m).1) ≠ 0 := by
    intro h
    have h' : j.castSucc = (0 : Fin (m + 1)) := h
    exact hj (by
      have hv := congrArg Fin.val h'
      simpa [Fin.val_castSucc] using hv)
  have hleaf' : ((⟨j.castSucc, α⟩ : PacketLabel m).1) ≠ Fin.last m := by
    intro h
    have h' : j.castSucc = Fin.last m := h
    have hv := congrArg Fin.val h'
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    omega
  have hcentral' : ¬(((⟨j.castSucc, α⟩ : PacketLabel m).1).val ≤ (layerLeadNode A).val) :=
      hcentral
  have hid : (layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩ := by
    rw [layerCore_raw_eq]
    unfold layerRaw layerPrefixRaw
    rw [if_neg hne, if_neg habs, dif_neg hleaf', dif_neg hcentral']
  have hall : ∀ s : LiftedFunction (FlagLift F) (n + k), s =
      layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩ →
      ∀ r : s.Representative, AnalyticOnNhd ℂ (LiftedFunction.value s r)
        (LiftedFunction.domain s r) := by
    intro s hs r
    subst hs
    exact layerPrefixRaw_late_analytic X C hC A word sign hlate r
  exact hall _ hid r

/- ## Mechanism data of the leading node -/

/-- The leading node of the layer clock is a dependent node. -/
private theorem layerLeadNode_dependent {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) :
    layerLeadNode A ∉ Set.range F.freeNode :=
  (layerPrimary A).primary_logs (layerLeadNode A) (ne_of_gt (layerLeadCoeff_pos A))

/-- The entries of a tuple below its first index vanish. -/
private theorem flagFirstIndex_zero_below {m : ℕ} (ν : Space m) {l : ℕ} (hlm : l < m)
    (hl : l < flagFirstIndex ν) : ν ⟨l, hlm⟩ = 0 := by
  by_cases h : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0
  · have hlt : l < Nat.find h := by
      unfold flagFirstIndex at hl
      rw [dif_pos h] at hl
      exact hl
    exact Classical.byContradiction fun hne =>
      (Nat.find_min h (by omega)) ⟨hlm, hne⟩
  · push_neg at h
    exact h l hlm

/-- The first index of the leading node's row exists, is above the leading node
and carries a positive entry. -/
private theorem layerInverseIndex_spec {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) :
    ∃ σ : Fin m, (layerLeadNode A).val < σ.val ∧ 0 < F.coefficient (layerLeadNode A) σ ∧
      layerInverseIndex A = σ.val := by
  obtain ⟨σ, hlt, hpos, hzero⟩ := F.leading (layerLeadNode A) (layerLeadNode_dependent A)
  refine ⟨σ, by simpa only [Fin.lt_def] using hlt, hpos, ?_⟩
  have hne : F.coefficient (layerLeadNode A) ⟨σ.val, σ.isLt⟩ ≠ 0 := ne_of_gt hpos
  have hpd : ∃ l' : ℕ, ∃ hl' : l' < m, F.coefficient (layerLeadNode A) ⟨l', hl'⟩ ≠ 0 :=
    ⟨σ.val, σ.isLt, hne⟩
  unfold layerInverseIndex flagFirstIndex
  rw [dif_pos hpd]
  have h1 : Nat.find hpd ≤ σ.val := Nat.find_le ⟨σ.isLt, hne⟩
  have h2 : ¬(Nat.find hpd < σ.val) := by
    intro hlt2
    obtain ⟨fhl, fhne⟩ := Nat.find_spec hpd
    exact fhne (hzero ⟨Nat.find hpd, fhl⟩ (by simpa only [Fin.lt_def] using hlt2))
  omega

/-- The leading node's row vanishes strictly below the first index. -/
private theorem layerLeadRow_zero_below {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) {j : Fin m} (hj : j.val ≤ layerInverseIndex A)
    (l : Fin m) (hl : l < j) : F.coefficient (layerLeadNode A) l = 0 :=
  flagFirstIndex_zero_below (F.coefficient (layerLeadNode A)) l.isLt (by
    show l.val < layerInverseIndex A
    have hv : l.val < j.val := by simpa only [Fin.lt_def] using hl
    omega)

/-- Every band room of a layer plan lies in every cutoff domain. -/
private theorem layer_room_cutoffDomain (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) (i : ι) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (c : (layerCore X C hC A word).Cutoff) :
    z ∈ (E' i).cutoffDomain c := by
  exact (hE i).cutoff_domain c
    ⟨((T.test i).room_ordinary_range hz).1,
      layerRequestPlan_chart X C hC A word R'
        ((T.test i).room_ordinary_range hz).2⟩

/- ## The empty decomposition of a holomorphic label -/

/-- A label with holomorphic raw functions has the empty source decomposition
on every band room covered by the request. -/
private def layer_zeroDecomposition (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word' : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hatom : (T.test i).sourceRegion H sign j
      (.raw sign ⟨j.castSucc, α⟩ : PacketAtom (layerCore X C hC A word)) ⊆ (E' i).domain sign ⟨j.castSucc, α⟩)
    (hholo : ∀ r : ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).Representative,
      AnalyticOnNhd ℂ
        (LiftedFunction.value ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩) r)
        (LiftedFunction.domain ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩) r)) :
    SourceDecomposition (E' i) sign j (.raw sign ⟨j.castSucc, α⟩) word' direction H := by
  refine ⟨0, Fin.elim0, hatom, ?_, fun _ => rfl⟩
  intro z hz
  exact (analyticDefect_on_domain ((E' i).raw sign ⟨j.castSucc, α⟩) hholo
    ((E' i).domain_open _ _) sign j hz.1.1.1 (hatom hz) word' direction).trans
      (Fin.sum_univ_zero _).symm

/- ## The cutoff source of a weighted label -/

/-- Assemble the supported dependent-row event with the actual cutoff jets.
Source: `07-regular.tex:511–526`; `04-calculus.tex:95–109,141–158`. -/
private theorem layer_source_firstJet_event (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (j : Fin m) (α : Space j.val), j.val ≤ layerInverseIndex A →
        ∀ z : ℂ, z ∈ ((T.test i).geometry.room sign j).domain →
          (T.test i).workingAnchor - (layerRequestPlan X C hC A word R').working.backstep ≤ z.re →
          H.Ready (T.test i).path z.re →
          ∃ slot : ComplexDerivativeSlot (n + k),
            ((E' i).cutoff (layerCharge A α, 0)).jet [slot] z ≠ 0 := by
  obtain ⟨σ, hrσ, hpositive, hindex⟩ := layerInverseIndex_spec A
  have hbefore : ∀ l : Fin m, l < σ → F.coefficient (layerLeadNode A) l = 0 :=
    layerLeadRow_zero_below A (by omega)
  obtain ⟨H, hHsupport, hHjet⟩ := exists_dependentRow_cutoff_firstJet_threshold
    (layerChartExtension A) T (layerRequestPlan_taylorOrder X C hC A word R')
    (layerRequestPlan_chart X C hC A word R') hrooms
    (layerLeadNode A) σ (layerLeadNode_dependent A) hrσ hpositive hbefore
  refine ⟨H, hHsupport, ?_⟩
  intro i sign j α hj z hz hf hready
  have hjσ : j ≤ σ := by simpa only [Fin.le_def] using (hj.trans_eq hindex)
  obtain ⟨slot, hslot⟩ := hHjet i sign j hjσ z hz hf hready
    (layerProportion X C word (layerCharge A α) * layerLeadCoeff A) 0
    (mul_pos (layerProportion_pos X C word _).1 (layerLeadCoeff_pos A))
  refine ⟨slot, ?_⟩
  have hinput : z ∈ chartPreimage (T.test i) (layerChartExtension A).domain :=
    ⟨((T.test i).full_ordinary_range sign j z hz hf).1,
      layerRequestPlan_chart X C hC A word R'
        ((T.test i).full_ordinary_range sign j z hz hf).2⟩
  rw [(hE i).cutoff_jet (layerCharge A α, 0) (none : FlagLift F) [slot] z hinput]
  change complexIndependentJet [slot]
    (fun y : ComplexSpace (n + k) =>
      (layerTruncationWeight X C word A (layerChartExtension A) (layerCharge A α) 0 y : ℂ))
    ((T.test i).input z) ≠ 0
  simpa only [layerTruncationWeight, layerLeadModulus, Nat.cast_zero, sub_zero, mul_assoc]
    using hslot

/-- The source assembler supplies one common-threshold cutoff-jet certificate
at the same room point. It puts this point in the existing cutoff region.
Source: `07-regular.tex:511–526`; `04-calculus.tex:95–109,141–158`. -/
private theorem layer_source_region (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hprefix : layerLabelPrefix X C A word sign j α) (hσ : j.val ≤ layerInverseIndex A)
    (word' : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hfirstJet : ∀ w ∈ ((T.test i).geometry.room sign j).domain,
      H.Ready (T.test i).path w.re → ∃ slot : ComplexDerivativeSlot (n + k),
        ((E' i).cutoff (layerCharge A α, 0)).jet [slot] w ≠ 0) {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (hready : H.Ready (T.test i).path z.re) :
    liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z = 0 ∨
      ∃ slot : ComplexDerivativeSlot (n + k),
        ((E' i).cutoff (layerCharge A α, 0)).jet [slot] z ≠ 0 := by
  exact Or.inr (hfirstJet z hz hready)

/-- The single cutoff source of a weighted label: the defect itself, supported
on the cutoff region, at the cost of the leading scale, with the defect bound as
its estimate. -/
private theorem layer_weightedSource (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hprefix : layerLabelPrefix X C A word sign j α)
    (hσ : j.val ≤ layerInverseIndex A)
    (hα : (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word' : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m) (c₀ Kpref : ℝ)
    (hc₀ : 0 < c₀) (hKpref : 0 < Kpref)
    (hatom : (T.test i).sourceRegion H sign j
      (.raw sign ⟨j.castSucc, α⟩ : PacketAtom (layerCore X C hC A word)) ⊆ (E' i).domain sign ⟨j.castSucc, α⟩)
    (hdefAt : ∀ z ∈ ((T.test i).geometry.room sign j).domain,
      z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
      ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z‖ ≤
        Kpref * Real.exp (-(c₀ *
          ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖)))
    (hfirstJet : ∀ w ∈ ((T.test i).geometry.room sign j).domain,
      H.Ready (T.test i).path w.re → ∃ slot : ComplexDerivativeSlot (n + k),
        ((E' i).cutoff (layerCharge A α, 0)).jet [slot] w ≠ 0) :
    ∃ D : SourceDecomposition (E' i) sign j (.raw sign ⟨j.castSucc, α⟩) word' direction H,
      D.count = 1 ∧
      (∀ q : Fin D.count, (D.source q).mechanism.joinIndex = none) ∧
      (∀ q : Fin D.count, min c₀ 1 ≤ (D.source q).precision) ∧
      (∀ q : Fin D.count, (D.source q).prefactor ≤ Kpref) ∧
      (∀ q : Fin D.count, min c₀ 1 ≤ (D.source q).costLower) ∧
      (∀ q : Fin D.count, (D.source q).cost =
        fun z => ‖flagScales (layerChartExtension A) ((T.test i).input z)
          (layerLeadNode A)‖) ∧
      (∀ q : Fin D.count, ∀ c' : (layerCore X C hC A word).Cutoff, ∀ (r' : Fin m)
          (hr' : r' < j) (hd' : r' ∉ Set.range F.freeNode)
          (hl' : ∀ l, l < j → F.coefficient r' l = 0) (cos' : Option (Fin m))
          (hc' : ∀ l, cos' = some l → j ≤ l),
          (D.source q).mechanism = SourceMechanism.cutoff c' r' hr' hd' hl' cos' hc' →
          c' = (layerCharge A α, 0)) ∧
      (∀ q : Fin D.count, ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re → (D.source q).value z ≠ 0 →
        (D.source q).value z = liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z) := by
  classical
  have hlead : layerLeadNode A < j := by
    simpa only [Fin.lt_def] using hprefix.2.2
  have hdep : layerLeadNode A ∉ Set.range F.freeNode := layerLeadNode_dependent A
  have hchild : ∀ l, l < j → F.coefficient (layerLeadNode A) l = 0 :=
    layerLeadRow_zero_below A hσ
  set mech : SourceMechanism (layerCore X C hC A word) j :=
    SourceMechanism.cutoff (layerCharge A α, 0) (layerLeadNode A) hlead hdep hchild none
      (fun _ h => absurd h (by simp)) with hmech
  let active := (T.test i).sourceRegion H sign j
      (.raw sign ⟨j.castSucc, α⟩ : PacketAtom (layerCore X C hC A word))
  set val : ℂ → ℂ := fun z =>
    if z ∈ mech.region (E' i) sign ∧ z ∈ active
      then liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z else 0 with hval
  set cost : ℂ → ℝ := fun z =>
    ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖ with hcost
  set src : PacketSource (E' i) sign j H :=
    { mechanism := mech
      value := val
      support := by
        intro z hzs
        by_contra hzr
        refine Function.mem_support.mp hzs ?_
        show val z = 0
        simp only [hval]
        exact if_neg (fun h => hzr h.1)
      cost := cost
      costLower := min c₀ 1
      costLower_positive := lt_min hc₀ zero_lt_one
      cost_comparison := by
        intro z hz hready _
        have hid := layer_flagScales_input X C hC A word R' T seed E' hE hz (layerLeadNode A)
        have hbase : (mech.baseline sign (T.test i)) z =
            Real.exp (((T.test i).geometry.determination sign j).logarithm
              (layerLeadNode A) z).re := rfl
        show min c₀ 1 * (mech.baseline sign (T.test i)) z ≤ cost z
        rw [hbase, hcost]
        simp only []
        rw [← Complex.norm_exp, hid, BandDetermination.scale]
        calc min c₀ 1 * ‖Complex.exp (((T.test i).geometry.determination sign j).logarithm
              (layerLeadNode A) z)‖
            ≤ 1 * ‖Complex.exp (((T.test i).geometry.determination sign j).logarithm
              (layerLeadNode A) z)‖ :=
              mul_le_mul_of_nonneg_right (min_le_right c₀ 1) (norm_nonneg _)
          _ = ‖Complex.exp (((T.test i).geometry.determination sign j).logarithm
              (layerLeadNode A) z)‖ := one_mul _
      cost_positive := by
        intro z hz _ _
        have hid := layer_flagScales_input X C hC A word R' T seed E' hE hz (layerLeadNode A)
        show 0 < cost z
        rw [hcost]
        simp only []
        rw [hid, BandDetermination.scale, Complex.norm_exp]
        exact Real.exp_pos _
      prefactor := Kpref
      prefactor_positive := hKpref
      precision := c₀
      precision_positive := hc₀
      estimate := by
        intro z hz hready
        by_cases hzr : z ∈ mech.region (E' i) sign ∧ z ∈ active
        · show ‖val z‖ ≤ Kpref * Real.exp (-c₀ * cost z)
          simp only [hval, hcost]
          rw [if_pos hzr]
          have h := hdefAt z hz (hatom hzr.2) hready
          rw [show -(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z)
                (layerLeadNode A)‖) =
              -c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z)
                (layerLeadNode A)‖ from by ring] at h
          exact h
        · show ‖val z‖ ≤ Kpref * Real.exp (-c₀ * cost z)
          simp only [hval]
          rw [if_neg hzr]
          simp
          positivity } with hsrc
  refine ⟨⟨1, fun _ => src, hatom, ?_, ?_⟩,
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨slot, hslot⟩ := hfirstJet z hz.1.1.1 hz.1.2.2
    have hzr : z ∈ mech.region (E' i) sign ∧ z ∈ active :=
      ⟨⟨layer_room_cutoffDomain X C hC A word R' T seed E' hE i sign j hz.1.1.1
        (layerCharge A α, 0), slot, hslot⟩, hz⟩
    rw [Fin.sum_univ_one]
    change liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z = val z
    exact (if_pos hzr).symm
  · intro hj0
    exact absurd hj0 (by
      have := hprefix.2.2
      omega)
  · intro q
    rfl
  · intro q
    show min c₀ 1 ≤ c₀
    exact min_le_left c₀ 1
  · intro q
    show Kpref ≤ Kpref
    exact le_refl _
  · intro q
    show min c₀ 1 ≤ min c₀ 1
    exact le_refl _
  · intro q
    show (fun z : ℂ => ‖flagScales (layerChartExtension A) ((T.test i).input z)
        (layerLeadNode A)‖) =
      (fun z : ℂ => ‖flagScales (layerChartExtension A) ((T.test i).input z)
        (layerLeadNode A)‖)
    rfl
  · intro q c' r' hr' hd' hl' cos' hc' heq
    injection heq with hc'' _
    exact hc''.symm
  · intro q z hz hready hne
    have hzr : z ∈ mech.region (E' i) sign ∧ z ∈ active := by
      by_contra hzr
      refine hne ?_
      show val z = 0
      simp only [hval]
      exact if_neg hzr
    show val z = liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z
    simp only [hval]
    exact if_pos hzr

/- ## Active-point loss estimates of the cutoff sources

At an active point (a ready room point of band `j` where the value is nonzero)
the cost `‖Z_i‖` is astronomically large. Writing `σ` for the first index of
the leading node's row, the dependency identity gives
`Re log_i = F_iσ Re Z_σ + ∑_{l>σ} F_il Re Z_l + Re bg`, every later real part
is nonnegative on the room (`layer_laterScale_nonneg`), and the cost bound
follows once every later real part is dominated by the leading one:

* below the side of the owning band by `layer_laterScale_ratio_belowSide`
  (the inward buffer),
* on the fringe of an earlier band by `layer_laterScale_ratio_fringe`
  (the later-ratio field),
* below the good contour of an earlier band by the propagated fringe ratio
  (a cosine comparison between the two phases),
* above the side of the owning band by the room-end condition (the room ends
  within twice its side width above the side), as in
  `chart_ratio_dominance` (`ChartRoomGeometry.lean`).

With the domination at hand, the arithmetic is the gap chain to the smallest
node (`smallest_log`, gaps at readiness) and `retained_buffer`, giving
`‖Z_i‖ ≥ exp (c exp (exp u))` against the modulus `exp (-exp u)`; the
background is bounded through the family's background controls. -/

/-- Later real parts of a band's determination are nonnegative on the band's
room: the retained buffer of every node from the band onward is positive. -/
private theorem layer_laterScale_nonneg {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j x : Fin m} (hjx : j ≤ x) {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
    0 ≤ ((G.determination sign j).scale x z).re := by
  have hret := G.retained_buffer sign j x z hjx hz
  have hL := G.reference_positive sign j x z.re hz.1
  refine le_trans ?_ hret
  have hpos : 0 < P.scale x z.re / (1 + P.referenceLog x z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpos.le

/-- Below its own side, a band's inward buffer bounds every later real part by
the band's own real part divided by the side weight. -/
private theorem layer_laterScale_ratio_belowSide {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {i l : Fin m} (hil : i < l) {z : ℂ}
    (hz : z ∈ (G.room sign i).domain)
    (hside : signedHeight sign z ≤ (G.room sign i).side z.re) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : K ≤ G.sideWeight) :
    K * ((G.determination sign i).scale l z).re ≤ ((G.determination sign i).scale i z).re := by
  have hin := G.inward_buffer sign i z hz hside
  have hpos : ∀ x : Fin m, i < x → 0 ≤ ((G.determination sign i).scale x z).re := fun x hx =>
    layer_laterScale_nonneg G (le_of_lt hx) hz
  have hmem : l ∈ Finset.univ.filter (fun x => i < x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ l, hil⟩
  have hsum : ((G.determination sign i).scale l z).re ≤
      ∑ x ∈ Finset.univ.filter (fun x => i < x), ((G.determination sign i).scale x z).re :=
    Finset.single_le_sum
      (f := fun x => ((G.determination sign i).scale x z).re)
      (s := Finset.univ.filter (fun x => i < x))
      (fun x hx => hpos x (Finset.mem_filter.mp hx).2) hmem
  have hmargin : 0 ≤ P.scale i z.re /
      (G.constant * Real.rpow (P.referenceLog i z.re) (G.sidePower + 1)) := by
    refine div_nonneg (Real.exp_pos _).le ?_
    exact mul_nonneg G.constant_positive.le
      (Real.rpow_pos_of_pos (by have := G.reference_positive sign i i z.re hz.1; linarith) _).le
  calc K * ((G.determination sign i).scale l z).re
      ≤ K * ∑ x ∈ Finset.univ.filter (fun x => i < x),
          ((G.determination sign i).scale x z).re :=
        mul_le_mul_of_nonneg_left hsum hK0
    _ ≤ G.sideWeight * ∑ x ∈ Finset.univ.filter (fun x => i < x),
          ((G.determination sign i).scale x z).re :=
        mul_le_mul_of_nonneg_right hK
          (Finset.sum_nonneg fun x hx => hpos x (Finset.mem_filter.mp hx).2)
    _ ≤ ((G.determination sign i).scale i z).re := by linarith

/-- On the fringe of an earlier band, the later-ratio field bounds every later
real part by the vanishing-modulus multiple of the retained one. -/
private theorem layer_laterScale_ratio_fringe {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j i l : Fin m} (hji : j < i) (hil : i < l) {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) :
    ((G.determination sign j).scale l z).re ≤
      G.error.value z.re * ((G.determination sign j).scale i z).re :=
  G.later_ratio sign j i l z hji hil hz

/- The source decompositions are fixed at the baseline constant and threshold. Holomorphic
labels have zero sources; each weighted prefix has one cutoff source, with its defect as
value and the norm of the leading scale as cost. The same choice fixes precision,
cost lower bound and prefactor before a numerical loss level is supplied.

At each positive level, combine the five eventual loss bounds by concatenating their
thresholds and taking the maximum of their constants. The cutoff identity and cost equality
of the fixed decomposition transfer those bounds to every one of its sources. The cost
lower bound has no additive loss constant; raw, rule, normalization and all containing-room
scale losses retain their common additive constant.
Source: `07-regular.tex:511–529,535–557`; `04-calculus.tex:455–489`. -/
/-- Raw source bounds of a re-evaluated layer jet at one constant and threshold of the family, from the defect bound
of the weighted prefix functions. Source: `07-regular.tex:511–526,535–557`; `03-separation.tex:174–204`. -/
theorem layer_sources_of_defect (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (hdef : ∃ c₀ : ℝ, 0 < c₀ ∧ EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ direction,
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖))) :
    EventuallyInThreshold T fun K H =>
      Nonempty (RawSourceBounds T E' H K (fun i sign r _ => chartNormalization (E' i) sign r)) := by
  classical
  obtain ⟨c₀, hc₀, hdef⟩ := hdef
  obtain ⟨Kd, Hd, Hdexpr, Hdall⟩ := eventuallyInThreshold_and T hdef window.event
  obtain ⟨Hcrit, Hcritexpr, Hcritjet⟩ :=
    layer_source_firstJet_event X C hC A word R' T seed E' hrooms hE
  refine ⟨max Kd 1, ⟨Hd.comparisons ++ (Hcrit.comparisons ++ allGapComparisons m 1)⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact Hdexpr e h
    · rcases List.mem_append.mp h with h | h
      · exact Hcritexpr e h
      · simp only [allGapComparisons, List.mem_flatMap, List.mem_filterMap] at h
        obtain ⟨a, -, b, -, hb⟩ := h
        by_cases hab : a < b
        · rw [if_pos hab] at hb
          have he : e = (gapExpression a b, (1:ℝ)) := (Option.some.inj hb).symm
          obtain ⟨t, htm, hte⟩ := T.gap_comparisons a b hab
          exact ⟨t, htm, by rw [he]; exact hte.symm⟩
        · rw [if_neg hab] at hb
          exact absurd hb (by simp)
  · intro K H hK hH
    have hKd : Kd ≤ K := le_trans (le_max_left Kd 1) hK
    have hHcrit : ∀ e ∈ Hcrit.comparisons, e ∈ H.comparisons := fun e he =>
      hH e (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl he))))
    have hHd : ∀ e ∈ Hd.comparisons, e ∈ H.comparisons := fun e he =>
      hH e (List.mem_append.mpr (Or.inl he))
    obtain ⟨bounded, cover⟩ := Hdall K H hKd hHd
    have key : ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives,
        ∀ direction : DefectDirection (n + k),
        ∃ D : SourceDecomposition (E' i) sign j (.raw sign ⟨j.castSucc, α⟩) word' direction H,
          D.count ≤ 1 ∧
          (∀ q : Fin D.count, (D.source q).mechanism.joinIndex = none) ∧
          (∀ q : Fin D.count, min c₀ 1 ≤ (D.source q).precision) ∧
          (∀ q : Fin D.count, (D.source q).prefactor ≤ K) ∧
          (∀ q : Fin D.count, min c₀ 1 ≤ (D.source q).costLower) ∧
          (∀ q : Fin D.count, (D.source q).cost =
            fun z => ‖flagScales (layerChartExtension A) ((T.test i).input z)
              (layerLeadNode A)‖) ∧
          (∀ q : Fin D.count, ∀ c' : (layerCore X C hC A word).Cutoff, ∀ (r' : Fin m)
              (hr' : r' < j) (hd' : r' ∉ Set.range F.freeNode)
              (hl' : ∀ l, l < j → F.coefficient r' l = 0) (cos' : Option (Fin m))
              (hc' : ∀ l, cos' = some l → j ≤ l),
              (D.source q).mechanism = SourceMechanism.cutoff c' r' hr' hd' hl' cos' hc' →
              c' = (layerCharge A α, 0)) ∧
          (D.count = 0 ∨ (layerLabelPrefix X C A word sign j α ∧ j.val ≤ layerInverseIndex A)) := by
      intro i sign j α hα word' hw direction
      have hatom : (T.test i).sourceRegion H sign j
          (.raw sign ⟨j.castSucc, α⟩ : PacketAtom (layerCore X C hC A word)) ⊆ (E' i).domain sign ⟨j.castSucc, α⟩ := by
        intro z hz
        rw [(hE i).domain]
        exact (cover i z hz.1.2).1 _ _ hz.2
      by_cases hroot : j.val = 0
      · have h0 : (layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word'
              direction H hatom (layerCore_raw_analytic_root X C hC A word sign hroot)).count = 0 := rfl
        refine ⟨layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word' direction H hatom
          (layerCore_raw_analytic_root X C hC A word sign hroot), by omega,
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q), Or.inl rfl⟩
      by_cases habs : labelAbsent (layerTree X C A word) sign ⟨j.castSucc, α⟩
      · have h0 : (layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word'
              direction H hatom (layerCore_raw_analytic_absent X C hC A word sign hroot habs)).count = 0 := rfl
        refine ⟨layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word' direction H hatom
          (layerCore_raw_analytic_absent X C hC A word sign hroot habs), by omega,
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q), Or.inl rfl⟩
      by_cases hcentral : j.val ≤ (layerLeadNode A).val
      · have h0 : (layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word'
              direction H hatom (layerCore_raw_analytic_central X C hC A word sign hroot habs
                hcentral)).count = 0 := rfl
        refine ⟨layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word' direction H hatom
          (layerCore_raw_analytic_central X C hC A word sign hroot habs hcentral), by omega,
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q), Or.inl rfl⟩
      by_cases hlate : layerInverseIndex A < j.val
      · have h0 : (layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word'
              direction H hatom (layerCore_raw_analytic_late X C hC A word sign hroot habs hcentral
                hlate)).count = 0 := rfl
        refine ⟨layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word' direction H hatom
          (layerCore_raw_analytic_late X C hC A word sign hroot habs hcentral hlate), by omega,
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q), Or.inl rfl⟩
      · have hprefix : layerLabelPrefix X C A word sign j α := ⟨hroot, habs, by omega⟩
        have hσ : j.val ≤ layerInverseIndex A := by omega
        obtain ⟨D, hd1, hd2, hd3, hd4, hd5, hd6, hd7, -⟩ :=
          layer_weightedSource X C hC A word R' T seed E' hE i sign j α hprefix hσ hα word'
            direction H c₀ K hc₀ (by
              have := le_max_right Kd 1
              linarith)
            hatom            (bounded i sign j α hα hprefix hσ word' hw direction)
            (fun z hz hready => Hcritjet i sign j α hσ z hz ((T.test i).cut_le_re_of_mem_room hz)
              (fun e he => hready e (hHcrit e he)))
        exact ⟨D, le_of_eq hd1, hd2, hd3, hd4, hd5, hd6, hd7, Or.inr ⟨hprefix, hσ⟩⟩
    have B : RawSourceBounds T E' H K (fun i sign r _ => chartNormalization (E' i) sign r) :=
      ⟨1, min c₀ 1, lt_min hc₀ zero_lt_one,
        fun i sign j α hα word' hw direction => (key i sign j α hα word' hw direction).choose,
        fun i sign j α hα word' hw direction q =>
          ((key i sign j α hα word' hw direction).choose_spec).2.1 q,
        fun i sign j α hα word' hw direction =>
          ((key i sign j α hα word' hw direction).choose_spec).1,
        fun i sign j α hα word' hw direction q =>
          ((key i sign j α hα word' hw direction).choose_spec).2.2.1 q,
        fun i sign j α hα word' hw direction q =>
          ((key i sign j α hα word' hw direction).choose_spec).2.2.2.1 q,
        fun i sign j α hα word' hw direction q =>
          ((key i sign j α hα word' hw direction).choose_spec).2.2.2.2.1 q,
        by
          intro epsilon hepsilon
          obtain ⟨Kcost, Hcost, hHcost, hcost⟩ :=
            layer_cost_large_eventually X C hC A word R' T seed E' hE hrooms epsilon hepsilon
          obtain ⟨Kraw, Hraw, hHraw, hraw⟩ :=
            layer_raw_loss_eventually X C hC A word R' T seed E' hE hrooms epsilon hepsilon
          obtain ⟨Krule, Hrule, hHrule, hrule⟩ :=
            layer_rule_loss_eventually X C hC A word R' T seed E' hE hrooms epsilon hepsilon
          obtain ⟨Knorm, Hnorm, hHnorm, hnorm⟩ :=
            layer_normalization_loss_eventually X C hC A word R' T seed E' hE hrooms
              epsilon hepsilon
          obtain ⟨Kscale, Hscale, hHscale, hscale⟩ :=
            layer_scale_loss_all_rooms_eventually X C hC A word R' T seed E' hE hrooms
              epsilon hepsilon
          let Kloss : ℝ := max 0 (max Kcost (max Kraw (max Krule (max Knorm Kscale))))
          let Hloss : RateThreshold m :=
            ⟨Hcost.comparisons ++ (Hraw.comparisons ++ (Hrule.comparisons ++
              (Hnorm.comparisons ++ Hscale.comparisons)))⟩
          refine ⟨Kloss, Hloss, ?_, ?_⟩
          · intro e he
            simp only [Hloss, List.mem_append] at he
            rcases he with he | he | he | he | he
            · exact hHcost e he
            · exact hHraw e he
            · exact hHrule e he
            · exact hHnorm e he
            · exact hHscale e he
          · intro L H' hL hH'
            have hlevels : 0 ≤ L ∧ Kcost ≤ L ∧ Kraw ≤ L ∧ Krule ≤ L ∧
                Knorm ≤ L ∧ Kscale ≤ L := by
              simpa only [Kloss, max_le_iff] using hL
            obtain ⟨hL0, hLcost, hLraw, hLrule, hLnorm, hLscale⟩ := hlevels
            have hcost' := hcost L H' hLcost (fun e he => hH' e (by
              simp only [Hloss, List.mem_append]
              exact Or.inl he))
            have hraw' := hraw L H' hLraw (fun e he => hH' e (by
              simp only [Hloss, List.mem_append]
              exact Or.inr (Or.inl he)))
            have hrule' := hrule L H' hLrule (fun e he => hH' e (by
              simp only [Hloss, List.mem_append]
              exact Or.inr (Or.inr (Or.inl he))))
            have hnorm' := hnorm L H' hLnorm (fun e he => hH' e (by
              simp only [Hloss, List.mem_append]
              exact Or.inr (Or.inr (Or.inr (Or.inl he)))))
            have hscale' := hscale L H' hLscale (fun e he => hH' e (by
              simp only [Hloss, List.mem_append]
              exact Or.inr (Or.inr (Or.inr (Or.inr he)))))
            refine ⟨hL0, ?_⟩
            intro _hbase
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro i sign j α hα word' hw direction q z hz hready hne
              obtain ⟨-, -, -, -, -, hd6, -, hdclass⟩ :=
                (key i sign j α hα word' hw direction).choose_spec
              rcases hdclass with h0 | ⟨hprefix, hσ⟩
              · exact Fin.elim0 (h0 ▸ q)
              · show 1 ≤ epsilon *
                  ((key i sign j α hα word' hw direction).choose.source q).cost z
                rw [hd6 q]
                exact hcost' i sign j α hα hprefix hσ z hz hready
            · intro i sign j α hα word' hw direction q z hz hready hne sign' α' hl word'' hw'' hz'
              obtain ⟨-, -, -, -, -, hd6, -, hdclass⟩ :=
                (key i sign j α hα word' hw direction).choose_spec
              rcases hdclass with h0 | ⟨hprefix, hσ⟩
              · exact Fin.elim0 (h0 ▸ q)
              · show logPlusNorm (((E' i).raw sign' α').jet word'' z) ≤ epsilon *
                  ((key i sign j α hα word' hw direction).choose.source q).cost z + L
                rw [hd6 q]
                exact hraw' i sign j α hα hprefix hσ z hz hready sign' α' hl word'' hw'' hz'
            · intro i sign j α hα word' hw direction q z hz hready hne c r hr hd hl cos hc hmech
                word'' hw''
              obtain ⟨-, -, -, -, -, hd6, hd7, hdclass⟩ :=
                (key i sign j α hα word' hw direction).choose_spec
              rcases hdclass with h0 | ⟨hprefix, hσ⟩
              · exact Fin.elim0 (h0 ▸ q)
              · have hcc : c = (layerCharge A α, 0) := hd7 q c r hr hd hl cos hc hmech
                show logPlusNorm (((E' i).cutoff c).jet word'' z) ≤ epsilon *
                  ((key i sign j α hα word' hw direction).choose.source q).cost z + L
                rw [hd6 q]
                exact hrule' i sign j α hα hprefix hσ z hz hready c hcc word'' hw''
            · intro i sign j α hα word' hw direction q z hz hready hne r hr hj word'' hw''
              obtain ⟨-, -, -, -, -, hd6, -, hdclass⟩ :=
                (key i sign j α hα word' hw direction).choose_spec
              rcases hdclass with h0 | ⟨hprefix, hσ⟩
              · exact Fin.elim0 (h0 ▸ q)
              · show logPlusNorm ((chartNormalization (E' i) sign r).jet word'' z) ≤
                  epsilon * ((key i sign j α hα word' hw direction).choose.source q).cost z + L
                rw [hd6 q]
                exact hnorm' i sign j α hα hprefix hσ z hz hready r hr hj word'' hw''
            · intro i sign j α hα word' hw direction q z hz hready hne sign' j' l hjl hz'
              obtain ⟨-, -, -, -, -, hd6, -, hdclass⟩ :=
                (key i sign j α hα word' hw direction).choose_spec
              rcases hdclass with h0 | ⟨hprefix, hσ⟩
              · exact Fin.elim0 (h0 ▸ q)
              · show |(((T.test i).geometry.determination sign' j').scale l z).re| +
                    logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
                  epsilon * ((key i sign j α hα word' hw direction).choose.source q).cost z + L
                rw [hd6 q]
                exact hscale' i sign j α hα hprefix hσ z hz hready sign' j' l hjl hz'⟩
    exact ⟨B⟩

end Hilbert16.OneRateLayers
