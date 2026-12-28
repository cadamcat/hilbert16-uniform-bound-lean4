import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSourceFamilies
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.Retest.PrefixSupport
/-! # Joint estimates of the frame and the members, and the safe columns of the output

The joint estimates of the frame and the members on one family are their differentiated bounds,
one threshold readying all of them, one join weight paid from the reserve of every source, the
numerical cross losses of each at the sources of each other, and in every ready interval one column
safe for all at once. At such a column the output is safe: where its raw is demanded at the
column, the members' letters are bounded by their constants times the scale, so the output's raw
is bounded by one constant times the scale once the scale exceeds one threshold; its background
raws are the frame's.
Source: `02-flags.tex:842–877`, `03-separation.tex:149–172,174–204`,
`04-calculus.tex:110–127,288–312,407–429,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Joint estimates -/

/-- **Joint estimates of the frame and the members on one family.** Their differentiated bounds,
one threshold readying all of them, one join weight dominating the frame's and paid from the
reserved join precision of every source, the numerical cross losses of the frame at the members'
sources, of each member at the frame's sources and of each member at each member's sources, and in
every ready interval of the request's safe length after the common start one column safe for the
frame and every member at once. -/
structure AnalyticJointEstimates {O : PacketRequest m n k b} {ι : Type}
    (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
    (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) where
  context : DifferentiatedPacketBounds fam E
  member : ∀ e, DifferentiatedPacketBounds fam (fun i => Em i e)
  commonThreshold : RateThreshold m
  common_expressions : ∀ e ∈ commonThreshold.comparisons,
    ∃ t ∈ fam.threshold.comparisons, e.1 = t.1
  ready_context : ∀ i u, commonThreshold.Ready (fam.test i).path u →
    context.threshold.Ready (fam.test i).path u
  ready_member : ∀ e i u, commonThreshold.Ready (fam.test i).path u →
    (member e).threshold.Ready (fam.test i).path u
  joinWeight : ℝ
  joinWeight_nonnegative : 0 ≤ joinWeight
  context_weight : context.fixedSourceLossData.joinWeight ≤ joinWeight
  context_join_room : ∀ (src : PacketSourceIndex context.toUniformPacketBounds) j,
    src.term.mechanism.joinIndex = some j →
      joinWeight * (fam.test src.member).geometry.constant *
          (fam.test src.member).geometry.epsilon j ≤
        context.fixedSourceLossData.joinReserve * (src.term.precision * src.term.costLower)
  member_join_room : ∀ e (src : PacketSourceIndex (member e).toUniformPacketBounds) j,
    src.term.mechanism.joinIndex = some j →
      joinWeight * (fam.test src.member).geometry.constant *
          (fam.test src.member).geometry.epsilon j ≤
        (member e).fixedSourceLossData.joinReserve * (src.term.precision * src.term.costLower)
  cross_context_member : ∀ e, FixedCrossLossEvent context.toUniformPacketBounds
    context.fixedSourceLossData (member e).toUniformPacketBounds joinWeight
  cross_member_context : ∀ e, FixedCrossLossEvent (member e).toUniformPacketBounds
    (member e).fixedSourceLossData context.toUniformPacketBounds joinWeight
  cross_member_member : ∀ e e', FixedCrossLossEvent (member e).toUniformPacketBounds
    (member e).fixedSourceLossData (member e').toUniformPacketBounds joinWeight
  common_safe_columns : ∀ i a, (fam.test i).geometry.commonStart < a →
    (∀ u ∈ Set.Icc a (a + O.safeIntervalLength), commonThreshold.Ready (fam.test i).path u) →
    ∃ u ∈ Set.Icc a (a + O.safeIntervalLength),
      SafeColumn (E i) context.threshold context.constant u ∧
        ∀ e, SafeColumn (Em i e) (member e).threshold (member e).constant u

/-! ## Column regions -/

section Columns

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  (hsrc : (sourceRequest A R).Refines O)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

/-- The points of a band in the window where an output raw is demanded and the members' letters of
it are bounded by a constant times the scale. -/
def columnRegion (Kc : ℝ) (i : ι) (Hth : RateThreshold m) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Set ℂ :=
  {z | z ∈ (((fam.weaken h htay).test i).geometry.room sign j).domain ∧
    ((fam.weaken h htay).test i).InWindow Hth z.re ∧
    ((fam.weaken h htay).test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z ∧
    ∀ e, ∀ ν ∈ wordLetters A sign j.castSucc α e, ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ R.derivatives.sup List.length →
      logPlusNorm (((Em i e).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z) ≤
        Kc * (((fam.test i).geometry.determination sign j).scale j z).re}

/-- The growth of the output raw of one pair on its column region. -/
def ColumnGrowthAt (Kc : ℝ) (x : Bool × PacketLabel m) (Hth : RateThreshold m) (K : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (α : Space j.val), x = (sign, ⟨j.castSucc, α⟩) →
    ∀ i, ∀ word ∈ R.derivatives, ∀ z ∈ columnRegion h htay fam Em Kc i Hth sign j α,
      logPlusNorm (((Out i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((((fam.weaken h htay).test i).geometry.determination sign j).scale j z).re

theorem columnGrowthAt_mono (Kc : ℝ) (x : Bool × PacketLabel m) (H₀ H₁ : RateThreshold m)
    (K₀ K₁ : ℝ) (hH : ∀ i u, H₁.Ready ((fam.weaken h htay).test i).path u →
      H₀.Ready ((fam.weaken h htay).test i).path u) (hK : K₀ ≤ K₁)
    (hP : ColumnGrowthAt H rm h htay fam E Em window ready covers Kc x H₀ K₀) :
    ColumnGrowthAt H rm h htay fam E Em window ready covers Kc x H₁ K₁ := by
  intro sign j α hx i word hw z hz
  have hz0 : z ∈ columnRegion h htay fam Em Kc i H₀ sign j α :=
    ⟨hz.1, ⟨hz.2.1.1, hH i _ hz.2.1.2⟩, hz.2.2.1, hz.2.2.2⟩
  have hs := ((fam.weaken h htay).test i).geometry.scale_re_positive (le_refl j) hz.1
  exact (hP sign j α hx i word hw z hz0).trans (mul_le_mul_of_nonneg_right hK hs.le)

variable (J : AnalyticJointEstimates fam E Em)
  {Hw : RateThreshold m} (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  {Hb : RateThreshold m}
  (hbexp : ∀ e ∈ Hb.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
  (hbW : ∀ i u, Hb.Ready (fam.test i).path u → Hw.Ready (fam.test i).path u)
  (hbwin : ∀ i u, Hb.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u)

include hB W hlift hbexp hbW hbwin in
/-- **Growth of an output raw on its column region**, at one requested pair. -/
theorem columnGrowthAt_exists (x : Bool × PacketLabel m) :
    ∃ (Hth : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ Hth.comparisons, ∃ t ∈ (fam.weaken h htay).threshold.comparisons, e.1 = t.1) ∧
      ColumnGrowthAt H rm h htay fam E Em window ready covers (∑ e, (J.member e).constant) x Hth K := by
  by_cases hx : ∃ (sign : Bool) (j : Fin m) (α : Space j.val), x = (sign, ⟨j.castSucc, α⟩)
  swap
  · exact ⟨Hb, 1, one_pos, hbexp, fun sign j α hx' => (hx ⟨sign, j, α, hx'⟩).elim⟩
  obtain ⟨sign, j, α, rfl⟩ := hx
  set Kc : ℝ := ∑ e, (J.member e).constant with hKc
  have hzP : ∀ q, columnRegion h htay fam Em Kc q Hb sign j α ⊆
      (Out q).domain sign ⟨j.castSucc, α⟩ := fun q z hz =>
    covers q sign ⟨j.castSucc, α⟩ z ⟨hz.2.1.1, hbwin q _ hz.2.1.2⟩ hz.2.2.1
  have hL : ∀ q (e : Fin s) (ν : Space j.val),
      (((Em q e).weaken h).raw sign ⟨j.castSucc, ν⟩).lift =
        ((Out q).raw sign ⟨j.castSucc, α⟩).lift := by
    intro q e ν
    rw [PacketEvaluation.raw_lift, PacketEvaluation.raw_lift]
    exact hlift q e sign j
  have hz0 : ∀ q (e : Fin s), columnRegion h htay fam Em Kc q Hb sign j α ⊆
      ((Em q e).weaken h).domain sign ⟨j.castSucc, 0⟩ := fun q e z hz =>
    (hzP q hz).2 e 0 (zero_mem_sourcePrefixes A sign j.castSucc α)
  have hzb : ∀ q (e : Fin s), ∀ ν ∈ wordLetters A sign j.castSucc α e,
      columnRegion h htay fam Em Kc q Hb sign j α ⊆
        ((Em q e).weaken h).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩ :=
    fun q e ν hν z hz => (hzP q hz).2 e _ (wordLetters_mem_sourcePrefixes hν)
  have hroom : ∀ q, ∀ z ∈ columnRegion h htay fam Em Kc q Hb sign j α,
      z ∈ ((fam.test q).geometry.room sign j).domain := fun q z hz =>
    (fam.test q).weaken_domain_subset h hz.1
  have hwinW : ∀ q, ∀ z ∈ columnRegion h htay fam Em Kc q Hb sign j α,
      (fam.test q).InWindow Hw z.re := fun q z hz =>
    inWindow_weaken (T := fam.test q) h (hbW q) hz.2.1
  have hread : ∀ q, ∀ z ∈ columnRegion h htay fam Em Kc q Hb sign j α,
      ZeroPrefixReadAt (fam.test q) (Em q) sign j.castSucc z := fun q z hz =>
    readAt_of_mainDemand (Em q)
      (PacketTest.mainDemandAt_mono ((fam.test q).ownerRegion_weaken_subset h) hz.2.2.1)
      (fun e => hz0 q e hz)
  have hadmit : ∀ q, ∀ z ∈ columnRegion h htay fam Em Kc q Hb sign j α,
      (fun e => (((Em q e).weaken h).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈
        Metric.closedBall W.center W.radius := fun q z hz =>
    Metric.closedBall_subset_closedBall (half_le_self W.radius_positive.le)
      (W.admit q sign j.castSucc z (hwinW q z hz) (hread q z hz))
  have hbase : ∀ q (e : Fin s), ∀ z ∈ columnRegion h htay fam Em Kc q Hb sign j α,
      ∀ w : List (ComplexDerivativeSlot (n + k)), 1 ≤ w.length →
        w.length ≤ R.derivatives.sup List.length →
        ‖(((Em q e).weaken h).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤ W.jetBound :=
    fun q e z hz w h1 h2 => W.base q sign j.castSucc z (hwinW q z hz) (hread q z hz) e w h1 h2
  have hgrow : ∀ q (e : Fin s), ∀ ν ∈ wordLetters A sign j.castSucc α e,
      ∀ z ∈ columnRegion h htay fam Em Kc q Hb sign j α,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R.derivatives.sup List.length →
        logPlusNorm ((((Em q e).weaken h).raw sign
            ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z) ≤
          Kc * ((((fam.weaken h htay).test q).geometry.determination sign j).scale j z).re +
            Kc * 0 := by
    intro q e ν hν z hz w hw
    rw [scale_weaken h hB htay, mul_zero, add_zero]
    exact hz.2.2.2 e ν hν w hw
  obtain ⟨Hs, Kout, hKout, hHs, hbound⟩ := raw_growth_family H rm (fam.weaken h htay) (Out)
    (fun e q => (Em q e).weaken h) sign j α
    (fun q => columnRegion h htay fam Em Kc q Hb sign j α) (fun q z hz => hz.1)
    (fun _ _ => 0) (fun _ _ => le_rfl)
    hzP hL hz0 hzb W.ball (zero_le_one.trans W.jetBound_one)
    (member_constant_sum_nonneg fam Em J.member) hadmit hbase hgrow
  refine ⟨⟨Hb.comparisons ++ Hs.comparisons⟩, Kout, hKout, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hbexp e he
    · exact hHs e he
  · intro sign' j' α' hx i word hw z hz
    obtain ⟨rfl, rfl, hα⟩ := pair_eq hx
    obtain rfl := eq_of_heq hα
    have hb := hbound i z
      ⟨hz.1, ⟨hz.2.1.1, fun e he => hz.2.1.2 e (List.mem_append_left _ he)⟩, hz.2.2.1, hz.2.2.2⟩
      (fun e he => hz.2.1.2 e (List.mem_append_right _ he)) word hw
    simp only [mul_zero, add_zero] at hb
    exact hb

include hB W hlift hbexp hbW hbwin in
/-- One threshold and one constant for the column growth of every requested pair. -/
theorem output_columns_exists :
    ∃ (Hth : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ Hth.comparisons, ∃ t ∈ (fam.weaken h htay).threshold.comparisons, e.1 = t.1) ∧
      ∀ x ∈ requestedPairs R,
        ColumnGrowthAt H rm h htay fam E Em window ready covers (∑ e, (J.member e).constant) x Hth K :=
  exists_common_bound (fam.weaken h htay) (requestedPairs R)
    (ColumnGrowthAt H rm h htay fam E Em window ready covers (∑ e, (J.member e).constant))
    (columnGrowthAt_mono H rm h htay fam E Em window ready covers _)
    (fun x _ => columnGrowthAt_exists H rm h hB htay fam E Em window ready covers J W hlift hbexp
      hbW hbwin x)

/-! ## The output is safe at a common column -/

variable {Hth : RateThreshold m} {K : ℝ}

include hB hsrc hwords in
/-- **The output is safe at a column safe for the frame and the members.** -/
theorem output_safeColumn
    (hP : ∀ x ∈ requestedPairs R,
      ColumnGrowthAt H rm h htay fam E Em window ready covers (∑ e, (J.member e).constant) x Hth K)
    (hHc : ∀ i u, Hth.Ready (fam.test i).path u → J.commonThreshold.Ready (fam.test i).path u)
    (hK : J.context.constant ≤ K) (hcollar : R.collarWindowConstant ≤ O.collarWindowConstant)
    (i : ι) (u : ℝ) (hctx : SafeColumn (E i) J.context.threshold J.context.constant u)
    (hmem : ∀ e, SafeColumn (Em i e) (J.member e).threshold (J.member e).constant u) :
    SafeColumn (Out i) Hth K u := by
  have hcut : ∀ z : ℂ, (fam.test i).workingAnchor - R.backstep ≤ z.re →
      (fam.test i).workingAnchor - O.backstep ≤ z.re := fun z hz =>
    (sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hz
  have hlogle : ∀ (j : Fin m) (x : ℝ),
      x ≤ R.collarWindowConstant * Real.log (2 + (fam.test i).path.enteringExceptional j) →
      x ≤ O.collarWindowConstant * Real.log (2 + (fam.test i).path.enteringExceptional j) :=
    fun j x hx => hx.trans (mul_le_mul_of_nonneg_right hcollar (Real.log_nonneg (by
      linarith [(fam.test i).path.enteringExceptional_nonnegative j])))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign j α word hw z hz hu hwin hd
    refine hP _ (mem_requestedPairs_of_mainDemand hd) sign j α rfl i word hw z
      ⟨BandRoom.belowSide_subset_domain _ hz, hwin, hd, ?_⟩
    intro e ν hν w hwl
    have hzO : z ∈ ((fam.test i).geometry.room sign j).belowSide := by
      rw [family_geometry_weaken h hB htay] at hz
      exact hz
    have hs := (fam.test i).geometry.scale_re_positive (le_refl j)
      (BandRoom.belowSide_subset_domain _ hzO)
    exact ((hmem e).growth sign j (exponentCoordinates j.val ν) w (hwords w hwl) z hzO hu
      ⟨hcut z hwin.1, J.ready_member e i _ (hHc i _ hwin.2)⟩
      (sourceRequest_mainDemandAt hsrc h (T := fam.test i) hd
        (wordLetters_mem_sourcePrefixes hν))).trans
      (mul_le_mul_of_nonneg_right (member_constant_le_sum fam Em J.member e) hs.le)
  · intro sign j hj α hexc word hw z hcol hdom hwin hd hlog
    refine hP _ (mem_requestedPairs_of_mainDemand hd) sign j α rfl i word hw z
      ⟨hdom, hwin, hd, ?_⟩
    intro e ν hν w hwl
    have hdomO : z ∈ ((fam.test i).geometry.room sign j).domain :=
      (fam.test i).weaken_domain_subset h hdom
    have hcolO : z ∈ ((fam.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar :=
      (fam.test i).weaken_collar_subset h hcol
    have hs := (fam.test i).geometry.scale_re_positive (le_refl j) hdomO
    exact ((hmem e).entering sign j hj (exponentCoordinates j.val ν) hexc w (hwords w hwl) z
      hcolO hdomO ⟨hcut z hwin.1, J.ready_member e i _ (hHc i _ hwin.2)⟩
      (sourceRequest_mainDemandAt hsrc h (T := fam.test i) hd (wordLetters_mem_sourcePrefixes hν))
      (hlogle j _ hlog)).trans
      (mul_le_mul_of_nonneg_right (member_constant_le_sum fam Em J.member e) hs.le)
  · intro sign j α l hl word hw z hz hu hwin hd
    rw [family_geometry_weaken h hB htay] at hz
    rw [scale_weaken h hB htay]
    have hs := (fam.test i).geometry.scale_re_positive (le_refl j)
      (BandRoom.belowSide_subset_domain _ hz)
    exact (hctx.background_growth sign j α l (requestedBackgroundLabel_refines h hl) word
      (h.2.2.1 hw) z hz hu ⟨hcut z hwin.1, J.ready_context i _ (hHc i _ hwin.2)⟩
      (backgroundDemandAt_weaken (T := fam.test i) h hd)).trans
      (mul_le_mul_of_nonneg_right hK hs.le)
  · intro sign j hj α l hl hexc word hw z hcol hdom hwin hd hlog
    have hdomO : z ∈ ((fam.test i).geometry.room sign j).domain :=
      (fam.test i).weaken_domain_subset h hdom
    have hcolO : z ∈ ((fam.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar :=
      (fam.test i).weaken_collar_subset h hcol
    rw [scale_weaken h hB htay]
    have hs := (fam.test i).geometry.scale_re_positive (le_refl j) hdomO
    exact (hctx.background_entering sign j hj α l (requestedBackgroundLabel_refines h hl) hexc word
      (h.2.2.1 hw) z hcolO hdomO ⟨hcut z hwin.1, J.ready_context i _ (hHc i _ hwin.2)⟩
      (backgroundDemandAt_weaken (T := fam.test i) h hd) (hlogle j _ hlog)).trans
      (mul_le_mul_of_nonneg_right hK hs.le)

include hB hsrc hwords in
/-- **The safe columns field of the output's bounds.** -/
theorem output_safe_columns
    (hP : ∀ x ∈ requestedPairs R,
      ColumnGrowthAt H rm h htay fam E Em window ready covers (∑ e, (J.member e).constant) x Hth K)
    (hHc : ∀ i u, Hth.Ready (fam.test i).path u → J.commonThreshold.Ready (fam.test i).path u)
    (hK : J.context.constant ≤ K) (hcollar : R.collarWindowConstant ≤ O.collarWindowConstant)
    (hsafe : O.safeIntervalLength ≤ R.safeIntervalLength) (i : ι) (a : ℝ)
    (ha : ((fam.weaken h htay).test i).geometry.commonStart < a)
    (hr : ∀ u ∈ Set.Icc a (a + R.safeIntervalLength), Hth.Ready ((fam.weaken h htay).test i).path u) :
    ∃ u ∈ Set.Icc a (a + R.safeIntervalLength), SafeColumn (Out i) Hth K u := by
  have ha' : (fam.test i).geometry.commonStart < a :=
    ((fam.test i).weaken_commonStart_of_backstep h hB).symm.trans_lt ha
  obtain ⟨u, hu, hctx, hmem⟩ := J.common_safe_columns i a ha'
    (fun u hu' => hHc i u (hr u ⟨hu'.1, by linarith [hu'.2]⟩))
  exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩,
    output_safeColumn H rm h hB htay hsrc fam E Em window ready covers J hwords hP hHc hK hcollar
      i u hctx hmem⟩

end Columns

#print axioms columnGrowthAt_exists
#print axioms output_columns_exists
#print axioms output_safeColumn
#print axioms output_safe_columns

end Hilbert16.CleanRoom.PositiveAnalytic
