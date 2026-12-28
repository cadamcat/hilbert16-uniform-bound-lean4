import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredProductSource
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RetainedProductTerm
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.ProductColumns
import Hilbert16.OwningSymbols.Pending.ProductGrowth
import Hilbert16.OwningSymbols.Pending.ProductLabelBounds
import Hilbert16.OwningSymbols.Pending.ProductOccurrences
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.Retest.JetProduct
/-! # The source fraction of a selected product tail

The product of two tails retains the supported sources of its actual
finite convolution. The multiplier accuracy may increase with the finite
request, while the fraction paid by an input source is at least the
original reply's reserve.
Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom Hilbert16.IndependentDerivatives
open Hilbert16.Retest (derivativePartitions)
open private rootPair_mem_prodFiber from Hilbert16.OwningSymbols.Pending.ProductGrowth
open Set Filter
open scoped Topology BigOperators

open private enteringExceptional_nonneg from Hilbert16.OwningSymbols.Pending.ProductLabelBounds
open private product_jet_log_le_all from Hilbert16.OwningSymbols.Pending.ProductLabelBounds
open private list_map_sum_eq_fin_sum from Hilbert16.OwningSymbols.Pending.ProductLabelBounds
open private card_fin_sum_fin from Hilbert16.OwningSymbols.Pending.ProductLabelBounds
open private product_liftedDefect from Hilbert16.OwningSymbols.Pending.ProductLabelBounds
open private sum_scale_re_nonneg from Hilbert16.OwningSymbols.Pending.ProductLabelBounds

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}
  (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
  (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)

set_option maxHeartbeats 5000000 in
/-- The selected product label bounds retain one reserve fraction of
each input source estimate. -/
theorem productLabelBounds_with_reserveFactors_and_count_exists (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (L₁ : ∀ a, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas (E a))
    (L₂ : ∀ a, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas (E a))
    (Lp : ∀ a, TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) (E a))
    (hL : ∀ a, ProductEvalSpec hN₁ hN₂ (L₁ a) (L₂ a) (Lp a))
    (hDomains : ∀ a, ProductEvalDomains hN₁ hN₂ (L₁ a) (L₂ a) (Lp a))
    (TB₁ : TailBoundsOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A E B L₁)
    (TB₂ : TailBoundsOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A E B L₂)
    (paid : ProductMultiplierControl (tailRequested p (π + π') R)
      TB₁.toTailLabelBoundsOn TB₂.toTailLabelBoundsOn) :
    ∃ LB : TailLabelBoundsOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) A E B Lp,
      (TB₁.sourceCount = 0 → TB₂.sourceCount = 0 → LB.sourceCount = 0) ∧
      (∀ theta : ℝ,
        Hilbert16.IndependentDerivatives.TailSourceFactorOutput B TB₁.toTailLabelBoundsOn theta →
        Hilbert16.IndependentDerivatives.TailSourceFactorOutput B TB₂.toTailLabelBoundsOn theta →
        Hilbert16.IndependentDerivatives.TailSourceFactorOutput B LB (theta * B.joinReserve)) := by
  classical
  let S_req := tailRequested p (π + π') R
  let S₁ := tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)
  let S₂ := tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)
  obtain ⟨r₁, hr₁, hr₁', join₁⟩ := exists_selected_join_reserve TB₁.toTailLabelBoundsOn
  obtain ⟨r₂, hr₂, hr₂', join₂⟩ := exists_selected_join_reserve TB₂.toTailLabelBoundsOn
  let maxJR := max r₁ r₂
  have hmaxJR0 : 0 < maxJR := B.joinReserve_positive.trans_le (hr₁.trans (le_max_left _ _))
  have hmaxJR1 : maxJR < 1 := max_lt hr₁' hr₂'
  let lambda := (maxJR + 1) / 2
  have hlambda : 0 < lambda := by dsimp [lambda]; linarith
  have hlambda1 : lambda < 1 := by dsimp [lambda]; linarith
  have hhalf : (1 / 2 : ℝ) ≤ lambda := by dsimp [lambda]; linarith
  have hmaxJR_lt_lambda : maxJR < lambda := by dsimp [lambda]; linarith
  have reserveKeep : B.joinReserve ≤ lambda := (hr₁.trans (le_max_left _ _)).trans hmaxJR_lt_lambda.le
  let jr := maxJR / lambda
  have hjr1 : jr < 1 := (div_lt_one hlambda).mpr hmaxJR_lt_lambda
  have hjr_lambda : jr * lambda = maxJR := div_mul_cancel₀ maxJR hlambda.ne'
  have hjr : B.joinReserve ≤ jr := by
    refine hr₁.trans ((le_max_left r₁ r₂).trans ((le_div_iff₀ hlambda).mpr ?_))
    exact mul_le_of_le_one_right hmaxJR0.le hlambda1.le
  let targetPrec := min TB₁.sourcePrecision TB₂.sourcePrecision
  have htargetPrec : 0 < targetPrec := lt_min TB₁.sourcePrecision_positive TB₂.sourcePrecision_positive
  let prec := lambda * targetPrec
  have hprec0 : 0 < prec := mul_pos hlambda htargetPrec
  obtain ⟨K₁, G₁, _, he₁, pay₁⟩ := paid.1 lambda hlambda hlambda1
  obtain ⟨K₂, G₂, _, he₂, pay₂⟩ := paid.2 lambda hlambda hlambda1
  let extra := prodGrowthExtra T₁.atlas T₂.atlas S_req
  have hextra0 : 0 ≤ extra := by
    unfold extra prodGrowthExtra
    exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one
  have gx : TailLabelGrowth (factorRequest T₁.atlas T₂.atlas true S_req)
      S₁ T₁.atlas A L₁ TB₁.constant := by
    refine ⟨TB₁.threshold, TB₁.threshold_expressions, ?_, ?_⟩
    · intro i sign j α w hw z hz
      exact TB₁.growth i sign j α w hw z
        ⟨hz.1, product_factor_request_at hN₁ hN₂ true hz.2⟩
    · intro i sign j α w hw z hz hd
      exact TB₁.side_growth i sign j α w hw z hz
        (product_factor_request_at hN₁ hN₂ true hd)
  have gy : TailLabelGrowth (factorRequest T₁.atlas T₂.atlas false S_req)
      S₂ T₂.atlas A L₂ TB₂.constant := by
    refine ⟨TB₂.threshold, TB₂.threshold_expressions, ?_, ?_⟩
    · intro i sign j α w hw z hz
      exact TB₂.growth i sign j α w hw z
        ⟨hz.1, product_factor_request_at hN₁ hN₂ false hz.2⟩
    · intro i sign j α w hw z hz hd
      exact TB₂.side_growth i sign j α w hw z hz
        (product_factor_request_at hN₁ hN₂ false hd)
  obtain ⟨G, hG, gband, gside⟩ :=
    productGrowth T₁ T₂ hN₁ hN₂ R S_req A E L₁ L₂ Lp hL _ _ gx gy
  let H : RateThreshold m := ⟨(TB₁.threshold.comparisons ++ TB₂.threshold.comparisons) ++
    ((G.comparisons ++ (productColumnThreshold A).comparisons) ++ (G₁.comparisons ++ G₂.comparisons))⟩
  have hthresh_exp : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact (List.mem_append.mp h).elim (TB₁.threshold_expressions e) (TB₂.threshold_expressions e)
    · rcases List.mem_append.mp h with h | h
      · exact (List.mem_append.mp h).elim (hG e) (productColumnThreshold_expressions A e)
      · exact (List.mem_append.mp h).elim (he₁ e) (he₂ e)
  have hthresh_base : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons :=
    fun e he => List.mem_append_left _ (List.mem_append_left _ (TB₁.threshold_base e he))
  have hready1 {P : FreePath F} {u} (h : H.Ready P u) : TB₁.threshold.Ready P u :=
    fun e he => h e (List.mem_append_left _ (List.mem_append_left _ he))
  have hready2 {P : FreePath F} {u} (h : H.Ready P u) : TB₂.threshold.Ready P u :=
    fun e he => h e (List.mem_append_left _ (List.mem_append_right _ he))
  have hreadyG {P : FreePath F} {u} (h : H.Ready P u) : G.Ready P u :=
    fun e he => h e (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ he)))
  have hreadyC {P : FreePath F} {u} (h : H.Ready P u) : (productColumnThreshold A).Ready P u :=
    fun e he => h e (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ he)))
  have ready₁ {P : FreePath F} {u} (h : H.Ready P u) : G₁.Ready P u :=
    fun e he => h e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))
  have ready₂ {P : FreePath F} {u} (h : H.Ready P u) : G₂.Ready P u :=
    fun e he => h e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
  let P := max (TB₁.constant * Real.exp K₁) (TB₂.constant * Real.exp K₂)
  let cnst := max (|TB₁.constant| + |TB₂.constant| + extra) P
  have hcnst0 : 0 < cnst := lt_of_lt_of_le
    (mul_pos TB₁.constant_positive (Real.exp_pos K₁)) ((le_max_left _ _).trans (le_max_right _ _))
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset (Lp i).room
  have hdom : ∀ i sign α (z : ℂ), ((A.test i).onTail S_req (Lp i).room).InWindow H z.re →
      (A.test i).MainDemandAt S_req sign α z → z ∈ (Lp i).domain sign α := by
    intro i sign α z time used
    by_cases eq : α = ⟨p.castSucc, π + π'⟩
    · subst α
      rw [(hDomains i).1 sign]
      have hq := rootPair_mem_prodFiber hN₁ hN₂ sign
      exact ⟨TB₁.coverage i sign _ z ⟨time.1, hready1 time.2⟩
        (product_factor_demand hN₁ hN₂ true hq used),
        TB₂.coverage i sign _ z ⟨time.1, hready2 time.2⟩
        (product_factor_demand hN₁ hN₂ false hq used)⟩
    · obtain ⟨d, μ⟩ := α
      rw [(hDomains i).2 sign d μ eq]
      refine Set.mem_iInter.mpr fun q => ?_
      exact ⟨TB₁.coverage i sign _ z ⟨time.1, hready1 time.2⟩
          (product_factor_demand hN₁ hN₂ true q.property used),
        TB₂.coverage i sign _ z ⟨time.1, hready2 time.2⟩
          (product_factor_demand hN₁ hN₂ false q.property used)⟩
  have hlosses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i sign (j : Fin m) z U, z ∈ ((A.test i).geometry.room sign j).domain →
      NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData eta c i sign j z U →
      (∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((A.test i).geometry.room sign' j').domain →
        |(((A.test i).geometry.determination sign' j').scale l z).re| +
          logPlusNorm (((A.test i).geometry.determination sign' j').scale l z) ≤ eta * U + c) →
      ∀ sign' α, (A.test i).MainLossDemandAt S_req sign' α z →
      ∀ word ∈ S_req.derivatives, z ∈ (Lp i).lossDomain sign' α →
        logPlusNorm (((Lp i).raw sign' α).jet word z) ≤
          (TB₁.lossFactor + TB₂.lossFactor) * (eta * U + c) +
            (TB₁.lossOffset + TB₂.lossOffset + extra) := by
    intro eta c hEta hc i sign j z U hzdom hloss hScales sign' α ha word hw hzLpl
    have hzLp : z ∈ (Lp i).domain sign' α := by
      unfold TailEvalOn.lossDomain at hzLpl
      split_ifs at hzLpl
      · exact hzLpl.2
      · exact hzLpl
    have below (h : α.1.val < m) :
        z ∈ ((A.test i).geometry.room sign' ⟨α.1.val, h⟩).belowSide := by
      unfold TailEvalOn.lossDomain at hzLpl
      rw [dite_eq_left h] at hzLpl
      exact hzLpl.1
    have hs := hScales sign j j le_rfl hzdom
    have hV : 0 ≤ eta * U + c := by
      have := abs_nonneg (((A.test i).geometry.determination sign j).scale j z).re
      have := logPlusNorm_nonneg (((A.test i).geometry.determination sign j).scale j z)
      linarith [hs]
    let B1 := TB₁.lossFactor * (eta * U + c) + TB₁.lossOffset
    let B2 := TB₂.lossFactor * (eta * U + c) + TB₂.lossOffset
    have hB10 : 0 ≤ B1 := add_nonneg (mul_nonneg TB₁.lossFactor_nonnegative hV) TB₁.lossOffset_nonnegative
    have hB20 : 0 ≤ B2 := add_nonneg (mul_nonneg TB₂.lossFactor_nonnegative hV) TB₂.lossOffset_nonnegative
    have hprod := product_jet_log_le_all hN₁ hN₂ (L₁ i) (L₂ i) (Lp i) (hL i) S_req sign' α.1 α.2
      (mem_tailGrowthLabels ha.requestedMainLabel) word hw hzLp
      hB10 hB20 ?_ ?_
    · calc logPlusNorm (((Lp i).raw sign' α).jet word z)
        _ ≤ extra + B1 + B2 := hprod
        _ = (TB₁.lossFactor + TB₂.lossFactor) * (eta * U + c) +
            (TB₁.lossOffset + TB₂.lossOffset + extra) := by dsimp [B1, B2]; ring
    · intro hroot s hs
      have ha' : (A.test i).MainLossDemandAt S_req sign' ⟨p.castSucc, π + π'⟩ z := by
        rw [← hroot]
        exact ha
      have hzL := (hL i).1 sign' z (by rw [← hroot]; exact hzLp)
      have hpz : z ∈ ((A.test i).geometry.room sign' p).belowSide := by
        have hzl : z ∈ (Lp i).lossDomain sign' ⟨p.castSucc, π + π'⟩ := by
          rw [← hroot]
          exact hzLpl
        unfold TailEvalOn.lossDomain at hzl
        rw [dite_eq_left (show p.castSucc.val < m from p.isLt)] at hzl
        exact hzl.1
      have hq := rootPair_mem_prodFiber hN₁ hN₂ sign'
      have hs₁ := R.derivatives_sublist word hw s.1 (derivativePartitions_sublist word hs).1
      have hs₂ := R.derivatives_sublist word hw s.2 (derivativePartitions_sublist word hs).2
      exact ⟨TB₁.losses eta c hEta hc i sign j z U
        hzdom hloss hScales sign' _
        (product_factor_loss_demand hN₁ hN₂ true hq ha') s.1 hs₁
        (TailEvalOn.mem_lossDomain (fun _ => hpz) hzL.1),
        TB₂.losses eta c hEta hc i sign j z U
        hzdom hloss hScales sign' _
        (product_factor_loss_demand hN₁ hN₂ false hq ha') s.2 hs₂
        (TailEvalOn.mem_lossDomain (fun _ => hpz) hzL.2)⟩
    · intro hfiber q s hs
      have hs₁ := R.derivatives_sublist word hw s.1 (derivativePartitions_sublist word hs).1
      have hs₂ := R.derivatives_sublist word hw s.2 (derivativePartitions_sublist word hs).2
      have hzL := (hL i).2.1 sign' α.1 α.2 hfiber z hzLp q.val q.2
      exact ⟨TB₁.losses eta c hEta hc i sign j z U
        hzdom hloss hScales sign' _
        (product_factor_loss_demand hN₁ hN₂ true q.property ha) s.1 hs₁
        (TailEvalOn.mem_lossDomain below hzL.1),
        TB₂.losses eta c hEta hc i sign j z U
        hzdom hloss hScales sign' _
        (product_factor_loss_demand hN₁ hN₂ false q.property ha) s.2 hs₂
        (TailEvalOn.mem_lossDomain below hzL.2)⟩
  have hjoin_losses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i (j : Fin m) z,
      JoinFactorsBoundedAt A E i j z (eta * (A.test i).path.joinCost j z.re + c) →
      ∀ sign (l : Fin m) (α : Space l.val), j < l → (A.test i).MainDemandAt S_req sign ⟨l.castSucc, α⟩ z →
      ∀ word ∈ S_req.derivatives, z ∈ ((A.test i).geometry.room sign l).domain →
      z ∈ (Lp i).domain sign ⟨l.castSucc, α⟩ →
        logPlusNorm (((Lp i).raw sign ⟨l.castSucc, α⟩).jet word z) ≤
          (TB₁.lossFactor + TB₂.lossFactor) * (eta * (A.test i).path.joinCost j z.re + c) +
            (TB₁.lossOffset + TB₂.lossOffset + extra) := by
    intro eta c hEta hc i j z hjloss sign l α hjl ha word hw hzdom hzLp
    have hs := hjloss.2.2.2 sign l l hjl le_rfl hzdom
    have hV : 0 ≤ eta * (A.test i).path.joinCost j z.re + c := by
      have := abs_nonneg (((A.test i).geometry.determination sign l).scale l z).re
      have := logPlusNorm_nonneg (((A.test i).geometry.determination sign l).scale l z)
      linarith [hs]
    let B1 := TB₁.lossFactor * (eta * (A.test i).path.joinCost j z.re + c) + TB₁.lossOffset
    let B2 := TB₂.lossFactor * (eta * (A.test i).path.joinCost j z.re + c) + TB₂.lossOffset
    have hB10 : 0 ≤ B1 := add_nonneg (mul_nonneg TB₁.lossFactor_nonnegative hV) TB₁.lossOffset_nonnegative
    have hB20 : 0 ≤ B2 := add_nonneg (mul_nonneg TB₂.lossFactor_nonnegative hV) TB₂.lossOffset_nonnegative
    have hprod := product_jet_log_le_all hN₁ hN₂ (L₁ i) (L₂ i) (Lp i) (hL i) S_req sign l.castSucc α
      (mem_tailGrowthLabels ha.requestedMainLabel) word hw hzLp
      hB10 hB20 ?_ ?_
    · calc logPlusNorm (((Lp i).raw sign ⟨l.castSucc, α⟩).jet word z)
        _ ≤ extra + B1 + B2 := hprod
        _ = (TB₁.lossFactor + TB₂.lossFactor) * (eta * (A.test i).path.joinCost j z.re + c) +
            (TB₁.lossOffset + TB₂.lossOffset + extra) := by dsimp [B1, B2]; ring
    · intro hroot s hs
      have hs1 : s.1 ∈ (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)).derivatives :=
        R.derivatives_sublist word hw s.1 (derivativePartitions_sublist word hs).1
      have hs2 : s.2 ∈ (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)).derivatives :=
        R.derivatives_sublist word hw s.2 (derivativePartitions_sublist word hs).2
      have hl : l = p := Fin.castSucc_injective _ (congrArg Sigma.fst hroot)
      have hzL := (hL i).1 sign z (by rw [← hroot]; exact hzLp)
      have ha' : (A.test i).MainDemandAt S_req sign ⟨p.castSucc, π + π'⟩ z := by
        rw [← hroot]
        exact ha
      have hq := rootPair_mem_prodFiber hN₁ hN₂ sign
      have hpz : z ∈ ((A.test i).geometry.room sign p).domain := hl ▸ hzdom
      have hjp : j < p := hl ▸ hjl
      exact ⟨TB₁.join_losses eta c hEta hc i j z hjloss sign p π hjp
        (product_factor_demand hN₁ hN₂ true hq ha') s.1 hs1 hpz hzL.1,
        TB₂.join_losses eta c hEta hc i j z hjloss sign p π' hjp
        (product_factor_demand hN₁ hN₂ false hq ha') s.2 hs2 hpz hzL.2⟩
    · intro hfiber q s hs
      have hs₁ := R.derivatives_sublist word hw s.1 (derivativePartitions_sublist word hs).1
      have hs₂ := R.derivatives_sublist word hw s.2 (derivativePartitions_sublist word hs).2
      have hzL := (hL i).2.1 sign l.castSucc α hfiber z hzLp q.val q.2
      exact ⟨TB₁.join_losses eta c hEta hc i j z hjloss sign l q.val.1 hjl
        (product_factor_demand hN₁ hN₂ true q.property ha) s.1 hs₁ hzdom hzL.1,
        TB₂.join_losses eta c hEta hc i j z hjloss sign l q.val.2 hjl
        (product_factor_demand hN₁ hN₂ false q.property ha) s.2 hs₂ hzdom hzL.2⟩
  let track (θ : ℝ) :=
    TailSourceFactorOutput B TB₁.toTailLabelBoundsOn θ ∧
      TailSourceFactorOutput B TB₂.toTailLabelBoundsOn θ
  let maxParts : ℕ := S_req.derivatives.sup (fun w => (derivativePartitions w).length)
  let maxFiber : ℕ := (tailGrowthLabels S_req).sup
    (fun lab => (prodFiber T₁.atlas T₂.atlas lab.1 lab.2.1 lab.2.2).card)
  let sourceCount := maxFiber * (maxParts * (TB₁.sourceCount + TB₂.sourceCount))
  have contributions : ∀ i sign (j : Fin m) (α : Space j.val),
      S_req.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ word ∈ S_req.derivatives, ∀ direction,
      ∃ count : ℕ, ∃ item : Fin count → {t : ProductContribution B i sign j H prec P jr track // productRetainsReserve t},
        count ≤ sourceCount ∧ (j.val = 0 → count = 0) ∧
        ∀ z ∈ ((A.test i).onTail S_req (Lp i).room).mainRegion S_req H sign j α,
          liftedDefect ((Lp i).raw sign ⟨j.castSucc, α⟩) word direction z =
            ∑ q, (item q).val.source.value z := by
    intro i sign j α ha word hw direction
    let D := ((A.test i).onTail S_req (Lp i).room).mainRegion S_req H sign j α
    let ι_fib := RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily sign j.castSucc α
    let ha1 (fib : ι_fib) : S₁.RequestedMainLabel sign ⟨j.castSucc, fib.val.1⟩ :=
      product_factor_requested hN₁ hN₂ true fib.property ha
    let ha2 (fib : ι_fib) : S₂.RequestedMainLabel sign ⟨j.castSucc, fib.val.2⟩ :=
      product_factor_requested hN₁ hN₂ false fib.property ha
    let parts := derivativePartitions word
    let hs1 (slot : Fin parts.length) : parts[slot.val].1 ∈ S₁.derivatives :=
      R.derivatives_sublist word hw _ (derivativePartitions_sublist word (List.get_mem parts slot)).1
    let hs2 (slot : Fin parts.length) : parts[slot.val].2 ∈ S₂.derivatives :=
      R.derivatives_sublist word hw _ (derivativePartitions_sublist word (List.get_mem parts slot)).2
    have d1 (fib : ι_fib) :
        D ⊆ ((A.test i).onTail S₁ (L₁ i).room).mainRegion S₁ TB₁.threshold sign j fib.val.1 :=
      fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hready1 hz.1.2.2⟩,
        product_factor_demand hN₁ hN₂ true fib.property hz.2⟩
    have d2 (fib : ι_fib) :
        D ⊆ ((A.test i).onTail S₂ (L₂ i).room).mainRegion S₂ TB₂.threshold sign j fib.val.2 :=
      fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hready2 hz.1.2.2⟩,
        product_factor_demand hN₁ hN₂ false fib.property hz.2⟩
    have used (fib : ι_fib) (slot : Fin parts.length) (z) (hz : z ∈ D) :
        ProductJetAt A T₁.atlas T₂.atlas S_req i sign j fib.val.1 fib.val.2
          parts[slot.val].1 parts[slot.val].2 z :=
      ⟨α, word, PacketTest.mainDemandAt_mono (orig i) hz.2, hw, fib.property, List.get_mem parts slot⟩
    let src1 (fib : ι_fib) (slot : Fin parts.length) :=
      TB₁.sources i sign j fib.val.1 (ha1 fib) parts[slot.val].1 (hs1 slot) direction
    let src2 (fib : ι_fib) (slot : Fin parts.length) :=
      TB₂.sources i sign j fib.val.2 (ha2 fib) parts[slot.val].2 (hs2 slot) direction
    let f1 (fib : ι_fib) (slot : Fin parts.length) :=
      ((L₁ i).raw sign ⟨j.castSucc, fib.val.1⟩).jet parts[slot.val].1
    let f2 (fib : ι_fib) (slot : Fin parts.length) :=
      ((L₂ i).raw sign ⟨j.castSucc, fib.val.2⟩).jet parts[slot.val].2
    have left (fib : ι_fib) (slot : Fin parts.length) (q : Fin (src1 fib slot).count) :
        ∃ item : {t : ProductContribution B i sign j H prec P jr track // productRetainsReserve t},
          ∀ z ∈ D, item.val.source.value z = f2 fib slot z * ((src1 fib slot).source q).value z := by
      obtain ⟨term, _, retained, values⟩ := exists_measured_product_contribution TB₁.toTailLabelBoundsOn
        (ha := ha1 fib) (hw := hs1 slot) (dir := direction) q D (d1 fib) (f2 fib slot)
        hhalf hlambda1.le reserveKeep (mul_le_mul_of_nonneg_left (min_le_left _ _) hlambda.le)
        (le_max_left _ _)
        (pay₁ i sign j fib.val.1 (ha1 fib) _ (hs1 slot) direction q fib.val.2 _
          (hs2 slot) D (d1 fib) (d2 fib) (fun _ hz => ready₁ hz.1.2.2) (used fib slot))
        (fun _ => hready1) (track := track) (fun _ h => h.1)
        ((le_max_left r₁ r₂).trans_eq hjr_lambda.symm) join₁ (rate := 0)
        (mul_nonneg (B.joinReserve_positive.le.trans hr₁)
          (mul_pos ((src1 fib slot).source q).precision_positive ((src1 fib slot).source q).costLower_positive).le)
      exact ⟨⟨term, retained⟩, values⟩
    have right (fib : ι_fib) (slot : Fin parts.length) (q : Fin (src2 fib slot).count) :
        ∃ item : {t : ProductContribution B i sign j H prec P jr track // productRetainsReserve t},
          ∀ z ∈ D, item.val.source.value z = f1 fib slot z * ((src2 fib slot).source q).value z := by
      obtain ⟨term, _, retained, values⟩ := exists_measured_product_contribution TB₂.toTailLabelBoundsOn
        (ha := ha2 fib) (hw := hs2 slot) (dir := direction) q D (d2 fib) (f1 fib slot)
        hhalf hlambda1.le reserveKeep (mul_le_mul_of_nonneg_left (min_le_right _ _) hlambda.le)
        (le_max_right _ _)
        (pay₂ i sign j fib.val.2 (ha2 fib) _ (hs2 slot) direction q fib.val.1 _
          (hs1 slot) D (d2 fib) (d1 fib) (fun _ hz => ready₂ hz.1.2.2) (used fib slot))
        (fun _ => hready2) (track := track) (fun _ h => h.2)
        ((le_max_right r₁ r₂).trans_eq hjr_lambda.symm) join₂ (rate := 0)
        (mul_nonneg (B.joinReserve_positive.le.trans hr₂)
          (mul_pos ((src2 fib slot).source q).precision_positive ((src2 fib slot).source q).costLower_positive).le)
      exact ⟨⟨term, retained⟩, values⟩
    choose leftItem leftEq using left
    choose rightItem rightEq using right
    let FiberIdx := Σ fib : ι_fib, Σ slot : Fin parts.length,
      (Fin (src1 fib slot).count ⊕ Fin (src2 fib slot).count)
    let fiberItem (idx : FiberIdx) : {t : ProductContribution B i sign j H prec P jr track // productRetainsReserve t} :=
      Sum.elim (leftItem idx.1 idx.2.1) (rightItem idx.1 idx.2.1) idx.2.2
    let e : Fin (Fintype.card FiberIdx) ≃ FiberIdx := (Fintype.equivFin FiberIdx).symm
    have hrc : j.val = 0 → Fintype.card FiberIdx = 0 := by
      intro hj0
      rw [Fintype.card_sigma]
      refine Finset.sum_eq_zero fun fib _ => ?_
      rw [Fintype.card_sigma]
      refine Finset.sum_eq_zero fun slot _ => ?_
      rw [card_fin_sum_fin]
      have h1 := (src1 fib slot).root_count hj0
      have h2 := (src2 fib slot).root_count hj0
      omega
    have hbound : (Fintype.card FiberIdx) ≤ (prodFiber T₁.atlas T₂.atlas sign j.castSucc α).card *
        ((derivativePartitions word).length * (TB₁.sourceCount + TB₂.sourceCount)) := by
      rw [Fintype.card_sigma]
      have hinner (fib : ι_fib) : Fintype.card (Σ slot : Fin (derivativePartitions word).length, (Fin (src1 fib slot).count ⊕ Fin (src2 fib slot).count)) ≤
          (derivativePartitions word).length * (TB₁.sourceCount + TB₂.sourceCount) := by
        rw [Fintype.card_sigma]
        calc (∑ slot : Fin (derivativePartitions word).length, Fintype.card (Fin (src1 fib slot).count ⊕ Fin (src2 fib slot).count))
            = ∑ slot : Fin (derivativePartitions word).length, ((src1 fib slot).count + (src2 fib slot).count) := by simp
          _ ≤ ∑ slot : Fin (derivativePartitions word).length, (TB₁.sourceCount + TB₂.sourceCount) :=
            Finset.sum_le_sum fun slot _ => add_le_add (TB₁.source_count ..) (TB₂.source_count ..)
          _ = (derivativePartitions word).length * (TB₁.sourceCount + TB₂.sourceCount) := by simp
      calc (∑ fib : ι_fib, Fintype.card (Σ slot : Fin (derivativePartitions word).length, (Fin (src1 fib slot).count ⊕ Fin (src2 fib slot).count)))
          ≤ ∑ fib : ι_fib, (derivativePartitions word).length * (TB₁.sourceCount + TB₂.sourceCount) :=
            Finset.sum_le_sum fun fib _ => hinner fib
        _ = (Fintype.card ι_fib) * ((derivativePartitions word).length * (TB₁.sourceCount + TB₂.sourceCount)) := by simp
        _ = (prodFiber T₁.atlas T₂.atlas sign j.castSucc α).card * ((derivativePartitions word).length * (TB₁.sourceCount + TB₂.sourceCount)) := by
          rw [Fintype.card_coe]
    have hlen : parts.length ≤ maxParts :=
      Finset.le_sup (f := fun w => (derivativePartitions w).length) hw
    have hfib : (prodFiber T₁.atlas T₂.atlas sign j.castSucc α).card ≤ maxFiber :=
      Finset.le_sup (f := fun lab => (prodFiber T₁.atlas T₂.atlas lab.1 lab.2.1 lab.2.2).card)
        (mem_tailGrowthLabels ha)
    refine ⟨_, fun k => fiberItem (e k), hbound.trans
      (Nat.mul_le_mul hfib (Nat.mul_le_mul_right _ hlen)), hrc, ?_⟩
    intro z hz
    rw [product_liftedDefect hN₁ hN₂ (L₁ i) (L₂ i) (Lp i) (hL i) sign j α word direction
      (orig i sign j .band hz.1.1).1
      (hdom i sign _ z hz.1.2 (PacketTest.mainDemandAt_mono (orig i) hz.2))]
    refine Eq.trans ?_ (Fintype.sum_equiv e _ (fun x => (fiberItem x).val.source.value z)
      (fun _ => rfl)).symm
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun fib _ => ?_
    rw [list_map_sum_eq_fin_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun slot _ => ?_
    rw [Fintype.sum_sum_type]
    refine congrArg₂ HAdd.hAdd ?_ ?_
    · change _ = ∑ q, (leftItem fib slot q).val.source.value z
      refine (congrArg (fun a : ℂ => a * f2 fib slot z)
        ((src1 fib slot).exact_sum z (d1 fib hz))).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ =>
        (mul_comm _ _).trans (leftEq fib slot q z hz).symm
    · change _ = ∑ q, (rightItem fib slot q).val.source.value z
      refine (congrArg (fun a : ℂ => f1 fib slot z * a)
        ((src2 fib slot).exact_sum z (d2 fib hz))).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => (rightEq fib slot q z hz).symm
  choose count item spec using contributions
  let sources (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (ha : S_req.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (word : List (ComplexDerivativeSlot (n+k))) (hw : word ∈ S_req.derivatives)
      (direction : DefectDirection (n+k)) : TailSourcesOn (Lp i) sign j α word direction H :=
    { count := count i sign j α ha word hw direction
      cutoff := fun q => (item i sign j α ha word hw direction q).val.cutoff
      source := fun q => (item i sign j α ha word hw direction q).val.source
      domain := fun z hz => hdom i sign _ z hz.1.2 (PacketTest.mainDemandAt_mono (orig i) hz.2)
      exact_sum := (spec i sign j α ha word hw direction).2.2
      root_count := (spec i sign j α ha word hw direction).2.1 }
  let LB : TailLabelBoundsOn S_req (productAtlas hN₁ hN₂) A E B Lp :=
    { constant := cnst
      constant_positive := hcnst0
      threshold := H
      threshold_expressions := hthresh_exp
      threshold_base := hthresh_base
      cap_control := TB₁.cap_control
      coverage := hdom
      growth := by
        intro i sign j α word hw z hz
        exact (gband i sign j α word hw z
          ⟨⟨hz.1.1, hz.1.2.1, hreadyG hz.1.2.2⟩, hz.2⟩).trans
            (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (sum_scale_re_nonneg (A.test i).geometry le_rfl (orig i sign j .band hz.1.1).1))
              (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (enteringExceptional_nonneg (A.test i).path j)))
      side_growth := by
        intro i sign j α word hw z hz used
        exact (gside i sign j α word hw z ⟨hz.1, hz.2.1, hreadyG hz.2.2⟩ used).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (sum_scale_re_nonneg (A.test i).geometry le_rfl (orig i sign j .fringe hz.1).1))
      safe_columns := fun i u col =>
        (productColumnBound hN₁ hN₂ (L₁ i) (L₂ i) (Lp i) (hL i) (H := H)
          (TB₁.safe_columns i u col) (TB₂.safe_columns i u col)
          (fun _ time => hready1 time) (fun _ time => hready2 time)
          (fun sign j z hz hr => productColumnThreshold_scale A i sign j z hz (hreadyC hr))
          (hdom i)).mono (fun _ time => time) (le_max_left _ _)
      sourceCount := sourceCount
      sourcePrecision := prec
      sourcePrecision_positive := hprec0
      sources := sources
      source_count := fun i sign j α ha w hw dir => (spec i sign j α ha w hw dir).1
      source_precision := fun i sign j α ha w hw dir q => (item i sign j α ha w hw dir q).val.precision
      source_prefactor := fun i sign j α ha w hw dir q =>
        (item i sign j α ha w hw dir q).val.prefactor.trans (le_max_right _ _)
      source_cost := fun i sign j α ha w hw dir q => (item i sign j α ha w hw dir q).val.costLower
      lossFactor := TB₁.lossFactor + TB₂.lossFactor
      lossFactor_nonnegative := add_nonneg TB₁.lossFactor_nonnegative TB₂.lossFactor_nonnegative
      lossOffset := TB₁.lossOffset + TB₂.lossOffset + extra
      lossOffset_nonnegative := add_nonneg
        (add_nonneg TB₁.lossOffset_nonnegative TB₂.lossOffset_nonnegative) hextra0
      losses := hlosses
      join_losses := hjoin_losses }
  refine ⟨LB, ?_, ?_⟩
  · intro empty₁ empty₂
    simp only [LB, sourceCount, empty₁, empty₂, add_zero, mul_zero]
  intro theta h₁ h₂
  refine ⟨mul_nonneg h₁.factor_nonnegative B.joinReserve_positive.le, ?_, ⟨jr, hjr, hjr1, ?_⟩, ?_⟩
  · change (theta * B.joinReserve) * B.sourcePrecision ≤ lambda * targetPrec
    calc
      _ = B.joinReserve * (theta * B.sourcePrecision) := by ring
      _ ≤ B.joinReserve * targetPrec :=
        mul_le_mul_of_nonneg_left (le_min h₁.common_precision h₂.common_precision) B.joinReserve_positive.le
      _ ≤ lambda * targetPrec := mul_le_mul_of_nonneg_right reserveKeep htargetPrec.le
  · intro i sign j α ha w hw dir q node hm
    obtain ⟨a, hidx, hi, hs, hb, act, margin⟩ :=
      (item i sign j α ha w hw dir q).val.join theta ⟨h₁, h₂⟩ node hm
    exact ⟨a, hidx, hi, hs, hb, fun z hz => act z hz.2, margin⟩
  · intro i sign j α ha w hw dir q
    obtain ⟨a, hi, hs, hb, hm, hc, hp, hl, act⟩ :=
      (item i sign j α ha w hw dir q).property theta ⟨h₁, h₂⟩
    exact ⟨a, hi, hs, hb, hm, hc, hp, hl, fun z hz => act z hz.2⟩

/-- The selected product keeps its reserve certificate on the literal labels. -/
theorem productLabelBounds_with_reserveFactors_exists (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (L₁ : ∀ a, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas (E a))
    (L₂ : ∀ a, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas (E a))
    (Lp : ∀ a, TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) (E a))
    (hL : ∀ a, ProductEvalSpec hN₁ hN₂ (L₁ a) (L₂ a) (Lp a))
    (hDomains : ∀ a, ProductEvalDomains hN₁ hN₂ (L₁ a) (L₂ a) (Lp a))
    (TB₁ : TailBoundsOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A E B L₁)
    (TB₂ : TailBoundsOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A E B L₂)
    (paid : ProductMultiplierControl (tailRequested p (π + π') R)
      TB₁.toTailLabelBoundsOn TB₂.toTailLabelBoundsOn) :
    ∃ LB : TailLabelBoundsOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) A E B Lp,
      ∀ theta : ℝ,
        Hilbert16.IndependentDerivatives.TailSourceFactorOutput B TB₁.toTailLabelBoundsOn theta →
        Hilbert16.IndependentDerivatives.TailSourceFactorOutput B TB₂.toTailLabelBoundsOn theta →
        Hilbert16.IndependentDerivatives.TailSourceFactorOutput B LB (theta * B.joinReserve) := by
  obtain ⟨LB, _, factors⟩ := productLabelBounds_with_reserveFactors_and_count_exists
    T₁ T₂ hN₁ hN₂ hπ hπ' R A E B L₁ L₂ Lp hL hDomains TB₁ TB₂ paid
  exact ⟨LB, factors⟩

#print axioms productLabelBounds_with_reserveFactors_exists

end Hilbert16.OwningSymbols
