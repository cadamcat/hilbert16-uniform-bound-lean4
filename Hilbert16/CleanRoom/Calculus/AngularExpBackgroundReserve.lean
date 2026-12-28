import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularTailReserveTransport
import Hilbert16.IndependentDerivatives.SourceControls.SourceRetention
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
/-! # The reserve of a supported background exponential

The exponential rule spends a fraction of the ordinary source precision
on its finite product of background jets. The source otherwise retains
its original cost and activity. The same selection pays the last-band
transition estimates.
Source: 03-separation.tex:174–205; 04-calculus.tex:315–354,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom Set Filter
open scoped Topology BigOperators

open private ordinaryProjection from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpSeries from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpAtlas from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private labelLeafCoord from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpDemand from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private repValue from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpEvalRaw from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpEvalRaw_root_jet from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpEvalRaw_band_other_jet from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpBandDomain from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpCoverage from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpEval from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private wordBound from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private length_le_wordBound from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private expBackgroundGrowthConst from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private expBackground_background_le_scale from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private expBackground_point_logPlusNorm_le from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private enteringExceptional_nonneg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpRootUse from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private requestedBackgroundLabel_lastExpDemand from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpColumn from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private ExponentialSourceTerm_expBg.sourceWord from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private LeafSeries.coef from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private LeafCoef.ord from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private ExponentialSourceTerm_expBg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private exponentialSourceForm_expBg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private exponentialSourceForm_expBg_spec from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private liftedDefect_zeroJet_expBg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private expSourceCoeff from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private exponentialBand_liftedDefect_eq from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private retainedFactorLossThreshold_expBg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private retainedProduct_expBg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private expBgRoomBound from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private expBgRoomBound_nonneg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private expLossConst from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private one_le_expLossConst from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private expSourceCoeff_active_loss from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private strengthenPacketSource_expBg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private mkExpSourceItem_value from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private pmapFlatMap_expBg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private length_pmapFlatMap_le_mul_expBg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private length_pmapFlatMap_eq_zero_expBg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private sum_map_pmapFlatMap_expBg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private sum_map_finRange_mul_expBg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private fin_sum_get_eq_map_sum_expBg from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private exists_uniform_bound_of_list from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpLeaf_uniform_lossOffset from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private expBackground_loss_point from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private tailTransitionMono from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private lastExpTransition_single from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private structure ReservedExpSourceItem (C : PacketCore Tag F n b) {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (a : ι) (sign : Bool) (band : Fin m)
    (H : RateThreshold m) (prec P reserve : ℝ) where
  source : PacketSource (E a) sign band H
  base : PacketSourceIndex B.toUniformPacketBounds
  base_member : base.member = a
  base_sign : base.sign = sign
  base_band : base.band = band
  source_factor : IndependentDerivatives.SourceFactorRetained B source B.joinReserve
  precision_le : prec ≤ source.precision
  prefactor_le : source.prefactor ≤ P
  costLower_le : prec ≤ source.costLower
  join_cert : ∀ j' : Fin m, source.mechanism.joinIndex = some j' →
    base.term.mechanism.joinIndex = some j' ∧
      (∀ z ∈ ((A.test a).geometry.room sign band).domain, H.Ready (A.test a).path z.re →
        source.value z ≠ 0 → z ∈ base.active) ∧
      B.joinReserve * (base.term.precision * base.term.costLower) ≤
        reserve * (source.precision * source.costLower)

private def mkReservedExpSourceItem (C : PacketCore Tag F n b) (l : Fin m) {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (N : ℕ)
    (eta c : ℝ) (hEta : 0 ≤ eta) (hc : 0 ≤ c) (Hs H : RateThreshold m)
    (hSource : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c Hs)
    (hHB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons)
    (hHS : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons)
    (hHs_loss : ∀ (s : PacketSourceIndex B.toUniformPacketBounds) (z : ℂ),
      z ∈ ((A.test s.member).geometry.room s.sign s.band).domain →
      Hs.Ready (A.test s.member).path z.re → s.term.value z ≠ 0 →
      expLossConst C W B N * (eta * s.term.cost z + c + 1) ≤
        (1 - (1 + B.joinReserve) / 2) * s.term.precision * s.term.cost z +
          expLossConst C W B N * (c + 1))
    (a : ι) (sign : Bool) (band : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (hN : word.length ≤ N)
    (hwords : ∀ v, v.Sublist word → v ∈ W.derivatives)
    (direction : DefectDirection (n + k))
    (t : ExponentialSourceTerm_expBg (n + k)) (ht : t ∈ exponentialSourceForm_expBg word)
    (q_b : Fin (B.sources a sign band (.background sign band l)
      (Or.inr (Or.inl ⟨l, rfl⟩)) (ExponentialSourceTerm_expBg.sourceWord t)
      (hwords (ExponentialSourceTerm_expBg.sourceWord t) ((exponentialSourceForm_expBg_spec word).2 t ht).2.1)
      direction).count) :
    ReservedExpSourceItem C B a sign band H
      (((1 + B.joinReserve) / 2) * B.sourcePrecision)
      (B.constant * Real.exp (expLossConst C W B N * (c + 1)))
      ((1 + B.joinReserve) / 2) :=
  let reserve : ℝ := (1 + B.joinReserve) / 2
  let K_loss : ℝ := expLossConst C W B N * (c + 1)
  have hres0 : 0 < reserve := by
    have := B.joinReserve_positive
    change 0 < (1 + B.joinReserve) / 2
    linarith
  have hres1 : reserve ≤ 1 := by
    have := B.joinReserve_lt_one
    change (1 + B.joinReserve) / 2 ≤ 1
    linarith
  let s_idx : PacketSourceIndex B.toUniformPacketBounds :=
    { member := a
      sign := sign
      band := band
      atom := .background sign band l
      requested := Or.inr (Or.inl ⟨l, rfl⟩)
      word := (ExponentialSourceTerm_expBg.sourceWord t)
      word_requested := hwords (ExponentialSourceTerm_expBg.sourceWord t) ((exponentialSourceForm_expBg_spec word).2 t ht).2.1
      direction := direction
      index := q_b }
  let region := (A.test a).sourceRegion B.threshold sign band (.background sign band l : PacketAtom C)
  let original : PacketSource (E a) sign band H :=
    strengthenPacketSource_expBg C s_idx.term (fun _ hr e he => hr e (hHB e he))
  let s_str := sourceOnUse region original
  have active {z : ℂ} (hv : s_str.value z ≠ 0) : z ∈ s_idx.active :=
    sourceOnUse_active region original hv
  have hf_bound : ∀ z ∈ ((A.test a).geometry.room sign band).domain,
      H.Ready (A.test a).path z.re → s_str.value z ≠ 0 →
      logPlusNorm (expSourceCoeff C (E a) sign band l t z) ≤
        (1 - reserve) * s_str.precision * s_str.cost z + K_loss := by
    intro z hz hr hv
    have hSready : Hs.Ready (A.test a).path z.re := fun e he => hr e (hHS e he)
    exact (expSourceCoeff_active_loss C l B eta c hEta hc Hs hSource s_idx word N hN hwords ht hz (active hv) hSready).trans
      (hHs_loss s_idx z hz hSready (active hv).2)
  let prod := retainedProduct_expBg C s_str (expSourceCoeff C (E a) sign band l t)
    reserve hres0 hres1 K_loss hf_bound
  let s' := prod.choose
  have hs' := prod.choose_spec
  { source := s'
    base := s_idx
    base_member := rfl
    base_sign := rfl
    base_band := rfl
    precision_le := by
      rw [hs'.2.2.2.2.1]
      exact mul_le_mul_of_nonneg_left
        (B.source_precision a sign band _ _ _ _ direction q_b) hres0.le
    prefactor_le := by
      rw [hs'.2.2.2.2.2]
      exact mul_le_mul_of_nonneg_right
        (B.source_prefactor a sign band _ _ _ _ direction q_b) (Real.exp_pos _).le
    costLower_le := by
      rw [hs'.2.2.2.1]
      have h1 : reserve * B.sourcePrecision ≤ 1 * B.sourcePrecision :=
        mul_le_mul_of_nonneg_right hres1 B.sourcePrecision_positive.le
      rw [one_mul] at h1
      exact h1.trans (B.source_cost_lower a sign band _ _ _ _ direction q_b)
    source_factor := by
      refine ⟨s_idx, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact heq_of_eq hs'.1
      · exact hs'.2.2.1
      · rw [hs'.2.2.2.2.1]
        change B.joinReserve * s_idx.term.precision ≤ reserve * s_idx.term.precision
        exact mul_le_mul_of_nonneg_right (by dsimp only [reserve]; linarith [B.joinReserve_lt_one])
          s_idx.term.precision_positive.le
      · rw [hs'.2.2.2.1]
        change B.joinReserve * s_idx.term.costLower ≤ s_idx.term.costLower
        exact mul_le_of_le_one_left s_idx.term.costLower_positive.le B.joinReserve_lt_one.le
      · intro z hz hr hv
        rw [congrFun hs'.2.1 z] at hv
        exact active (right_ne_zero_of_mul hv)
    join_cert := by
      intro j' hj'
      rw [hs'.1] at hj'
      refine ⟨hj', ⟨fun z hz hr hv => ?_, ?_⟩⟩
      · rw [congrFun hs'.2.1 z] at hv
        exact active (right_ne_zero_of_mul hv)
      · rw [hs'.2.2.2.2.1, hs'.2.2.2.1]
        change B.joinReserve * (s_idx.term.precision * s_idx.term.costLower) ≤
          reserve * (reserve * s_idx.term.precision * s_idx.term.costLower)
        rw [show reserve * (reserve * s_idx.term.precision * s_idx.term.costLower) =
          (reserve * reserve) * (s_idx.term.precision * s_idx.term.costLower) by ring]
        have hres_sq : B.joinReserve ≤ reserve * reserve := by
          have hsq : 0 ≤ ((1 - B.joinReserve) / 2) ^ 2 := sq_nonneg _
          change B.joinReserve ≤ ((1 + B.joinReserve) / 2) * ((1 + B.joinReserve) / 2)
          nlinarith
        exact mul_le_mul_of_nonneg_right hres_sq
          (mul_nonneg s_idx.term.precision_positive.le s_idx.term.costLower_positive.le) }

theorem exponentialBandSources_atReserve (C : PacketCore Tag F n b) (p l : Fin m)
    (S W : PacketRequest m n k b) (back : S.backstep ≤ W.backstep)
    (words : S.derivatives ⊆ W.derivatives)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    {V : PacketAtlas Tag F n b} (L : ∀ a, TailEvalOn S V (E a))
    (dom : ∀ a sign (j : Fin m) α, S.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ((A.test a).geometry.room sign j).domain ⊆ (L a).domain sign ⟨j.castSucc, α⟩)
    (jets : ∀ a sign w z, z ∈ ((A.test a).geometry.room sign p).domain →
      ((L a).raw sign ⟨p.castSucc, 0⟩).jet w z = complexIndependentJet w
        (repValue (liftedExp (C.background sign p l)) ((E a).lift sign p) ((A.test a).input z))
        ((A.test a).input z))
    (off : ∀ a sign (j : Fin m) α,
      (⟨j.castSucc, α⟩ : PacketLabel m) ≠ ⟨p.castSucc, 0⟩ →
      ∀ w z, ((L a).raw sign ⟨j.castSucc, α⟩).jet w z = 0) :
    ∃ Hs : RateThreshold m, (∀ e ∈ Hs.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    ∃ (count : ℕ) (prec P reserve : ℝ), 0 < prec ∧ 0 < reserve ∧ reserve < 1 ∧
    B.joinReserve * B.sourcePrecision ≤ prec ∧ B.joinReserve ≤ reserve ∧
    ∀ H : RateThreshold m, (∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons) →
      (∀ e ∈ Hs.comparisons, e ∈ H.comparisons) →
      ∃ sources : ∀ a sign (j : Fin m) α, S.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
          ∀ word ∈ S.derivatives, ∀ direction,
            TailSourcesOn (L a)
              sign j α word direction H,
        (∀ a sign j α ha word hw direction,
          (sources a sign j α ha word hw direction).count ≤ count) ∧
        (∀ a sign j α ha word hw direction q,
          prec ≤ ((sources a sign j α ha word hw direction).source q).precision) ∧
        (∀ a sign j α ha word hw direction q,
          ((sources a sign j α ha word hw direction).source q).prefactor ≤ P) ∧
        (∀ a sign j α ha word hw direction q,
          prec ≤ ((sources a sign j α ha word hw direction).source q).costLower) ∧
        (∀ a sign j α ha word hw direction q (j' : Fin m),
          ((sources a sign j α ha word hw direction).source q).mechanism.joinIndex = some j' →
          ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = some j' ∧
            s.member = a ∧ s.sign = sign ∧ s.band = j ∧
            (∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
              ((sources a sign j α ha word hw direction).source q).value z ≠ 0 →
                z ∈ s.active) ∧
            B.joinReserve * (s.term.precision * s.term.costLower) ≤
              reserve * (((sources a sign j α ha word hw direction).source q).precision *
                ((sources a sign j α ha word hw direction).source q).costLower)) ∧
        (∀ a sign j α ha word hw direction q,
          ∃ s : PacketSourceIndex B.toUniformPacketBounds,
            s.member = a ∧ s.sign = sign ∧ s.band = j ∧
            HEq ((sources a sign j α ha word hw direction).source q).mechanism s.term.mechanism ∧
            ((sources a sign j α ha word hw direction).source q).cost = s.term.cost ∧
            B.joinReserve * s.term.precision ≤
              ((sources a sign j α ha word hw direction).source q).precision ∧
            B.joinReserve * s.term.costLower ≤
              ((sources a sign j α ha word hw direction).source q).costLower ∧
            ∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
              ((sources a sign j α ha word hw direction).source q).value z ≠ 0 → z ∈ s.active) := by
  let N : ℕ := wordBound S
  set reserve : ℝ := (1 + B.joinReserve) / 2 with hres_def
  have hres0 : 0 < reserve := by have := B.joinReserve_positive; linarith
  have hres1 : reserve < 1 := by have := B.joinReserve_lt_one; linarith
  let M0 : ℝ := expLossConst C W B N
  have hM0 : 1 ≤ M0 := one_le_expLossConst C W B N
  obtain ⟨eta0, c0, Hs, hEta0, hc0, hHs_expr, hB0, hHs_loss⟩ :=
    retainedFactorLossThreshold_expBg C B reserve hres0 hres1 M0 hM0
  let K_loss : ℝ := M0 * (c0 + 1)
  let prec : ℝ := reserve * B.sourcePrecision
  have hprec : 0 < prec := mul_pos hres0 B.sourcePrecision_positive
  let P : ℝ := B.constant * Real.exp K_loss
  let count : ℕ := (N + 1) * N.factorial * B.sourceCount
  have hlen : ∀ word ∈ S.derivatives, word.length ≤ N :=
    fun word hw => Finset.le_sup (f := List.length) hw
  have hwordW : ∀ word ∈ S.derivatives, ∀ v, v.Sublist word →
      v ∈ W.derivatives := by
    intro word hw v hv
    exact words (S.derivatives_sublist word hw v hv)
  refine ⟨Hs, hHs_expr, count, prec, P, reserve, hprec, hres0, hres1, ?_, ?_, ?_⟩
  · change B.joinReserve * B.sourcePrecision ≤ reserve * B.sourcePrecision
    exact mul_le_mul_of_nonneg_right (by dsimp only [reserve]; linarith [B.joinReserve_lt_one])
      B.sourcePrecision_positive.le
  · dsimp only [reserve]
    have := B.joinReserve_lt_one
    linarith
  · intro H hHB hHS
    let itemList : ∀ a sign (j : Fin m) (α : Space j.val)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ S.derivatives → DefectDirection (n + k) →
        List (ReservedExpSourceItem C B a sign j H prec P reserve) :=
      fun a sign j α word hw direction =>
        letI : Decidable ((⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩) := Classical.dec _
        if (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩ then
          pmapFlatMap_expBg (exponentialSourceForm_expBg word) fun t ht =>
            (List.finRange (B.sources a sign j (.background sign j l)
              (Or.inr (Or.inl ⟨l, rfl⟩)) (ExponentialSourceTerm_expBg.sourceWord t)
              (hwordW word hw (ExponentialSourceTerm_expBg.sourceWord t) ((exponentialSourceForm_expBg_spec word).2 t ht).2.1)
              direction).count).map fun q_b =>
                mkReservedExpSourceItem C l B N eta0 c0 hEta0.le hc0 Hs H hB0 hHB hHS hHs_loss a sign j word
                  (hlen word hw) (hwordW word hw) direction t ht q_b
        else []
    have orig (a : ι) := (A.test a).ownerRegion_onTail_subset (L a).room
    let sources : ∀ a sign (j : Fin m) α, S.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ word ∈ S.derivatives, ∀ direction,
          TailSourcesOn (L a)
            sign j α word direction H :=
      fun a sign j α ha word hw direction =>
        { count := (itemList a sign j α word hw direction).length
          cutoff := fun _ c => ⟨(E a).cutoffDomain c, (E a).cutoff c⟩
          source := fun q => ((itemList a sign j α word hw direction).get q).source
          domain := fun _ hz => dom a sign j α ha (orig a sign j .band hz.1.1).1
          exact_sum := by
            intro z point
            have hz : z ∈ ((A.test a).geometry.room sign j).domain :=
              (orig a sign j .band point.1.1).1
            have hr : H.Ready (A.test a).path z.re := point.1.2.2
            rw [fin_sum_get_eq_map_sum_expBg (itemList a sign j α word hw direction)
              (fun item => item.source.value z)]
            dsimp only [itemList]
            split_ifs with hlab
            · have hj : j = p := Fin.castSucc_inj.mp (congrArg Sigma.fst hlab)
              subst hj
              rw [hlab, exponentialBand_liftedDefect_eq C j l (A.test a) (E a) sign word
                direction _ (jets a sign) hz]
              symm
              refine sum_map_pmapFlatMap_expBg (exponentialSourceForm_expBg word) _
                (fun item : ReservedExpSourceItem C B a sign j H prec P reserve => item.source.value z)
                (fun t => expSourceCoeff C (E a) sign j l t z *
                  liftedDefect ((E a).background sign j l) (ExponentialSourceTerm_expBg.sourceWord t) direction z)
                fun t ht => ?_
              have hBready : B.threshold.Ready (A.test a).path z.re :=
                fun e he => hr e (hHB e he)
              have here : z ∈ (A.test a).sourceRegion B.threshold sign j
                  (.background sign j l : PacketAtom C) :=
                ⟨⟨orig a sign j .band point.1.1, (sub_le_sub_left back
                  (A.test a).workingAnchor).trans point.1.2.1, hBready⟩, trivial⟩
              let S_base := B.sources a sign j (.background sign j l)
                (Or.inr (Or.inl ⟨l, rfl⟩)) (ExponentialSourceTerm_expBg.sourceWord t)
                (hwordW word hw (ExponentialSourceTerm_expBg.sourceWord t)
                  ((exponentialSourceForm_expBg_spec word).2 t ht).2.1)
                direction
              rw [sum_map_finRange_mul_expBg (expSourceCoeff C (E a) sign j l t z)
                (fun q_b => (S_base.source q_b).value z) _
                (fun item : ReservedExpSourceItem C B a sign j H prec P reserve => item.source.value z)
                (fun q_b => mkExpSourceItem_value C l B N eta0 c0 hEta0.le hc0 Hs H hB0 hHB hHS hHs_loss a sign j
                  word (hlen word hw) (hwordW word hw) direction t ht q_b z here),
                ← S_base.exact_sum z here]
              rfl
            · simp only [List.map_nil, List.sum_nil]
              exact liftedDefect_zeroJet_expBg _ (off a sign j α hlab) word direction z
          root_count := by
            intro hj0
            dsimp only [itemList]
            split_ifs with hlab
            · refine length_pmapFlatMap_eq_zero_expBg _ _ fun t ht => ?_
              rw [List.length_map, List.length_finRange]
              exact (B.sources a sign j (.background sign j l)
                (Or.inr (Or.inl ⟨l, rfl⟩)) (ExponentialSourceTerm_expBg.sourceWord t)
                (hwordW word hw (ExponentialSourceTerm_expBg.sourceWord t)
                  ((exponentialSourceForm_expBg_spec word).2 t ht).2.1)
                direction).root_count hj0
            · rfl }
    refine ⟨sources, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a sign j α ha word hw direction
      dsimp only [sources, itemList]
      split_ifs with hlab
      · refine (length_pmapFlatMap_le_mul_expBg _ _ B.sourceCount fun t ht => ?_).trans ?_
        · rw [List.length_map, List.length_finRange]
          exact B.source_count a sign j (.background sign j l) _ (ExponentialSourceTerm_expBg.sourceWord t) _ direction
        · have hw_len := hlen word hw
          have hform_len : (exponentialSourceForm_expBg word).length ≤ (N + 1) * N.factorial :=
            ((exponentialSourceForm_expBg_spec word).1).trans
              (Nat.mul_le_mul (Nat.add_le_add_right hw_len 1) (Nat.factorial_le hw_len))
          exact Nat.mul_le_mul_right B.sourceCount hform_len
      · exact Nat.zero_le count
    · intro a sign j α ha word hw direction q
      exact ((itemList a sign j α word hw direction).get q).precision_le
    · intro a sign j α ha word hw direction q
      exact ((itemList a sign j α word hw direction).get q).prefactor_le
    · intro a sign j α ha word hw direction q
      exact ((itemList a sign j α word hw direction).get q).costLower_le
    · intro a sign j α ha word hw direction q j' hj'
      let item := (itemList a sign j α word hw direction).get q
      have hcert := item.join_cert j' hj'
      exact ⟨item.base, hcert.1, item.base_member, item.base_sign, item.base_band,
        hcert.2.1, hcert.2.2⟩
    · intro a sign j α ha word hw direction q
      exact ((itemList a sign j α word hw direction).get q).source_factor

private theorem lastExpLabelBounds_with_reserve (C : PacketCore Tag F n b) (p : Fin m) (hp0 : 0 < p.val)
    (hlast : p.val + 1 = m) (l : Fin m) (R : PacketRequest m n k b)
    (W : PacketRequest m n k b) (hW : (lastExpDemand C p l R).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hK : PacketLabelGrowth A E (lastExpDemand C p l R) K) :
    ∃ LB : TailLabelBoundsOn (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l) A E B
      (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)),
      IndependentDerivatives.TailSourceFactorOutput B LB B.joinReserve := by
  obtain ⟨H₀, hH₀, hg⟩ := hK
  obtain ⟨Hs, hHs_expr, count, prec, P, reserve, hprec, hres0, hres1, hcommon, hreserve, hsrc⟩ :=
    exponentialBandSources_atReserve C p l (tailRequested p 0 R) W hW.2.2.2.2.2.2.2.2.2.2.1
      hW.2.2.1 ι A E B (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a))
      (fun a sign j α _ => lastExpBandDomain C p l (E a) sign j α)
      (fun a sign w z _ => lastExpEvalRaw_root_jet C p l (E a) sign w z)
      (fun a => lastExpEvalRaw_band_other_jet C p l (E a))
  obtain ⟨leafLossOffset, hleafLoss0, hleafLoss⟩ :=
    lastExpLeaf_uniform_lossOffset C p l hW A
  let N : ℕ := wordBound R
  set start : ℝ := 5040 * A.commonBound + A.commonBound ^ 2 +
    ((W.taylorOrder + 2 : ℝ) * A.commonBound) + 1
  let H : RateThreshold m :=
    ⟨((List.finRange m).map fun j => (RateExpression.logarithm j, start)) ++
      H₀.comparisons ++ B.threshold.comparisons ++ Hs.comparisons⟩
  have hHB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons :=
    fun e he => List.mem_append_left _ (List.mem_append_right _ he)
  have hHS : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons :=
    fun e he => List.mem_append_right _ he
  have hr₀ : ∀ a u, H.Ready (A.test a).path u → H₀.Ready (A.test a).path u :=
    fun a u hr e he =>
      hr e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
  have hrB : ∀ a u, H.Ready (A.test a).path u → B.threshold.Ready (A.test a).path u :=
    fun a u hr e he => hr e (hHB e he)
  have hlog : ∀ a (j : Fin m) u, H.Ready (A.test a).path u →
      start ≤ (A.test a).path.referenceLog j u :=
    fun a j u hr =>
      hr _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))))
  obtain ⟨sources, hcount, hprecs, hpref, hcost, hjoin, horigin⟩ := hsrc H hHB hHS
  let cG : ℝ := expBackgroundGrowthConst N K
  let cS : ℝ := expBackgroundGrowthConst N B.constant
  let c : ℝ := max 1 (max cG (max cS P))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcG : cG ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcS : cS ≤ c :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcP : P ≤ c :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hreqD : ∀ sign, RequestedBackgroundLabel (lastExpDemand C p l R) sign p 0 l :=
    requestedBackgroundLabel_lastExpDemand C p l R
  have hreqW : ∀ sign, RequestedBackgroundLabel W sign p 0 l := by
    intro sign
    obtain ⟨u, hu, h1, h2, h3⟩ := hreqD sign
    exact ⟨u, hW.2.2.2.1 u hu, h1, h2, h3⟩
  have hwordD : ∀ word ∈ (tailRequested p 0 R).derivatives, ∀ v, v.Sublist word →
      v ∈ (lastExpDemand C p l R).derivatives :=
    fun word hw v hv => R.derivatives_sublist word hw v hv
  have hwordW : ∀ word ∈ (tailRequested p 0 R).derivatives, ∀ v, v.Sublist word →
      v ∈ W.derivatives :=
    fun word hw v hv => hW.2.2.1 (hwordD word hw v hv)
  have hzero : logPlusNorm (0 : ℂ) = 0 := by
    unfold logPlusNorm
    simp
  have hfact1 : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hlogFact0 : 0 ≤ Real.log (N.factorial : ℝ) := Real.log_nonneg hfact1
  let lossOff : ℝ := Real.log (N.factorial : ℝ) + expBgRoomBound W A + leafLossOffset
  have hlossOff0 : 0 ≤ lossOff := by
    have := expBgRoomBound_nonneg W A
    linarith
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  let LB : TailLabelBoundsOn (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l) A E B
      (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)) := by
    refine {
      constant := c
      constant_positive := lt_of_lt_of_le zero_lt_one hc1
      threshold := H
      threshold_expressions := ?_
      threshold_base := hHB
      cap_control := by
        intro i j k hij hjk leading free ε hε
        obtain ⟨U, hU⟩ := A.cap_control i j k hij hjk leading free ε hε
        exact ⟨U, fun q u hu hs => hU q u hu ((sub_le_sub_left back _).trans hs)⟩
      coverage := fun a sign α z time used =>
        lastExpCoverage C p l hW (E a)
          (B.coverage a z ⟨(sub_le_sub_left back _).trans time.1, hrB _ _ time.2⟩) sign α used
      growth := ?_
      side_growth := ?_
      safe_columns := fun a u hu =>
        (lastExpColumn C p hp0 hlast l R W hW A a (E a) hu (hrB a) (hlog a)).mono
          (fun _ h => h) hcS
      sourceCount := count
      sourcePrecision := prec
      sourcePrecision_positive := hprec
      sources := sources
      source_count := hcount
      source_precision := hprecs
      source_prefactor := fun a sign j α ha word hw direction q =>
        (hpref a sign j α ha word hw direction q).trans hcP
      source_cost := hcost
      lossFactor := (N : ℝ)
      lossFactor_nonnegative := Nat.cast_nonneg N
      lossOffset := lossOff
      lossOffset_nonnegative := hlossOff0
      losses := ?_
      join_losses := ?_ }
    · intro e he
      change e ∈ ((List.finRange m).map fun j => (RateExpression.logarithm j, start)) ++
        H₀.comparisons ++ B.threshold.comparisons ++ Hs.comparisons at he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
            obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons j
            exact ⟨t, ht, hte.symm⟩
          · exact hH₀ e he
        · exact B.threshold_expressions e he
      · exact hHs_expr e he
    · intro a sign j α word hw z hall
      have hz : z ∈ ((A.test a).geometry.room sign j).belowSide :=
      (A.test a).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)).room sign j .band hall.1.1
      have hr : H.Ready (A.test a).path z.re := hall.1.2.2
      have hgeom := expBackground_background_le_scale l A a sign j hz (hlog a j z.re hr)
      set Y := (((A.test a).geometry.determination sign j).scale j z).re
      set e := (A.test a).path.enteringExceptional j
      have he0 : 0 ≤ e := enteringExceptional_nonneg j
      by_cases hlab : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
      · have hj : j = p := Fin.castSucc_inj.mp (congrArg Sigma.fst hlab)
        subst hj
        change logPlusNorm ((lastExpEvalRaw C j l (E a) sign ⟨j.castSucc, α⟩).jet word z) ≤ _
        rw [hlab, lastExpEvalRaw_root_jet]
        have hb := expBackground_point_logPlusNorm_le C j l (E a) sign
          (BandRoom.belowSide_subset_domain _ hz) word (length_le_wordBound hw) hgeom.1 he0
          (fun v hv => by
            have hgrow := hg.background_raw_growth a sign j (0 : Space j.val) l (hreqD sign) v
              (hwordD word hw v hv) z hz
                ⟨(sub_le_sub_left back _).trans hall.1.2.1, hr₀ a z.re hr⟩
                ⟨_, lastExpRootUse C j l R sign, rfl, rfl, rfl, Or.inl rfl, hz⟩
            have hKY : K * Y ≤ |K| * Y :=
              mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
            have hKe : K * e ≤ |K| * e :=
              mul_le_mul_of_nonneg_right (le_abs_self K) he0
            linarith)
          hgeom.2
        refine hb.trans ?_
        exact add_le_add (mul_le_mul_of_nonneg_right hcG (zero_le_one.trans hgeom.1))
          (mul_le_mul_of_nonneg_right hcG he0)
      · change logPlusNorm ((lastExpEvalRaw C p l (E a) sign ⟨j.castSucc, α⟩).jet word z) ≤ _
        rw [lastExpEvalRaw_band_other_jet C p l (E a) sign j α hlab word z, hzero]
        exact add_nonneg (mul_nonneg (zero_le_one.trans hc1) (zero_le_one.trans hgeom.1))
          (mul_nonneg (zero_le_one.trans hc1) he0)
    · intro a sign j α word hw z hall _
      have hz : z ∈ ((A.test a).geometry.room sign j).fringe :=
      (A.test a).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)).room sign j .fringe hall.1
      have hr : H.Ready (A.test a).path z.re := hall.2.2
      have hzbelow := BandRoom.fringe_subset_belowSide _ hz
      have hgeom := expBackground_background_le_scale l A a sign j hzbelow (hlog a j z.re hr)
      set Y := (((A.test a).geometry.determination sign j).scale j z).re
      by_cases hlab : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
      · have hj : j = p := Fin.castSucc_inj.mp (congrArg Sigma.fst hlab)
        subst hj
        change logPlusNorm ((lastExpEvalRaw C j l (E a) sign ⟨j.castSucc, α⟩).jet word z) ≤ _
        rw [hlab, lastExpEvalRaw_root_jet]
        have hb := expBackground_point_logPlusNorm_le C j l (E a) sign
          (BandRoom.belowSide_subset_domain _ hzbelow) word (length_le_wordBound hw) hgeom.1 le_rfl
          (fun v hv => by
            have hside := hg.background_raw_side a sign j (0 : Space j.val) l (hreqD sign) v
              (hwordD word hw v hv) z hz
                ⟨(sub_le_sub_left back _).trans hall.2.1, hr₀ a z.re hr⟩
                ⟨_, lastExpRootUse C j l R sign, rfl, rfl, rfl, Or.inl rfl, hzbelow⟩
            have hKY : K * Y ≤ |K| * Y :=
              mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
            linarith)
          hgeom.2
        rw [mul_zero, add_zero] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right hcG (zero_le_one.trans hgeom.1))
      · change logPlusNorm ((lastExpEvalRaw C p l (E a) sign ⟨j.castSucc, α⟩).jet word z) ≤ _
        rw [lastExpEvalRaw_band_other_jet C p l (E a) sign j α hlab word z, hzero]
        exact mul_nonneg (zero_le_one.trans hc1) (zero_le_one.trans hgeom.1)
    · intro eta c hEta hc a sign j z U hz hL hScales sign' α hα word hw hzL
      have room : z ∈ ((A.test a).geometry.room sign j).domain := hz
      set V := eta * U + c
      have hV0 : 0 ≤ V := by
        have h := hScales sign j j le_rfl room
        have := logPlusNorm_nonneg (((A.test a).geometry.determination sign j).scale j z)
        have := abs_nonneg (((A.test a).geometry.determination sign j).scale j z).re
        linarith
      have hNV0 : 0 ≤ (N : ℝ) * V := mul_nonneg (Nat.cast_nonneg N) hV0
      change logPlusNorm ((lastExpEvalRaw C p l (E a) sign' α).jet word z) ≤ (N : ℝ) * V + lossOff
      by_cases h1 : α = ⟨p.castSucc, (0 : Space p.val)⟩
      · subst h1
        have hzp : z ∈ ((A.test a).geometry.room sign' p).domain :=
          TailEvalOn.mem_room_of_mem_lossDomain (α := ⟨p.castSucc, 0⟩) (by simp) hzL
        have below : z ∈ ((A.test a).geometry.room sign' p).belowSide := by
          unfold TailEvalOn.lossDomain at hzL
          rw [dif_pos (show p.castSucc.val < m from p.isLt)] at hzL
          exact hzL.1
        rw [lastExpEvalRaw_root_jet]
        have hb := expBackground_loss_point C p l A E a sign' hzp word
          (N := N) (length_le_wordBound (R := R) hw) hV0
          (fun v hv => hL.2.1 sign' p 0 l (hreqW sign') v (hwordW word hw v hv)
            ⟨_, hW.2.2.2.1 _ (lastExpRootUse C p l R sign'), rfl, rfl, rfl, Or.inl rfl, below⟩
            ((E a).background_zero_prefix l sign' p hzp))
        dsimp only [N, lossOff] at hb ⊢
        linarith [hleafLoss0]
      · unfold lastExpEvalRaw
        rw [dite_eq_right h1]
        split_ifs with h2
        · have hαR : (sign', α) ∈ tailGrowthLabels R := by
            classical
            apply mem_tailGrowthLabels
            rcases hα.requestedMainLabel with listed | used
            · rcases Finset.mem_union.mp listed with old | root
              · exact Or.inl old
              · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at root
                rcases root with ⟨_, eq⟩ | ⟨_, eq⟩ <;> exact absurd eq h1
            · exact Or.inr used
          have hlt : p.val < α.1.val := h2.1.symm ▸ p.isLt
          have hcoord : α.2 ⟨p.val, hlt⟩ = labelLeafCoord p α := by
            unfold labelLeafCoord
            rw [dite_eq_left hlt]
          change logPlusNorm (complexIndependentJet word
            (fun y => (LeafCoef.ord (LeafSeries.coef (lastExpSeries C p l sign') (α.2 ⟨p.val, hlt⟩))).value
              (ordinaryProjection y))
            ((A.test a).input z)) ≤ (N : ℝ) * V + lossOff
          rw [hcoord]
          have hleaf := hleafLoss sign' α hαR word hw a j sign z room
          have := expBgRoomBound_nonneg W A
          dsimp only [N, lossOff]
          linarith [hNV0, hlogFact0]
        · change logPlusNorm (0 : ℂ) ≤ (N : ℝ) * V + lossOff
          rw [hzero]
          linarith [hNV0, hlossOff0]
    · intro eta c hEta hc a j z hJ sign j' α hjj' _ word hw hzj' _
      set V := eta * (A.test a).path.joinCost j z.re + c
      have hV0 : 0 ≤ V := by
        have h := hJ.2.2.2 sign j' j' hjj' le_rfl hzj'
        have := logPlusNorm_nonneg (((A.test a).geometry.determination sign j').scale j' z)
        have := abs_nonneg (((A.test a).geometry.determination sign j').scale j' z).re
        linarith
      have hNV0 : 0 ≤ (N : ℝ) * V := mul_nonneg (Nat.cast_nonneg N) hV0
      change logPlusNorm ((lastExpEvalRaw C p l (E a) sign ⟨j'.castSucc, α⟩).jet word z) ≤
        (N : ℝ) * V + lossOff
      by_cases hlab : (⟨j'.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
      · have hj'p : j' = p := Fin.castSucc_inj.mp (congrArg Sigma.fst hlab)
        subst hj'p
        rw [hlab, lastExpEvalRaw_root_jet]
        have hb := expBackground_loss_point C j' l A E a sign hzj' word
          (N := N) (length_le_wordBound (R := R) hw) hV0
          (fun v hv => by
            rw [(E a).background_zero_value l sign j' v z hzj']
            exact hJ.2.2.1 sign j' l hjj' v (hwordW word hw v hv) hzj')
        dsimp only [N, lossOff] at hb ⊢
        linarith [hleafLoss0]
      · rw [lastExpEvalRaw_band_other_jet C p l (E a) sign j' α hlab word z, hzero]
        linarith [hNV0, hlossOff0]

  refine ⟨LB, {
    factor_nonnegative := B.joinReserve_positive.le
    common_precision := hcommon
    reserve_dominates := ⟨reserve, hreserve, hres1, ?_⟩
    sources_retained := ?_ }⟩
  · intro a sign j α ha word hw direction q r hr
    obtain ⟨s, eq, hm, hs, hj, active, cmp⟩ := hjoin a sign j α ha word hw direction q r hr
    exact ⟨s, eq, hm, hs, hj, fun z hz => active z
      ((A.test a).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)).room sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2, cmp⟩
  · intro a sign j α ha word hw direction q
    obtain ⟨s, hm, hs, hj, mech, cost, prec, lower, active⟩ := horigin a sign j α ha word hw direction q
    exact ⟨s, hm, hs, hj, mech, cost, prec, lower,
      fun z hz => active z
      ((A.test a).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)).room sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2⟩

private theorem lastExpBounds_with_reserve (C : PacketCore Tag F n b) (p : Fin m)
    (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p 0 R)
    (W : PacketRequest m n k b) (hW : (lastExpDemand C p l R).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hK : PacketLabelGrowth A E (lastExpDemand C p l R) K) :
    ∃ TB : TailBoundsOn (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l) A E B
      (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)),
      IndependentDerivatives.TailSourceFactorOutput B TB.toTailLabelBoundsOn B.joinReserve := by
  obtain ⟨L_bounds, hsource⟩ := lastExpLabelBounds_with_reserve C p hp0 hlast l R W hW ι A E B K hK
  let start : ℝ := 5040 * A.commonBound + A.commonBound ^ 2 +
    ((W.taylorOrder + 2 : ℝ) * A.commonBound) + 1
  let H_trans : RateThreshold m :=
    ⟨(RateExpression.logarithm p, start) :: B.threshold.comparisons⟩
  have hH_expr : ∀ e ∈ H_trans.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_cons.mp he with rfl | heB
    · obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons p
      exact ⟨t, ht, hte.symm⟩
    · exact B.threshold_expressions e heB
  obtain ⟨K_trans, _, hK_trans⟩ := exists_uniform_bound_of_list R.transitions
    (fun t M => Nonempty (TailTransitionOn (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l)
      A E (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)) t H_trans M))
    (fun _ _ _ hm ⟨tr⟩ => ⟨tailTransitionMono hm tr⟩)
    (fun t ht => lastExpTransition_single C p hp0 hlast l R hR W hW A E B t ht)
  exact ⟨{
    toTailLabelBoundsOn := L_bounds
    transitionThreshold := H_trans
    transitionThreshold_expressions := hH_expr
    transitionConstant := K_trans
    transition := fun t ht => (hK_trans t ht).some }, hsource⟩

/-- The selected last-band exponential tail spends one multiplication
in the input source reserve. -/
theorem expBackgroundLastTailCoreOf_reserveTransport (C : PacketCore Tag F n b)
    (D : PacketData C) (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    TailReserveTransport (expBackgroundLastTailCoreOf C D p hp0 hlast l) (fun _ => 1) := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, measured⟩ := lastExpBounds_with_reserve C p hp0 hlast l R hR W hW ι A E B K hK
  rw [← pow_one B.joinReserve] at measured
  exact ⟨TB, measured⟩

#print axioms exponentialBandSources_atReserve
#print axioms expBackgroundLastTailCoreOf_reserveTransport

end Hilbert16.OwningSymbols
