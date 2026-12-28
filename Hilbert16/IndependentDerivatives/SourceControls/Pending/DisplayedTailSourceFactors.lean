import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DisplayedSourcePullback
import Hilbert16.IndependentDerivatives.SourceControls.DisplayedTailSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DisplayedPullbackFactors
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Factors and join reserve of the actual displayed source lists

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Classical in
private lemma retainedSourcePullbackAtIndex_prefactor {C Q : PacketCore Tag F n b}
    {R W : PacketRequest m n k b} (hRW : R.Refines W) (hback : R.backstep = W.backstep) {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m)
    {HO : RateThreshold m} {E' : PacketEvaluation Q ((A.test i).weaken hRW)}
    (out : PacketSource E' sign j HO) (s : PacketSourceIndex B)
    (hmember : s.member = i) (hsign : s.sign = sign) (hband : s.band = j)
    (hcost : out.cost = s.term.cost)
    (hactive : ∀ z ∈ ((A.test i).geometry.room sign j).domain,
      HO.Ready (A.test i).path z.re → out.value z ≠ 0 → z ∈ s.active) :
    (retainedSourcePullbackAtIndex hRW hback A E B i sign j out s hmember hsign hband hcost hactive).prefactor = out.prefactor := by
  cases hmember
  cases hsign
  cases hband
  rfl

open Classical in
private lemma retainedSourcePullbackAtIndex_precision {C Q : PacketCore Tag F n b}
    {R W : PacketRequest m n k b} (hRW : R.Refines W) (hback : R.backstep = W.backstep) {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m)
    {HO : RateThreshold m} {E' : PacketEvaluation Q ((A.test i).weaken hRW)}
    (out : PacketSource E' sign j HO) (s : PacketSourceIndex B)
    (hmember : s.member = i) (hsign : s.sign = sign) (hband : s.band = j)
    (hcost : out.cost = s.term.cost)
    (hactive : ∀ z ∈ ((A.test i).geometry.room sign j).domain,
      HO.Ready (A.test i).path z.re → out.value z ≠ 0 → z ∈ s.active) :
    (retainedSourcePullbackAtIndex hRW hback A E B i sign j out s hmember hsign hband hcost hactive).precision = out.precision := by
  cases hmember
  cases hsign
  cases hband
  rfl

open Classical in
private lemma displayedSourcePullbackOfOrigin_prefactor {C Q : PacketCore Tag F n b}
    {R W : PacketRequest m n k b} (hRW : R.Refines W) (hback : R.backstep = W.backstep) {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m)
    {HO : RateThreshold m} {lambda : ℝ}
    {E' : PacketEvaluation Q ((A.test i).weaken hRW)} (out : PacketSource E' sign j HO)
    (origin : DisplayedSourceOrigin B i sign j HO lambda out) :
    (displayedSourcePullbackOfOrigin hRW hback A E B i sign j out origin).prefactor = out.prefactor :=
  retainedSourcePullbackAtIndex_prefactor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

open Classical in
private lemma displayedSourcePullbackOfOrigin_precision {C Q : PacketCore Tag F n b}
    {R W : PacketRequest m n k b} (hRW : R.Refines W) (hback : R.backstep = W.backstep) {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m)
    {HO : RateThreshold m} {lambda : ℝ}
    {E' : PacketEvaluation Q ((A.test i).weaken hRW)} (out : PacketSource E' sign j HO)
    (origin : DisplayedSourceOrigin B i sign j HO lambda out) :
    (displayedSourcePullbackOfOrigin hRW hback A E B i sign j out origin).precision = out.precision :=
  retainedSourcePullbackAtIndex_precision _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/- Unfold only the new list constructor. For each q use the already retained
origin certificate and displayedSourcePullbackOfOrigin_source_factors with
 theta = 1/2. H.rawSource_count/precision/prefactor bound the literal terms;
B.source_cost_lower bounds the chosen original term. Put lambda=(r+1)/2:
0<r<lambda<1, and max H.joinReserve (r/lambda) is positive and below one.
The exact precision and costLower identities pay the original join product. -/
/-- The actual source lists retain both relative factors and one reserve
paying the full precision product of each same original source.
Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452. -/
theorem displayedTailSourcesOfBase_source_factors
    (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l))
    {R W : PacketRequest m n k b}
    (hsrc : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (H : DisplayedBaseRawInputWithOrigins C gamma scaleCoeff scaleRep hsrc ι A E B) :
    let lambda := (B.joinReserve + 1) / 2
    let reserve := max H.joinReserve (B.joinReserve / lambda)
    0 < reserve ∧ reserve < 1 ∧ B.joinReserve ≤ reserve ∧
    ∀ (i : ι) (sign : Bool) (j : Fin m) (alpha : Space j.val)
      (ha : (displayedMergeRequest F C gamma scaleCoeff scaleRep R W).RequestedMainLabel
        sign ⟨j.castSucc, alpha⟩)
      (word : List (ComplexDerivativeSlot (n + k)))
      (hw : word ∈ (displayedMergeRequest F C gamma scaleCoeff scaleRep R W).derivatives)
      (direction : DefectDirection (n + k)),
      let src := displayedTailSourcesOfBase C gamma scaleCoeff scaleRep hsrc A E B H
        i sign j alpha ha word hw direction
      src.count ≤ H.rawSourceCount ∧
      ∀ q : Fin src.count, ∃ s : PacketSourceIndex B.toUniformPacketBounds,
        s.member = i ∧ s.sign = sign ∧ s.band = j ∧
        HEq (src.source q).mechanism s.term.mechanism ∧
        (src.source q).cost = s.term.cost ∧
        (src.source q).costLower = s.term.costLower ∧
        (src.source q).precision = lambda * s.term.precision ∧
        (1 / 2 : ℝ) * s.term.precision ≤ (src.source q).precision ∧
        (1 / 2 : ℝ) * s.term.costLower ≤ (src.source q).costLower ∧
        H.rawSourcePrecision ≤ (src.source q).precision ∧
        B.sourcePrecision ≤ (src.source q).costLower ∧
        (src.source q).prefactor ≤ H.C_raw ∧
        B.joinReserve * (s.term.precision * s.term.costLower) ≤
          reserve * ((src.source q).precision * (src.source q).costLower) ∧
        ∀ z ∈ ((A.test i).geometry.room sign j).domain,
          (⟨B.threshold.comparisons ++ H.rawThreshold.comparisons⟩ : RateThreshold m).Ready
            (A.test i).path z.re → (src.source q).value z ≠ 0 → z ∈ s.active := by
  intro lambda reserve
  have hB_pos := B.joinReserve_positive
  have hB_lt_one := B.joinReserve_lt_one
  have hH_base := H.joinReserve_base
  have hH_lt_one := H.joinReserve_lt_one
  have hlambda_pos : 0 < lambda := by
    dsimp only [lambda]
    linarith [hB_pos]
  have hB_lt_lambda : B.joinReserve < lambda := by
    dsimp only [lambda]
    linarith [hB_lt_one]
  have hdiv_lt_one : B.joinReserve / lambda < 1 := by
    rwa [div_lt_one hlambda_pos]
  have hH_pos : 0 < H.joinReserve := lt_of_lt_of_le hB_pos hH_base
  have hres_pos : 0 < reserve := lt_of_lt_of_le hH_pos (le_max_left _ _)
  have hres_lt_one : reserve < 1 := max_lt hH_lt_one hdiv_lt_one
  have hB_le_res : B.joinReserve ≤ reserve := le_trans hH_base (le_max_left _ _)
  refine ⟨hres_pos, hres_lt_one, hB_le_res, ?_⟩
  intro i sign j alpha ha word hw direction src
  let hreq : RequestedSourceObject (displayedMergeRequest F C gamma scaleCoeff scaleRep R W)
      sign j (.raw sign ⟨j.castSucc, alpha⟩ :
        PacketAtom (displayedCore F C gamma scaleCoeff scaleRep)) := Or.inl ⟨alpha, rfl, ha⟩
  let dec := H.rawSources i sign j sign ⟨j.castSucc, alpha⟩ hreq word hw direction
  have hcount : src.count ≤ H.rawSourceCount :=
    H.rawSource_count i sign j sign ⟨j.castSucc, alpha⟩ hreq word hw direction
  refine ⟨hcount, ?_⟩
  intro q
  let out := dec.source q
  let origin := H.origin i sign j sign ⟨j.castSucc, alpha⟩ hreq word hw direction q
  have hsrc_eq : src.source q = displayedSourcePullbackOfOrigin
      (displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R W hsrc) rfl
      A E B.toUniformPacketBounds i sign j out origin := rfl
  have htheta : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hthetaLambda : (1 / 2 : ℝ) ≤ lambda := by
    dsimp only [lambda]
    linarith [hB_pos]
  obtain ⟨s, _, hmem, hsign, hband, hmech, hcost, hcostLower, hprec,
      htheta_prec, htheta_costLower, _, hactive⟩ :=
    displayedSourcePullbackOfOrigin_source_factors
      (displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R W hsrc) rfl
      A E B.toUniformPacketBounds i sign j out origin (1 / 2) htheta hthetaLambda
  have hmech_src : HEq (src.source q).mechanism s.term.mechanism := by
    rw [hsrc_eq]
    exact hmech
  have hcost_src : (src.source q).cost = s.term.cost := by
    rw [hsrc_eq]
    exact hcost
  have hcostLower_src : (src.source q).costLower = s.term.costLower := by
    rw [hsrc_eq]
    exact hcostLower
  have hprec_src : (src.source q).precision = lambda * s.term.precision := by
    rw [hsrc_eq]
    exact hprec
  have htheta_prec_src : (1 / 2 : ℝ) * s.term.precision ≤ (src.source q).precision := by
    rw [hsrc_eq]
    exact htheta_prec
  have htheta_costLower_src : (1 / 2 : ℝ) * s.term.costLower ≤ (src.source q).costLower := by
    rw [hsrc_eq]
    exact htheta_costLower
  have hprec_raw : H.rawSourcePrecision ≤ (src.source q).precision := by
    rw [hsrc_eq, displayedSourcePullbackOfOrigin_precision
      (displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R W hsrc) rfl
      A E B.toUniformPacketBounds i sign j out origin]
    exact H.rawSource_precision i sign j sign ⟨j.castSucc, alpha⟩ hreq word hw direction q
  have hcost_raw : B.sourcePrecision ≤ (src.source q).costLower := by
    rw [hcostLower_src]
    exact B.toUniformPacketBounds.source_cost_lower s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction s.index
  have hpref_raw : (src.source q).prefactor ≤ H.C_raw := by
    rw [hsrc_eq, displayedSourcePullbackOfOrigin_prefactor
      (displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R W hsrc) rfl
      A E B.toUniformPacketBounds i sign j out origin]
    exact H.rawSource_prefactor i sign j sign ⟨j.castSucc, alpha⟩ hreq word hw direction q
  have hjoin_le : B.joinReserve * (s.term.precision * s.term.costLower) ≤
      reserve * ((src.source q).precision * (src.source q).costLower) := by
    have hpos_prec : 0 ≤ s.term.precision := le_of_lt s.term.precision_positive
    have hpos_lower : 0 ≤ s.term.costLower := le_of_lt s.term.costLower_positive
    have hpos_prod : 0 ≤ s.term.precision * s.term.costLower := mul_nonneg hpos_prec hpos_lower
    have hreserve_lambda : B.joinReserve ≤ reserve * lambda := by
      have hdiv_le : B.joinReserve / lambda ≤ reserve := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hdiv_le (le_of_lt hlambda_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hlambda_pos)] at hmul
      exact hmul
    have hprod_le := mul_le_mul_of_nonneg_right hreserve_lambda hpos_prod
    rw [hprec_src, hcostLower_src]
    calc B.joinReserve * (s.term.precision * s.term.costLower)
      ≤ (reserve * lambda) * (s.term.precision * s.term.costLower) := hprod_le
      _ = reserve * ((lambda * s.term.precision) * s.term.costLower) := by ring
  have hactive_src : ∀ z ∈ ((A.test i).geometry.room sign j).domain,
      (⟨B.threshold.comparisons ++ H.rawThreshold.comparisons⟩ : RateThreshold m).Ready
        (A.test i).path z.re → (src.source q).value z ≠ 0 → z ∈ s.active := by
    rw [hsrc_eq]
    exact hactive
  exact ⟨s, hmem, hsign, hband, hmech_src, hcost_src, hcostLower_src, hprec_src,
    htheta_prec_src, htheta_costLower_src, hprec_raw, hcost_raw, hpref_raw, hjoin_le, hactive_src⟩

end Hilbert16.IndependentDerivatives
