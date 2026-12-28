import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.Pending.OverlayMonoLeft
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyOccurrenceCoverage
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
/-!
# Differentiated bounds of the polynomial packet from its base

The polynomial evaluations keep every background object of the base
evaluation, so the background-side bounds, sources and transitions are the
base ones. The polynomial raws contribute their growth, their transition
remainders at the source truncation of the output tree, and their source
decompositions.
Source: 04-calculus.tex:245–313,407–452.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

theorem polyToBaseFormula_backgroundLabelTransition (A : PacketTuple C s)
    (p : PacketPolynomial s) (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) :
    polyToBaseFormula A p (PacketFormula.backgroundLabelTransition l sign j α terms) =
      PacketFormula.backgroundLabelTransition l sign j α terms := by
  simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg,
    polyToBaseFormula, polyToBaseAtom, polyToBaseFormula_sum, List.map_map]
  rfl

theorem polyIsNonRawFormula_backgroundLabelTransition (A : PacketTuple C s)
    (p : PacketPolynomial s) (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) :
    PolyIsNonRawFormula
      (PacketFormula.backgroundLabelTransition
        (C := polyOrdinaryTerminalCore A p) l sign j α terms) := by
  refine ⟨trivial, trivial, ?_⟩
  apply polyIsNonRawFormula_sum
  intro f hf
  rcases List.mem_map.mp hf with ⟨a, _, rfl⟩
  exact ⟨⟨trivial, trivial⟩, trivial⟩

/-- The polynomial evaluation before forgetting the transition closure. -/
abbrev polyClosureEvaluation (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} (h : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) :=
  let Rc := polyTransitionClosure A p R
  let S := polyOrdinarySourceRequest A p Rc
  let prep := commonSourcePreparation { A with evaluationMap := evalMap } S
  let hSQ := prep.refines.trans h
  let hOS := PacketRequest.overlay_refines_right hSQ
  polyOrdinaryEvaluationOn A p Rc
    (PacketRequest.overlay_mono_left Q (polyOrdinarySourceRequest_refines A p Rc))
    Set.Subset.rfl (fun _ hx => hx) Set.Subset.rfl (fun _ hx => hx) hSQ.2.2.2.2.2.2.2.2.2.2.2.2.1
    (T.weaken hOS) (E.weaken hOS)
    (fun i => (evalMap i).evaluateOn S Q ((prep.source i).trans h) T E)
    (fun i => (evalMap i).evaluateOn_lift S Q ((prep.source i).trans h) T E)

/-- Parents of the requested transitions lie in the polynomial domains. -/
theorem polyEvalOfBase_parent_domain (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} (h : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) {z : ℂ} (hz : z ∈
    (T.geometry.room t.sign t.band).belowSide)
    (reads : PolyOperandReadsAt A evalMap p R Q h E z) :
    z ∈
      (polyEvalOfBase A evalMap p h E).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ :=
  polyEvalOfBase_main A evalMap p h E reads
    (Or.inl ⟨t.band, t.prefixValues, rfl,
      Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem ht)), hz⟩)

/-- Children of the source truncations of the requested transitions lie in the
polynomial domains on the fringe. -/
theorem polyEvalOfBase_child_domain (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} (h : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) {c : ℝ}
    (hc : c ∈ (sourcePrefixTruncation (polyOrdinaryTerminalCore A p).tree t.sign t.band
      t.prefixValues t.budget).terms)
    {z : ℂ} (hz : z ∈ (T.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p R Q h E z) :
    z ∈ (polyEvalOfBase A evalMap p h E).domain t.sign
        (PacketLabel.child t.band t.prefixValues c) := by
  let v : PacketDomainUse m :=
    ⟨t.sign, PacketLabel.child t.band t.prefixValues c, none, t.band, .fringe⟩
  have hv : v ∈ (polyTransitionClosure A p R).domainUses :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht,
      List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩⟩)
  exact polyEvalOfBase_main A evalMap p h E reads
    (Or.inr ⟨v, hv, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩)

/-- Base background-label transitions are polynomial background-label transitions. -/
def polyBackgroundLabelTransitionOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (H_thresh : RateThreshold m)
    {C0 : ℝ} (hC0 : B_base.constant ≤ C0)
    (hReady : ∀ (i : ι) (z : ℂ),
      H_thresh.Ready (A_base.test i).path z.re →
        B_base.threshold.Ready (A_base.test i).path z.re)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (t : TransitionRequest m)
    (ht : t ∈ (R.overlay Q).transitions)
    (hα : α ≠ 0)
    (hreq : RequestedBackgroundTransition (R.overlay Q)
      l sign j α t) :
    UniformBackgroundLabelTransition
      (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
      (fun i => polyEvalOfBase A evalMap p h_src (E_base i))
      l sign j α t.budget H_thresh C0 :=
  let hWQ := polyOverlay_refines_right A evalMap p h_src
  let T_bg := B_base.background_label_transition l sign j α t (hWQ.2.2.2.2.2.2.1 t ht) hα
    (by
      obtain ⟨hmt, u, hu, hs, hb, hl⟩ := hreq
      exact ⟨hmt, u, hWQ.2.2.2.1 u hu, hs, hb, hl⟩)
  { truncation := T_bg.truncation
    truncation_terms := T_bg.truncation_terms
    evaluation := fun i =>
      polyFormulaEvaluationOfBase A evalMap p h_src (E_base i)
        (polyIsNonRawFormula_backgroundLabelTransition A p l sign j α
          T_bg.truncation.terms.toList)
        (polyToBaseFormula_backgroundLabelTransition A p
          l sign j α T_bg.truncation.terms.toList)
        ((T_bg.evaluation i).restrict (fun z hz =>
          ⟨(A_base.test i).weaken_fringe_subset hWQ hz.1, hz.2.1, hReady i z hz.2.2⟩))
    estimate := fun i word hw z hz =>
      (T_bg.estimate i word (hWQ.2.2.1 hw) z
        ⟨(A_base.test i).weaken_fringe_subset hWQ hz.1, hz.2.1, hReady i z hz.2.2⟩).trans
        (mul_le_mul_of_nonneg_right hC0 (Real.exp_nonneg _)) }

/-- Raw-side input for `polyDifferentiatedBoundsOfBase`. Every background-side
field, the threshold merging and the constant selection come from the base
bounds; background and background-raw source decompositions are the base ones
(`polyOutOutputSources`). The polynomial raws need their growth, their
transition remainders at the source truncation of the output tree, and their
source decompositions with uniform constants and loss conditions. -/
structure PolyRawInput (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (_h_src : (polyPrepReq A evalMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) where
  rawThreshold : RateThreshold m
  rawThreshold_expressions : ∀ e ∈ rawThreshold.comparisons,
    ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1
  /-- All operands of the finite preparation are read at the same time,
  including the backward segment. Source: 03-separation.tex:91–147 and
  04-calculus.tex:46–77,95–109,245–313. -/
  operandCoverage : ∀ i (z : ℂ), (A_base.test i).InWindow rawThreshold z.re →
    PolyOperandReadsAt A evalMap p R Q _h_src (E_base i) z
  C_raw : ℝ
  /-- Raw growth of each requested occurrence of a polynomial label, after any requested independent derivatives, on the band
  room with the entering term (04-calculus.tex:101–109,288–306). -/
  raw_growth :
    ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
      ∀ word ∈ (R.overlay Q).derivatives,
      ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room sign j).belowSide →
      B_base.threshold.Ready (A_base.test i).path z.re →
      (A_base.test i).InWindow rawThreshold z.re →
      (A_base.test i).MainDemandAt (R.overlay Q) sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((polyEvalOfBase A evalMap p _h_src (E_base i)).raw
        sign ⟨j.castSucc, α⟩).jet word z) ≤
        C_raw * (((A_base.test i).geometry.determination sign j).scale j z).re +
          C_raw * (A_base.test i).path.enteringExceptional j
  /-- The improvement on the band's own fringe, without the entering term. -/
  raw_side_growth :
    ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
      ∀ word ∈ (R.overlay Q).derivatives,
      ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room sign j).fringe →
      B_base.threshold.Ready (A_base.test i).path z.re →
      (A_base.test i).InWindow rawThreshold z.re →
      (A_base.test i).MainDemandAt (R.overlay Q) sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((polyEvalOfBase A evalMap p _h_src (E_base i)).raw
        sign ⟨j.castSucc, α⟩).jet word z) ≤
        C_raw * (((A_base.test i).geometry.determination sign j).scale j z).re
  /-- Every safe column of the base is a safe column of the polynomial raws. -/
  raw_column_growth :
    ∀ (i : ι) (u : ℝ), SafeColumn (E_base i) B_base.threshold B_base.constant u →
      (∀ sign (j : Fin m) (α : Space j.val),
        ∀ word ∈ (R.overlay Q).derivatives, ∀ z,
        z ∈ ((A_base.test i).geometry.room sign j).belowSide → z.re = u →
        B_base.threshold.Ready (A_base.test i).path z.re →
        (A_base.test i).InWindow rawThreshold z.re →
        (A_base.test i).MainDemandAt (R.overlay Q) sign ⟨j.castSucc, α⟩ z →
        logPlusNorm (((polyEvalOfBase A evalMap p _h_src (E_base i)).raw
          sign ⟨j.castSucc, α⟩).jet word z) ≤
          C_raw * (((A_base.test i).geometry.determination sign j).scale j z).re) ∧
      (∀ sign (j : Fin m) (h : 0 < j.val) (α : Space j.val),
        (A_base.test i).path.scale j u /
            Real.rpow ((A_base.test i).path.referenceLog j u)
              ((A_base.test i).geometry.sidePower + 3) <
          (A_base.test i).path.enteringExceptional j →
        ∀ word ∈ (R.overlay Q).derivatives, ∀ z,
        z ∈ ((A_base.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ ((A_base.test i).geometry.room sign j).domain →
        B_base.threshold.Ready (A_base.test i).path z.re →
        (A_base.test i).InWindow rawThreshold z.re →
        (A_base.test i).MainDemandAt (R.overlay Q) sign ⟨j.castSucc, α⟩ z →
        |(A_base.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
          (A_base.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
            (R.overlay Q).collarWindowConstant *
              Real.log (2 + (A_base.test i).path.enteringExceptional j) →
        logPlusNorm (((polyEvalOfBase A evalMap p _h_src (E_base i)).raw
          sign ⟨j.castSucc, α⟩).jet word z) ≤
          C_raw * (((A_base.test i).geometry.determination sign j).scale j z).re)
  C_tr : ℝ
  /-- The differentiated transition remainder of every requested transition, at
  the plan truncation: the Taylor remainder of the band expansion
  (04-calculus.tex:288–354). -/
  transition_bound :
    ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions) (i : ι)
      (word : List (ComplexDerivativeSlot (n + k))),
      word ∈ (R.overlay Q).derivatives →
      ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
      B_base.threshold.Ready (A_base.test i).path z.re →
      (A_base.test i).InWindow rawThreshold z.re →
      ‖transitionRemainderJet (polyEvalOfBase A evalMap p _h_src (E_base i))
        t (sourcePrefixTruncation ((polyOrdinaryTerminalCore A p).tree) t.sign t.band t.prefixValues
          t.budget).terms
        word z‖ ≤
        C_tr * Real.exp (-t.budget *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)
  /-- Raw defects are finite sums of supported sources. On the first band this
  is the empty sum; on later bands the band monomial's defects pull back the
  base background defects through the actual chain rule (04-calculus.tex:407–452). -/
  rawSources : ∀ (i : ι) (sign : Bool) (j : Fin m) (s : Bool) (α : PacketLabel m),
    RequestedSourceObject (R.overlay Q) sign j
      (PacketAtom.raw s α : PacketAtom (polyOrdinaryTerminalCore A p)) →
    ∀ word ∈ (R.overlay Q).derivatives,
    ∀ direction : DefectDirection (n + k),
    SourceDecomposition (polyEvalOfBase A evalMap p _h_src (E_base i))
      sign j (PacketAtom.raw s α) word direction rawThreshold
  rawSourceCount : ℕ
  rawSource_count : ∀ i sign j s α ha word hw direction,
    (rawSources i sign j s α ha word hw direction).count ≤ rawSourceCount
  rawSourcePrecision : ℝ
  rawSourcePrecision_positive : 0 < rawSourcePrecision
  rawSource_precision : ∀ i sign j s α ha word hw direction q,
    rawSourcePrecision ≤ ((rawSources i sign j s α ha word hw direction).source q).precision
  rawSource_cost_lower : ∀ i sign j s α ha word hw direction q,
    rawSourcePrecision ≤ ((rawSources i sign j s α ha word hw direction).source q).costLower
  rawSource_prefactor : ∀ i sign j s α ha word hw direction q,
    ((rawSources i sign j s α ha word hw direction).source q).prefactor ≤ C_raw
  /-- One nonnegative affine pair transports both cutoff and later-join
  losses, before every numerical loss level (04-calculus.tex:305–310,407–429). -/
  lossFactor : ℝ
  lossOffset : ℝ
  lossFactor_nonnegative : 0 ≤ lossFactor
  lossOffset_nonnegative : 0 ≤ lossOffset
  raw_loss : PolyRawLoss A evalMap p _h_src A_base E_base B_base lossFactor lossOffset
  raw_join_loss : PolyRawJoinLoss A evalMap p _h_src A_base E_base B_base lossFactor lossOffset
  /-- The join reserve of the polynomial bounds, at least the base reserve. -/
  joinReserve : ℝ
  joinReserve_base : B_base.joinReserve ≤ joinReserve
  joinReserve_lt_one : joinReserve < 1
  /-- A common numerical event for the same fixed raw sources, including
  cost largeness for cutoff and join sources (04-calculus.tex:407–452). -/
  rawSource_losses : ∀ epsilon : ℝ, 0 < epsilon →
    EventuallyInFamilyThreshold A_base (fun K cut =>
      0 ≤ K ∧
      ((∀ e ∈ rawThreshold.comparisons, e ∈ cut.comparisons) →
        (∀ e ∈ B_base.threshold.comparisons, e ∈ cut.comparisons) →
        ∀ i sign j s α ha word hw direction q,
          PolyTermLosses A evalMap p _h_src A_base E_base i (.raw s α)
            ((rawSources i sign j s α ha word hw direction).source q)
            epsilon K B_base.joinWeight joinReserve cut))
  /-- Every raw cutoff source lies in a base cutoff source of the same member,
  sign and band, with the same cost (04-calculus.tex:305–310,407–452). -/
  rawSource_base : ∀ i sign j s α ha word hw direction q,
    ((rawSources i sign j s α ha word hw direction).source q).mechanism.joinIndex = none →
    ∃ s_b : PacketSourceIndex B_base.toUniformPacketBounds,
      s_b.term.mechanism.joinIndex = none ∧ s_b.member = i ∧ s_b.sign = sign ∧ s_b.band = j ∧
      ∀ z ∈ ((A_base.test i).geometry.room sign j).domain,
        rawThreshold.Ready (A_base.test i).path z.re →
        ((rawSources i sign j s α ha word hw direction).source q).value z ≠ 0 →
        z ∈ s_b.active ∧
          ((rawSources i sign j s α ha word hw direction).source q).cost z = s_b.term.cost z
  /-- Every raw join source lies in a base join source of the same member, sign,
  band and join index, and keeps the reserved part of its join precision: the
  base join weight was paid when that join was chosen, and the factor losses at
  the join are absorbed afterwards (03-separation.tex:192–200;
  04-calculus.tex:416–424). -/
  rawSource_join_base : ∀ i sign j s α ha word hw direction q (j' : Fin m),
    ((rawSources i sign j s α ha word hw direction).source q).mechanism.joinIndex = some j' →
    ∃ s_b : PacketSourceIndex B_base.toUniformPacketBounds,
      s_b.term.mechanism.joinIndex = some j' ∧ s_b.member = i ∧ s_b.sign = sign ∧ s_b.band = j ∧
      B_base.joinReserve * (s_b.term.precision * s_b.term.costLower) ≤
        joinReserve * (((rawSources i sign j s α ha word hw direction).source q).precision *
          ((rawSources i sign j s α ha word hw direction).source q).costLower) ∧
      ∀ z ∈ ((A_base.test i).geometry.room sign j).domain,
        rawThreshold.Ready (A_base.test i).path z.re →
        ((rawSources i sign j s α ha word hw direction).source q).value z ≠ 0 → z ∈ s_b.active

/-- A base safe column serves the same inputs over the working window
of the product, with all used background occurrences carried through.
Source: 03-separation.tex:91–172 and 04-calculus.tex:95–109,245–313. -/
theorem polySafeColumnOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (H : PolyRawInput A evalMap p h_src ι A_base E_base B_base)
    (i : ι) (u : ℝ) (hcol_base : SafeColumn (E_base i) B_base.threshold B_base.constant u) :
    SafeColumn (polyEvalOfBase A evalMap p h_src (E_base i))
      (polyMergedThreshold B_base H.rawThreshold) (max (max B_base.constant H.C_raw) H.C_tr) u := by
  let hWQ := polyOverlay_refines_right A evalMap p h_src
  let A_t := A_base.weaken hWQ rfl
  let C0 : ℝ := max (max B_base.constant H.C_raw) H.C_tr
  have hbase_le : B_base.constant ≤ C0 :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hraw_le : H.C_raw ≤ C0 :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hreq_bg : ∀ sign j α l,
      RequestedBackgroundLabel (R.overlay Q) sign j α l →
        RequestedBackgroundLabel Q sign j α l := by
    rintro sign j α l ⟨u, hu, hs, hb, hl⟩
    exact ⟨u, hWQ.2.2.2.1 u hu, hs, hb, hl⟩
  have pull {i : ι} {sign : Bool} {l : Fin m} {α : PacketLabel m} {z : ℂ}
      (h : (A_t.test i).BackgroundDemandAt (R.overlay Q) l sign α z) :
      (A_base.test i).BackgroundDemandAt Q l sign α z := by
    obtain ⟨v, hv, hs, hb, he, ho, hz⟩ := h
    exact ⟨v, hWQ.2.2.2.1 v hv, hs, hb, he, ho,
      (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hz⟩
  obtain ⟨hcolg, hcole⟩ := H.raw_column_growth i u hcol_base
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign j α word hw z hz hzu hr use
    exact (hcolg sign j α word hw z
      ((A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz) hzu
      (polyMergedThreshold_ready_base B_base H.rawThreshold hr.2)
      ⟨hr.1, polyMergedThreshold_ready_raw B_base H.rawThreshold hr.2⟩
      (PacketTest.mainDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hWQ) use)).trans
      (mul_le_mul_of_nonneg_right hraw_le
        (packetTestScale_nonneg (A_t.test i) sign j z (BandRoom.belowSide_subset_domain _ hz)))
  · intro sign j hj α hineq word hw z hzc hzdom hr use hwin
    exact (hcole sign j hj α hineq word hw z
      ((A_base.test i).weaken_collar_subset hWQ hzc)
      ((A_base.test i).weaken_domain_subset hWQ hzdom)
      (polyMergedThreshold_ready_base B_base H.rawThreshold hr.2)
      ⟨hr.1, polyMergedThreshold_ready_raw B_base H.rawThreshold hr.2⟩
      (PacketTest.mainDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hWQ) use) hwin).trans
      (mul_le_mul_of_nonneg_right hraw_le
        (packetTestScale_nonneg (A_t.test i) sign j z hzdom))
  · intro sign j α l hreq word hw z hz hzu hr use
    have h1 := hcol_base.background_growth sign j α l (hreq_bg sign j α l hreq)
      word (hWQ.2.2.1 hw) z
      ((A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz) hzu
      ⟨hr.1, polyMergedThreshold_ready_base B_base H.rawThreshold hr.2⟩ (pull use)
    have hscale_pos := (A_t.test i).geometry.scale_re_positive le_rfl (BandRoom.belowSide_subset_domain _ hz)
    exact h1.trans (mul_le_mul_of_nonneg_right hbase_le (le_of_lt hscale_pos))
  · intro sign j h α l hreq hineq word hw z hzcol hzdom hr use hwin
    have h1 := hcol_base.background_entering sign j h α l (hreq_bg sign j α l hreq)
      hineq word (hWQ.2.2.1 hw) z
      ((A_base.test i).weaken_collar_subset hWQ hzcol)
      ((A_base.test i).weaken_domain_subset hWQ hzdom)
      ⟨hr.1, polyMergedThreshold_ready_base B_base H.rawThreshold hr.2⟩ (pull use) hwin
    have hscale_pos := (A_t.test i).geometry.scale_re_positive le_rfl hzdom
    exact h1.trans (mul_le_mul_of_nonneg_right hbase_le (le_of_lt hscale_pos))

/-- The polynomial source witness, growth bounds, thresholds and precision
reserves, before assigning differentiated loss bounds. The supported source
lists retain their original values, costs and prefactors.
Source: 04-calculus.tex:245–313,407–452. -/
abbrev polyUniformBoundsOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (H : PolyRawInput A evalMap p h_src ι A_base E_base B_base) :
    UniformPacketBounds
      (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
      (fun i => polyEvalOfBase A evalMap p h_src (E_base i)) :=
  let hWQ := polyOverlay_refines_right A evalMap p h_src
  let A_t := A_base.weaken hWQ rfl
  have rooms (i : ι) (sign : Bool) (j : Fin m) :
      (A_t.test i).geometry.room sign j = (A_base.test i).geometry.room sign j :=
    (A_base.test i).weaken_room_of_backstep hWQ rfl sign j
  have starts (i : ι) : (A_t.test i).geometry.commonStart = (A_base.test i).geometry.commonStart :=
    (A_base.test i).weaken_commonStart_of_backstep hWQ rfl
  let E := fun i => polyEvalOfBase A evalMap p h_src (E_base i)
  let T_merged := polyMergedThreshold B_base H.rawThreshold
  let C0 : ℝ := max (max B_base.constant H.C_raw) H.C_tr
  have hbase_le : B_base.constant ≤ C0 :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hraw_le : H.C_raw ≤ C0 :=
    (le_max_right _ _).trans (le_max_left _ _)
  have htr_le : H.C_tr ≤ C0 := le_max_right _ _
  have hC0_pos : 0 < C0 := lt_of_lt_of_le B_base.constant_positive hbase_le
  have hC0_nn : 0 ≤ C0 := le_of_lt hC0_pos
  have hent : ∀ (i : ι) (j : Fin m), 0 ≤ (A_t.test i).path.enteringExceptional j :=
    fun i j => (A_t.test i).path.enteringExceptional_nonnegative j
  have hreq_bg : ∀ sign j α l,
      RequestedBackgroundLabel (R.overlay Q) sign j α l →
        RequestedBackgroundLabel Q sign j α l := by
    rintro sign j α l ⟨u, hu, hs, hb, hl⟩
    exact ⟨u, hWQ.2.2.2.1 u hu, hs, hb, hl⟩
  have pull {i : ι} {sign : Bool} {l : Fin m} {α : PacketLabel m} {z : ℂ}
      (h : (A_t.test i).BackgroundDemandAt (R.overlay Q) l sign α z) :
      (A_base.test i).BackgroundDemandAt Q l sign α z := by
    obtain ⟨v, hv, hs, hb, he, ho, hz⟩ := h
    exact ⟨v, hWQ.2.2.2.1 v hv, hs, hb, he, ho,
      (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hz⟩
  have reads : ∀ i (z : ℂ), (A_t.test i).InWindow T_merged z.re →
      PolyOperandReadsAt A evalMap p R Q h_src (E_base i) z :=
    fun i z hz => H.operandCoverage i z ⟨hz.1, polyMergedThreshold_ready_raw B_base H.rawThreshold hz.2⟩
  let U : UniformPacketBounds A_t E :=
    { constant := C0
      constant_positive := hC0_pos
      threshold := T_merged
      threshold_expressions := fun e he => by
        rcases List.mem_append.mp he with he | he
        · exact B_base.threshold_expressions e he
        · exact H.rawThreshold_expressions e he
      coverage := fun i z hz => polyEvalOfBase_coverAt A evalMap p h_src (E_base i)
        (reads i z hz) (B_base.coverage i z ⟨hz.1, polyMergedThreshold_ready_base B_base H.rawThreshold hz.2⟩)
      comparisons_diverge := fun i e he => by
        rcases List.mem_append.mp he with he | he
        · exact B_base.comparisons_diverge i e he
        · obtain ⟨t, ht, hteq⟩ := H.rawThreshold_expressions e he
          rw [hteq]
          exact A_base.comparisons_diverge i t ht
      raw_growth := fun i sign j α word hw z hz =>
        (H.raw_growth i sign j α word hw z
          ((A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz.1.1)
          (polyMergedThreshold_ready_base B_base H.rawThreshold hz.1.2.2)
          ⟨hz.1.2.1, polyMergedThreshold_ready_raw B_base H.rawThreshold hz.1.2.2⟩
          (PacketTest.mainDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hWQ) hz.2)).trans
        (add_le_add
          (mul_le_mul_of_nonneg_right hraw_le (packetTestScale_nonneg (A_t.test i) sign j z hz.1.1.1))
          (mul_le_mul_of_nonneg_right hraw_le (hent i j)))
      side_growth := fun i sign j α word hw z hz use =>
        (H.raw_side_growth i sign j α word hw z
          ((A_base.test i).weaken_fringe_subset hWQ hz.1)
          (polyMergedThreshold_ready_base B_base H.rawThreshold hz.2.2)
          ⟨hz.2.1, polyMergedThreshold_ready_raw B_base H.rawThreshold hz.2.2⟩
          (PacketTest.mainDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hWQ) use)).trans
        (mul_le_mul_of_nonneg_right hraw_le
          (packetTestScale_nonneg (A_t.test i) sign j z hz.1.1))
      background_raw_growth := fun i sign j α l hreq word hw z hz hr use => by
        have h1 := B_base.background_raw_growth i sign j α l (hreq_bg sign j α l hreq)
          word (hWQ.2.2.1 hw) z (by simp only [rooms] at hz; exact hz)
          ⟨hr.1,polyMergedThreshold_ready_base B_base H.rawThreshold hr.2⟩ (pull use)
        have hscale_pos := (A_t.test i).geometry.scale_re_positive le_rfl (BandRoom.belowSide_subset_domain _ hz)
        have h2 : B_base.constant * (((A_t.test i).geometry.determination sign j).scale j z).re ≤
            C0 * (((A_t.test i).geometry.determination sign j).scale j z).re :=
          mul_le_mul_of_nonneg_right hbase_le (le_of_lt hscale_pos)
        have h3 : B_base.constant * (A_t.test i).path.enteringExceptional j ≤
            C0 * (A_t.test i).path.enteringExceptional j :=
          mul_le_mul_of_nonneg_right hbase_le
            ((A_t.test i).path.enteringExceptional_nonnegative j)
        exact h1.trans (add_le_add h2 h3)
      background_raw_side := fun i sign j α l hreq word hw z hz hr use => by
        have h1 := B_base.background_raw_side i sign j α l (hreq_bg sign j α l hreq)
          word (hWQ.2.2.1 hw) z (by simp only [rooms] at hz; exact hz)
          ⟨hr.1,polyMergedThreshold_ready_base B_base H.rawThreshold hr.2⟩ (pull use)
        have hscale_pos := (A_t.test i).geometry.scale_re_positive le_rfl hz.1
        exact h1.trans (mul_le_mul_of_nonneg_right hbase_le (le_of_lt hscale_pos))
      background_jets := by
        obtain ⟨Kb, hKb⟩ := B_base.background_jets
        exact ⟨Kb, fun i sign j l word hw z hz hr => hKb i sign j l word (hWQ.2.2.1 hw) z (by simp only [rooms] at hz; exact hz)
          (polyMergedThreshold_ready_base B_base H.rawThreshold hr)⟩
      safe_columns := fun i a ha hready => by
        obtain ⟨u, hu_mem, hcol_base⟩ := B_base.safe_columns i a (by rwa [starts] at ha)
          (fun u hu => polyMergedThreshold_ready_base B_base H.rawThreshold (hready u hu))
        exact ⟨u, hu_mem, polySafeColumnOfBase A evalMap p h_src ι A_base E_base B_base H i u hcol_base⟩
      transition := fun t ht =>
        let T_tr := sourcePrefixTruncation ((polyOrdinaryTerminalCore A p).tree) t.sign t.band
          t.prefixValues t.budget
        { truncation := T_tr
          truncation_terms := fun a ha => (T_tr.exact_terms a).mp ha |>.2
          evaluation := fun i =>
            transitionFormulaEvaluationOn (E i) t T_tr.terms (fun _ hz => hz.1)
              (fun z hz => polyEvalOfBase_parent_domain A evalMap p h_src (E_base i) ht
                (BandRoom.fringe_subset_belowSide _ ((A_base.test i).weaken_fringe_subset hWQ hz.1)) (reads i z hz.2))
              (fun c hc z hz => polyEvalOfBase_child_domain A evalMap p h_src (E_base i) ht hc
                ((A_base.test i).weaken_fringe_subset hWQ hz.1) (reads i z hz.2))
          estimate := fun i word hw z hz => by
            change ‖transitionRemainderJet (E i) t T_tr.terms word z‖ ≤ _
            exact (H.transition_bound t ht i word hw z ((A_base.test i).weaken_fringe_subset hWQ hz.1)
              (polyMergedThreshold_ready_base B_base H.rawThreshold hz.2.2)
              ⟨hz.2.1, polyMergedThreshold_ready_raw B_base H.rawThreshold hz.2.2⟩).trans
              (mul_le_mul_of_nonneg_right htr_le (Real.exp_nonneg _)) }
      joinPrecision := B_base.joinPrecision
      joinPrecision_positive := B_base.joinPrecision_positive
      fringePrecision := B_base.fringePrecision
      fringePrecision_positive := B_base.fringePrecision_positive
      background_join := fun i sign j h l z hz hr =>
        (B_base.background_join i sign j h l z (by simp only [rooms] at hz; exact hz)
          (polyMergedThreshold_ready_base B_base H.rawThreshold hr)).trans
          (mul_le_mul_of_nonneg_right hbase_le (Real.exp_nonneg _))
      background_fringe := fun i sign j h l z hz hr =>
        (B_base.background_fringe i sign j h l z (by simp only [rooms] at hz; exact hz)
          (polyMergedThreshold_ready_base B_base H.rawThreshold hr)).trans
          (mul_le_mul_of_nonneg_right hbase_le (Real.exp_nonneg _))
      sourceCount := max B_base.sourceCount H.rawSourceCount
      sourcePrecision := min B_base.sourcePrecision H.rawSourcePrecision
      sourcePrecision_positive :=
        lt_min B_base.sourcePrecision_positive H.rawSourcePrecision_positive
      sources := fun i sign j a ha word hw direction =>
        polyOutOutputSources A evalMap p h_src A_base E_base B_base
          H.rawThreshold H.rawSources T_merged
          (fun _ _ hr => polyMergedThreshold_ready_base B_base H.rawThreshold hr)
          (fun _ _ hr => polyMergedThreshold_ready_raw B_base H.rawThreshold hr)
          i sign j a ha word hw direction
      source_count := fun i sign j a ha word hw direction => by
        cases a with
        | raw s α =>
          exact (H.rawSource_count i sign j s α ha word hw direction).trans (le_max_right _ _)
        | background s j' l =>
          exact (B_base.source_count i sign j _ _ word _ direction).trans (le_max_left _ _)
        | backgroundRaw l s α =>
          exact (B_base.source_count i sign j _ _ word _ direction).trans (le_max_left _ _)
        | logarithm _ _ _ =>
          exact (polyOutRequested_not_logarithm A evalMap p ha).elim
        | cutoff _ => exact (polyOutRequested_not_cutoff A evalMap p ha).elim
      source_precision := fun i sign j a ha word hw direction q => by
        cases a with
        | raw s α =>
          exact (min_le_right _ _).trans (H.rawSource_precision i sign j s α ha word hw direction q)
        | background s j' l =>
          exact (min_le_left _ _).trans (B_base.source_precision i sign j _ _ word _ direction q)
        | backgroundRaw l s α =>
          exact (min_le_left _ _).trans (B_base.source_precision i sign j _ _ word _ direction q)
        | logarithm _ _ _ =>
          exact (polyOutRequested_not_logarithm A evalMap p ha).elim
        | cutoff _ => exact (polyOutRequested_not_cutoff A evalMap p ha).elim
      source_prefactor := fun i sign j a ha word hw direction q => by
        cases a with
        | raw s α =>
          exact (H.rawSource_prefactor i sign j s α ha word hw direction q).trans hraw_le
        | background s j' l =>
          exact (B_base.source_prefactor i sign j _ _ word _ direction q).trans hbase_le
        | backgroundRaw l s α =>
          exact (B_base.source_prefactor i sign j _ _ word _ direction q).trans hbase_le
        | logarithm _ _ _ =>
          exact (polyOutRequested_not_logarithm A evalMap p ha).elim
        | cutoff _ => exact (polyOutRequested_not_cutoff A evalMap p ha).elim
      source_cost_lower := fun i sign j a ha word hw direction q => by
        cases a with
        | raw s α =>
          exact (min_le_right _ _).trans (H.rawSource_cost_lower i sign j s α ha word hw direction q)
        | background s j' l =>
          exact (min_le_left _ _).trans (B_base.source_cost_lower i sign j _ _ word _ direction q)
        | backgroundRaw l s α =>
          exact (min_le_left _ _).trans (B_base.source_cost_lower i sign j _ _ word _ direction q)
        | logarithm _ _ _ =>
          exact (polyOutRequested_not_logarithm A evalMap p ha).elim
        | cutoff _ => exact (polyOutRequested_not_cutoff A evalMap p ha).elim }
  U

/-- Fixed normalization and join data of the polynomial bounds. Raw join
sources retain the base join and its reserved precision; copied background
sources keep their costs and precision. Source: 03-separation.tex:187–204;
04-calculus.tex:416–429. -/
def polyFixedSourceLossDataOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (H : PolyRawInput A evalMap p h_src ι A_base E_base B_base) :
    FixedSourceLossData
      (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
      (fun i => polyEvalOfBase A evalMap p h_src (E_base i))
      (polyUniformBoundsOfBase A evalMap p h_src ι A_base E_base B_base H) where
  normalization := polyOutNormalization A evalMap p R ι
    (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
    (fun i => polyEvalOfBase A evalMap p h_src (E_base i))
  joinWeight := B_base.joinWeight
  joinWeight_nonnegative := B_base.joinWeight_nonnegative
  joinReserve := H.joinReserve
  joinReserve_positive := lt_of_lt_of_le B_base.joinReserve_positive H.joinReserve_base
  joinReserve_lt_one := H.joinReserve_lt_one
  join_precision_room := by
    rintro ⟨i, sign, j, a, ha, word, hw, direction, q⟩ j₀ hj
    have hWQ := polyOverlay_refines_right A evalMap p h_src
    cases a with
    | raw s α =>
      obtain ⟨s_b, h1, h2, h3, h4, h5, _⟩ :=
        H.rawSource_join_base i sign j s α ha word hw direction q j₀ hj
      cases h2
      cases h3
      cases h4
      exact (B_base.join_precision_room s_b j₀ h1).trans h5
    | background s j' l =>
      let s_b : PacketSourceIndex B_base.toUniformPacketBounds :=
        ⟨i, sign, j, _, polyOutRequested_background A evalMap p ha, word,
          hWQ.2.2.1 hw, direction, q⟩
      have hbase : s_b.term.mechanism.joinIndex = some j₀ := by
        simpa [PacketSourceIndex.term, polyUniformBoundsOfBase, polyOutOutputSources,
          polyOutDecompositionOfBase, polyOutSourceOfBase, polyOutMechanism_joinIndex, s_b] using hj
      exact (B_base.join_precision_room s_b j₀ hbase).trans
        (mul_le_mul_of_nonneg_right H.joinReserve_base
          (mul_pos s_b.term.precision_positive s_b.term.costLower_positive).le)
    | backgroundRaw l s α =>
      let s_b : PacketSourceIndex B_base.toUniformPacketBounds :=
        ⟨i, sign, j, _, polyOutRequested_backgroundRaw A evalMap p h_src ha, word,
          hWQ.2.2.1 hw, direction, q⟩
      have hbase : s_b.term.mechanism.joinIndex = some j₀ := by
        simpa [PacketSourceIndex.term, polyUniformBoundsOfBase, polyOutOutputSources,
          polyOutDecompositionOfBase, polyOutSourceOfBase, polyOutMechanism_joinIndex, s_b] using hj
      exact (B_base.join_precision_room s_b j₀ hbase).trans
        (mul_le_mul_of_nonneg_right H.joinReserve_base
          (mul_pos s_b.term.precision_positive s_b.term.costLower_positive).le)
    | logarithm _ _ _ => exact (polyOutRequested_not_logarithm A evalMap p ha).elim
    | cutoff _ => exact (polyOutRequested_not_cutoff A evalMap p ha).elim

end Hilbert16.PacketCalculus
