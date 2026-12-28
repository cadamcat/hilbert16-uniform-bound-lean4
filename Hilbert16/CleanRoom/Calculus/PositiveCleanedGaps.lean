import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCleanedCut
import Hilbert16.CleanRoom.Calculus.PositiveCutChildren
import Hilbert16.CleanRoom.Calculus.PositiveGaps
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.Retest.FormalArray
/-! # Cleaned transitions and gaps from the deleted negative children

On a reply on the family itself, the cleaned transitions of cuts chosen before the working request and the gaps of the
adjacent zero-prefix raws follow from the bound of the deleted negative children of the planned cuts, once the side
weight is large against the label growth of the kept children at the margin of the cuts.
Source: `03-separation.tex:132–172`; `04-calculus.tex:291–309,494–537,561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {Q R' : PacketRequest m n k b} {P : PlannedPacketRequest C Q} {ι : Type}
  {A : ControlledPacketTests F b P.working ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The deleted negative children of the planned truncations at the zero-prefix transitions of the working request
which a predicate selects, at every band, are exponentially small against the
budget on the owning fringe, in every word of the asking request, at its forward targets of a common far threshold.
Source: `04-calculus.tex:494–537`; `03-separation.tex:222–262`. -/
def NegativeChildrenSmall (P : PlannedPacketRequest C Q) (asked : PacketRequest m n k b)
    (selected : TransitionRequest m → Prop) (O : FlagPacketResponse A seed) : Prop :=
  ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar A H ∧
    ∀ i t (ht : t ∈ P.working.transitions), selected t → t.prefixValues = 0 →
      ∀ word ∈ asked.derivatives, ∀ z, z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe →
      ForwardTarget A H i z →
      ∑ a ∈ (P.truncation t ht).terms.filter (· < 0), ‖transitionChildJet (O.evaluation i) t a word z‖ ≤
        K * Real.exp (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- Deleted children are small at the forward targets beyond the given lead. -/
def NegativeChildrenSmallAfter (P : PlannedPacketRequest C Q) (asked : PacketRequest m n k b)
    (selected : TransitionRequest m → Prop) (O : FlagPacketResponse A seed) (lead : ℝ) : Prop :=
  ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar A H ∧
    ∀ i t (ht : t ∈ P.working.transitions), selected t → t.prefixValues = 0 →
      ∀ word ∈ asked.derivatives, ∀ z, z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe →
      ForwardTarget A H i z → lead ≤ familyLead A i z →
      ∑ a ∈ (P.truncation t ht).terms.filter (· < 0), ‖transitionChildJet (O.evaluation i) t a word z‖ ≤
        K * Real.exp (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- Smallness at all forward targets implies smallness beyond any fixed lead. -/
theorem NegativeChildrenSmall.after {asked : PacketRequest m n k b} {selected : TransitionRequest m → Prop}
    {O : FlagPacketResponse A seed} (negative : NegativeChildrenSmall P asked selected O) (lead : ℝ) :
    NegativeChildrenSmallAfter P asked selected O lead := by
  obtain ⟨K, H, K0, common, small⟩ := negative
  exact ⟨K, H, K0, common, fun i t ht sel hz word hw z fringe target _ => small i t ht sel hz word hw z fringe target⟩

/-- Restrict the transition set without changing the lead or threshold. -/
theorem NegativeChildrenSmallAfter.mono {asked : PacketRequest m n k b} {selected fewer : TransitionRequest m → Prop}
    {O : FlagPacketResponse A seed} {lead : ℝ} (negative : NegativeChildrenSmallAfter P asked selected O lead)
    (subset : ∀ t, fewer t → selected t) : NegativeChildrenSmallAfter P asked fewer O lead := by
  obtain ⟨K, H, K0, common, small⟩ := negative
  exact ⟨K, H, K0, common, fun i t ht sel => small i t ht (subset t sel)⟩

/-- The cleaned transitions of the cuts and the gaps of the adjacent zero-prefix raws on a response, at every band, from the deleted negative children of the planned truncations at its transitions
and at one gap transition of the working request per band, the label growth of the kept children with a side weight
at least `2 (K + 1) / η` at the margin `η` of the cuts and of the positive children of the gap transitions.
Source: `03-separation.tex:132–172`; `04-calculus.tex:291–309,494–537,561–575`. -/
theorem cleanedTransitions_and_gapsAfter (O : FlagPacketResponse A seed)
    (cuts : PlannedCuts P O) (cut : CleanupTruncations C R')
    (transitions : ∀ t ∈ R'.transitions, t ∈ P.working.transitions)
    (contains : ∀ t ht hzero, (P.truncation t (transitions t ht)).terms ⊆ (cut t ht hzero).terms)
    (fit : CleanupTermsFit cut P.working)
    (wordsW : ∀ word ∈ R'.derivatives, word ∈ P.working.derivatives)
    (labels : ∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ P.working.labels)
    (nextUses : ∀ sign (j : Fin m) (h : j.val + 1 < m),
      ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
        backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ P.working.domainUses)
    (coefficients : ∀ sign, closure P.working.ordinary.larger ⊆ (C.coefficient sign 0).domain)
    (agree : EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure P.working.ordinary.larger))
    (forward : ∃ H : RateThreshold m, CommonFar A H ∧ ResponseAtTargets O H)
    (gap : TransitionRequest m → Prop)
    (gapTransitions : ∀ sign (j : Fin m), ∃ t, ∃ _ : t ∈ P.working.transitions,
      gap t ∧ t.sign = sign ∧ t.band = j ∧ t.prefixValues = 0 ∧ 0 < t.budget)
    (gapFit : ∀ t (ht : t ∈ P.working.transitions), gap t → t.prefixValues = 0 →
      ∀ a ∈ (P.truncation t ht).terms, 0 < a → ∀ terminal : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m,
        closure P.working.ordinary.larger ⊆
          (C.coefficient t.sign ((PacketLabel.child t.band t.prefixValues a).terminalExponent terminal)).domain)
    {lead : ℝ} (lead0 : 0 ≤ lead)
    (negative : NegativeChildrenSmallAfter P R' (fun t => t ∈ R'.transitions ∨ gap t) O lead)
    {L : PacketRequest m n k b} {K : ℝ} {HL : RateThreshold m}
    (growth : PacketLabelGrowthAt O.family O.evaluation L HL K)
    (growthReady : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i z, ForwardTarget A H i z → HL.Ready (A.test i).path z.re)
    (words : ∀ word ∈ R'.derivatives, word ∈ L.derivatives)
    (uses : ∀ t (ht : t ∈ R'.transitions) (hzero : t.prefixValues = 0), ∀ a ∈ (cut t ht hzero).terms, 0 ≤ a →
      t.band.val + 1 < m →
      (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
        L.domainUses)
    (gapUses : ∀ t (ht : t ∈ P.working.transitions), gap t → t.prefixValues = 0 →
      ∀ a ∈ (P.truncation t ht).terms, 0 < a → t.band.val + 1 < m →
      (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
        L.domainUses)
    {η : ℝ} (hη : 0 < η)
    (margin : ∀ t (ht : t ∈ R'.transitions) (hzero : t.prefixValues = 0), ∀ a ∈ (cut t ht hzero).terms,
      (0 < a → 4 * η ≤ a) ∧ (t.budget < a → t.budget + 2 * η ≤ a))
    (gapMargin : ∀ t (ht : t ∈ P.working.transitions), gap t → t.prefixValues = 0 →
      ∀ a ∈ (P.truncation t ht).terms, 0 < a → 4 * η ≤ a)
    (side : 2 * (K + 1) / η ≤ P.working.minimumSideWeight) :
    TargetCleanedTransitionsAfter cut lead O ∧ ZeroPrefixGapsOn R' O (fun i z => lead ≤ familyLead A i z) := by
  classical
  -- the kept children of the cuts
  obtain ⟨K', H, hK', common, kept⟩ :=
    keptChildren_bound O forward R'.transitions (fun t ht hzero => (cut t ht hzero).terms) fit growth
      growthReady wordsW words uses hη side
  -- the strictly positive children of the planned truncations of the gap transitions
  let gapTerms : ∀ t ∈ P.working.transitions, t.prefixValues = 0 → Finset ℝ := fun t ht _ =>
    if gap t then (P.truncation t ht).terms.filter (0 < ·) else ∅
  have gapMem (t : TransitionRequest m) (ht : t ∈ P.working.transitions) (hzero : t.prefixValues = 0) (a : ℝ)
      (ha : a ∈ gapTerms t ht hzero) :
      gap t ∧ a ∈ (P.truncation t ht).terms ∧ 0 < a := by
    simp only [gapTerms] at ha
    split_ifs at ha with hg
    · exact ⟨hg, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
    · simp at ha
  obtain ⟨K₂, H₂, hK₂, common₂, keptGap⟩ :=
    keptChildren_bound O forward P.working.transitions gapTerms
      (fun t ht hzero a ha _ => by
        obtain ⟨hg, hp, pos⟩ := gapMem t ht hzero a ha
        exact ⟨P.child_use t ht a hp, fun terminal => gapFit t ht hg hzero a hp pos terminal⟩)
      growth growthReady wordsW words
      (fun t ht hzero a ha _ next => by
        obtain ⟨hg, hp, pos⟩ := gapMem t ht hzero a ha
        exact gapUses t ht hg hzero a hp pos next) hη side
  have extra : ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar A H ∧
      ∀ i t (ht : t ∈ R'.transitions) (hzero : t.prefixValues = 0),
        ∀ word ∈ R'.derivatives, ∀ z,
        z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe → ForwardTarget A H i z →
        ∀ a ∈ ((cut t ht hzero).terms \ (P.truncation t (transitions t ht)).terms).filter (0 ≤ ·),
          ‖transitionChildJet (O.evaluation i) t a word z‖ ≤ K * Real.exp
            (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
    refine ⟨K', H, hK', common, fun i t ht hzero word hword z fringe target a ha => ?_⟩
    obtain ⟨hdiff, nonneg⟩ := Finset.mem_filter.mp ha
    obtain ⟨hcut, hplan⟩ := Finset.mem_sdiff.mp hdiff
    have child := (((cut t ht hzero).exact_terms a).mp hcut).1
    have above : t.budget < a := by
      by_contra low
      exact hplan (((P.truncation t (transitions t ht)).exact_terms a).mpr
        ⟨child, lt_of_le_of_lt (not_lt.mp low) (P.truncation t (transitions t ht)).deeper⟩)
    have scale_nonneg := packetTestScale_nonneg (O.family.test i) t.sign t.band z fringe.1
    have decay := Real.exp_le_exp.mpr (show -(a - 2 * η) *
        (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re ≤
        -t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re by
      nlinarith [(margin t ht hzero a hcut).2 above])
    exact (kept i t ht hzero word hword z fringe target a hcut nonneg).trans
      (mul_le_mul_of_nonneg_left decay hK')
  obtain ⟨Kn, Hn, hKn, cn, small⟩ := negative
  have deleted : ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar A H ∧
      ∀ i t (ht : t ∈ R'.transitions), t.prefixValues = 0 → ∀ word ∈ R'.derivatives, ∀ z,
        z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe → ForwardTarget A H i z → lead ≤ familyLead A i z →
        ∑ a ∈ (P.truncation t (transitions t ht)).terms.filter (· < 0),
          ‖transitionChildJet (O.evaluation i) t a word z‖ ≤ K * Real.exp
            (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
    ⟨Kn, Hn, hKn, cn, fun i t ht hzero word hword z fringe target after =>
      small i t (transitions t ht) (Or.inl ht) hzero word hword z fringe target after⟩
  have cleaned := targetCleanedTransitions_of_childrenAfter O cuts cut transitions contains fit labels wordsW
    forward lead0 deleted extra
  refine ⟨cleaned, zeroPrefixGaps_of_plannedOn O wordsW forward cuts labels nextUses coefficients agree gap
    gapTransitions ⟨Kn, Hn, hKn, cn, fun i t ht hg hzero word hword z fringe target after =>
      small i t ht (Or.inr hg) hzero word hword z fringe target after⟩
    ⟨K₂, 2 * η, H₂, hK₂, by positivity, common₂,
      fun i t ht hg hzero word hword z fringe target a ha pos => ?_⟩⟩
  have mem : a ∈ gapTerms t ht hzero := by
    simp only [gapTerms, if_pos hg]
    exact Finset.mem_filter.mpr ⟨ha, pos⟩
  have scale_nonneg := packetTestScale_nonneg (O.family.test i) t.sign t.band z fringe.1
  have decay := Real.exp_le_exp.mpr (show -(a - 2 * η) *
      (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re ≤
      -(2 * η) * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re by
    nlinarith [gapMargin t ht hg hzero a ha pos])
  exact (keptGap i t ht hzero word hword z fringe target a mem pos.le).trans
    (mul_le_mul_of_nonneg_left decay hK₂)

/-- Cleaned transitions and gaps on the entire forward domain. -/
theorem cleanedTransitions_and_gaps (O : FlagPacketResponse A seed)
    (cuts : PlannedCuts P O) (cut : CleanupTruncations C R')
    (transitions : ∀ t ∈ R'.transitions, t ∈ P.working.transitions)
    (contains : ∀ t ht hzero, (P.truncation t (transitions t ht)).terms ⊆ (cut t ht hzero).terms)
    (fit : CleanupTermsFit cut P.working)
    (wordsW : ∀ word ∈ R'.derivatives, word ∈ P.working.derivatives)
    (labels : ∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ P.working.labels)
    (nextUses : ∀ sign (j : Fin m) (h : j.val + 1 < m),
      ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
        backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ P.working.domainUses)
    (coefficients : ∀ sign, closure P.working.ordinary.larger ⊆ (C.coefficient sign 0).domain)
    (agree : EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure P.working.ordinary.larger))
    (forward : ∃ H : RateThreshold m, CommonFar A H ∧ ResponseAtTargets O H)
    (gap : TransitionRequest m → Prop)
    (gapTransitions : ∀ sign (j : Fin m), ∃ t, ∃ _ : t ∈ P.working.transitions,
      gap t ∧ t.sign = sign ∧ t.band = j ∧ t.prefixValues = 0 ∧ 0 < t.budget)
    (gapFit : ∀ t (ht : t ∈ P.working.transitions), gap t → t.prefixValues = 0 →
      ∀ a ∈ (P.truncation t ht).terms, 0 < a → ∀ terminal : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m,
        closure P.working.ordinary.larger ⊆
          (C.coefficient t.sign ((PacketLabel.child t.band t.prefixValues a).terminalExponent terminal)).domain)
    (negative : NegativeChildrenSmall P R' (fun t => t ∈ R'.transitions ∨ gap t) O)
    {L : PacketRequest m n k b} {K : ℝ} {HL : RateThreshold m}
    (growth : PacketLabelGrowthAt O.family O.evaluation L HL K)
    (growthReady : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i z, ForwardTarget A H i z → HL.Ready (A.test i).path z.re)
    (words : ∀ word ∈ R'.derivatives, word ∈ L.derivatives)
    (uses : ∀ t (ht : t ∈ R'.transitions) (hzero : t.prefixValues = 0), ∀ a ∈ (cut t ht hzero).terms, 0 ≤ a →
      t.band.val + 1 < m →
      (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
        L.domainUses)
    (gapUses : ∀ t (ht : t ∈ P.working.transitions), gap t → t.prefixValues = 0 →
      ∀ a ∈ (P.truncation t ht).terms, 0 < a → t.band.val + 1 < m →
      (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
        L.domainUses)
    {η : ℝ} (hη : 0 < η)
    (margin : ∀ t (ht : t ∈ R'.transitions) (hzero : t.prefixValues = 0), ∀ a ∈ (cut t ht hzero).terms,
      (0 < a → 4 * η ≤ a) ∧ (t.budget < a → t.budget + 2 * η ≤ a))
    (gapMargin : ∀ t (ht : t ∈ P.working.transitions), gap t → t.prefixValues = 0 →
      ∀ a ∈ (P.truncation t ht).terms, 0 < a → 4 * η ≤ a)
    (side : 2 * (K + 1) / η ≤ P.working.minimumSideWeight) :
    TargetCleanedTransitionsAfter cut 0 O ∧ ZeroPrefixGaps R' O := by
  obtain ⟨cleaned, gaps⟩ := cleanedTransitions_and_gapsAfter O cuts cut transitions contains fit wordsW labels
    nextUses coefficients agree forward gap gapTransitions gapFit le_rfl (negative.after 0) growth growthReady words uses
    gapUses hη margin gapMargin side
  obtain ⟨M, p, far, M0, p0, common, estimate⟩ := gaps
  refine ⟨cleaned, M, p, far, M0, p0, common, fun word hw i sign j z fringe target => ?_⟩
  exact estimate word hw i sign j z fringe target (sub_nonneg.mpr target.1)

#print axioms NegativeChildrenSmall
#print axioms cleanedTransitions_and_gapsAfter
#print axioms cleanedTransitions_and_gaps

end Hilbert16.CleanRoom
