import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.NegativeTransitionJets
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Retest.FormalArray
/-! # Cleaned transitions of a larger cut on a planned reply

A cut chosen before the working request contains the planned cut of the same budget, since both keep exactly the
children below their cutoffs and the planned children lie below one more than the budget. On a reply on the family
itself, the cleaned transition of the larger cut is the planned transition, plus the deleted negative children of the
planned cut, minus the nonnegative children which the larger cut keeps beyond the planned one. The cleaned transitions
of the larger cut therefore hold at the forward targets once the deleted negative children and the extra kept
children are exponentially small against the budget there.
Source: `03-separation.tex:132–147`; `04-calculus.tex:46–77,101–109,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The weighted jet of one transition child, in the explicit form of the remainder jet. -/
def explicitChildJet {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (c : ℝ) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  ((wordSplits word).map fun qp =>
    Hilbert16.ExponentialMonomial.transitionWeightJet E t.sign t.band c qp.1 z *
      (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum

/-- On the owning band the explicit weighted child jet is the weighted jet of the child. -/
theorem explicitChildJet_eq {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (c : ℝ) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room t.sign t.band).domain) :
    explicitChildJet E t c word z = transitionChildJet E t c word z := by
  unfold explicitChildJet transitionChildJet
  congr 1
  refine List.map_congr_left fun qp _ => ?_
  obtain ⟨w₁, w₂⟩ := qp
  show _ = transitionWeightJet E t c w₁ z * _
  rw [transitionWeightJet_eq_explicit E t c w₁ z hz]

/-- The remainder jet of a sum of term lists splits into the two partial sums. -/
theorem transitionRemainderJet_split {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (t : TransitionRequest m) {plan larger : Finset ℝ} (inside : plan ⊆ larger)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    Hilbert16.ExponentialMonomial.transitionRemainderJet E t (larger.filter (0 ≤ ·)) word z =
      Hilbert16.ExponentialMonomial.transitionRemainderJet E t plan word z +
        ∑ c ∈ plan.filter (· < 0), explicitChildJet E t c word z -
        ∑ c ∈ (larger \ plan).filter (0 ≤ ·), explicitChildJet E t c word z := by
  classical
  unfold Hilbert16.ExponentialMonomial.transitionRemainderJet
  change _ - ∑ c ∈ larger.filter (0 ≤ ·), explicitChildJet E t c word z =
    (_ - ∑ c ∈ plan, explicitChildJet E t c word z) + _ - _
  have kept : larger.filter (0 ≤ ·) = plan.filter (0 ≤ ·) ∪ (larger \ plan).filter (0 ≤ ·) := by
    rw [← Finset.filter_union, Finset.union_sdiff_of_subset inside]
  have apart : Disjoint (plan.filter (0 ≤ ·)) ((larger \ plan).filter (0 ≤ ·)) :=
    Finset.disjoint_filter_filter Finset.disjoint_sdiff
  have whole := Finset.sum_filter_add_sum_filter_not plan (fun c : ℝ => 0 ≤ c)
    (fun c => explicitChildJet E t c word z)
  simp only [not_le] at whole
  rw [kept, Finset.sum_union apart, ← whole]
  ring

section Reply

variable {Q R' : PacketRequest m n k b} {P : PlannedPacketRequest C Q} {ι : Type}
  {A : ControlledPacketTests F b P.working ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- A cut of the same budget whose cutoff is at least one more than the budget contains every planned cut.
Source: `03-separation.tex:132–147`. -/
theorem planned_terms_subset (t : TransitionRequest m) (ht : t ∈ P.working.transitions)
    {cut : PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget} (high : max 0 t.budget + 1 ≤ cut.cutoff) :
    (P.truncation t ht).terms ⊆ cut.terms := by
  intro a ha
  obtain ⟨child, _⟩ := ((P.truncation t ht).exact_terms a).mp ha
  exact (cut.exact_terms a).mpr ⟨child, (P.truncation_terms t ht a ha).trans_le high⟩

/-- The cleaned transitions of a larger cut on a reply on the family itself, from the deleted negative children of the
planned cut and the extra kept children, each exponentially small against the budget at the forward targets of a
common far threshold, from the working request's cut.
Source: `04-calculus.tex:46–77,101–109,494–537`. -/
theorem targetCleanedTransitions_of_childrenAfter (O : FlagPacketResponse A seed)
    (cuts : PlannedCuts P O) (cut : CleanupTruncations C R')
    (transitions : ∀ t ∈ R'.transitions, t ∈ P.working.transitions)
    (contains : ∀ t ht hzero, (P.truncation t (transitions t ht)).terms ⊆ (cut t ht hzero).terms)
    (fit : CleanupTermsFit cut P.working)
    (labels : ∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ P.working.labels)
    (words : ∀ word ∈ R'.derivatives, word ∈ P.working.derivatives)
    (forward : ∃ H : RateThreshold m, CommonFar A H ∧ ResponseAtTargets O H)
    {lead : ℝ} (lead0 : 0 ≤ lead)
    (negative : ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar A H ∧
      ∀ i t (ht : t ∈ R'.transitions), t.prefixValues = 0 → ∀ word ∈ R'.derivatives, ∀ z,
        z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe → ForwardTarget A H i z → lead ≤ familyLead A i z →
        ∑ a ∈ (P.truncation t (transitions t ht)).terms.filter (· < 0),
          ‖transitionChildJet (O.evaluation i) t a word z‖ ≤ K * Real.exp
            (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (extra : ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar A H ∧
      ∀ i t (ht : t ∈ R'.transitions) (hzero : t.prefixValues = 0),
        ∀ word ∈ R'.derivatives, ∀ z,
        z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe → ForwardTarget A H i z →
        ∀ a ∈ ((cut t ht hzero).terms \ (P.truncation t (transitions t ht)).terms).filter (0 ≤ ·),
          ‖transitionChildJet (O.evaluation i) t a word z‖ ≤ K * Real.exp
            (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    TargetCleanedTransitionsAfter cut lead O := by
  classical
  obtain ⟨G, cG, readyG⟩ := forward
  obtain ⟨H₀, c₀, ready, window⟩ := exists_response_window O cG readyG
  obtain ⟨K₁, H₁, hK₁, c₁, deleted⟩ := negative
  obtain ⟨K₂, H₂, hK₂, c₂, kept⟩ := extra
  let far : RateThreshold m := ⟨H₀.comparisons ++ (H₁.comparisons ++ H₂.comparisons)⟩
  have common : CommonFar A far := c₀.append (c₁.append c₂)
  have t₀ {i z} (h : ForwardTarget A far i z) : ForwardTarget A H₀ i z := h.left
  have t₁ {i z} (h : ForwardTarget A far i z) : ForwardTarget A H₁ i z :=
    h.right.left
  have t₂ {i z} (h : ForwardTarget A far i z) : ForwardTarget A H₂ i z :=
    h.right.right
  -- the number of extra kept children is bounded over the finitely many transitions
  let count : ℝ := ∑ t ∈ R'.transitions.toFinset.attach,
    if hzero : t.1.prefixValues = 0 then
      (((cut t.1 (List.mem_toFinset.mp t.2) hzero).terms \
        (P.truncation t.1 (transitions t.1 (List.mem_toFinset.mp t.2))).terms).filter (0 ≤ ·)).card else 0
  have hcount (t : TransitionRequest m) (ht : t ∈ R'.transitions) (hzero : t.prefixValues = 0) :
      ((((cut t ht hzero).terms \ (P.truncation t (transitions t ht)).terms).filter (0 ≤ ·)).card : ℝ) ≤ count := by
    have mem : (⟨t, List.mem_toFinset.mpr ht⟩ : {x // x ∈ R'.transitions.toFinset}) ∈
        R'.transitions.toFinset.attach := Finset.mem_attach _ _
    refine le_trans ?_ (Finset.single_le_sum (f := fun x : {x // x ∈ R'.transitions.toFinset} =>
      if hzero : x.1.prefixValues = 0 then
        ((((cut x.1 (List.mem_toFinset.mp x.2) hzero).terms \
          (P.truncation x.1 (transitions x.1 (List.mem_toFinset.mp x.2))).terms).filter (0 ≤ ·)).card : ℝ)
      else 0) (fun x _ => by split_ifs <;> positivity) mem)
    simp only [dite_eq_left hzero]
    rfl
  have count_nonneg : 0 ≤ count := Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  refine ⟨O.bounds.constant + K₁ + count * K₂, far, lead,
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg O.bounds.constant_positive hK₁) (mul_nonneg count_nonneg hK₂),
    lead0, le_rfl, common, ?_, ?_⟩
  · exact (ready.append ⟨H₁.comparisons ++ H₂.comparisons⟩).from_backstep (sub_le_self _ lead0)
  intro t ht hzero i
  have ht' := transitions t ht
  -- the points of the region: their coverage and their admission to the planned transition
  have cover {z : ℂ} (target : ForwardTarget A far i z) :=
    O.cover_of_window ready (t₀ target) (window i z (t₀ target))
  have admitted {z : ℂ} (hz : z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe)
      (target : ForwardTarget A far i z) :
      z ∈ (O.family.test i).admittedRegion O.bounds.threshold t.sign t.band .fringe :=
    ⟨hz, window i z (t₀ target), (ready i z (t₀ target)).2⟩
  have parent {z : ℂ} (hz : z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe)
      (target : ForwardTarget A far i z) :
      z ∈ (O.evaluation i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ :=
    (cover target).1 _ _ (.inl ⟨t.band, t.prefixValues, rfl, by rw [hzero]; exact labels t.sign t.band,
      ((O.family.test i).geometry.room t.sign t.band).fringe_subset_belowSide hz⟩)
  have child {z : ℂ} (hz : z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe)
      (target : ForwardTarget A far i z) {a : ℝ}
      (use : (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
        P.working.domainUses) :
      z ∈ (O.evaluation i).domain t.sign (PacketLabel.child t.band t.prefixValues a) :=
    (cover target).1 _ _ (.inr ⟨_, use, rfl, rfl, rfl, .inr (.inl ⟨rfl, rfl⟩), hz⟩)
  let region := {z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe | ForwardTargetFrom A (P.working.backstep - lead) far i z}
  let keep := (cut t ht hzero).terms.filter (0 ≤ ·)
  let V := Hilbert16.ExponentialMonomial.transitionFormulaEvaluationOn (O.evaluation i) t keep
    (D := region) (fun z hz => hz.1) (fun z hz => parent hz.1 (hz.2.forward (sub_le_self _ lead0)))
    (fun a ha z hz => child hz.1 (hz.2.forward (sub_le_self _ lead0)) ((fit t ht hzero a (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp ha).2).1))
  have hformula : PacketFormula.transition (C := C) t.sign t.band t.prefixValues keep.toList =
      cleanedTransitionFormula C t (cut t ht hzero).terms :=
    congrArg (fun α => PacketFormula.transition t.sign t.band α keep.toList) hzero
  refine ⟨⟨hformula ▸ V.atom_domains, V.jet, hformula ▸ V.local_formula⟩, fun word hword z hz => ?_⟩
  change ‖Hilbert16.ExponentialMonomial.transitionRemainderJet (O.evaluation i) t keep word z‖ ≤ _
  obtain ⟨fringe, forward⟩ := hz
  have target : ForwardTarget A far i z := forward.forward (sub_le_self _ lead0)
  have after : lead ≤ familyLead A i z := by
    unfold familyLead
    linarith [forward.1]
  have room : z ∈ ((O.family.test i).geometry.room t.sign t.band).domain := fringe.1
  let plan := (P.truncation t ht').terms
  -- the planned transition, read in its explicit form at the point
  let single := Hilbert16.ExponentialMonomial.transitionFormulaEvaluationOn (O.evaluation i) t
    (O.bounds.transition t ht').truncation.terms (D := {z}) (fun _ h => h ▸ fringe)
    (fun _ h => h ▸ parent fringe target)
    (fun a ha _ h => h ▸ child fringe target (by
      rw [cuts.1 t ht'] at ha
      exact P.child_use t ht' a ha))
  have planned : Hilbert16.ExponentialMonomial.transitionRemainderJet (O.evaluation i) t plan word z =
      ((O.bounds.transition t ht').evaluation i).jet word z := by
    have same' := Hilbert16.PacketCalculus.SourceAlgebra.formulaEvaluation_jet_unique single
      ((O.bounds.transition t ht').evaluation i) word (mem_singleton z) (admitted fringe target)
    change Hilbert16.ExponentialMonomial.transitionRemainderJet (O.evaluation i) t
      (O.bounds.transition t ht').truncation.terms word z = _ at same'
    have terms : (O.bounds.transition t ht').truncation.terms = plan := by rw [cuts.1 t ht']
    rw [← terms]
    exact same'
  have split := transitionRemainderJet_split (O.evaluation i) t (contains t ht hzero) word z
  change Hilbert16.ExponentialMonomial.transitionRemainderJet (O.evaluation i) t keep word z = _ at split
  rw [split, planned]
  have explicit (a : ℝ) := explicitChildJet_eq (O.evaluation i) t a word room
  simp only [explicit]
  have b₀ := (O.bounds.transition t ht').estimate i word (words word hword) z (admitted fringe target)
  have b₁ := (norm_sum_le _ _).trans (deleted i t ht hzero word hword z fringe (t₁ target) after)
  have b₂ : ‖∑ a ∈ ((cut t ht hzero).terms \ plan).filter (0 ≤ ·),
      transitionChildJet (O.evaluation i) t a word z‖ ≤
        count * K₂ * Real.exp (-t.budget *
          (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a ha => kept i t ht hzero word hword z fringe (t₂ target) a ha).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcount t ht hzero) hK₂) (Real.exp_nonneg _)
  calc _ ≤ ‖((O.bounds.transition t ht').evaluation i).jet word z +
          ∑ a ∈ plan.filter (· < 0), transitionChildJet (O.evaluation i) t a word z‖ +
        ‖∑ a ∈ ((cut t ht hzero).terms \ plan).filter (0 ≤ ·), transitionChildJet (O.evaluation i) t a word z‖ :=
        norm_sub_le _ _
    _ ≤ (‖((O.bounds.transition t ht').evaluation i).jet word z‖ +
          ‖∑ a ∈ plan.filter (· < 0), transitionChildJet (O.evaluation i) t a word z‖) +
        ‖∑ a ∈ ((cut t ht hzero).terms \ plan).filter (0 ≤ ·), transitionChildJet (O.evaluation i) t a word z‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by
        have := add_le_add (add_le_add b₀ b₁) b₂
        refine this.trans (le_of_eq ?_)
        ring

/-- The cut estimate when the negative children are small throughout the forward domain. -/
theorem targetCleanedTransitions_of_children (O : FlagPacketResponse A seed)
    (cuts : PlannedCuts P O) (cut : CleanupTruncations C R')
    (transitions : ∀ t ∈ R'.transitions, t ∈ P.working.transitions)
    (contains : ∀ t ht hzero, (P.truncation t (transitions t ht)).terms ⊆ (cut t ht hzero).terms)
    (fit : CleanupTermsFit cut P.working)
    (labels : ∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ P.working.labels)
    (words : ∀ word ∈ R'.derivatives, word ∈ P.working.derivatives)
    (forward : ∃ H : RateThreshold m, CommonFar A H ∧ ResponseAtTargets O H)
    (negative : ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar A H ∧
      ∀ i t (ht : t ∈ R'.transitions), t.prefixValues = 0 → ∀ word ∈ R'.derivatives, ∀ z,
        z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe → ForwardTarget A H i z →
        ∑ a ∈ (P.truncation t (transitions t ht)).terms.filter (· < 0),
          ‖transitionChildJet (O.evaluation i) t a word z‖ ≤ K * Real.exp
            (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (extra : ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar A H ∧
      ∀ i t (ht : t ∈ R'.transitions) (hzero : t.prefixValues = 0),
        ∀ word ∈ R'.derivatives, ∀ z,
        z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe → ForwardTarget A H i z →
        ∀ a ∈ ((cut t ht hzero).terms \ (P.truncation t (transitions t ht)).terms).filter (0 ≤ ·),
          ‖transitionChildJet (O.evaluation i) t a word z‖ ≤ K * Real.exp
            (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    TargetCleanedTransitionsAfter cut 0 O := by
  obtain ⟨K, H, K0, common, small⟩ := negative
  exact targetCleanedTransitions_of_childrenAfter O cuts cut transitions contains fit labels words forward
    le_rfl ⟨K, H, K0, common, fun i t ht hzero word hw z fringe target _ => small i t ht hzero word hw z fringe target⟩ extra

#print axioms explicitChildJet_eq
#print axioms transitionRemainderJet_split
#print axioms planned_terms_subset
#print axioms targetCleanedTransitions_of_children

end Reply

end Hilbert16.CleanRoom
