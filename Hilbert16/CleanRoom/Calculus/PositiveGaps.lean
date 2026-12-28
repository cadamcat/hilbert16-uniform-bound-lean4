import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCleanedCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.OrdinaryCoefficientRoomZero
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Retest.FormalArray
/-! # Gaps between adjacent zero-prefix raws

At a zero-prefix transition, the cleaned transition keeps the nonnegative children. Its zero child is the next
zero-prefix raw, or at the last band the terminal raw of exponent zero, which is the ordinary exponent-zero coefficient;
when zero is not a child, the next raw and that coefficient vanish. The difference of adjacent zero-prefix raws is
therefore the cleaned remainder plus the strictly positive children, and it is exponentially small on the owning fringe
once the positive children are. Source: `04-calculus.tex:95–109,494–537,561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A positive function on a finite type has a positive lower bound. -/
theorem exists_pos_le_of_finite {κ : Type} [Fintype κ] (f : κ → ℝ) (h : ∀ x, 0 < f x) :
    ∃ q : ℝ, 0 < q ∧ ∀ x, q ≤ f x := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨1, one_pos, fun x => isEmptyElim x⟩
  · exact ⟨Finset.univ.inf' Finset.univ_nonempty f, (Finset.lt_inf'_iff _).2 fun x _ => h x,
      fun x => Finset.inf'_le _ (Finset.mem_univ x)⟩

/-- The zero child of a zero prefix is the next zero-prefix label. -/
theorem child_zero_label (j : Fin m) (h : j.val + 1 < m) :
    PacketLabel.child j (0 : Space j.val) 0 = ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩ := by
  have hs : (Fin.snoc (0 : Space j.val) (0 : ℝ) : Space (j.val + 1)) = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  unfold PacketLabel.child
  rw [hs]
  rfl

section Pointwise

variable {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The weighted jet of the child of exponent zero is the jet of the child. -/
theorem explicitChildJet_zero (E : PacketEvaluation C T) (t : TransitionRequest m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    explicitChildJet E t 0 word z = (E.raw t.sign (PacketLabel.child t.band t.prefixValues 0)).jet word z :=
  wordSplits_transitionWeightJet_zero E t.sign t.band word z
    (fun q => (E.raw t.sign (PacketLabel.child t.band t.prefixValues 0)).jet q z)

/-- The parent of a transition is its cleaned remainder, plus the strictly positive children, plus the zero child.
Source: `04-calculus.tex:494–537,569–575`. -/
theorem parent_eq_remainder_add (E : PacketEvaluation C T) (t : TransitionRequest m) (terms : Finset ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (room : z ∈ (T.geometry.room t.sign t.band).domain) :
    (E.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet word z =
      Hilbert16.ExponentialMonomial.transitionRemainderJet E t (terms.filter (0 ≤ ·)) word z +
        ∑ c ∈ terms.filter (0 < ·), transitionChildJet E t c word z +
        (if (0 : ℝ) ∈ terms then (E.raw t.sign (PacketLabel.child t.band t.prefixValues 0)).jet word z else 0) := by
  classical
  unfold Hilbert16.ExponentialMonomial.transitionRemainderJet
  change _ = (_ - ∑ c ∈ terms.filter (0 ≤ ·), explicitChildJet E t c word z) + _ + _
  have split : ∑ c ∈ terms.filter (0 ≤ ·), explicitChildJet E t c word z =
      ∑ c ∈ terms.filter (0 < ·), explicitChildJet E t c word z +
        (if (0 : ℝ) ∈ terms then explicitChildJet E t 0 word z else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not (terms.filter (0 ≤ ·)) (fun c : ℝ => 0 < c),
      Finset.filter_filter, Finset.filter_filter]
    have e₁ : terms.filter (fun c : ℝ => 0 ≤ c ∧ 0 < c) = terms.filter (0 < ·) :=
      Finset.filter_congr fun c _ => ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
    have e₂ : terms.filter (fun c : ℝ => 0 ≤ c ∧ ¬ 0 < c) = terms.filter (fun c : ℝ => c = 0) :=
      Finset.filter_congr fun c _ => ⟨fun h => le_antisymm (not_lt.mp h.2) h.1, fun h => ⟨h.ge, by simp [h]⟩⟩
    rw [e₁, e₂, Finset.filter_eq']
    split_ifs <;> simp
  rw [split, explicitChildJet_zero]
  have explicit (c : ℝ) := explicitChildJet_eq E t c word room
  simp only [explicit]
  ring

/-- The zero child of the zero prefix is the next zero-prefix raw, and at the last band the ordinary exponent-zero
coefficient; when zero is not a child, both vanish. Source: `04-calculus.tex:95–109,494–537,569–575`. -/
theorem zeroChild_eq_next (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (room : z ∈ (T.geometry.room sign j).domain)
    (terms : Finset ℝ) {cutoff : ℝ} (pos : 0 < cutoff)
    (exact : ∀ a : ℝ, a ∈ terms ↔ a ∈ C.tree.children sign j 0 ∧ a < cutoff)
    (childDomain : (0 : ℝ) ∈ terms → z ∈ E.domain sign (PacketLabel.child j 0 0))
    (nextDomain : ∀ h : j.val + 1 < m, z ∈ E.domain sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩)
    (coefficients : ∀ sign, closure R.ordinary.larger ⊆ (C.coefficient sign 0).domain)
    (agree : EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure R.ordinary.larger)) :
    (if (0 : ℝ) ∈ terms then (E.raw sign (PacketLabel.child j 0 0)).jet word z else 0) =
      nextZeroPrefixJet E (C.coefficient true 0).value sign j word z := by
  classical
  -- a raw whose values vanish has vanishing jets
  have vanish : ∀ (label : PacketLabel m), z ∈ E.domain sign label →
      (∀ r x, x ∈ (C.raw sign label).domain r → (C.raw sign label).value r x = 0) →
      (E.raw sign label).jet word z = 0 := by
    intro label hz zero
    obtain ⟨r, jets⟩ := (E.raw sign label).sample_representative hz
    rw [jets word]
    have same : (C.raw sign label).value r.representative =ᶠ[𝓝 (T.input z)] fun _ => (0 : ℂ) := by
      filter_upwards [((C.raw sign label).domain_open _).mem_nhds r.contains] with x hx
      exact zero _ x hx
    rw [(Hilbert16.Blueprint.complexIndependentJet_eventuallyEq same word).eq_of_nhds]
    cases word with
    | nil => rfl
    | cons a rest =>
      exact Hilbert16.PacketCalculus.complexIndependentJet_const (a :: rest) 0 (T.input z) (List.cons_ne_nil _ _)
  have absent : (0 : ℝ) ∉ terms → (0 : ℝ) ∉ C.tree.children sign j 0 :=
    fun h₀ hc => h₀ ((exact 0).2 ⟨hc, pos⟩)
  by_cases h : j.val + 1 < m
  · rw [nextZeroPrefixJet, dite_eq_left_of_eq_true (eq_true h)]
    have label := child_zero_label j h
    split_ifs with h₀
    · rw [label]
    · symm
      rw [← label]
      exact vanish _ (by rw [label]; exact nextDomain h) fun r x hx =>
        C.absent_raw sign j 0 0 (absent h₀) r x hx
  · obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by have := j.isLt; omega⟩
    have hj : j = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hj
    rw [nextZeroPrefixJet, dite_eq_right_of_eq_false (eq_false h)]
    let projection : ComplexSpace (n + k) → ComplexSpace n := fun x i => x (Fin.castAdd k i)
    have openProjection : IsOpen (projection ⁻¹' R.ordinary.larger) :=
      R.ordinary.larger_open.preimage (continuous_pi fun i => continuous_apply (Fin.castAdd k i))
    have hit : T.input z ∈ projection ⁻¹' R.ordinary.larger := by
      simpa only [projection, mem_preimage, PacketTest.input, Fin.append_left] using
        (T.room_ordinary_range room).2
    have toTrue : ∀ y ∈ R.ordinary.larger, (C.coefficient sign 0).value y = (C.coefficient true 0).value y := by
      intro y hy
      cases sign
      · exact (agree (subset_closure hy)).symm
      · rfl
    have hs : (Fin.snoc (0 : Space d) (0 : ℝ) : Space (d + 1)) = 0 := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    split_ifs with h₀
    · obtain ⟨r, jets⟩ := (E.raw sign (PacketLabel.child (Fin.last d) 0 0)).sample_representative (childDomain h₀)
      rw [jets word]
      have same : (C.raw sign (PacketLabel.child (Fin.last d) 0 0)).value r.representative =ᶠ[𝓝 (T.input z)]
          ordinaryCoefficientExtension (C.coefficient true 0).value := by
        filter_upwards [((C.raw sign _).domain_open _).mem_nhds r.contains, openProjection.mem_nhds hit]
          with x hx hp
        have inside : projection x ∈ (C.coefficient sign (Fin.snoc (0 : Space d) 0)).domain := by
          rw [hs]
          exact coefficients sign (subset_closure hp)
        have value := C.terminal_identity sign (Fin.snoc (0 : Space d) 0) r.representative x hx inside
        have coefficient : (C.coefficient sign (Fin.snoc (0 : Space d) 0)).value (projection x) =
            (C.coefficient sign 0).value (projection x) := by
          rw [hs]
        exact value.trans (coefficient.trans (toTrue _ hp))
      exact (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq same word).eq_of_nhds
    · have missing : (0 : Space (d + 1)) (Fin.last d) ∉
          C.tree.children sign (Fin.last d) (PacketLabel.takePrefix (0 : Space (d + 1)) (Fin.last d)) :=
        absent h₀
      have zero := Hilbert16.ExponentialMonomial.ordinaryCoefficient_zero_on_room (C.coefficient sign 0) R.ordinary
        (subset_closure.trans (coefficients sign)) (C.tree.absent_leaf sign 0 (Fin.last d) missing)
      have same : ordinaryCoefficientExtension (C.coefficient true 0).value =ᶠ[𝓝 (T.input z)]
          fun _ => (0 : ℂ) := by
        filter_upwards [openProjection.mem_nhds hit] with x hp
        exact (toTrue _ hp).symm.trans (zero hp)
      rw [(Hilbert16.Blueprint.complexIndependentJet_eventuallyEq same word).eq_of_nhds]
      cases word with
      | nil => rfl
      | cons a rest =>
        exact (Hilbert16.PacketCalculus.complexIndependentJet_const (a :: rest) 0 (T.input z)
          (List.cons_ne_nil _ _)).symm

end Pointwise

section Reply

variable {Q : PacketRequest m n k b} {P : PlannedPacketRequest C Q} {ι : Type}
  {A : ControlledPacketTests F b P.working ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The gaps of adjacent zero-prefix raws on a response, at every band, from one
zero-prefix transition of positive budget of the working request at each band: its planned transition is the
bounded remainder of the response, and its deleted negative children and its strictly positive children are
exponentially small on the owning fringe at the forward targets of the working request.
Source: `04-calculus.tex:494–537,561–575`. -/
theorem zeroPrefixGaps_of_plannedOn (O : FlagPacketResponse A seed) {asked : PacketRequest m n k b}
    (words : ∀ word ∈ asked.derivatives, word ∈ P.working.derivatives)
    (forward : ∃ H : RateThreshold m, CommonFar A H ∧ ResponseAtTargets O H) (cuts : PlannedCuts P O)
    (labels : ∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ P.working.labels)
    (uses : ∀ sign (j : Fin m) (h : j.val + 1 < m),
      ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
        backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ P.working.domainUses)
    (coefficients : ∀ sign, closure P.working.ordinary.larger ⊆ (C.coefficient sign 0).domain)
    (agree : EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure P.working.ordinary.larger))
    (gap : TransitionRequest m → Prop)
    (gapTransitions : ∀ sign (j : Fin m), ∃ t, ∃ _ : t ∈ P.working.transitions,
      gap t ∧ t.sign = sign ∧ t.band = j ∧ t.prefixValues = 0 ∧ 0 < t.budget)
    {on : ι → ℂ → Prop}
    (negative : ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar A H ∧
      ∀ i t (ht : t ∈ P.working.transitions), gap t → t.prefixValues = 0 →
        ∀ word ∈ asked.derivatives, ∀ z, z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe →
        ForwardTarget A H i z → on i z →
        ∑ a ∈ (P.truncation t ht).terms.filter (· < 0), ‖transitionChildJet (O.evaluation i) t a word z‖ ≤
          K * Real.exp (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (positive : ∃ (K p : ℝ) (H : RateThreshold m), 0 ≤ K ∧ 0 < p ∧ CommonFar A H ∧
      ∀ i t (ht : t ∈ P.working.transitions), gap t → t.prefixValues = 0 →
        ∀ word ∈ asked.derivatives, ∀ z, z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe →
        ForwardTarget A H i z → ∀ a ∈ (P.truncation t ht).terms, 0 < a →
          ‖transitionChildJet (O.evaluation i) t a word z‖ ≤ K * Real.exp
            (-p * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ZeroPrefixGapsOn asked O on := by
  classical
  obtain ⟨G, cG, readyG⟩ := forward
  obtain ⟨H₀, c₀, ready, window⟩ := exists_response_window O cG readyG
  obtain ⟨K₁, H₁, hK₁, c₁, deleted⟩ := negative
  obtain ⟨K₂, p, H₂, hK₂, ppos, c₂, small⟩ := positive
  -- one gap transition at every band
  let pick : Bool × Fin m → TransitionRequest m := fun sj => Classical.choose (gapTransitions sj.1 sj.2)
  have pick_spec (sj : Bool × Fin m) :
      ∃ _ : pick sj ∈ P.working.transitions, gap (pick sj) ∧ (pick sj).sign = sj.1 ∧
        (pick sj).band = sj.2 ∧ (pick sj).prefixValues = 0 ∧ 0 < (pick sj).budget :=
    Classical.choose_spec (gapTransitions sj.1 sj.2)
  let budgetOf : Bool × Fin m → ℝ := fun sj => (pick sj).budget
  obtain ⟨q, qpos, qle⟩ := exists_pos_le_of_finite budgetOf fun sj => by
    obtain ⟨_, _, _, _, _, hb⟩ := pick_spec sj
    exact hb
  let countOf : Bool × Fin m → ℝ := fun sj =>
    (((P.truncation (pick sj) (pick_spec sj).1).terms.filter (0 < ·)).card : ℝ)
  let count : ℝ := ∑ sj : Bool × Fin m, countOf sj
  have countOf_nonneg (sj : Bool × Fin m) : 0 ≤ countOf sj := Nat.cast_nonneg _
  have count_nonneg : 0 ≤ count := Finset.sum_nonneg fun sj _ => countOf_nonneg sj
  let far : RateThreshold m := ⟨H₀.comparisons ++ (H₁.comparisons ++ H₂.comparisons)⟩
  let limit := (C.coefficient true 0).value
  have key : ∀ (t : TransitionRequest m) (ht : t ∈ P.working.transitions), gap t → t.prefixValues = 0 →
      q ≤ t.budget →
      ((((P.truncation t ht).terms.filter (0 < ·)).card : ℕ) : ℝ) ≤ count →
      ∀ i, ∀ word ∈ asked.derivatives, ∀ z, z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe →
        ForwardTarget A far i z → on i z →
        ‖((O.evaluation i).raw t.sign ⟨t.band.castSucc, 0⟩).jet word z -
          nextZeroPrefixJet (O.evaluation i) limit t.sign t.band word z‖ ≤
            (O.bounds.constant + K₁ + count * K₂) * Real.exp
              (-min p q * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
    intro t ht hgap hzero hq hcard i word hword z fringe target hon
    have room : z ∈ ((O.family.test i).geometry.room t.sign t.band).domain := fringe.1
    have scale_nonneg := packetTestScale_nonneg (O.family.test i) t.sign t.band z room
    set x := (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re with hx
    have forwardAt : ForwardTarget A H₀ i z := target.left
    have cover := O.cover_of_window ready forwardAt (window i z forwardAt)
    have admitted : z ∈ (O.family.test i).admittedRegion O.bounds.threshold t.sign t.band .fringe :=
      ⟨fringe, window i z forwardAt, (ready i z forwardAt).2⟩
    have parent : z ∈ (O.evaluation i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ :=
      cover.1 _ _ (.inl ⟨t.band, t.prefixValues, rfl, by rw [hzero]; exact labels t.sign t.band,
        ((O.family.test i).geometry.room t.sign t.band).fringe_subset_belowSide fringe⟩)
    have child {a : ℝ}
        (use : (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
          P.working.domainUses) :
        z ∈ (O.evaluation i).domain t.sign (PacketLabel.child t.band t.prefixValues a) :=
      cover.1 _ _ (.inr ⟨_, use, rfl, rfl, rfl, .inr (.inl ⟨rfl, rfl⟩), fringe⟩)
    let terms := (P.truncation t ht).terms
    -- the planned transition, read in its explicit form at the point
    let single := Hilbert16.ExponentialMonomial.transitionFormulaEvaluationOn (O.evaluation i) t
      (O.bounds.transition t ht).truncation.terms (D := {z}) (fun _ h => h ▸ fringe)
      (fun _ h => h ▸ parent)
      (fun a ha _ h => h ▸ child (by
        rw [cuts.1 t ht] at ha
        exact P.child_use t ht a ha))
    have planned : Hilbert16.ExponentialMonomial.transitionRemainderJet (O.evaluation i) t terms word z =
        ((O.bounds.transition t ht).evaluation i).jet word z := by
      have same' := Hilbert16.PacketCalculus.SourceAlgebra.formulaEvaluation_jet_unique single
        ((O.bounds.transition t ht).evaluation i) word (mem_singleton z) admitted
      change Hilbert16.ExponentialMonomial.transitionRemainderJet (O.evaluation i) t
        (O.bounds.transition t ht).truncation.terms word z = _ at same'
      have hterms : (O.bounds.transition t ht).truncation.terms = terms := by rw [cuts.1 t ht]
      rw [← hterms]
      exact same'
    have split := transitionRemainderJet_split (O.evaluation i) t (subset_refl terms) word z
    rw [Finset.sdiff_self, Finset.filter_empty, Finset.sum_empty, sub_zero, planned] at split
    have identity := parent_eq_remainder_add (O.evaluation i) t terms word room
    have exact' : ∀ a : ℝ, a ∈ terms ↔ a ∈ C.tree.children t.sign t.band 0 ∧ a < (P.truncation t ht).cutoff := by
      intro a
      rw [← hzero]
      exact (P.truncation t ht).exact_terms a
    have cutoff_pos : 0 < (P.truncation t ht).cutoff := (qpos.trans_le hq).trans (P.truncation t ht).deeper
    have next := zeroChild_eq_next (O.evaluation i) t.sign t.band word room terms cutoff_pos exact'
      (fun h₀ => by
        have := child (P.child_use t ht 0 h₀)
        rw [hzero] at this
        exact this)
      (fun h => cover.1 _ _ (.inr ⟨_, uses t.sign t.band h, rfl, rfl, rfl, .inr (.inl ⟨rfl, rfl⟩), fringe⟩))
      coefficients agree
    rw [hzero] at identity
    have explicit (a : ℝ) := explicitChildJet_eq (O.evaluation i) t a word room
    simp only [explicit] at split
    have difference : ((O.evaluation i).raw t.sign ⟨t.band.castSucc, 0⟩).jet word z -
        nextZeroPrefixJet (O.evaluation i) limit t.sign t.band word z =
        ((O.bounds.transition t ht).evaluation i).jet word z +
          ∑ c ∈ terms.filter (· < 0), transitionChildJet (O.evaluation i) t c word z +
          ∑ c ∈ terms.filter (0 < ·), transitionChildJet (O.evaluation i) t c word z := by
      rw [← next, identity, split]
      ring
    rw [difference]
    have b₀ : ‖((O.bounds.transition t ht).evaluation i).jet word z‖ ≤ O.bounds.constant * Real.exp (-t.budget * x) :=
      (O.bounds.transition t ht).estimate i word (words word hword) z admitted
    have b₁ : ‖∑ c ∈ terms.filter (· < 0), transitionChildJet (O.evaluation i) t c word z‖ ≤
        K₁ * Real.exp (-t.budget * x) :=
      (norm_sum_le _ _).trans (deleted i t ht hgap hzero word hword z fringe target.right.left hon)
    have b₂ : ‖∑ c ∈ terms.filter (0 < ·), transitionChildJet (O.evaluation i) t c word z‖ ≤
        count * K₂ * Real.exp (-p * x) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun a ha => small i t ht hgap hzero word hword z fringe target.right.right a
        (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hK₂) (Real.exp_nonneg _)
    have e₁ : Real.exp (-t.budget * x) ≤ Real.exp (-min p q * x) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right p q])
    have e₂ : Real.exp (-p * x) ≤ Real.exp (-min p q * x) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left p q])
    have constant_nonneg := O.bounds.constant_positive.le
    calc _ ≤ ‖((O.bounds.transition t ht).evaluation i).jet word z +
            ∑ c ∈ terms.filter (· < 0), transitionChildJet (O.evaluation i) t c word z‖ +
          ‖∑ c ∈ terms.filter (0 < ·), transitionChildJet (O.evaluation i) t c word z‖ := norm_add_le _ _
      _ ≤ (‖((O.bounds.transition t ht).evaluation i).jet word z‖ +
            ‖∑ c ∈ terms.filter (· < 0), transitionChildJet (O.evaluation i) t c word z‖) +
          ‖∑ c ∈ terms.filter (0 < ·), transitionChildJet (O.evaluation i) t c word z‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (O.bounds.constant * Real.exp (-min p q * x) + K₁ * Real.exp (-min p q * x)) +
            count * K₂ * Real.exp (-min p q * x) :=
          add_le_add (add_le_add (b₀.trans (mul_le_mul_of_nonneg_left e₁ constant_nonneg))
            (b₁.trans (mul_le_mul_of_nonneg_left e₁ hK₁)))
            (b₂.trans (mul_le_mul_of_nonneg_left e₂ (mul_nonneg count_nonneg hK₂)))
      _ = (O.bounds.constant + K₁ + count * K₂) * Real.exp (-min p q * x) := by ring
  refine ⟨O.bounds.constant + K₁ + count * K₂, min p q, far,
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg O.bounds.constant_positive hK₁) (mul_nonneg count_nonneg hK₂),
    lt_min ppos qpos, c₀.append (c₁.append c₂), ?_⟩
  intro word hword i sign j z fringe target hon
  obtain ⟨ht, hgap, tsign, tband, tzero, _⟩ := pick_spec (sign, j)
  have hq : q ≤ (pick (sign, j)).budget := qle (sign, j)
  have hcard : ((((P.truncation (pick (sign, j)) ht).terms.filter (0 < ·)).card : ℕ) : ℝ) ≤ count :=
    Finset.single_le_sum (f := countOf) (fun sj _ => countOf_nonneg sj) (Finset.mem_univ (sign, j))
  have := key (pick (sign, j)) ht hgap tzero hq hcard i word hword z
    (by rw [tsign, tband]; exact fringe) target hon
  rw [tsign, tband] at this
  exact this

/-- The gap estimate when the negative children are small throughout the forward domain. -/
theorem zeroPrefixGaps_of_planned (O : FlagPacketResponse A seed) {asked : PacketRequest m n k b}
    (words : ∀ word ∈ asked.derivatives, word ∈ P.working.derivatives)
    (forward : ∃ H : RateThreshold m, CommonFar A H ∧ ResponseAtTargets O H) (cuts : PlannedCuts P O)
    (labels : ∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ P.working.labels)
    (uses : ∀ sign (j : Fin m) (h : j.val + 1 < m),
      ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
        backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ P.working.domainUses)
    (coefficients : ∀ sign, closure P.working.ordinary.larger ⊆ (C.coefficient sign 0).domain)
    (agree : EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure P.working.ordinary.larger))
    (gap : TransitionRequest m → Prop)
    (gapTransitions : ∀ sign (j : Fin m), ∃ t, ∃ _ : t ∈ P.working.transitions,
      gap t ∧ t.sign = sign ∧ t.band = j ∧ t.prefixValues = 0 ∧ 0 < t.budget)
    (negative : ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar A H ∧
      ∀ i t (ht : t ∈ P.working.transitions), gap t → t.prefixValues = 0 →
        ∀ word ∈ asked.derivatives, ∀ z, z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe →
        ForwardTarget A H i z →
        ∑ a ∈ (P.truncation t ht).terms.filter (· < 0), ‖transitionChildJet (O.evaluation i) t a word z‖ ≤
          K * Real.exp (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (positive : ∃ (K p : ℝ) (H : RateThreshold m), 0 ≤ K ∧ 0 < p ∧ CommonFar A H ∧
      ∀ i t (ht : t ∈ P.working.transitions), gap t → t.prefixValues = 0 →
        ∀ word ∈ asked.derivatives, ∀ z, z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe →
        ForwardTarget A H i z → ∀ a ∈ (P.truncation t ht).terms, 0 < a →
          ‖transitionChildJet (O.evaluation i) t a word z‖ ≤ K * Real.exp
            (-p * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ZeroPrefixGaps asked O := by
  obtain ⟨K, H, K0, common, small⟩ := negative
  exact (zeroPrefixGaps_of_plannedOn O words forward cuts labels uses coefficients agree gap gapTransitions
    (on := fun _ _ => True)
    ⟨K, H, K0, common, fun i t ht hg hz word hw z fringe target _ => small i t ht hg hz word hw z fringe target⟩
    positive).all

#print axioms parent_eq_remainder_add
#print axioms zeroChild_eq_next
#print axioms zeroPrefixGaps_of_planned

end Reply

end Hilbert16.CleanRoom
