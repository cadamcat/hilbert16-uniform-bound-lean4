import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RetainedPacketStates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AnchorAboveBackstep
import Hilbert16.Blueprint.Pending.IdentityRetainedPacketState
import Hilbert16.Blueprint.Systems
/-! # Complete continuations of retained finite states -/

namespace Hilbert16.Blueprint
namespace RetainedStateClosure


private theorem laterRequestExtension_trans {m n k : ℕ} {b : Space n}
    {R O Q : PacketRequest m n k b}
    (hRO : LaterRequestExtension R O) (hOQ : LaterRequestExtension O Q) :
    LaterRequestExtension R Q := by
  refine ⟨hRO.1.trans hOQ.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact le_trans (hRO.2.1 j hj) (hOQ.2.1 j (hRO.1.2.1 hj))
  · intro p hp
    exact hOQ.2.2.1 p (hRO.2.2.1 p hp)
  · exact le_trans hOQ.2.2.2.1 hRO.2.2.2.1
  · exact le_trans hRO.2.2.2.2.1 hOQ.2.2.2.2.1
  · intro r hr hrR j hj l hlj
    by_cases hrO : r ∈ O.normalizations
    · exact hRO.2.2.2.2.2.1 r hrO hrR j hj l hlj
    · exact hOQ.2.2.2.2.2.1 r hr hrO j (hRO.1.2.1 hj) l hlj
  · intro t ht hj
    exact hRO.2.2.2.2.2.2 t (hOQ.2.2.2.2.2.2 t ht (hRO.1.2.1 hj)) hj

private theorem refines_withBackstep {m n k : ℕ} {b : Space n}
    (Q : PacketRequest m n k b) (B : ℝ) (hB : Q.backstep ≤ B) :
    Q.Refines (Q.withBackstep B hB) := by
  refine ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _, fun _ h => h,
    le_rfl, fun _ => le_rfl, fun _ h => h, Finset.Subset.refl _, le_rfl, le_rfl, hB,
    subset_rfl, subset_rfl, fun _ h => h⟩

private theorem laterRequestExtension_withBackstep {m n k : ℕ} {b : Space n}
    {R Q : PacketRequest m n k b} (later : LaterRequestExtension R Q)
    (B : ℝ) (hB : Q.backstep ≤ B) :
    LaterRequestExtension R (Q.withBackstep B hB) := by
  refine ⟨later.1.trans (refines_withBackstep Q B hB), ?_, ?_, ?_, ?_, ?_, later.2.2.2.2.2.2⟩
  · intro j hj
    exact later.2.1 j hj
  · intro p hp
    exact later.2.2.1 p hp
  · exact later.2.2.2.1
  · exact later.2.2.2.2.1
  · intro r hr hrR j hj l hlj
    exact later.2.2.2.2.2.1 r hr hrR j hj l hlj

private theorem laterRequestExtension_of_withBackstep {m n k : ℕ} {b : Space n}
    {R₀ R_next : PacketRequest m n k b} (later : LaterRequestExtension R₀ R_next)
    (backstep : ℝ) (hinc : R₀.backstep ≤ backstep) (hle : backstep ≤ R_next.backstep) :
    LaterRequestExtension (R₀.withBackstep backstep hinc) R_next := by
  rcases later with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, h13⟩, g1, g2, g3, g4, g5⟩
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hle, h12, h13⟩, g1, g2, g3, g4, g5⟩

private theorem samePacketPath_symm {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SamePacketPath T U) : SamePacketPath U T :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

private theorem samePacketPath_trans {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R1 R2 R3 : PacketRequest m n k b} {T1 : PacketTest F n b R1}
    {T2 : PacketTest F n b R2} {T3 : PacketTest F n b R3}
    (h12 : SamePacketPath T1 T2) (h23 : SamePacketPath T2 T3) : SamePacketPath T1 T3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, h12.2.2.1.trans h23.2.2.1,
   h12.2.2.2.1.trans h23.2.2.2.1, h12.2.2.2.2.1.trans h23.2.2.2.2.1, h12.2.2.2.2.2.trans h23.2.2.2.2.2⟩

private theorem retainedDemands_withBackstep {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {h : V.History} (S : RetainedPacketState V h)
    {Q : PacketRequest m n k b} (words : HeldDemandsKept S.state.request Q)
    (B : ℝ) (hB : Q.backstep ≤ B) :
    HeldDemandsKept (V.state h).request (Q.withBackstep B hB) := by
  rw [S.request] at words
  exact ⟨words.words, ⟨words.items.labels, words.items.uses, words.items.normalizations,
    words.items.transitions, words.items.earlierTransitions⟩, words.entries⟩

noncomputable def adjoinNextHistory {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} (V : PacketPathSupply C D)
    (w : Σ h : V.History, RetainedPacketState V h) (Q : PacketRequest m n k b)
    (hr : LaterRequestExtension w.2.state.request Q) (words : HeldDemandsKept w.2.state.request Q) :
    Σ h : V.History, RetainedPacketState V h := by
  let h := w.1
  let S := w.2
  let currentAnchor := (S.state.family.test ()).workingAnchor
  let B := max Q.backstep (currentAnchor + 1)
  have hB : Q.backstep ≤ B := le_max_left _ _
  have hlaterQ' : LaterRequestExtension S.state.request (Q.withBackstep B hB) :=
    laterRequestExtension_withBackstep hr B hB
  have hlaterOrig : LaterRequestExtension (V.state h).request (Q.withBackstep B hB) :=
    laterRequestExtension_trans S.extension hlaterQ'
  have nativeDemands := retainedDemands_withBackstep S words B hB
  let h_next := V.next h (Q.withBackstep B hB) hlaterOrig nativeDemands
  let S_next := (identity_retained_packet_state V h_next).choose
  exact ⟨h_next, S_next⟩

/-- Use histories Sigma h, RetainedPacketState V h; state is the recorded
actual state. Identity witnesses embed all original histories. For a
later request Q, raise ONLY its backstep to max(Q.backstep,currentAnchor+1)
and call the original V.next on the underlying history. Its anchor is at least
that backstep by backstep_le_workingAnchor; return its identity witness.
Refines.trans and the retained request equality prove requested/compatible.
All non-backstep request contents agree with the underlying history;
old joins agree by epsilon/good and actual paths/lifts by same_path/lifts.
Clock/gap entries follow from ControlledPacketTests comparison fields.
through_anchors uses original histories embedded by identity witnesses.
No new actual functions, germs or interpolation bounds are manufactured.
Source: 03-separation.tex:91–112,1211–1287;04-calculus.tex:34–42. -/
theorem adjoin_retained_states
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C}
    (V : PacketPathSupply C D) :
    ∃ (W : PacketPathSupply C D) (old : V.History → W.History)
      (added : ∀ h : V.History, RetainedPacketState V h → W.History),
      (∀ h, W.state (old h) = V.state h) ∧
      ∀ h S, W.state (added h S) = S.state := by
  let History := Σ h : V.History, RetainedPacketState V h
  let state : History → PacketPathState C := fun w => w.2.state
  let old : V.History → History := fun h => ⟨h, (identity_retained_packet_state V h).choose⟩
  let added : ∀ h : V.History, RetainedPacketState V h → History := fun h S => ⟨h, S⟩
  have hold : ∀ h, state (old h) = V.state h := fun h => (identity_retained_packet_state V h).choose_spec
  have hadded : ∀ h S, state (added h S) = S.state := fun h S => rfl
  let next : ∀ (w : History) (Q : PacketRequest m n k b),
      LaterRequestExtension (state w).request Q → HeldDemandsKept (state w).request Q → History :=
    fun w Q hr words => adjoinNextHistory V w Q hr words
  have hnext_eq : ∀ w Q hr words, (next w Q hr words).2.state =
      V.state (V.next w.1 (Q.withBackstep (max Q.backstep ((w.2.state.family.test ()).workingAnchor + 1)) (le_max_left _ _))
        (laterRequestExtension_trans w.2.extension (laterRequestExtension_withBackstep hr
          (max Q.backstep ((w.2.state.family.test ()).workingAnchor + 1)) (le_max_left _ _)))
        (retainedDemands_withBackstep w.2 words _ _)) := by
    intro w Q hr words
    change (identity_retained_packet_state V _).choose.state = _
    exact (identity_retained_packet_state V _).choose_spec
  refine ⟨{
    History := History
    state := state
    free_rules := fun w => w.2.same_path.followsFreeRules (V.free_rules w.1)
    next := next
    requested := ?_
    compatible := ?_
    initial_joins := V.initial_joins
    extension_joins := ?_
    clock_expression := fun w => (state w).family.logarithm_comparisons ⟨m - 1, by have hpos := C.firstBand.isLt; omega⟩
    gap_expressions := fun w j l hjl => (state w).family.gap_comparisons j l hjl
    same_path := ?_
    anchor := ?_
    lifts := ?_
    joins := ?_
    join_collars := ?_
    collar_window := ?_
    through_anchors := ?_
  }, old, added, hold, hadded⟩
  · intro w Q hr words
    let h := w.1
    let S := w.2
    let currentAnchor := (S.state.family.test ()).workingAnchor
    let B := max Q.backstep (currentAnchor + 1)
    have hB : Q.backstep ≤ B := le_max_left _ _
    have hlaterQ' : LaterRequestExtension S.state.request (Q.withBackstep B hB) :=
      laterRequestExtension_withBackstep hr B hB
    have hlaterOrig : LaterRequestExtension (V.state h).request (Q.withBackstep B hB) :=
      laterRequestExtension_trans S.extension hlaterQ'
    have nativeDemands := retainedDemands_withBackstep S words B hB
    have hreq := V.requested h (Q.withBackstep B hB) hlaterOrig nativeDemands
    rw [show state (next w Q hr words) = V.state (V.next h (Q.withBackstep B hB) hlaterOrig nativeDemands) from hnext_eq w Q hr words]
    exact (refines_withBackstep Q B hB).trans hreq
  · intro w Q hr words
    let h := w.1
    let S := w.2
    let currentAnchor := (S.state.family.test ()).workingAnchor
    let B := max Q.backstep (currentAnchor + 1)
    have hB : Q.backstep ≤ B := le_max_left _ _
    have hlaterQ' : LaterRequestExtension S.state.request (Q.withBackstep B hB) :=
      laterRequestExtension_withBackstep hr B hB
    have hlaterOrig : LaterRequestExtension (V.state h).request (Q.withBackstep B hB) :=
      laterRequestExtension_trans S.extension hlaterQ'
    have nativeDemands := retainedDemands_withBackstep S words B hB
    have hcomp := V.compatible h (Q.withBackstep B hB) hlaterOrig nativeDemands
    have hreq := V.requested h (Q.withBackstep B hB) hlaterOrig nativeDemands
    rw [show state (next w Q hr words) = V.state (V.next h (Q.withBackstep B hB) hlaterOrig nativeDemands) from hnext_eq w Q hr words]
    have hle_back : S.backstep ≤ (V.state (V.next h (Q.withBackstep B hB) hlaterOrig nativeDemands)).request.backstep := by
      rcases hr.1 with ⟨_, _, _, _, _, _, _, _, _, _, hback, _, _⟩
      rcases hreq with ⟨_, _, _, _, _, _, _, _, _, _, hreq_back, _, _⟩
      have hSreq : S.state.request.backstep = S.backstep := by
        rw [S.request]
        rfl
      rw [hSreq] at hback
      change B ≤ _ at hreq_back
      linarith
    rw [S.request]
    exact laterRequestExtension_of_withBackstep hcomp S.backstep S.backstep_increases hle_back
  · intro w Q hr words
    let h := w.1
    let S := w.2
    let currentAnchor := (S.state.family.test ()).workingAnchor
    let B := max Q.backstep (currentAnchor + 1)
    have hB : Q.backstep ≤ B := le_max_left _ _
    have hlaterQ' : LaterRequestExtension S.state.request (Q.withBackstep B hB) :=
      laterRequestExtension_withBackstep hr B hB
    have hlaterOrig : LaterRequestExtension (V.state h).request (Q.withBackstep B hB) :=
      laterRequestExtension_trans S.extension hlaterQ'
    have nativeDemands := retainedDemands_withBackstep S words B hB
    have hext := V.extension_joins h (Q.withBackstep B hB) hlaterOrig nativeDemands
    rw [show state (next w Q hr words) = V.state (V.next h (Q.withBackstep B hB) hlaterOrig nativeDemands) from hnext_eq w Q hr words]
    exact hext
  · intro w Q hr words
    let h := w.1
    let S := w.2
    let currentAnchor := (S.state.family.test ()).workingAnchor
    let B := max Q.backstep (currentAnchor + 1)
    have hB : Q.backstep ≤ B := le_max_left _ _
    have hlaterQ' : LaterRequestExtension S.state.request (Q.withBackstep B hB) :=
      laterRequestExtension_withBackstep hr B hB
    have hlaterOrig : LaterRequestExtension (V.state h).request (Q.withBackstep B hB) :=
      laterRequestExtension_trans S.extension hlaterQ'
    have nativeDemands := retainedDemands_withBackstep S words B hB
    have hsame := V.same_path h (Q.withBackstep B hB) hlaterOrig nativeDemands
    have hsymm := samePacketPath_symm S.same_path
    have htrans := samePacketPath_trans hsymm hsame
    have hst : state (next w Q hr words) = V.state (V.next h (Q.withBackstep B hB) hlaterOrig nativeDemands) := hnext_eq w Q hr words
    rw [hst]
    exact htrans
  · intro w Q hr words
    let h := w.1
    let S := w.2
    let currentAnchor := (S.state.family.test ()).workingAnchor
    let B := max Q.backstep (currentAnchor + 1)
    have hB : Q.backstep ≤ B := le_max_left _ _
    have hlaterQ' : LaterRequestExtension S.state.request (Q.withBackstep B hB) :=
      laterRequestExtension_withBackstep hr B hB
    have hlaterOrig : LaterRequestExtension (V.state h).request (Q.withBackstep B hB) :=
      laterRequestExtension_trans S.extension hlaterQ'
    have nativeDemands := retainedDemands_withBackstep S words B hB
    have hreq := V.requested h (Q.withBackstep B hB) hlaterOrig nativeDemands
    rcases hreq with ⟨_, _, _, _, _, _, _, _, _, _, hreq_back, _, _⟩
    change B ≤ _ at hreq_back
    have hB2 : currentAnchor + 1 ≤ B := le_max_right _ _
    let T_next := (V.state (V.next h (Q.withBackstep B hB) hlaterOrig nativeDemands)).family.test ()
    have hanchor_le := PacketTest.backstep_le_workingAnchor T_next
    have hst : state (next w Q hr words) = V.state (V.next h (Q.withBackstep B hB) hlaterOrig nativeDemands) := hnext_eq w Q hr words
    rw [hst]
    change currentAnchor ≤ T_next.workingAnchor
    linarith
  · intro w Q hr words
    let h := w.1
    let S := w.2
    let currentAnchor := (S.state.family.test ()).workingAnchor
    let B := max Q.backstep (currentAnchor + 1)
    have hB : Q.backstep ≤ B := le_max_left _ _
    have hlaterQ' : LaterRequestExtension S.state.request (Q.withBackstep B hB) :=
      laterRequestExtension_withBackstep hr B hB
    have hlaterOrig : LaterRequestExtension (V.state h).request (Q.withBackstep B hB) :=
      laterRequestExtension_trans S.extension hlaterQ'
    have nativeDemands := retainedDemands_withBackstep S words B hB
    have hvlifts := V.lifts h (Q.withBackstep B hB) hlaterOrig nativeDemands
    have hst : state (next w Q hr words) = V.state (V.next h (Q.withBackstep B hB) hlaterOrig nativeDemands) := hnext_eq w Q hr words
    rw [hst]
    exact hvlifts.trans S.lifts.symm
  · intro w Q hr words sign j hj
    let h := w.1
    let S := w.2
    let currentAnchor := (S.state.family.test ()).workingAnchor
    let B := max Q.backstep (currentAnchor + 1)
    have hB : Q.backstep ≤ B := le_max_left _ _
    have hlaterQ' : LaterRequestExtension S.state.request (Q.withBackstep B hB) :=
      laterRequestExtension_withBackstep hr B hB
    have hlaterOrig : LaterRequestExtension (V.state h).request (Q.withBackstep B hB) :=
      laterRequestExtension_trans S.extension hlaterQ'
    have nativeDemands := retainedDemands_withBackstep S words B hB
    have hj_h : j ∈ (V.state h).request.retainedJoins := by
      have hSreq : S.state.request.retainedJoins = (V.state h).request.retainedJoins := by
        rw [S.request]
        rfl
      rwa [← hSreq]
    have hvjoins := V.joins h (Q.withBackstep B hB) hlaterOrig nativeDemands sign j hj_h
    have hst : state (next w Q hr words) = V.state (V.next h (Q.withBackstep B hB) hlaterOrig nativeDemands) := hnext_eq w Q hr words
    rw [hst]
    constructor
    · rw [congr_fun S.epsilon j]
      exact hvjoins.1
    · intro u hu_next hu_curr
      rw [congr_fun (S.good sign j) u]
      apply hvjoins.2 u hu_next
      rw [((V.state h).family.test ()).geometry.common_start]
      have hu_current : (S.state.family.test ()).geometry.commonStart < u := by
        change ((S.state.family.test ()).geometry.room sign j).start < u at hu_curr
        rwa [(S.state.family.test ()).geometry.common_start sign j] at hu_curr
      exact S.start.trans_lt hu_current
  · intro w Q hr words sign j hj hm z hz hzstart
    let h := w.1
    let S := w.2
    let currentAnchor := (S.state.family.test ()).workingAnchor
    let B := max Q.backstep (currentAnchor + 1)
    have hB : Q.backstep ≤ B := le_max_left _ _
    have hlaterQ' : LaterRequestExtension S.state.request (Q.withBackstep B hB) :=
      laterRequestExtension_withBackstep hr B hB
    have hlaterOrig : LaterRequestExtension (V.state h).request (Q.withBackstep B hB) :=
      laterRequestExtension_trans S.extension hlaterQ'
    have nativeDemands := retainedDemands_withBackstep S words B hB
    have hj_h : j ∈ (V.state h).request.retainedJoins := by
      have hSreq : S.state.request.retainedJoins = (V.state h).request.retainedJoins := by
        rw [S.request]
        rfl
      rwa [← hSreq]
    have hst : state (next w Q hr words) = V.state (V.next h (Q.withBackstep B hB) hlaterOrig nativeDemands) := hnext_eq w Q hr words
    rw [hst] at hz
    have hstart_h : (((V.state h).family.test ()).geometry.room sign j).start < z.re := by
      rw [((V.state h).family.test ()).geometry.common_start]
      have hz_current : (S.state.family.test ()).geometry.commonStart < z.re := by
        change ((S.state.family.test ()).geometry.room sign j).start < z.re at hzstart
        rwa [(S.state.family.test ()).geometry.common_start sign j] at hzstart
      exact S.start.trans_lt hz_current
    exact S.collars sign j z
      (V.join_collars h (Q.withBackstep B hB) hlaterOrig nativeDemands sign j hj_h hm z hz hstart_h) hzstart
  · intro w Q hr words
    let h := w.1
    let S := w.2
    let currentAnchor := (S.state.family.test ()).workingAnchor
    let B := max Q.backstep (currentAnchor + 1)
    have hB : Q.backstep ≤ B := le_max_left _ _
    have hlaterQ' : LaterRequestExtension S.state.request (Q.withBackstep B hB) :=
      laterRequestExtension_withBackstep hr B hB
    have hlaterOrig : LaterRequestExtension (V.state h).request (Q.withBackstep B hB) :=
      laterRequestExtension_trans S.extension hlaterQ'
    have nativeDemands := retainedDemands_withBackstep S words B hB
    have hst : state (next w Q hr words) = V.state (V.next h (Q.withBackstep B hB) hlaterOrig nativeDemands) := hnext_eq w Q hr words
    rw [hst]
    exact V.collar_window h (Q.withBackstep B hB) hlaterOrig nativeDemands
  · intro R T
    obtain ⟨I, hist, hhist⟩ := V.through_anchors R T
    refine ⟨I, fun q => old (hist q), ?_⟩
    intro q
    obtain ⟨hreq, htest, hlift⟩ := hhist q
    have hst : state (old (hist q)) = V.state (hist q) := hold (hist q)
    rw [hst]
    exact ⟨hreq, htest, hlift⟩

end RetainedStateClosure

/-- The complete continuation constructor has exactly the original
retained-state interface. Source: 03-separation.tex:91–112,1211–1287. -/
theorem adjoin_retained_packet_states_proof : type_of% @RetainedStateClosure.adjoin_retained_states :=
  @RetainedStateClosure.adjoin_retained_states

end Hilbert16.Blueprint

#print axioms Hilbert16.Blueprint.RetainedStateClosure.adjoin_retained_states

#print axioms Hilbert16.Blueprint.adjoin_retained_packet_states_proof
