import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularPreparedEarlierFold
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedAdvance
/-! # Advance the selected prepared exponent

At each nonterminal band the earlier finite siblings are upgraded
before the selected coefficient is continued. The next answer and its
angles depend only on the prefix and those earlier numerical estimates.
Source: 03-separation.tex:1053–1115,1211–1255,1335–1354.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6000000 in
/-- Advance the selected exponent on the same prepared scalar answers.
The earlier upgrades and the chosen continuation share a cofinal tail. -/
theorem exists_workingAdvance_of_recordedSelections
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth)
    (tails : TrackedCertificatesOnTails V near D growth) (regime : PacketRegimeWitness C)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (parent : P.Answer) (p : Fin m) (ell : Space m) (hp : p.val + 1 < m)
    (O : OrdinaryRoom n b) (room : O.larger ⊆ (P.working parent).ordinary.larger)
    (eps extra : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (extra0 : ∀ j, 0 < extra j)
    (epsBound : ∀ j ∈ (P.working parent).retainedJoins, eps j ≤ (P.working parent).maximumJoinEpsilon j)
    (joins : (P.working parent).retainedJoins = Finset.univ.filter (· < p))
    (old side power : ℝ) (old0 : 0 ≤ old) (powerLow : 2 < power) (powerHigh : power ≤ V.power)
    (priorChoice : ∀ c ∈ earlierChildSet C p ell (ell p),
      PreparedPhaseSelection P parent (childRequestAt C (P.working parent) p ell c 1 one_pos))
    (chosen : PreparedPhaseSelection P parent (childRequestAt C (P.working parent) p ell (ell p) 1 one_pos))
    (earlierRecorded : ∀ c (hc : c ∈ earlierChildSet C p ell (ell p)),
      RecordedCutoffContinuation V near D P (priorChoice c hc).answer)
    (recorded : RecordedCutoffContinuation V near D P chosen.answer)
    (zero : ∀ c ∈ earlierChildSet C p ell (ell p), ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    let R := P.working parent
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    ∃ (next : P.Answer) (shift clock weight : ℝ) (angle : Fin m → ℝ),
      0 ≤ shift ∧ 0 ≤ clock ∧ (∀ j, 0 < angle j ∧ angle j ≤ (P.working next).maximumJoinEpsilon j) ∧
      (P.working next).retainedJoins = Finset.univ.filter (· < nextBand) ∧
      (P.working next).ordinary.larger = R.ordinary.larger ∧ next = chosen.answer ∧
      ∀ Q : TerminalWorkingPrefix D p ell,
        WindowWorkingPrefixWithCharges V near growth O R old side power 0 eps Q →
        ∃ (N : ℕ) (Q' : TerminalWorkingPrefix D nextBand ell),
          WindowWorkingPrefixWithCharges V near growth O (P.working next) clock weight power 0 angle Q' ∧
          CofinalRoomAdvance Q.source Q'.source N shift := by
  classical
  dsimp only
  let R := P.working parent
  let nextBand : Fin m := ⟨p.val + 1, hp⟩
  obtain ⟨prior, pass⟩ := exists_workingEarlier_of_recordedSelections V near D P tails regime cutoffs parent p ell (ell p) hp
    O room eps extra eps0 extra0 epsBound joins old side power old0 powerLow powerHigh priorChoice earlierRecorded zero
  let number (t : ℝ) : EarlierUpgradeNumbers :=
    if covered : t ∈ earlierChildSet C p ell (ell p) then prior t covered else ⟨1, 1, 0, one_pos, one_pos⟩
  have before (j : Fin m) (held : j ∈ R.retainedJoins) : j < p := by
    rw [joins] at held
    exact (Finset.mem_filter.mp held).2
  have down (i j : Fin m) (order : i ≤ j) (held : j ∈ R.retainedJoins) : i ∈ R.retainedJoins := by
    rw [joins]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, order.trans_lt (before j held)⟩
  have fresh : p ∉ R.retainedJoins := fun h => lt_irrefl p (before p h)
  obtain ⟨B, exactAnswer, _⟩ := PreparedPhaseSelection.exists_childContourOn V near D P parent p ell (ell p) hp chosen
    (cutoffs chosen.answer) eps extra eps0 extra0 epsBound fresh number
  let W := P.working B.answer
  let clock := workingChildClockBound old 0 0 B.lead
  have clock0 : 0 ≤ clock := old0.trans ((le_max_left _ _).trans (le_max_left _ _))
  have nextJoins : W.retainedJoins = Finset.univ.filter (· < nextBand) := by
    rw [B.joins, joins]
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    change (j = p ∨ j.val < p.val) ↔ j.val < p.val + 1
    constructor
    · rintro (rfl | earlier)
      · exact Nat.lt_succ_self _
      · omega
    · intro earlier
      by_cases last : j.val = p.val
      · exact Or.inl (Fin.ext last)
      · exact Or.inr (by omega)
  obtain ⟨shift, weight, shift0, _, advance⟩ := exists_nestedCutoffAdvance_of_recordedContinuation
    (old := old) V near D P B.answer (exactAnswer.symm ▸ recorded) tails B.backstep p ell hp B.angle B.positive B.cap power (side + 1)
    powerLow powerHigh B.small B.lead_nonnegative one_pos B.seam
    (childRequestAtNamed_refinesExceptAngles B.demands.exceptAngles) B.demands.exceptAngles B.window B.joins B.cutoff
  refine ⟨B.answer, shift, clock, weight, B.angle, shift0, clock0, fun j => ⟨B.positive j, B.cap j⟩,
    nextJoins, Subset.antisymm B.demands.exceptAngles.larger B.room, exactAnswer, ?_⟩
  intro Q state
  obtain ⟨N, earlier, siblings, tail, kept, paid⟩ := pass Q state
  have ready : SelectedEarlierReady (earlierChildSet_finite C p ell (ell p)).toFinset number earlier := by
    refine ⟨fun c hc => siblings c ((Set.Finite.mem_toFinset _).mp hc), fun c hc => ?_⟩
    have member := (Set.Finite.mem_toFinset _).mp hc
    simpa only [number, dite_eq_left member] using paid c member
  have request : earlier.request = R := kept.request
  have childClosed (i j : Fin m) (order : i ≤ j)
      (hj : j ∈ earlier.request.retainedJoins) : i ∈ earlier.request.retainedJoins := by
    rw [request] at hj ⊢
    exact down i j order hj
  have childHeld (j : Fin m) (hj : j ∈ earlier.request.retainedJoins) : B.angle j = eps j := by
    rw [request] at hj
    exact B.retained j hj
  have childNew (j : Fin m) (hj : j ∉ earlier.request.retainedJoins) : 2 * B.angle j ≤ eps j := by
    rw [request] at hj
    exact B.narrowed j hj
  obtain ⟨M, Q', settled, step⟩ := advance earlier O side eps kept (room.trans B.room) ready
    childClosed childHeld childNew le_rfl
  have aligned : CofinalRoomAdvance Q.source earlier.source N 0 := by
    simpa only [Nat.add_zero] using (CofinalRoomAdvance.refl Q.source).on_working_prefix_tail tail
  exact ⟨M + N, Q', settled, by simpa only [zero_add] using aligned.trans step⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
