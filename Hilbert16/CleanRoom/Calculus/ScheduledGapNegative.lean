import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveChildren
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveNegativeLast
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWeight
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ScheduledChildTargets
import Hilbert16.CleanRoom.Calculus.ScheduledGapDomains
import Hilbert16.CleanRoom.Calculus.ScheduledGapNormalized
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalNegativeJet
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.Retest.FormalArray
/-! # The sum of the negative terms in the gap transitions

On the last band the negative terminal germs are zero. On every
earlier band the decay of the actual jets of a deleted child pays
the derivatives of its shift. The sum uses just the finite terms
in the truncations of this response.
Source: `03-separation.tex:91–147`,
`04-calculus.tex:34–77,494–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {U : Set (ComplexSpace n)}
  {ι : Type} {P : PlannedPacketRequest K Q} {A : ControlledPacketTests F b P.working ι}
  {seed : ∀ i, PacketFlagEvaluation K (A.test i)} {O : FlagPacketResponse A seed}
  {rate lead : ℝ}

theorem GapDomains.lastJet (domains : GapDomains K U)
    (positive : K.tree.array.IsPositive) (inside : P.working.ordinary.larger ⊆ U)
    {T : PacketTest F n b P.working} (E : PacketEvaluation K T)
    (t : TransitionRequest m) (ht : t ∈ P.working.transitions)
    (last : t.band.val + 1 = m) (zero : t.prefixValues = 0)
    (a : ℝ) (term : a ∈ (P.truncation t ht).terms) (negative : a < 0)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (fringe : z ∈ (T.geometry.room t.sign t.band).fringe)
    (here : z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues a)) :
    transitionChildJet E t a word z = 0 := by
  have terminal : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m := Fin.ext last
  have child := (((P.truncation t ht).exact_terms a).mp term).1
  have fit := inside.trans (domains.terminal _ _ _ a zero child (negative.trans (by norm_num)) terminal)
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have band : t.band = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
  refine terminalNegativeChild_jet_eq_zero positive P E t ht band zero a term negative ?_ word fringe here
  obtain ⟨sign, j, π, budget⟩ := t
  change j = Fin.last d at band
  subst j
  change π = 0 at zero
  rw [terminalExponent_child_last π zero a terminal] at fit
  exact fit

def NegativeChildrenSmallOn {Q : PacketRequest m n k b} (P : PlannedPacketRequest K Q) (asked : PacketRequest m n k b)
    (selected : TransitionRequest m → Prop) {A : ControlledPacketTests F b P.working ι} {seed : ∀ i, PacketFlagEvaluation K (A.test i)}
    (O : FlagPacketResponse A seed) (on : ι → ℂ → Prop) : Prop :=
  ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar A H ∧
    ∀ i t (ht : t ∈ P.working.transitions), selected t → t.prefixValues = 0 →
      ∀ word ∈ asked.derivatives, ∀ z, z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe →
      ForwardTarget A H i z → on i z →
      ∑ a ∈ (P.truncation t ht).terms.filter (· < 0), ‖transitionChildJet (O.evaluation i) t a word z‖ ≤
        K * Real.exp (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)

set_option maxHeartbeats 2700000 in
theorem GapDomains.negativeOn {on : ι → ℂ → Prop} (domains : GapDomains K U)
    (positive : K.tree.array.IsPositive) (inside : P.working.ordinary.larger ⊆ U)
    (budget : ∀ t ∈ R.transitions, t.budget = 1)
    (words : R.derivatives ⊆ P.working.derivatives) (pos : 0 < rate)
    (small : ∀ j, P.working.maximumJoinEpsilon j ≤ gapAngle K rate j)
    (tests : O.family.test = A.test) (children : TargetChildJetsOn O R rate on) :
    NegativeChildrenSmallOn P R (fun t => t ∈ R.transitions) O on := by
  classical
  obtain ⟨N, common, normalized⟩ := children.gapNormalized pos tests small
  obtain ⟨_, far, _, named, targets, _⟩ := children
  obtain ⟨H, numerical, _, cover⟩ := exists_response_cover O named targets
  obtain ⟨B, G, _, commonG, bound⟩ := normalizedChild_bound O ⟨far, named, targets⟩ (asked := R)
    (fun _ hw => words hw) one_pos
  let price (t : {t // t ∈ P.working.transitions}) :=
    ∑ w ∈ R.derivatives, ∑ a ∈ (P.truncation t.1 t.2).terms.filter (· < 0),
      childWeightFactor F t.val.band w a B
  let M := (P.working.transitions.attach.map price).foldr max 0
  refine ⟨max 0 M, ⟨N.comparisons ++ H.comparisons ++ G.comparisons⟩, le_max_left _ _,
    (common.append numerical).append commonG, ?_⟩
  intro i t ht own zero w hw z fringe ready late
  let scale := (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re
  let deleted := (P.truncation t ht).terms.filter (· < 0)
  have each (a : ℝ) (ha : a ∈ deleted) :
      ‖transitionChildJet (O.evaluation i) t a w z‖ ≤
        childWeightFactor F t.band w a B * Real.exp (-t.budget * scale) := by
    obtain ⟨term, neg⟩ := Finset.mem_filter.mp ha
    by_cases earlier : t.band.val + 1 < m
    · have child := (((P.truncation t ht).exact_terms a).mp term).1
      have estimate := bound i t a (1 + 1 - a) w hw z fringe ready.right (by
        intro u hu
        rw [zero] at child ⊢
        exact normalized i t.sign t.band z earlier fringe ready.left.left late a child neg u
          (R.derivatives_sublist w hw u hu))
      rw [show a + (1 + 1 - a) - 1 = t.budget by rw [budget t own]; ring] at estimate
      exact estimate
    · have last : t.band.val + 1 = m := by omega
      have here : z ∈ (O.evaluation i).domain t.sign (PacketLabel.child t.band t.prefixValues a) :=
        (cover i z ready.left.right).1 _ _
          (Or.inr ⟨_, P.child_use t ht a term, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), fringe⟩)
      rw [domains.lastJet positive inside _ t ht last zero a term neg w fringe here, norm_zero]
      exact mul_nonneg (childWeightFactor_nonneg _ _ _ _ _) (Real.exp_pos _).le
  have paid : ∑ a ∈ deleted, childWeightFactor F t.band w a B ≤ price ⟨t, ht⟩ :=
    Finset.single_le_sum (f := fun u => ∑ a ∈ deleted, childWeightFactor F t.band u a B)
      (fun _ _ => Finset.sum_nonneg fun _ _ => childWeightFactor_nonneg _ _ _ _ _) hw
  have within : price ⟨t, ht⟩ ≤ M :=
    le_foldr_max _ _ (List.mem_map.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, rfl⟩)
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((paid.trans within).trans (le_max_right _ _)) (Real.exp_pos _).le

theorem GapDomains.negative (domains : GapDomains K U)
    (positive : K.tree.array.IsPositive) (inside : P.working.ordinary.larger ⊆ U)
    (budget : ∀ t ∈ R.transitions, t.budget = 1)
    (words : R.derivatives ⊆ P.working.derivatives) (pos : 0 < rate)
    (small : ∀ j, P.working.maximumJoinEpsilon j ≤ gapAngle K rate j)
    (tests : O.family.test = A.test) (children : TargetChildJets O R rate lead) :
    NegativeChildrenSmallAfter P R (fun t => t ∈ R.transitions) O lead := by
  exact domains.negativeOn (on := fun i z => lead ≤ familyLead A i z) positive inside budget words pos small tests children

#print axioms GapDomains.negativeOn
#print axioms GapDomains.lastJet
#print axioms GapDomains.negative

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
