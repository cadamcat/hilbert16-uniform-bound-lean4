import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveGaps
import Hilbert16.CleanRoom.Calculus.PositiveZeroGerms
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Tools.JointLawZeroCoefficients
import Hilbert16.Retest.FormalArray
/-! # The finite domains of the zero-prefix transitions

All the transition budgets used for the adjacent gaps are one.
The coefficient neighbourhood and the margin for the side estimate
can therefore be fixed before asking for any derivatives.
Source: `03-separation.tex:91–147`, `04-calculus.tex:34–77,494–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Filter Hilbert16.Blueprint Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {R W : PacketRequest m n k b} {U : Set (ComplexSpace n)}

structure GapDomains (K : PacketCore Tag F n b) (U : Set (ComplexSpace n)) : Prop where
  coefficients : ∀ sign, U ⊆ (K.coefficient sign 0).domain
  agree : EqOn (K.coefficient true 0).value (K.coefficient false 0).value U
  terminal : ∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 →
    a ∈ K.tree.children sign j π → a < 2 →
    ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
      U ⊆ (K.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain

theorem gapDomains (D : PacketData K) (positive : K.tree.array.IsPositive) :
    ∃ U, IsOpen U ∧ Blueprint.complexify b ∈ U ∧ GapDomains K U := by
  obtain ⟨T, openT, inT, terminal⟩ := exists_terminalChildren_room K 2
  obtain ⟨Z, sub, openZ, inZ⟩ := mem_nhds_iff.mp
    (zeroCoefficients_eventually (zeroGermsAgree_of_positive D positive))
  refine ⟨Z ∩ T, openZ.inter openT, ⟨inZ, inT⟩, fun s z hz => ?_, fun _ hz => (sub hz.1).2.2,
    fun s j π a zero child small last => inter_subset_right.trans (terminal s j π a zero child small last)⟩
  cases s
  · exact (sub hz.1).2.1
  · exact (sub hz.1).1

theorem gapInventory_labels (pay : (gapInventory K R).Refines W) (s : Bool) (j : Fin m) :
    (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels :=
  pay.1 (mem_withZeroLabels.mpr (Or.inr rfl))

theorem gapInventory_next (pay : (gapInventory K R).Refines W) (s : Bool) (j : Fin m)
    (h : j.val + 1 < m) :
    (⟨s, ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩, none, j, .fringe⟩ : PacketDomainUse m) ∈ W.domainUses := by
  rw [← child_zero_label j h]
  exact pay.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨(s, j), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)))

theorem gapInventory_child (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (zero : t.prefixValues = 0) (a : ℝ) (ha : a ∈ (sourceCleanupCut K R t ht zero).terms) :
    (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m)
      ∈ (gapInventory K R).domainUses :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, mainChildUse_mem ha⟩)

theorem GapDomains.fit (h : GapDomains K U) (inside : closure W.ordinary.larger ⊆ U)
    (pay : (gapInventory K R).Refines W) (small : ∀ t ∈ R.transitions, t.budget ≤ 1) :
    CleanupTermsFit (sourceCleanupCut K R) W := by
  intro t ht zero a ha _
  refine ⟨pay.2.2.2.1 _ (gapInventory_child t ht zero a ha), fun last => ?_⟩
  obtain ⟨child, lt⟩ := mem_sourcePrefixTruncation.mp ha
  have two : a < 2 := by linarith [max_le zero_le_one (small t ht)]
  exact inside.trans (h.terminal _ _ _ a zero child two last)

theorem gapTransition_budget {t : TransitionRequest m}
    (mem : t ∈ gapTransitionList (Finset.univ : Finset (Fin m))) : t.budget = 1 := by
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

#print axioms gapDomains
#print axioms gapInventory_labels
#print axioms gapInventory_next
#print axioms gapInventory_child
#print axioms GapDomains.fit
#print axioms gapTransition_budget

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
