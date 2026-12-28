import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CoefficientRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.RootTargets.RootRequest
/-!
# A common finite terminal request

The terminal demand adds both selected labels and the full finite
transition windows, including background labels. Every old join and
normalization is kept, and the ordinary room can be fixed in advance.
Source: 03-separation.tex:91–112,1094–1166,1226–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The terminal continuation has no new join or normalization. -/
def leafTerminalRequest (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (p : Fin m) (ell : Space m) (a : ℝ) (room : OrdinaryRoom n b) :
    PacketRequest m n k b := by
  classical
  exact { R with
    labels := R.labels ∪ leafChildLabels C ell p a
    domainUses := R.domainUses ++ [leafChildUse ell true p a, leafChildUse ell false p a]
    minimumSideWeight := max R.minimumSideWeight
      (max (Hilbert16.RootTargets.leadingSideWeight F) (2 + ∑ j, |ell j|))
    minimumSideWeight_positive := lt_max_of_lt_left R.minimumSideWeight_positive
    transitions := R.transitions ++ [leafChildTransition ell true p a, leafChildTransition ell false p a]
    taylorOrder := max R.taylorOrder 2
    collarWindowConstant := max R.collarWindowConstant 2
    collarWindowConstant_positive := lt_max_of_lt_right two_pos
    ordinary := room }

/-- The terminal demand refines its input, independently of any selected path.
Source: `03-separation.tex:132–147,1107–1115,1226–1238`. -/
theorem leafTerminalRequest_refines (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (p : Fin m) (ell : Space m) (a : ℝ) (room : OrdinaryRoom n b)
    (hs : room.smaller ⊆ R.ordinary.smaller) (hl : room.larger ⊆ R.ordinary.larger) :
    R.Refines (leafTerminalRequest C R p ell a room) :=
  ⟨Finset.subset_union_left, Finset.Subset.rfl, Finset.Subset.rfl,
    fun _ hu => List.mem_append_left _ hu, le_max_left _ _, fun _ => le_rfl,
    fun _ ht => List.mem_append_left _ ht, Finset.Subset.rfl, le_rfl,
    le_max_left _ _, le_rfl, hs, hl, fun _ hU => hU⟩

/-- At a band still to be joined the terminal demand keeps the transitions
of all earlier joins. Source: `03-separation.tex:132–147,1107–1115,1226–1238`. -/
theorem leafTerminalRequest_extension (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (p : Fin m) (ell : Space m) (a : ℝ) (room : OrdinaryRoom n b)
    (hs : room.smaller ⊆ R.ordinary.smaller) (hl : room.larger ⊆ R.ordinary.larger)
    (fresh : p ∉ R.retainedJoins) :
    LaterRequestExtension R (leafTerminalRequest C R p ell a room) := by
  refine ⟨leafTerminalRequest_refines C R p ell a room hs hl,
    fun _ _ => le_rfl, fun _ hp => hp, le_rfl, le_max_left _ _,
    fun r hr hnot => (hnot hr).elim, ?_⟩
  · intro t ht hj
    simp only [leafTerminalRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact old
    · exact (fresh hj).elim
    · exact (fresh hj).elim

/-- Both lateral labels, collar uses and transitions are requested together. -/
theorem leafTerminalRequest_contains (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (p : Fin m) (ell : Space m) (a : ℝ) (room : OrdinaryRoom n b) (sign : Bool) :
    (sign, PacketLabel.child p (prefixCoefficients ell p) a) ∈
        (leafTerminalRequest C R p ell a room).labels ∧
      leafChildUse ell sign p a ∈ (leafTerminalRequest C R p ell a room).domainUses ∧
      leafChildTransition ell sign p a ∈ (leafTerminalRequest C R p ell a room).transitions := by
  classical
  cases sign <;> simp [leafTerminalRequest, leafChildLabels]

/-- Every primitive or background label in a transition window is present. -/
theorem leafTerminalRequest_window_labels (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) (p : Fin m) (ell : Space m) (a : ℝ)
    (room : OrdinaryRoom n b) (sign : Bool) :
    leafTransitionLabels C (leafChildTransition ell sign p a) ⊆
      (leafTerminalRequest C R p ell a room).labels := by
  classical
  intro x hx
  exact Finset.mem_union_right _ (leafChildLabels_transition C ell p a sign hx)

/-- Coefficient domains, earlier zeros, collar uses and compact transition
rooms persist on every request refining the common terminal demand. -/
theorem leafTerminalRequest_refines_properties {C : PacketCore Tag F n b}
    (R : PacketRequest m n k b) (p : Fin m) (ell : Space m) (a : ℝ)
    (room : OrdinaryRoom n b)
    (hdomain : ∀ sign, room.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain)
    (hzero : ∀ c ∈ earlierChildSet C p ell a, ∀ sign t, t ∈ room.larger →
      (C.coefficient sign (Function.update ell p c)).value t = 0)
    (hK : ∀ sign, ∃ K : Set (ComplexSpace n), IsCompact K ∧ room.larger ⊆ K ∧
      ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
        c < max 0 (childBudget a) + 1 →
          K ⊆ (C.coefficient sign (Function.update ell p c)).domain)
    (R'' : PacketRequest m n k b)
    (href : (leafTerminalRequest C R p ell a room).Refines R'') :
    (∀ sign, R''.ordinary.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c ∈ earlierChildSet C p ell a, ∀ sign t, t ∈ R''.ordinary.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      (∀ sign, leafChildUse ell sign p a ∈ R''.domainUses) ∧
      (∀ sign, ∃ budget, a < budget ∧
        (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈ R''.transitions ∧
        ∃ K : Set (ComplexSpace n), IsCompact K ∧ R''.ordinary.larger ⊆ K ∧
          ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
            c < max 0 budget + 1 →
              K ⊆ (C.coefficient sign (Function.update ell p c)).domain) := by
  rcases href with ⟨_, _, _, huses, _, _, htrans, _, _, _, _, _, hlarger, _⟩
  refine ⟨fun sign => hlarger.trans (hdomain sign),
    fun c hc sign t ht => hzero c hc sign t (hlarger ht),
    fun sign => huses _ (leafTerminalRequest_contains C R p ell a room sign).2.1,
    fun sign => ?_⟩
  refine ⟨childBudget a, ?_,
    htrans _ (leafTerminalRequest_contains C R p ell a room sign).2.2, ?_⟩
  · unfold childBudget
    linarith [le_max_left a (0 : ℝ)]
  · obtain ⟨K, hcompact, hroom, hcoeff⟩ := hK sign
    exact ⟨K, hcompact, hlarger.trans hroom, hcoeff⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
