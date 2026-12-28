import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequestRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.RootTargets.RootRequest
/-!
# A common terminal request preserving the preceding joins

The fixed labels, transition windows and collar uses are requested without
inserting a new terminal join or a new inner normalization.
Source: 03-separation.tex:91–112,1065–1147,1226–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Hilbert16.Blueprint Set
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The terminal demand keeps all old joins and their ceilings, with the
same ordinary room and the complete finite child and background windows. -/
def probeTerminalRequest (C : PacketCore Tag F n b) (ell : Space m)
    (R : PacketRequest m n k b) (p : Fin m) (a : ℝ) : PacketRequest m n k b :=
  { probeChildRequest C ell R p a 1 zero_lt_one with
    retainedJoins := R.retainedJoins
    maximumJoinEpsilon := R.maximumJoinEpsilon
    maximumJoinEpsilon_positive := R.maximumJoinEpsilon_positive
    normalizations := R.normalizations }

/-- The terminal demand is a later request with no added inner multiplier
when the terminal band has not been joined. Source: `03-separation.tex:132–147,1107–1115,1226–1238`. -/
theorem probeTerminalRequest_extension (C : PacketCore Tag F n b)
    (ell : Space m) (R : PacketRequest m n k b) (p : Fin m) (a : ℝ)
    (fresh : p ∉ R.retainedJoins) :
    LaterRequestExtension R (probeTerminalRequest C ell R p a) := by
  refine ⟨⟨Finset.subset_union_left, Finset.Subset.rfl, Finset.Subset.rfl,
    fun _ hu => List.mem_append_left _ hu, le_max_left _ _, fun _ => le_rfl,
    fun _ ht => List.mem_append_left _ ht, Finset.Subset.rfl, le_rfl,
    le_max_left _ _, le_rfl, subset_rfl, subset_rfl, fun _ hU => hU⟩,
    fun _ _ => le_rfl, fun _ hp => hp, le_rfl, le_max_left _ _,
    fun r hr hnot => (hnot hr).elim, ?_⟩
  · intro t ht hj
    simp only [probeTerminalRequest, probeChildRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact old
    · exact (fresh hj).elim
    · exact (fresh hj).elim

/-- Room fit uses precisely the existing finite child-domain list. -/
theorem probeTerminalRequest_room_fits (C : PacketCore Tag F n b)
    (ell : Space m) (R : PacketRequest m n k b) (p : Fin m) (a : ℝ)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    (items : ∀ U ∈ firstLeafItemDomains C ell, closure R.ordinary.larger ⊆ U) :
    OrdinaryRoomFits C R (probeTerminalRequest C ell R p a) :=
  probeChildRequest_room_fits C ell R p a 1 zero_lt_one ha items

/-- Both terminal collar uses and transition budgets occur in the demand. -/
theorem probeTerminalRequest_contains (C : PacketCore Tag F n b)
    (ell : Space m) (R : PacketRequest m n k b) (p : Fin m) (a : ℝ) (sign : Bool) :
    (sign, PacketLabel.child p (prefixCoefficients ell p) a) ∈
        (probeTerminalRequest C ell R p a).labels ∧
      probeChildUse ell sign p a ∈ (probeTerminalRequest C ell R p a).domainUses ∧
      probeChildTransition ell sign p a ∈ (probeTerminalRequest C ell R p a).transitions :=
  probeChildRequest_contains C ell R p a 1 zero_lt_one sign

/-- The full original and background transition windows are requested. -/
theorem probeTerminalRequest_window_labels (C : PacketCore Tag F n b)
    (ell : Space m) (R : PacketRequest m n k b) (p : Fin m) (a : ℝ) (sign : Bool) :
    probeTransitionLabels C (probeChildTransition ell sign p a) ⊆
      (probeTerminalRequest C ell R p a).labels :=
  probeChildRequest_window_labels C ell R p a 1 zero_lt_one sign

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
