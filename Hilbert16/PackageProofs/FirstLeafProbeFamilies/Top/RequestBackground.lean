import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SolvedBackgroundDomains
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalRequest
import Hilbert16.Retest.FormalArray
set_option autoImplicit false

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint Hilbert16.CleanRoom.Series Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The finite child room contains the coefficient domains of its two
transitions in the actual background atlases. The new collar uses are main. -/
theorem probeChildRequest_backgroundFits (C : PacketCore Tag F n b) (ell : Space m)
    (R : PacketRequest m n k b) (p : Fin m) (a ε : ℝ) (hε : 0 < ε)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    (items : ∀ U ∈ firstLeafItemDomains C ell, closure R.ordinary.larger ⊆ U) :
    BackgroundRoomFits C R (probeChildRequest C ell R p a ε hε) := by
  classical
  have fits (t : TransitionRequest m) (mem : t ∈ (probeChildRequest C ell R p a ε hε).transitions)
      (fresh : t ∉ R.transitions) (U : Set (ComplexSpace n)) (domain : U ∈ backgroundChildDomains C t) :
      closure R.ordinary.larger ⊆ U := by
    change t ∈ R.transitions ++ [probeChildTransition ell true p a, probeChildTransition ell false p a] at mem
    rcases List.mem_append.mp mem with old | new
    · exact (fresh old).elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
      rcases new with rfl | rfl
      · exact items U (announced_domain_item_mem C ell (probeAnnouncedDomains_background C ell p a ha true domain))
      · exact items U (announced_domain_item_mem C ell (probeAnnouncedDomains_background C ell p a ha false domain))
  have main (u : PacketDomainUse m) (mem : u ∈ (probeChildRequest C ell R p a ε hε).domainUses)
      (fresh : u ∉ R.domainUses) : u.backgroundNode = none := by
    change u ∈ R.domainUses ++ [probeChildUse ell true p a, probeChildUse ell false p a] at mem
    rcases List.mem_append.mp mem with old | new
    · exact (fresh old).elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
      rcases new with rfl | rfl <;> rfl
  intro l sign label last added
  rcases added with ⟨t, ht, fresh, c, hc, j, child, rfl⟩ | ⟨u, hu, fresh, node, _, rfl⟩ |
    ⟨t, ht, fresh, side, c, hc, child, rfl⟩ | ⟨t, ht, active, _⟩
  · have lastBand : j.val + 1 = m := congrArg Fin.val last
    apply fits t ht fresh
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l,
      List.mem_flatMap.mpr ⟨sign, ?_, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩⟩)
    · cases sign <;> simp
    · rw [dite_eq_left lastBand]
      exact List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (mem_terms_iff.mpr ⟨child, hc⟩), rfl⟩
  · have impossible : (none : Option (Fin m)) = some l := (main u hu fresh).symm.trans node
    cases impossible
  · subst sign
    have lastBand : t.band.val + 1 = m := congrArg Fin.val last
    apply fits t ht fresh
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)
    rw [dite_eq_left lastBand]
    exact List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (mem_terms_iff.mpr ⟨child, hc⟩), rfl⟩
  · obtain ⟨_, u, mem, fresh, node, _⟩ := active
    have impossible : (none : Option (Fin m)) = some l := (main u mem fresh).symm.trans node
    cases impossible

/-- The terminal visit has the same background domains as its child request. -/
theorem probeTerminalRequest_backgroundFits (C : PacketCore Tag F n b) (ell : Space m)
    (R : PacketRequest m n k b) (p : Fin m) (a : ℝ)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    (items : ∀ U ∈ firstLeafItemDomains C ell, closure R.ordinary.larger ⊆ U) :
    BackgroundRoomFits C R (probeTerminalRequest C ell R p a) :=
  probeChildRequest_backgroundFits C ell R p a 1 zero_lt_one ha items

#print axioms probeChildRequest_backgroundFits
#print axioms probeTerminalRequest_backgroundFits

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
