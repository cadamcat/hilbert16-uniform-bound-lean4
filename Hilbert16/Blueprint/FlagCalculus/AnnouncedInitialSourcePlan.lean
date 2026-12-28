import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- Add the own-band uses of the main labels announced by this request. -/
def PacketRequest.withMainBandUses (W : PacketRequest m n k b) : PacketRequest m n k b :=
  { W with domainUses := W.domainUses ++ W.mainBandUses }

/-- Record every listed nonterminal main label at its owning band in the
initial plan. Its finite truncations use the same cuts and ordinary room.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:95–109,291–313. -/
def InitialSourcePlan.announceMainBandUses (P : InitialSourcePlan C R) : InitialSourcePlan C R where
  working := P.working.withMainBandUses
  refines := by
    obtain ⟨labels, joins, words, uses, weight, epsilon, transitions, normalizations,
      jet, taylor, backstep, small, large, named⟩ := P.refines
    exact ⟨labels, joins, words, fun u hu => List.mem_append_left _ (uses u hu),
      weight, epsilon, transitions, normalizations, jet, taylor, backstep, small, large, named⟩
  comparisons := P.comparisons
  comparisons_clockFree := P.comparisons_clockFree
  buffer_requests := P.buffer_requests
  safe_interval := P.safe_interval
  collar_window := P.collar_window
  truncation := P.truncation
  truncation_terms := P.truncation_terms
  child_use := fun t ht a ha => List.mem_append_left _ (P.child_use t ht a ha)
  backgroundTruncation := P.backgroundTruncation
  backgroundTruncation_terms := P.backgroundTruncation_terms
  background_child_use := fun l sign j t ht matchAt a ha =>
    List.mem_append_left _ (P.background_child_use l sign j t ht matchAt a ha)
  retained_joins := P.retained_joins
  ordinary_range := P.ordinary_range
  ordinary_source := P.ordinary_source
  ordinary_unit_radius := P.ordinary_unit_radius
  zero_prefix_requested := P.zero_prefix_requested
  parent_requested := P.parent_requested
  truncation_positive := P.truncation_positive
  background_truncation_positive := P.background_truncation_positive
  normBound := P.normBound
  normBound_positive := P.normBound_positive
  ordinary_bound := P.ordinary_bound

/-- An announced transition parent has its main band use already recorded
in the initial preparation. -/
theorem InitialSourcePlan.announcedParentBandUse (P : InitialSourcePlan C R)
    (t : TransitionRequest m)
    (parent : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ P.working.labels) :
    (⟨t.sign, ⟨t.band.castSucc, t.prefixValues⟩, none, t.band, .band⟩ : PacketDomainUse m) ∈
      P.announceMainBandUses.working.domainUses := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨(t.sign, ⟨t.band.castSucc, t.prefixValues⟩), Finset.mem_toList.mpr parent, ?_⟩
  split_ifs with below
  · exact List.mem_singleton.mpr (by cases t; rfl)
  · exact (below (show t.band.castSucc.val < m from t.band.isLt)).elim

/-- The source plan includes the main band uses of its listed labels. -/
def buildAnnouncedInitialSourcePlan (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) : InitialSourcePlan C R :=
  buildInitialSourcePlan C R

#print axioms InitialSourcePlan.announcedParentBandUse

end Hilbert16.Blueprint
