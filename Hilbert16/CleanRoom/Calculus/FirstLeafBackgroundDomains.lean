import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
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
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.TerminalRequestAt
/-! # Background domains of the fixed finite leaf visits -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {K : Set (ComplexSpace n)}

private def leafBackgroundDomains (C : PacketCore Tag F n b) (ell : Space m) :
    Set (Set (ComplexSpace n)) :=
  ⋃ p : Fin m, ⋃ c ∈ insert (ell p) (earlierChildSet C p ell (ell p)), ⋃ sign : Bool,
    {U | U ∈ backgroundChildDomains C ⟨sign, p, prefixCoefficients ell p, childBudget c⟩}

/-- The selected leaf visits fit their finite background transition
domains. Both the leading child and all earlier children are covered.
Source: `03-separation.tex:91–112,1065–1166,1335–1354`; `04-calculus.tex:46–77,141–158`. -/
def PacketLeafBackgroundRoom (C : PacketCore Tag F n b) (ell : Space m)
    (K : Set (ComplexSpace n)) : Prop :=
  ∀ U ∈ leafBackgroundDomains C ell, K ⊆ U

/-- All the listed background domains contain one compact neighbourhood
of the germ. Source: `03-separation.tex:91–112,1335–1354`; `04-calculus.tex:46–77,141–158`. -/
theorem exists_packetLeafBackgroundRoom (C : PacketCore Tag F n b) (ell : Space m) :
    ∃ r : ℝ, 0 < r ∧ PacketLeafBackgroundRoom C ell (Metric.closedBall (fun j => (b j : ℂ)) r) := by
  have finite : (leafBackgroundDomains C ell).Finite := by
    unfold leafBackgroundDomains
    exact Set.finite_iUnion fun p => ((earlierChildSet_finite C p ell (ell p)).insert (ell p)).biUnion
      fun _ _ => Set.finite_iUnion fun _ => List.finite_toSet _
  have near (U : Set (ComplexSpace n)) (mem : U ∈ leafBackgroundDomains C ell) :
      U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    obtain ⟨p, mem⟩ := Set.mem_iUnion.mp mem
    obtain ⟨c, _, mem⟩ := Set.mem_iUnion₂.mp mem
    obtain ⟨sign, mem⟩ := Set.mem_iUnion.mp mem
    exact backgroundDomain_nhds (exists_of_mem_backgroundChildDomains (K := C) mem)
  have neighborhood : ⋂₀ leafBackgroundDomains C ell ∈ 𝓝 (fun j => (b j : ℂ)) :=
    (Filter.sInter_mem finite).2 near
  obtain ⟨r, positive, room⟩ := Metric.mem_nhds_iff.mp neighborhood
  exact ⟨r / 2, half_pos positive, fun U mem =>
    (Metric.closedBall_subset_ball (half_lt_self positive)).trans (room.trans (Set.sInter_subset_of_mem mem))⟩

/-- The new background domains of this visit are among its fixed
finite transition and use domains. Source:
`03-separation.tex:91–112,1065–1166`; `04-calculus.tex:46–77,141–158`. -/
private theorem backgroundFits_of_newDomains {R Q : PacketRequest m n k b}
    (transition : ∀ t ∈ Q.transitions, t ∉ R.transitions →
      ∀ U ∈ backgroundChildDomains C t, closure R.ordinary.larger ⊆ U)
    (main : ∀ u ∈ Q.domainUses, u ∉ R.domainUses → u.backgroundNode = none) :
    BackgroundRoomFits C R Q := by
  classical
  intro l sign label last added
  rcases added with ⟨t, ht, fresh, a, ha, j, child, rfl⟩ | ⟨u, hu, fresh, node, sameSign, rfl⟩ |
    ⟨t, ht, fresh, sameSign, a, ha, child, rfl⟩ | ⟨t, ht, active, a, ha, child, rfl⟩
  · have lastBand : j.val + 1 = m := congrArg Fin.val last
    apply transition t ht fresh
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, List.mem_flatMap.mpr ⟨sign, ?_,
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩⟩)
    · cases sign <;> simp
    · rw [dite_eq_left lastBand]
      exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (mem_terms_iff.mpr ⟨child, ha⟩), rfl⟩
  · have impossible : (none : Option (Fin m)) = some l := (main u hu fresh).symm.trans node
    cases impossible
  · subst sameSign
    have lastBand : t.band.val + 1 = m := congrArg Fin.val last
    apply transition t ht fresh
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)
    rw [dite_eq_left lastBand]
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (mem_terms_iff.mpr ⟨child, ha⟩), rfl⟩
  · obtain ⟨_, u, mem, fresh, node, _⟩ := active
    have impossible : (none : Option (Fin m)) = some l := (main u mem fresh).symm.trans node
    cases impossible

private theorem coversLeafTransition {ell : Space m} {p : Fin m} {c : ℝ}
    (room : PacketLeafBackgroundRoom C ell K) (occurs : c ∈ insert (ell p) (earlierChildSet C p ell (ell p)))
    {U : Set (ComplexSpace n)} {sign : Bool}
    (mem : U ∈ backgroundChildDomains C ⟨sign, p, prefixCoefficients ell p, childBudget c⟩) : K ⊆ U :=
  room U (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion₂.mpr ⟨c, occurs, Set.mem_iUnion.mpr ⟨sign, mem⟩⟩⟩)

/-- The chosen leaf room fits the background labels of the exact child
request. Source: `03-separation.tex:91–112,1065–1115`; `04-calculus.tex:46–77,141–158`. -/
theorem PacketLeafBackgroundRoom.childFits {ell : Space m} (room : PacketLeafBackgroundRoom C ell K)
    {R W : PacketRequest m n k b} (paid : R.Refines W) (within : closure W.ordinary.larger ⊆ K)
    {p : Fin m} {c ε : ℝ} (positive : 0 < ε)
    (occurs : c ∈ insert (ell p) (earlierChildSet C p ell (ell p))) :
    BackgroundRoomFits C W (childRequestAt C R p ell c ε positive) := by
  apply backgroundFits_of_newDomains
  · intro t ht fresh U mem
    change t ∈ R.transitions ++ [⟨true, p, prefixCoefficients ell p, childBudget c⟩,
      ⟨false, p, prefixCoefficients ell p, childBudget c⟩] at ht
    rcases List.mem_append.mp ht with old | child
    · exact (fresh (paid.2.2.2.2.2.2.1 _ old)).elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at child
      rcases child with rfl | rfl <;> exact within.trans (coversLeafTransition room occurs mem)
  · intro u hu fresh
    exact (fresh (paid.2.2.2.1 u hu)).elim

/-- The terminal visit adds the two terminal transitions, both covered
by the same background room. Its added uses are main collar uses.
Source: `03-separation.tex:91–112,1118–1166`; `04-calculus.tex:46–77,141–158`. -/
theorem PacketLeafBackgroundRoom.terminalFits {ell : Space m} (room : PacketLeafBackgroundRoom C ell K)
    {R W : PacketRequest m n k b} (paid : R.Refines W) (within : closure W.ordinary.larger ⊆ K)
    (p : Fin m) (O : OrdinaryRoom n b) :
    BackgroundRoomFits C W (terminalRequestAt C R p ell (ell p) O) := by
  apply backgroundFits_of_newDomains
  · intro t ht fresh U mem
    change t ∈ R.transitions ++ [⟨true, p, prefixCoefficients ell p, childBudget (ell p)⟩,
      ⟨false, p, prefixCoefficients ell p, childBudget (ell p)⟩] at ht
    rcases List.mem_append.mp ht with old | child
    · exact (fresh (paid.2.2.2.2.2.2.1 _ old)).elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at child
      rcases child with rfl | rfl <;> exact within.trans (coversLeafTransition room (Set.mem_insert _ _) mem)
  · intro u hu fresh
    change u ∈ R.domainUses ++ [⟨true, PacketLabel.child p (prefixCoefficients ell p) (ell p), none, p, .collar⟩,
      ⟨false, PacketLabel.child p (prefixCoefficients ell p) (ell p), none, p, .collar⟩] at hu
    rcases List.mem_append.mp hu with old | new
    · exact (fresh (paid.2.2.2.1 _ old)).elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
      rcases new with rfl | rfl <;> rfl

/-- Restrict the finite background rooms to a smaller ordinary set. -/
theorem PacketLeafBackgroundRoom.mono {ell : Space m} {K' : Set (ComplexSpace n)}
    (room : PacketLeafBackgroundRoom C ell K) (small : K' ⊆ K) :
    PacketLeafBackgroundRoom C ell K' :=
  fun U mem => small.trans (room U mem)

#print axioms exists_packetLeafBackgroundRoom
#print axioms PacketLeafBackgroundRoom.childFits
#print axioms PacketLeafBackgroundRoom.terminalFits

end Hilbert16.CleanRoom
