import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FirstLeafBackgroundDomains
import Hilbert16.CleanRoom.Calculus.PositiveZeroEarlierTerminalRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafItemRoom
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.TerminalRequestAt
/-!
# A compact room for the whole chain of a leaf with zero earlier subtrees

A small closed ball about the germ is a terminal room of a leaf whose earlier children at the last band have zero
subtrees, and lies in the finitely many item domains that the requests of its chain add. A copy of the rooms of the
first-leaf chain with the zero subtrees in place of the first paired exponent.
Source: 03-separation.tex:91–98,1094–1099,1118–1166,1211–1224; 04-calculus.tex:46–77,280–313.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The new transition of the chain at band `p` with budget point `c`, of sign `s`. -/
private def leafChainTransition (ell : Space m) (s : Bool) (p : Fin m) (c : ℝ) :
    TransitionRequest m :=
  ⟨s, p, prefixCoefficients ell p, childBudget c⟩

/-- The new domain use of the chain at band `p` with budget point `c`, of sign `s`. -/
private def leafChainUse (ell : Space m) (s : Bool) (p : Fin m) (c : ℝ) : PacketDomainUse m :=
  ⟨s, PacketLabel.child p (prefixCoefficients ell p) c, none, p, .collar⟩

/-- The new labels of the chain at band `p` with budget point `c`: the two child labels and the
later children below the transition bound. -/
private def leafChainLabels (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m) (c : ℝ) :
    Set (Bool × PacketLabel m) :=
  {x | x = (true, PacketLabel.child p (prefixCoefficients ell p) c) ∨
    x = (false, PacketLabel.child p (prefixCoefficients ell p) c) ∨
    x ∈ laterChildLabels C p ell c true ∨ x ∈ laterChildLabels C p ell c false}

private theorem leafChainLabels_finite (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m)
    (c : ℝ) : (leafChainLabels C ell p c).Finite := by
  refine (Finset.finite_toSet
    ({(true, PacketLabel.child p (prefixCoefficients ell p) c),
        (false, PacketLabel.child p (prefixCoefficients ell p) c)} ∪
      (laterChildLabels C p ell c true ∪ laterChildLabels C p ell c false))).subset ?_
  intro x hx
  simp only [leafChainLabels, Set.mem_ofPred_eq] at hx
  rw [Finset.mem_coe]
  rcases hx with h | h | h | h <;> simp [h]

/-- The domains that the chain adds at band `p` with budget point `c`: the two child transitions,
the new labels, and the two collar uses. -/
private def leafChainItems (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m) (c : ℝ) :
    Set (Set (ComplexSpace n)) :=
  {U | U ∈ C.transitionDomains (leafChainTransition ell true p c)} ∪
    {U | U ∈ C.transitionDomains (leafChainTransition ell false p c)} ∪
    (⋃ x ∈ leafChainLabels C ell p c, {U | U ∈ C.labelDomains x}) ∪
    {U | U ∈ C.useDomains (leafChainUse ell true p c)} ∪
    {U | U ∈ C.useDomains (leafChainUse ell false p c)}

private theorem leafChainItems_finite (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m)
    (c : ℝ) : (leafChainItems C ell p c).Finite := by
  unfold leafChainItems
  exact ((((List.finite_toSet _).union (List.finite_toSet _)).union
    ((leafChainLabels_finite C ell p c).biUnion fun x _ => List.finite_toSet _)).union
    (List.finite_toSet _)).union (List.finite_toSet _)

private theorem leafChainItems_nhds (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m)
    (c : ℝ) : ∀ U ∈ leafChainItems C ell p c, U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  intro U hU
  unfold leafChainItems at hU
  rcases hU with ((((hA | hB) | hL) | hUA) | hUB)
  · exact C.transitionDomains_nhds _ U hA
  · exact C.transitionDomains_nhds _ U hB
  · obtain ⟨x, _, hx⟩ := Set.mem_iUnion₂.1 hL
    exact C.labelDomains_nhds x U hx
  · exact C.useDomains_nhds _ U hUA
  · exact C.useDomains_nhds _ U hUB

private theorem leafChainItems_transTrue (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m)
    (c : ℝ) {U : Set (ComplexSpace n)}
    (h : U ∈ C.transitionDomains (leafChainTransition ell true p c)) :
    U ∈ leafChainItems C ell p c := by
  unfold leafChainItems
  exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
    (Set.mem_union_left _ h)))

private theorem leafChainItems_transFalse (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m)
    (c : ℝ) {U : Set (ComplexSpace n)}
    (h : U ∈ C.transitionDomains (leafChainTransition ell false p c)) :
    U ∈ leafChainItems C ell p c := by
  unfold leafChainItems
  exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
    (Set.mem_union_right _ h)))

private theorem leafChainItems_label (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m)
    (c : ℝ) {x : Bool × PacketLabel m} {U : Set (ComplexSpace n)}
    (hx : x ∈ leafChainLabels C ell p c) (hU : U ∈ C.labelDomains x) :
    U ∈ leafChainItems C ell p c := by
  unfold leafChainItems
  exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _
    (Set.mem_iUnion₂.2 ⟨x, hx, hU⟩)))

private theorem leafChainItems_useTrue (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m)
    (c : ℝ) {U : Set (ComplexSpace n)}
    (h : U ∈ C.useDomains (leafChainUse ell true p c)) :
    U ∈ leafChainItems C ell p c := by
  unfold leafChainItems
  exact Set.mem_union_left _ (Set.mem_union_right _ h)

private theorem leafChainItems_useFalse (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m)
    (c : ℝ) {U : Set (ComplexSpace n)}
    (h : U ∈ C.useDomains (leafChainUse ell false p c)) :
    U ∈ leafChainItems C ell p c := by
  unfold leafChainItems
  exact Set.mem_union_right _ h

/-- The domains of the first-band request: the domains of its root labels. -/
private def leafChainRootItems (C : PacketCore Tag F n b) : Set (Set (ComplexSpace n)) :=
  ⋃ x ∈ (↑(Hilbert16.RootTargets.rootLabels m) : Set (Bool × PacketLabel m)),
    {U | U ∈ C.labelDomains x}

/-- All item domains of the first-leaf chain, over every band and every budget point of the
earlier children and the leaf's own exponent. -/
private def leafChainAllItems (C : PacketCore Tag F n b) (ell : Space m) :
    Set (Set (ComplexSpace n)) :=
  leafChainRootItems C ∪
    ⋃ p : Fin m, ⋃ c ∈ insert (ell p) (earlierChildSet C p ell (ell p)), leafChainItems C ell p c

private theorem leafChainAllItems_finite (C : PacketCore Tag F n b) (ell : Space m) :
    (leafChainAllItems C ell).Finite := by
  unfold leafChainAllItems leafChainRootItems
  exact ((Finset.finite_toSet _).biUnion fun x _ => List.finite_toSet _).union
    (Set.finite_iUnion fun p => ((earlierChildSet_finite C p ell (ell p)).insert (ell p)).biUnion
      fun c _ => leafChainItems_finite C ell p c)

private theorem leafChainAllItems_nhds (C : PacketCore Tag F n b) (ell : Space m) :
    ∀ U ∈ leafChainAllItems C ell, U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  intro U hU
  unfold leafChainAllItems leafChainRootItems at hU
  rcases hU with hU | hU
  · obtain ⟨x, _, hx⟩ := Set.mem_iUnion₂.1 hU
    exact C.labelDomains_nhds x U hx
  · obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hU
    obtain ⟨c, _, hc⟩ := Set.mem_iUnion₂.1 hp
    exact leafChainItems_nhds C ell p c U hc

/-- A small closed ball about the germ lies in every item domain of the first-leaf chain. -/
private theorem leafChainAllItems_ball (C : PacketCore Tag F n b) (ell : Space m) :
    ∃ r : ℝ, 0 < r ∧
      ∀ U ∈ leafChainAllItems C ell, Metric.closedBall (fun j => (b j : ℂ)) r ⊆ U := by
  have hmem : ⋂₀ leafChainAllItems C ell ∈ 𝓝 (fun j => (b j : ℂ)) :=
    (Filter.sInter_mem (leafChainAllItems_finite C ell)).2 (leafChainAllItems_nhds C ell)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  exact ⟨ε / 2, half_pos hε, fun U hU =>
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans
      (hball.trans (Set.sInter_subset_of_mem hU))⟩

private theorem leafChainAllItems_root (C : PacketCore Tag F n b) (ell : Space m)
    {x : Bool × PacketLabel m} (hx : x ∈ Hilbert16.RootTargets.rootLabels m)
    {U : Set (ComplexSpace n)} (hU : U ∈ C.labelDomains x) :
    U ∈ leafChainAllItems C ell := by
  unfold leafChainAllItems leafChainRootItems
  exact Set.mem_union_left _ (Set.mem_iUnion₂.2 ⟨x, Finset.mem_coe.2 hx, hU⟩)

private theorem leafChainAllItems_chain (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m)
    (c : ℝ) (hc : c ∈ insert (ell p) (earlierChildSet C p ell (ell p)))
    {U : Set (ComplexSpace n)} (hU : U ∈ leafChainItems C ell p c) :
    U ∈ leafChainAllItems C ell := by
  unfold leafChainAllItems
  exact Set.mem_union_right _ (Set.mem_iUnion.2 ⟨p, Set.mem_iUnion₂.2 ⟨c, hc, hU⟩⟩)

/-- The item domains of the first-band request lie in the family. -/
private theorem leafChain_root_mem (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (ell : Space m) {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewItemDomain C R (firstLeafRootRequest F R ell) U) :
    U ∈ leafChainAllItems C ell := by
  unfold PacketRequest.NewItemDomain at h
  rcases h with ⟨t, ht, hnew, -⟩ | ⟨x, hx, hnew, hU⟩ | ⟨u, hu, hnew, -⟩
  · exact absurd ht hnew
  · simp only [firstLeafRootRequest, Finset.mem_union] at hx
    rcases hx with h1 | h1
    · exact absurd h1 hnew
    · exact leafChainAllItems_root C ell h1 hU
  · exact absurd hu hnew

/-- The item domains of a child request at band `p` lie in the family. -/
private theorem leafChain_child_mem (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (ell : Space m) (p : Fin m) (c : ℝ) (hc : c ∈ insert (ell p) (earlierChildSet C p ell (ell p)))
    (ε : ℝ) (hε : 0 < ε) {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewItemDomain C R (childRequestAt C R p ell c ε hε) U) :
    U ∈ leafChainAllItems C ell := by
  unfold PacketRequest.NewItemDomain at h
  rcases h with ⟨t, ht, hnew, hU⟩ | ⟨x, hx, hnew, hU⟩ | ⟨u, hu, hnew, -⟩
  · have ht' : t ∈ R.transitions ++
        [leafChainTransition ell true p c, leafChainTransition ell false p c] := ht
    rcases List.mem_append.1 ht' with h1 | h1
    · exact absurd h1 hnew
    · rcases List.mem_cons.1 h1 with rfl | h2
      · exact leafChainAllItems_chain C ell p c hc (leafChainItems_transTrue C ell p c hU)
      · rw [List.mem_singleton] at h2
        subst h2
        exact leafChainAllItems_chain C ell p c hc (leafChainItems_transFalse C ell p c hU)
  · have hx' : x ∈ leafChainLabels C ell p c := by
      simp only [childRequestAt, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hx
      rcases hx with h1 | (h1 | h1) | (h1 | h1)
      · exact absurd h1 hnew
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
    exact leafChainAllItems_chain C ell p c hc (leafChainItems_label C ell p c hx' hU)
  · exact absurd hu hnew

/-- The item domains of a terminal request at band `p` lie in the family. -/
private theorem leafChain_terminal_mem (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (ell : Space m) (p : Fin m) (a : ℝ) (ha : a ∈ insert (ell p) (earlierChildSet C p ell (ell p)))
    (room : OrdinaryRoom n b) {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewItemDomain C R (terminalRequestAt C R p ell a room) U) :
    U ∈ leafChainAllItems C ell := by
  unfold PacketRequest.NewItemDomain at h
  rcases h with ⟨t, ht, hnew, hU⟩ | ⟨x, hx, hnew, hU⟩ | ⟨u, hu, hnew, hU⟩
  · have ht' : t ∈ R.transitions ++
        [leafChainTransition ell true p a, leafChainTransition ell false p a] := ht
    rcases List.mem_append.1 ht' with h1 | h1
    · exact absurd h1 hnew
    · rcases List.mem_cons.1 h1 with rfl | h2
      · exact leafChainAllItems_chain C ell p a ha (leafChainItems_transTrue C ell p a hU)
      · rw [List.mem_singleton] at h2
        subst h2
        exact leafChainAllItems_chain C ell p a ha (leafChainItems_transFalse C ell p a hU)
  · exact (hnew hx).elim
  · have hu' : u ∈ R.domainUses ++
        [leafChainUse ell true p a, leafChainUse ell false p a] := hu
    rcases List.mem_append.1 hu' with h1 | h1
    · exact absurd h1 hnew
    · rcases List.mem_cons.1 h1 with rfl | h2
      · exact leafChainAllItems_chain C ell p a ha (leafChainItems_useTrue C ell p a hU)
      · rw [List.mem_singleton] at h2
        subst h2
        exact leafChainAllItems_chain C ell p a ha (leafChainItems_useFalse C ell p a hU)

/-- A terminal room is inherited by every smaller set. -/
private theorem terminalRoomAt_anti {C : PacketCore Tag F n b} {p : Fin m} {ell : Space m}
    {a : ℝ} {K K' : Set (ComplexSpace n)} (h : TerminalRoomAt C p ell a K) (hK : K' ⊆ K) :
    TerminalRoomAt C p ell a K' := by
  unfold TerminalRoomAt at h ⊢
  exact ⟨fun sign c hc hc' => hK.trans (h.1 sign c hc hc'),
    fun c hc sign t ht => h.2.1 c hc sign t (hK ht),
    fun q l sign c hc hc' => hK.trans (h.2.2 q l sign c hc hc')⟩

/-- A small closed ball about the germ is a terminal room of a leaf whose earlier children at the last band have zero
subtrees and lies in the item domains of the requests of its chain (`exists_first_leaf_rooms` with the zero subtrees in
place of the first paired exponent).
Source: 03-separation.tex:91–98,1094–1099,1118–1166,1211–1224; 04-calculus.tex:46–77,280–313. -/
theorem exists_zero_earlier_rooms (C : PacketCore Tag F n b) (ν : Retest.FlagExponent m)
    (zeroLast : ∀ c : ℝ, c < exponentCoordinates m ν (packetLastBand C) →
      ZeroSubtree C.tree (PacketLabel.child (packetLastBand C)
        (prefixCoefficients (exponentCoordinates m ν) (packetLastBand C)) c)) :
    ∃ r : ℝ, 0 < r ∧
      TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν)
        (exponentCoordinates m ν (packetLastBand C)) (Metric.closedBall (fun j => (b j : ℂ)) r) ∧
      FirstLeafItemRoom C ν (Metric.closedBall (fun j => (b j : ℂ)) r) := by
  obtain ⟨r₁, hr₁, hroom⟩ := exists_zero_earlier_terminal_room C ν zeroLast
  obtain ⟨r₂, hr₂, hball⟩ := leafChainAllItems_ball C (exponentCoordinates m ν)
  obtain ⟨r₃, hr₃, hbackground⟩ := Hilbert16.CleanRoom.exists_packetLeafBackgroundRoom C
    (exponentCoordinates m ν)
  let r := min r₁ (min r₂ r₃)
  have main := Metric.closedBall_subset_closedBall (x := fun j => (b j : ℂ))
    (show r ≤ r₂ from (min_le_right _ _).trans (min_le_left _ _))
  have background := Metric.closedBall_subset_closedBall (x := fun j => (b j : ℂ))
    (show r ≤ r₃ from (min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, lt_min hr₁ (lt_min hr₂ hr₃), ?_, ?_⟩
  · exact terminalRoomAt_anti hroom (Metric.closedBall_subset_closedBall (min_le_left _ _))
  · unfold FirstLeafItemRoom
    refine ⟨?_, ?_, ?_, hbackground.mono background⟩
    · intro R U hU
      exact main.trans
        (hball U (leafChain_root_mem C R (exponentCoordinates m ν) hU))
    · intro p _ c hc R ε hε U hU
      exact main.trans
        (hball U (leafChain_child_mem C R (exponentCoordinates m ν) p c
          (Set.mem_insert_iff.2 hc) ε hε hU))
    · intro R room U hU
      exact main.trans
        (hball U (leafChain_terminal_mem C R (exponentCoordinates m ν) (packetLastBand C)
          (exponentCoordinates m ν (packetLastBand C)) (Set.mem_insert _ _) room hU))

#print axioms exists_zero_earlier_rooms

end Hilbert16.Separation
