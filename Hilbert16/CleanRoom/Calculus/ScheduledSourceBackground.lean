import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.ScheduledGatherBackground
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # Background coefficients in the finite source plan

The earlier closed plan has all the fixed zero uses. A new
background use in the source plan either belongs to the caller
or comes from a new transition at the matching zero prefix.
The latter is a child on a fringe and cannot activate a parent.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,141–158,223–241,291–313,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open private mem_sourcePlanUses sourceGeneratedUses sourceMainChildUses sourceBackgroundChildUses
  backgroundChild_mem from Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b}

private theorem backgroundUse_origin (closed : ClosedDemands C R)
    {u : PacketDomainUse m} {l : Fin m}
    (member : u ∈ (sourceNext C Q).domainUses) (fresh : u ∉ R.domainUses)
    (node : u.backgroundNode = some l) :
    u ∈ Q.domainUses ∨
      ∃ t ∈ Q.transitions, t ∉ R.transitions ∧ ∃ a : ℝ, a < max 0 t.budget + 1 ∧
        a ∈ (C.backgroundAtlas l).tree.children u.sign u.owner 0 ∧
        u.label = PacketLabel.child u.owner 0 a := by
  classical
  rcases (mem_sourcePlanUses C Q u).mp member with caller | extra
  · exact Or.inl caller
  simp only [sourceGeneratedUses, List.mem_append] at extra
  rcases extra with ((zero | main) | background) | band
  · exact (fresh (closed.uses u (buildInitialSourcePlan_fixedZeroUse C R zero))).elim
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp main
    rcases List.mem_cons.mp h with rfl | child
    · cases node
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp child
    cases node
  · simp only [sourceBackgroundChildUses, List.mem_flatMap] at background
    obtain ⟨i, _, s, _, j, _, t, used, child⟩ := background
    unfold sourceMatchingBackgroundUsesAt at child
    split_ifs at child with matchesAt
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp child
      have term := Finset.mem_toList.mp ha
      change some i = some l at node
      obtain rfl := Option.some.inj node
      have newTransition : t ∉ R.transitions := by
        intro held
        exact fresh (closed.uses _ ((mem_sourcePlanUses C R _).mpr (Or.inr
          (List.mem_append_left _ (List.mem_append_right _
            (backgroundChild_mem C R i s j t held matchesAt a term))))))
      have paid := ((sourcePrefixTruncation (C.backgroundAtlas i).tree s j 0 t.budget).exact_terms a).mp term
      exact Or.inr ⟨t, used, newTransition, a, paid.2, paid.1, rfl⟩
    · exact (List.not_mem_nil child).elim
  · have main := (PacketRequest.mem_mainBandUses band).2.2.1
    rw [node] at main
    cases main

theorem BackgroundRoomFits.sourceNext {O : OrdinaryRoom n b}
    (fit : BackgroundRoomFits C (R.withRoom O) Q) (closed : ClosedDemands C R) :
    BackgroundRoomFits C (R.withRoom O) (JointGrowth.sourceNext C Q) := by
  intro l sign label last added
  apply fit l sign label last
  rcases added with tr | ⟨u, member, fresh, node, side, same⟩ | tr |
    ⟨t, ht, ⟨side, u, mem, fresh, node, s, owner, eq, region⟩, rest⟩
  · exact Or.inl tr
  · rcases backgroundUse_origin (Q := Q) closed member fresh node with old | ⟨t, used, absent, a, lt, child, eq⟩
    · exact Or.inr (Or.inl ⟨u, old, fresh, node, side, same⟩)
    subst sign
    exact Or.inl ⟨t, used, absent, a, lt, u.owner, child, same.symm.trans eq⟩
  · exact Or.inr (Or.inr (Or.inl tr))
  · rcases backgroundUse_origin (Q := Q) closed mem fresh node with old | ⟨_, _, _, _, _, _, child⟩
    · exact Or.inr (Or.inr (Or.inr
        ⟨t, ht, ⟨side, u, old, fresh, node, s, owner, eq, region⟩, rest⟩))
    have impossible := congrArg (fun x : PacketLabel m => x.1.val) (eq.symm.trans child)
    rw [owner] at impossible
    change t.band.val = t.band.val + 1 at impossible
    omega

#print axioms BackgroundRoomFits.sourceNext

end Hilbert16.CleanRoom.JointGrowth
