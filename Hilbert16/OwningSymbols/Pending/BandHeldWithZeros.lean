import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.Pending.BandHeldInAmbient
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Tails
/-! # Held band demand with the core's fixed zero items

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private childDemand demandParts joinReqs_refines_part bandDemand_loose childDemand_loose
  from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {π : Space i.val} {g : Bool → LiftedFunction Tag (n + k)} {BD : BandData C D i hi π g}

private theorem withZeros_keepsRefinement {L P : PacketRequest m n k b} (old : L.Refines P) :
    (withZeros C L).Refines (withZeros C P) := by
  classical
  refine ⟨Finset.union_subset_union_left old.1, old.2.1, old.2.2.1, ?_, old.2.2.2.2⟩
  intro u mem
  exact (List.mem_append.mp mem).elim
    (fun h => List.mem_append_left _ (old.2.2.2.1 u h)) (List.mem_append_right _)

/-- A fresh child can see the fixed zeros of the packet core at earlier
bands. Other earlier uses would require the child to have been selected
in the old request at the same owner and region. -/
theorem bandDemand_heldItemsCovered_withZeros (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (kept : HeldItemsCovered L R)
    (keys : ∀ j ∈ L.retainedJoins, i ≤ j → ∀ a ∈ bandChildKeys i R, a ∈ bandChildKeys i L)
    (root : HeldItemsCovered (RE.demand L hL) (RE.demand R hR))
    (child : ∀ a ∈ bandChildKeys i L, a ∈ bandChildKeys i R →
      HeldItemsCovered (withZeros C (childDemand BD a L)) (childDemand BD a R))
    (earlierLabels : ∀ a ∈ bandChildKeys i R, ∀ x ∈ (childDemand BD a R).labels,
      x.2.1.val < i.val + 1 → x ∈ fixedZeroLabels m)
    (terminal : ∀ a ∈ bandChildKeys i R, TerminalLabelsFrom (childReq i π a R) (childDemand BD a R))
    (earlierUses : ∀ a ∈ bandChildKeys i R, ∀ u ∈ (childDemand BD a R).domainUses,
      u.owner.val < i.val + 1 →
        u ∈ fixedZeroUses C ∨
          ∃ v ∈ (childReq i π a R).domainUses, v.owner = u.owner ∧ v.region = u.region) :
    HeldItemsCovered (withZeros C (bandDemand BA RE L hL)) (bandDemand BA RE R hR) := by
  classical
  have joins : (withZeros C (bandDemand BA RE L hL)).retainedJoins = L.retainedJoins :=
    (bandDemand_loose BA RE L hL).retainedJoins
  refine bandDemand_heldItemsCovered_in_ambient BA RE hL hR (withZeros_refines C _) joins.le
    kept keys root ?_ ?_ ?_
  · intro a selected active
    have part : childDemand BD a L ∈ demandParts BA RE L hL :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem selected)
    have refines := joinReqs_refines_part (tailRequested i π L) _ part
    exact heldItemsCovered_refine_left (withZeros_keepsRefinement refines)
      (joins.trans (childDemand_loose BD a L).retainedJoins.symm) (child a selected active)
  · intro a active fresh j joined x mem touches
    have oldJoin : j ∈ L.retainedJoins := joins ▸ joined
    have before : j.val + 1 ≤ i.val := lt_of_not_ge (fun atOrAfter => fresh (keys j oldJoin atOrAfter a active))
    rcases touches with near | leaf
    · exact Finset.mem_union_right _ (earlierLabels a active x mem (Nat.lt_succ_of_le (near.trans before)))
    · obtain ⟨l, asked, terminalLabel⟩ := terminal a active ⟨x, mem, leaf⟩
      exact (childReq_noListedTerminal_of_newKey oldJoin kept fresh terminalLabel asked).elim
  · intro a active fresh j joined u mem touches
    have oldJoin : j ∈ L.retainedJoins := joins ▸ joined
    have before : j.val + 1 ≤ i.val := lt_of_not_ge (fun atOrAfter => fresh (keys j oldJoin atOrAfter a active))
    have early : u.owner.val < i.val + 1 := by
      rcases touches with old | ⟨entry, _⟩
      · exact Nat.lt_succ_of_le ((Fin.le_def.mp old).trans ((Nat.le_succ _).trans before))
      · exact Nat.lt_succ_of_le (entry.trans_le before)
    rcases earlierUses a active u mem early with fixed | ⟨v, asked, owner, region⟩
    · exact List.mem_append_right _ fixed
    · have near : v.owner ≤ j ∨ (v.owner.val = j.val + 1 ∧ v.region = .band) := by
        rw [owner, region]
        exact touches
      exact (childReq_noHeldUse_of_newKey oldJoin kept fresh near asked).elim

#print axioms bandDemand_heldItemsCovered_withZeros

end Hilbert16.OwningSymbols
