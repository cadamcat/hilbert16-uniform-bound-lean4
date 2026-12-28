import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Tails
/-! # Held band demands in the earlier ambient request

Source: 03-separation.tex:132–147,191–205 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private childDemand demandParts joinReqs_refines_base joinReqs_refines_part bandDemand_loose
  childReq_isPrefix joinReqs_mem_labels joinReqs_mem_uses joinReqs_mem_transitions
  from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
  {hi : i.val + 1 < m} {π : Space i.val} {g : Bool → LiftedFunction Tag (n + k)}
  {BD : BandData C D i hi π g}

/-- In the earlier ambient request, an already selected child passes its
held coverage. A fresh child can read its fixed earlier items there. -/
theorem bandDemand_heldItemsCovered_in_ambient (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L R P : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (old : (bandDemand BA RE L hL).Refines P) (joins : P.retainedJoins ⊆ L.retainedJoins)
    (kept : HeldItemsCovered L R)
    (keys : ∀ j ∈ L.retainedJoins, i ≤ j → ∀ a ∈ bandChildKeys i R, a ∈ bandChildKeys i L)
    (root : HeldItemsCovered (RE.demand L hL) (RE.demand R hR))
    (child : ∀ a ∈ bandChildKeys i L, a ∈ bandChildKeys i R → HeldItemsCovered P (childDemand BD a R))
    (freshLabels : ∀ a ∈ bandChildKeys i R, a ∉ bandChildKeys i L →
      ∀ j ∈ P.retainedJoins, ∀ l ∈ (childDemand BD a R).labels,
        l.2.1.val ≤ j.val + 1 ∨ l.2.1.val = m → l ∈ P.labels)
    (freshUses : ∀ a ∈ bandChildKeys i R, a ∉ bandChildKeys i L →
      ∀ j ∈ P.retainedJoins, ∀ u ∈ (childDemand BD a R).domainUses,
        u.owner ≤ j ∨ (u.owner.val = j.val + 1 ∧ u.region = .band) → u ∈ P.domainUses) :
    HeldItemsCovered P (bandDemand BA RE R hR) := by
  classical
  have base := (joinReqs_refines_base (tailRequested i π L) (demandParts BA RE L hL)).trans old
  have rootPart := (joinReqs_refines_part (tailRequested i π L) (demandParts BA RE L hL)
    (show RE.demand L hL ∈ demandParts BA RE L hL from List.mem_cons_self)).trans old
  have rootJoin (j : Fin m) (hj : j ∈ P.retainedJoins) :
      j ∈ (RE.demand L hL).retainedJoins := (RE.demand_loose L hL).retainedJoins.symm ▸ joins hj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j held l mem touches
    rcases (joinReqs_mem_labels _ _ _).mp mem with requested | ⟨request, part, inPart⟩
    · rcases Finset.mem_union.mp requested with original | fixed
      · exact base.1 (Finset.mem_union_left _ (kept.labels j (joins held) l original touches))
      · exact base.1 (Finset.mem_union_right _ fixed)
    simp only [demandParts, List.mem_cons, List.mem_map] at part
    rcases part with rfl | ⟨a, active, rfl⟩
    · exact rootPart.1 (root.labels j (rootJoin j held) l inPart touches)
    · by_cases selected : a ∈ bandChildKeys i L
      · exact (child a selected active).labels j held l inPart touches
      · exact freshLabels a active selected j held l inPart touches
  · intro j held u mem touches
    rcases (joinReqs_mem_uses _ _ _).mp mem with requested | ⟨request, part, inPart⟩
    · exact base.2.2.2.1 u (kept.uses j (joins held) u requested touches)
    simp only [demandParts, List.mem_cons, List.mem_map] at part
    rcases part with rfl | ⟨a, active, rfl⟩
    · exact rootPart.2.2.2.1 u (root.uses j (rootJoin j held) u inPart touches)
    · by_cases selected : a ∈ bandChildKeys i L
      · exact (child a selected active).uses j held u inPart touches
      · exact freshUses a active selected j held u inPart touches
  · intro j held r mem
    rw [(bandDemand_loose BA RE R hR).normalizations] at mem
    exact (kept.normalizations j (joins held) r mem).imp (fun prior =>
      old.2.2.2.2.2.2.2.1 ((bandDemand_loose BA RE L hL).normalizations.symm ▸ prior)) id
  · intro j held t mem near fresh
    rcases (joinReqs_mem_transitions _ _ _).mp mem with requested | ⟨request, part, inPart⟩
    · exact base.1 (Finset.mem_union_left _ (kept.transitions j (joins held) t requested near
        (fun prior => fresh (base.2.2.2.2.2.2.1 t prior))))
    simp only [demandParts, List.mem_cons, List.mem_map] at part
    rcases part with rfl | ⟨a, active, rfl⟩
    · exact rootPart.1 (root.transitions j (rootJoin j held) t inPart near
        (fun prior => fresh (rootPart.2.2.2.2.2.2.1 t prior)))
    · by_cases selected : a ∈ bandChildKeys i L
      · exact (child a selected active).transitions j held t inPart near fresh
      · have before : j.val + 1 ≤ i.val :=
          lt_of_not_ge (fun atOrAfter => selected (keys j (joins held) atOrAfter a active))
        obtain ⟨origin, input, band, _⟩ := (BD.tail a).demand_transitions
          (childReq i π a R) (childReq i π a L)
          (childReq_isPrefix i hi π a R) (childReq_isPrefix i hi π a L) t inPart
        have beyond := ((childReq_isPrefix i hi π a R).2 origin input).1
        exact (not_lt_of_ge (near.trans before)
          (show i.val < t.band.val from band ▸
            (show i.val < origin.band.val from Fin.le_iff_val_le_val.mp beyond))).elim
  · intro j held t mem earlier
    exact old.2.2.2.2.2.2.1 t (bandDemand_keepsEarlierTransitions BA RE hL hR kept j (joins held) t mem earlier)

#print axioms bandDemand_heldItemsCovered_in_ambient

end Hilbert16.OwningSymbols
