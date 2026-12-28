import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.Pending.RetainedSymbolRequestEntries
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Held items of the rooted derivative symbol request

Source: 03-separation.tex:132–147 and 04-calculus.tex:245–268,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private derivSymbolTransition_band from Hilbert16.OwningSymbols.Pending.RetainedSymbolRequestEntries

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
  {p q : Fin m} {π : Space p.val} {L R : PacketRequest m n k b}

private theorem copiedFibers_held (fiber : Bool × PacketLabel m → List (Bool × PacketLabel m))
    {j : Fin m} (joined : j ∈ L.retainedJoins) (kept : HeldItemsCovered L R)
    {u : PacketDomainUse m}
    (used : u ∈ R.domainUses.flatMap (fun v => match v.backgroundNode with
      | none => (fiber (v.sign, v.label)).map fun x => { v with label := x.2 }
      | some _ => []))
    (touches : u.owner ≤ j ∨ u.owner.val = j.val + 1 ∧ u.region = .band) :
    u ∈ L.domainUses.flatMap (fun v => match v.backgroundNode with
      | none => (fiber (v.sign, v.label)).map fun x => { v with label := x.2 }
      | some _ => []) := by
  obtain ⟨v, original, mapped⟩ := List.mem_flatMap.mp used
  cases background : v.backgroundNode with
  | none =>
    simp only [background] at mapped
    obtain ⟨x, selected, rfl⟩ := List.mem_map.mp mapped
    exact List.mem_flatMap.mpr ⟨v, kept.uses j joined v original touches, by
      simp only [background]
      exact List.mem_map.mpr ⟨x, selected, rfl⟩⟩
  | some node =>
    simp only [background] at mapped
    exact (List.not_mem_nil mapped).elim

private theorem derivSymbolTransition_parentCovered {j : Fin m} (joined : j ∈ L.retainedJoins)
    (kept : HeldItemsCovered L R) {t u : TransitionRequest m} (original : t ∈ R.transitions)
    (used : u ∈ derivSymbolTransitions V S p π q t) (before : u.band.val ≤ j.val + 1) :
    (u.sign, (⟨u.band.castSucc, u.prefixValues⟩ : PacketLabel m)) ∈
      (tailRequested q 0 (derivSymbolRequest V S p π q L)).labels := by
  classical
  by_cases old : t ∈ L.transitions
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨t, old, List.mem_flatMap.mpr ⟨u, used, List.mem_singleton_self _⟩⟩)))
  · have parent := kept.transitions j joined t original (derivSymbolTransition_band V S used ▸ before) old
    unfold derivSymbolTransitions at used
    rcases List.mem_append.mp used with root | fibers
    · split_ifs at root with atBand
      · obtain rfl := List.mem_singleton.mp root
        subst q
        exact tailRequested_root _ _ _ _
      · exact (List.not_mem_nil root).elim
    · split_ifs at fibers with earlier
      · obtain ⟨f, selected, rfl⟩ := List.mem_map.mp fibers
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        apply List.mem_toFinset.mpr
        refine List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr parent, ?_⟩
        unfold derivSymbolFiberLabels
        have active : q.val < (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)).2.1.val :=
          Fin.lt_def.mp earlier
        rw [ite_eq_left active]
        exact List.mem_map.mpr ⟨f, selected, rfl⟩
      · exact (List.not_mem_nil fibers).elim

/-- The two selected owning roots and the fibers of the old output labels
supply the held parents of the production symbol operand. -/
theorem derivSymbolRequest_rooted_heldItems (kept : HeldItemsCovered L R) :
    HeldItemsCovered (tailRequested q 0 (derivSymbolRequest V S p π q L))
      (tailRequested q 0 (derivSymbolRequest V S p π q R)) := by
  classical
  refine ⟨?_, ?_, kept.normalizations, ?_, ?_⟩
  · intro j joined x used touches
    rcases Finset.mem_union.mp used with originalOrParent | root
    · rcases Finset.mem_union.mp originalOrParent with fibers | transitions
      · obtain ⟨y, listed, member⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp fibers)
        have same : x.2.1.val = y.2.1.val := by
          unfold derivSymbolFiberLabels at member
          split_ifs at member
          · obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
            rfl
          · exact (List.not_mem_nil member).elim
        have old := kept.labels j joined y (Finset.mem_toList.mp listed) (same ▸ touches)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr
          (List.mem_flatMap.mpr ⟨y, Finset.mem_toList.mpr old, member⟩)))
      · obtain ⟨t, original, member⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp transitions)
        obtain ⟨u, selected, parent⟩ := List.mem_flatMap.mp member
        obtain rfl := List.mem_singleton.mp parent
        exact derivSymbolTransition_parentCovered V S (p := p) (q := q) (π := π) (L := L) (R := R) joined kept original selected (touches.resolve_right u.band.isLt.ne)
    · exact Finset.mem_union_right _ root
  · intro j joined u used touches
    rcases List.mem_append.mp used with fibers | transitions
    · exact List.mem_append_left _
        (copiedFibers_held (L := L) (R := R) (derivSymbolFiberLabels V S p π q) joined kept fibers touches)
    · obtain ⟨t, original, member⟩ := List.mem_flatMap.mp transitions
      obtain ⟨s, selected, child⟩ := List.mem_flatMap.mp member
      have band := derivSymbolTransition_band V S selected
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
      have old := kept.earlierTransitions j joined t original (band ▸ touches.resolve_right (fun h => by cases h.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, old, member⟩)
  · intro j joined u used touches _
    obtain ⟨t, original, member⟩ := List.mem_flatMap.mp used
    exact derivSymbolTransition_parentCovered V S (p := p) (q := q) (π := π) (L := L) (R := R) joined kept original member touches
  · intro j joined u used earlier
    obtain ⟨t, original, member⟩ := List.mem_flatMap.mp used
    exact List.mem_flatMap.mpr ⟨t, kept.earlierTransitions j joined t original
      (derivSymbolTransition_band V S member ▸ earlier), member⟩

#print axioms derivSymbolRequest_rooted_heldItems

end Hilbert16.OwningSymbols
