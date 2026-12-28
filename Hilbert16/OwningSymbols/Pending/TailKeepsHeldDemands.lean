import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held demands of a tail at the common zero prefix

At a held join next to the tail's band or later, the preparation of the tail
pays its entering prefixes. At an earlier join every deeper item of the
preparation lies below the zero prefix, which the core announces.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {g : Bool → LiftedFunction Tag (n + k)}

/-- The finite preparation of a tail pays the held items and keeps its deeper
items below every zero prefix up to its own band.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,280–304. -/
structure PacketTailCore.KeepsHeldDemands (T : PacketTailCore C D p 0 g) : Prop where
  held : T.HeldWithZeros
  prefixes : ∀ a ≤ p, T.PreservesRequestPrefixAtOrBeyond a 0

/-- Below the zero prefix at the band entering a held join, the fixed zero
labels pay every entering prefix.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158. -/
theorem RequestUnderPrefixAtOrBeyond.heldEntriesAt {a j : Fin m} {S : PacketRequest m n k b}
    (under : RequestUnderPrefixAtOrBeyond a 0 S) (entering : a.val = j.val + 1)
    (O : PacketRequest m n k b) (zeros : fixedZeroLabels m ⊆ O.labels) :
    HeldEntryPrefixes.At O S j := by
  have zero {l : PacketLabel m} (below : UnderPrefix a 0 l) (d : ℕ) (bound : d ≤ l.1.val)
      (depth : d = a.val) : (l.atDepth d bound) = (⟨a.castSucc, 0⟩ : PacketLabel m) := by
    subst depth
    obtain ⟨_, coordinates⟩ := below
    change Sigma.mk a.castSucc _ = Sigma.mk a.castSucc _
    congr 1
    funext i
    exact coordinates i
  refine ⟨?_, ?_, ?_⟩
  · intro x listed _ deeper
    have below := under.labels x listed (entering.le.trans deeper.le)
    change (x.1, x.2.atDepth (j.val + 1) deeper.le) ∈ O.labels
    rw [zero below (j.val + 1) deeper.le entering.symm]
    exact zeros (zeroPrefix_mem_fixedZeroLabels x.1 a)
  · intro u listed _ owned later
    have reaches : j.val + 1 ≤ u.label.1.val := by
      have next : j.val + 1 ≤ u.owner.val := Fin.lt_def.mp later
      rcases owned with same | ⟨fringe, _⟩ | terminal
      · exact next.trans same.le
      · exact next.trans ((Nat.le_succ _).trans fringe.le)
      · exact next.trans (u.owner.isLt.le.trans terminal.ge)
    have below := under.uses u listed (entering.le.trans reaches)
    right
    change (u.sign, u.label.atDepth (min u.label.1.val (j.val + 1)) (min_le_left _ _)) ∈ O.labels
    rw [zero below _ _ ((min_eq_right reaches).trans entering.symm)]
    exact zeros (zeroPrefix_mem_fixedZeroLabels u.sign a)
  · intro t listed _ deeper
    have below := under.transitions t listed (entering.le.trans deeper.le)
    change (t.sign, PacketLabel.atDepth (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)
      (j.val + 1) deeper.le) ∈ O.labels
    rw [zero below (j.val + 1) deeper.le entering.symm]
    exact zeros (zeroPrefix_mem_fixedZeroLabels t.sign a)

/-- A tail pays the preparation of a later request whose main occurrences keep
their announced prefixes at every held join next to its band or later.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,280–304. -/
theorem PacketTailCore.KeepsHeldDemands.demand {T : PacketTailCore C D p 0 g}
    (laws : T.KeepsHeldDemands) {L R : PacketRequest m n k b}
    (hL : PrefixTailRequest p 0 L) (hR : PrefixTailRequest p 0 R)
    (onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none) (kept : WordsItemsKept L R)
    (main : ∀ j ∈ L.retainedJoins, p.val ≤ j.val + 1 → HeldMainEntryPrefixesAt j L R)
    (under : ∀ a ≤ p, RequestUnderPrefix a 0 R) :
    HeldPreparationItems (withZeros C (T.demand L hL)) (T.demand R hR) := by
  classical
  refine ⟨laws.held.covered hL hR onlyMain kept
    (fun j joined within => main j joined ((Fin.le_iff_val_le_val.mp within).trans (Nat.le_succ _))), ?_⟩
  intro j joined
  have prior : j ∈ L.retainedJoins := (T.demand_loose L hL).retainedJoins ▸ joined
  by_cases within : p.val ≤ j.val + 1
  · have entries := main j prior within
    refine laws.held.entriesAt hL hR onlyMain kept prior entries ?_
    obtain ⟨labels, uses, transitions⟩ := entries j (Finset.mem_singleton_self j)
    exact ⟨labels, fun u listed fresh _ later => Or.inr (uses u listed fresh (onlyMain u listed) later),
      transitions⟩
  · have before : j.val + 1 < p.val := Nat.lt_of_not_le within
    let a : Fin m := ⟨j.val + 1, before.trans p.isLt⟩
    have earlier : a ≤ p := Fin.le_iff_val_le_val.mpr before.le
    exact (laws.prefixes a earlier R hR (under a earlier)).heldEntriesAt rfl _ Finset.subset_union_right

#print axioms RequestUnderPrefixAtOrBeyond.heldEntriesAt
#print axioms PacketTailCore.KeepsHeldDemands.demand

end Hilbert16.OwningSymbols
