import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SupportTreeUnusedPrefix
/-! # Support trees at an inserted node

When the refined support is the zero extension of the old one, its exponents
vanish at the inserted nodes. A label and its zero child at such a node are
then present together.
Source: `03-separation.tex:62–76,113–118`, `04-calculus.tex:245–277,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Refinement Hilbert16.FlagSequences
open private supportTree_prefix_present from Hilbert16.TerminalAtlas.RootAdapter.Pending.SupportTreeUnusedPrefix

variable {m n M N : ℕ} {b : Space n} {b' : Space N}

private theorem supportTree_prefix_present_of_nonempty (A : PairedArray m n b)
    (S : Set (Retest.FlagExponent m)) (finite : Retest.PrefixLeftFinite S)
    (sign : Bool) (x : PacketLabel m)
    (someSupport : ∃ ν : Space m, exponentOfCoordinates m ν ∈ Function.support (A sign).coeff ∪ S) :
    ¬ labelAbsent (supportPacketTree A S finite) sign x ↔
      ∃ ν : Space m, exponentOfCoordinates m ν ∈ Function.support (A sign).coeff ∪ S ∧
        ∀ l : Fin x.1.val, ν ⟨l.val, l.isLt.trans_le (Nat.le_of_lt_succ x.1.isLt)⟩ = x.2 l := by
  by_cases positive : 0 < x.1.val
  · exact supportTree_prefix_present A S finite sign x positive
  · have zero : x.1.val = 0 := Nat.eq_zero_of_not_pos positive
    constructor
    · intro _
      obtain ⟨ν, member⟩ := someSupport
      exact ⟨ν, member, fun l => Fin.elim0 (Fin.cast zero l)⟩
    · rintro _ ⟨j, depth, _⟩
      omega

/-- The zero child at an unused coordinate has the same absence test
as its parent, including when that parent is the root. -/
theorem supportTree_unused_zero_child_of_nonempty (A : PairedArray m n b)
    (S : Set (Retest.FlagExponent m)) (finite : Retest.PrefixLeftFinite S)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (someSupport : ∃ ν : Space m, exponentOfCoordinates m ν ∈ Function.support (A sign).coeff ∪ S)
    (unused : ∀ ν : Space m, exponentOfCoordinates m ν ∈ Function.support (A sign).coeff ∪ S → ν j = 0) :
    labelAbsent (supportPacketTree A S finite) sign (PacketLabel.child j α 0) ↔
      labelAbsent (supportPacketTree A S finite) sign ⟨j.castSucc, α⟩ := by
  by_cases positive : 0 < j.val
  · exact supportTree_unused_zero_child A S finite sign j positive α unused
  · have noParent : ¬ labelAbsent (supportPacketTree A S finite) sign ⟨j.castSucc, α⟩ := by
      rintro ⟨i, depth, _⟩
      change i.val + 1 = j.val at depth
      omega
    obtain ⟨ν, member⟩ := someSupport
    have noChild := (supportTree_prefix_present_of_nonempty A S finite sign
      (PacketLabel.child j α 0) ⟨ν, member⟩).mpr ⟨ν, member, fun l => by
        have last : l = Fin.last j.val := Fin.ext (by
          have bound : l.val < j.val + 1 := l.isLt
          change l.val = j.val
          omega)
        rw [last]
        simpa only [PacketLabel.child, Fin.val_last, Fin.snoc_last] using unused ν member⟩
    exact iff_of_false noChild noParent

section Inserted

variable {node : Fin m ↪o Fin M} {A : PairedArray m n b} {A' : PairedArray M N b'}
  {S : Set (Retest.FlagExponent m)} {S' : Set (Retest.FlagExponent M)} {sign : Bool}

/-- A refined support exponent vanishes at the inserted nodes. -/
theorem support_zero_at_inserted
    (support : extendScaleCoefficient node ''
        {ν : Space m | exponentOfCoordinates m ν ∈ Function.support (A sign).coeff ∪ S} =
      {ν : Space M | exponentOfCoordinates M ν ∈ Function.support (A' sign).coeff ∪ S'})
    {ν : Space M} (member : exponentOfCoordinates M ν ∈ Function.support (A' sign).coeff ∪ S')
    {j : Fin M} (fresh : j ∉ range node) : ν j = 0 := by
  have image : ν ∈ extendScaleCoefficient node ''
      {ν : Space m | exponentOfCoordinates m ν ∈ Function.support (A sign).coeff ∪ S} := by
    rw [support]
    exact member
  obtain ⟨γ, -, rfl⟩ := image
  exact extendScaleCoefficient_new node γ j fresh

end Inserted

#print axioms supportTree_unused_zero_child_of_nonempty
#print axioms support_zero_at_inserted

end Hilbert16.OneRateLayers
