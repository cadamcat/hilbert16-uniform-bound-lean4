import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.CleanRoom.Calculus.ExactZeroPrefix
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordLabelRequest
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafRootRooms
/-! # The common ordinary room for the negative labels of a word packet

Choose one first-negative exponent for each reachable negative label read by the finite
derivative calculation. The root and child items of those chains fit in one ordinary
ball, fixed before the initial certified request.
Source: `03-separation.tex:91–98,1065–1116,1211–1256`; `04-calculus.tex:46–60,505–511`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {hm : 0 < m}

/-- The nonterminal first-negative labels read in the packet of a word. -/
structure ReadNegativeChild (Dc : DerivativeChain C hm) (N : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) where
  sign : Bool
  band : Fin m
  nonterminal : band.val + 1 < m
  coefficients : Space (band.val + 1)
  reachable : reachableRawPrefix (Dc.packet w).tree sign (Nat.succ_le_of_lt band.isLt) coefficients
  negative : FirstNegative coefficients
  read : ∃ d ≤ N, Dc.ReadLabel d coefficients

private theorem finite_readNegativeChild (Dc : DerivativeChain C hm) (N : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) : Finite (ReadNegativeChild Dc N w) := by
  classical
  let L := (wordLabelRequest Dc N w).labels
  let f (α : ReadNegativeChild Dc N w) : {x // x ∈ L} :=
    ⟨(α.sign, ⟨⟨α.band.val + 1, Nat.succ_lt_succ α.band.isLt⟩, α.coefficients⟩),
      by
        obtain ⟨d, hd, read⟩ := α.read
        exact mem_wordLabelRequest Dc hd w α.sign ⟨α.band.val + 1, α.nonterminal⟩
          α.coefficients α.reachable read⟩
  refine Finite.of_injective f ?_
  rintro ⟨s, p, hp, a, ra, na, da⟩ ⟨s', p', hp', a', ra', na', da'⟩ eq
  have he := congrArg Subtype.val eq
  have hs : s = s' := congrArg Prod.fst he
  have hj : p.val + 1 = p'.val + 1 := congrArg (fun x => x.2.1.val) he
  have hp_eq : p = p' := Fin.ext (Nat.succ.inj hj)
  subst s'
  subst p'
  have ha : a = a' := eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.snd he)).2
  subst a'
  rfl

end Hilbert16.CleanRoom.Cleanup
