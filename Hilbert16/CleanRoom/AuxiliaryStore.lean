import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.Retest.PrefixSupport
/-! # The additional stores before the transverse replacement

Besides the reverse polynomials of the starting slots, store
only ordinary coordinates and the reverse polynomials of the
listed nonnegative-order monomials.
Source: `05-elimination.tex:264–281,283–293,305–317`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Change

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k m' k' : ℕ} {c : Change m k}

inductive Auxiliary : Change m k → Prop where
  | ordinary {d n : ℕ} (i : Fin n) : Auxiliary (.store (.ordinary (count := d) i))
  | reverse {d n : ℕ} (γ : Space m) (pos : 0 ≤ exponentOfCoordinates m γ) (i : Fin n) (depth : ℕ) :
      Auxiliary (.store ((PacketFormula.monomial γ : PacketFormula d n m k).reverseTaylor i depth))

theorem Auxiliary.isStore (h : c.Auxiliary) :
    ∃ (l a : ℕ) (f : PacketFormula l a m k), c = .store f := by
  cases h <;> exact ⟨_, _, _, rfl⟩

theorem Auxiliary.cast (h : c.Auxiliary) (hm : m = m') (hk : k = k') :
    (c.cast hm hk).Auxiliary := by
  subst m' k'
  exact h

#print axioms Auxiliary.isStore
#print axioms Auxiliary.cast

end Hilbert16.CleanRoom.Change
