import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.CleanRoom.Calculus.PositiveInsideCollar
import Hilbert16.CleanRoom.Calculus.PositiveInsideTerminal
import Hilbert16.CleanRoom.Calculus.PositiveInsideDomain
/-! # Placing a point inside a band on the terminal isolation

The premise of the inside placement: below the band of the point, the narrowing of the terminal isolation has, at the
real part of the point, the good contours and collar widths of the given geometry (`SameRoomsBelow`). With it, a point
inside the band of the given geometry which lies in the room of that band of the narrowing, with the same band
logarithm there and an angle over the rate at most half as large, lies in the inner terminal domain, in the room of the
band of the selected test at or below the inner edge of its collar, and in the coupled domain; a point of the selected
collar of the previous band lies in the owning fringe of the previous band of the given geometry, where its gaps hold.
Source: `03-separation.tex:270–294,1118–1147,1288–1299`; `04-calculus.tex:561–575`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A point of a usable band outside its owning fringe lies at or below the inner edge of its collar. -/
theorem le_good_sub_of_not_fringe {R : PacketRequest m n k b} (T : PacketTest F n b R) {sign : Bool} {j : Fin m}
    {z : ℂ} (usable : z ∈ usablePacketBand T sign j) (outside : z ∉ (T.geometry.room sign j).fringe) :
    signedHeight sign z ≤ (T.geometry.room sign j).good z.re - (T.geometry.room sign j).collarWidth z.re := by
  by_contra! h
  exact outside ⟨usable.1, h, usable.2⟩

/-- The value of a terminal family at a point of the terminal coupled domain of one side is the terminal value of that
side. -/
theorem terminal_value_eq_isolated {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {last : p.val + 1 = m}
    {ell : Space m} {e : ℝ} (T : ControlledTerminalFamily V p ell e last) (q : ℕ) (sign : Bool) {z : ℂ}
    (hz : z ∈ terminalCoupledDomain (T.isolated q).narrowing.geometry sign p) :
    T.value q z = (T.isolated q).value sign z := by
  classical
  unfold ControlledTerminalFamily.value
  cases sign
  · by_cases ht : z ∈ terminalCoupledDomain (T.isolated q).narrowing.geometry true p
    · rw [if_pos ht]
      exact (T.isolated q).overlap ⟨ht, hz⟩
    · rw [if_neg ht]
  · rw [if_pos hz]

end Hilbert16.CleanRoom
