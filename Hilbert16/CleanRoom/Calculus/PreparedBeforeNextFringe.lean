import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.SheetReads
/-! # Prepared fringes at adjacent bands
Source: `03-separation.tex:115–147`; `04-calculus.tex:795–812,971–996`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}

/-- The usable inclusions of two consecutive bands imply fringe inclusion at
their join. The lower edge of the next prepared band is the lower edge of the
owning prepared fringe. -/
theorem PreparedBeforeData.nextFringe (P : PreparedBeforeData A reserve nonnegative)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (next : j.val + 1 < m)
    (fringe : z ∈ ((A.test i).geometry.room sign j).fringe) :
    z ∈ ((P.reference.test i).geometry.room sign j).fringe := by
  let G := (P.reference.test i).geometry
  let l : Fin m := ⟨j.val + 1, next⟩
  have usable : z ∈ usablePacketBand (A.test i) sign j := ⟨fringe.1, fringe.2.2⟩
  have here := P.usable i sign j usable
  have there := P.usable i sign l (usablePacketBand_next (A.test i) usable fringe.2.1 next)
  have past : G.commonStart < z.re := (G.common_start sign l).symm.trans_lt there.1.1
  have low : (G.room sign l).lower z.re < signedHeight sign z := there.1.2.1
  have previous : (⟨l.val - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp [l])
  rw [G.entering_boundary sign l (Nat.zero_lt_succ j.val) z.re past, previous] at low
  exact ⟨here.1, low, here.2⟩

/-- Only the terminal fringe has no following usable band from which to
read its lower edge. -/
theorem PreparedBeforeData.retainsFringe_of_terminal (P : PreparedBeforeData A reserve nonnegative)
    (terminal : ∀ i sign (j : Fin m), j.val + 1 = m →
      ((A.test i).geometry.room sign j).fringe ⊆ ((P.reference.test i).geometry.room sign j).fringe) :
    P.RetainsFringe := by
  intro i sign j z fringe
  by_cases next : j.val + 1 < m
  · exact P.nextFringe next fringe
  · exact terminal i sign j (by have := j.isLt; omega) fringe

/-- When the request retains its terminal join, every reading fringe is
covered by the prepared reference. -/
theorem PreparedBeforeData.retainsFringe_of_terminal_retained (P : PreparedBeforeData A reserve nonnegative)
    (held : ∀ j : Fin m, j.val + 1 = m → j ∈ R.retainedJoins) : P.RetainsFringe :=
  P.retainsFringe_of_terminal fun _ _ j last _ fringe => P.retainedFringe (held j last) fringe

#print axioms PreparedBeforeData.nextFringe
#print axioms PreparedBeforeData.retainsFringe_of_terminal
#print axioms PreparedBeforeData.retainsFringe_of_terminal_retained

end Hilbert16.CleanRoom
