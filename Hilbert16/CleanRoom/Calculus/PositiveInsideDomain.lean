import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
/-! # Points inside a band lie in the inner terminal domain

Past the common start the good contours of one geometry are ordered with their collars: the outer edge of the collar of
a band lies below the inner edge of the collar of every later band. So a point of the room of a band at or below the
inner edge of its own collar, or below the last good contour in the last band, lies in the coupled domain, below the
last good contour, and in the inner terminal domain of a narrowing.
Source: `02-flags.tex:581–634`; `03-separation.tex:270–294,1288–1299`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- Past the common start, the outer edge of the collar of a band lies below the inner edge of the collar of every later
band. -/
theorem good_add_collar_lt_of_lt {P : FreePath F} (G : AngularGeometry P) (sign : Bool) {u : ℝ}
    (past : G.commonStart < u) : ∀ (d : ℕ) (i l : Fin m), l.val = i.val + d + 1 →
      (G.room sign i).good u + (G.room sign i).collarWidth u <
        (G.room sign l).good u - (G.room sign l).collarWidth u
  | 0, i, l, hl => by
    have h : i.val + 1 < m := by omega
    have nest := G.contours_nested sign i h u past
    have hi : (G.room sign i).start < u := by rw [G.common_start]; exact past
    have ord := (G.room sign i).ordered u hi
    have hsw := (G.room sign i).side_positive u hi
    have hl' : l = ⟨i.val + 1, h⟩ := Fin.ext (by simpa using hl)
    subst hl'
    linarith [ord.2.1]
  | d + 1, i, l, hl => by
    have h : i.val + d + 1 < m := by omega
    have prev := good_add_collar_lt_of_lt G sign past d i ⟨i.val + d + 1, h⟩ rfl
    have next := good_add_collar_lt_of_lt G sign past 0 ⟨i.val + d + 1, h⟩ l (by simp only; omega)
    have hm : ((⟨i.val + d + 1, h⟩ : Fin m) : Fin m).val = i.val + d + 1 := rfl
    have hst : (G.room sign ⟨i.val + d + 1, h⟩).start < u := by rw [G.common_start]; exact past
    have hcw := (G.room sign ⟨i.val + d + 1, h⟩).collar_positive u hst
    linarith

/-- A point of the room of a band at or below the inner edge of its own collar before the last band, or strictly below
the good contour of the last band, lies in the coupled domain and strictly below the outer edge of the last collar and
the last good contour. -/
theorem mem_terminal_of_band {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j p : Fin m) (hj : j ≤ p)
    {z : ℂ} (room : z ∈ (G.room sign j).domain)
    (below : j < p → signedHeight sign z ≤ (G.room sign j).good z.re - (G.room sign j).collarWidth z.re)
    (belowLast : j = p → signedHeight sign z < (G.room sign p).good z.re) :
    z ∈ terminalCoupledDomain G sign p ∧ signedHeight sign z < (G.room sign p).good z.re := by
  have past : G.commonStart < z.re := G.commonStart_lt_of_mem_room room
  have hp : (G.room sign p).start < z.re := by rw [G.common_start]; exact past
  have hcwp := (G.room sign p).collar_positive z.re hp
  have hj' : (G.room sign j).start < z.re := by rw [G.common_start]; exact past
  have hcwj := (G.room sign j).collar_positive z.re hj'
  have lastGood : signedHeight sign z < (G.room sign p).good z.re := by
    rcases lt_or_eq_of_le hj with hlt | heq
    · have := good_add_collar_lt_of_lt G sign past (p.val - j.val - 1) j p (by
        have := Fin.lt_def.mp hlt
        omega)
      linarith [below hlt]
    · exact belowLast heq
  refine ⟨⟨⟨j, hj, room, ?_⟩, show signedHeight sign z < (G.room sign p).good z.re +
    (G.room sign p).collarWidth z.re by linarith⟩, lastGood⟩
  split_ifs with hlt
  · linarith [below hlt]
  · have heq : j = p := le_antisymm hj (not_lt.mp hlt)
    subst heq
    have ord := (G.room sign j).ordered z.re hj'
    have hsw := (G.room sign j).side_positive z.re hj'
    linarith [ord.2.1]

#print axioms good_add_collar_lt_of_lt
#print axioms mem_terminal_of_band

end Hilbert16.CleanRoom
