import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.OldReads
/-! # The cleaned transitions which an angular answer pays

At the zero prefix of a positive scalar the negative children are deleted from the truncation. The angular answer to a request bounds
these cleaned transitions on every family of its working request, at the clear points above the good contour of the owning band. The
angular law of a scalar now answers at every band for each bound of the orders (`AskedAllBands`), and its readers take the answers there.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,494–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.ScaleLoss
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}

/-- The determination of the next band, or the terminal one. -/
def nextTag (mark : Bool → Fin m → Tag) (last : Bool → Tag) (sign : Bool) (j : Fin m) : Tag :=
  if h : j.val + 1 < m then mark sign ⟨j.val + 1, h⟩ else last sign

end Hilbert16.CleanRoom.Series
