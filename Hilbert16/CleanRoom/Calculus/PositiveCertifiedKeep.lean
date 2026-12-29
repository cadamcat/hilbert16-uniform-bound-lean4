import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PositiveSideClear
import Hilbert16.CleanRoom.Calculus.KeptRoomPoints
/-! # The inside points of a terminal isolation along a certified test

A certified test at a point of a member keeps the point for every later geometry along it (`kept_of_certified`). A
terminal isolation whose next test and narrowing keep the certified test (their rooms of bands `j - 1` and `j` inside
the test's, the point past their common starts, their angles at band `j` at most half a lower bound of the member's,
and the next test with the test's angle at band `j - 1`) has the point in the narrowing's room of band `j`, the narrowing at least twice as
vertical as the member at the band, and the point clear of the selected collar of band `j - 1`.
Source: `03-separation.tex:106–112,244–251,1065–1147`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
  Hilbert16.CleanRoom.KeptRoomPoints

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A point of a band strictly above the collar's outer edge is not in the collar. -/
theorem not_mem_collar_of_above {sign : Bool} {B : BandRoom sign} {z : ℂ}
    (above : B.good z.re + B.collarWidth z.re < signedHeight sign z) : z ∉ B.collar := by
  intro hc
  have := (abs_lt.mp hc.2).2
  linarith

end Hilbert16.CleanRoom
