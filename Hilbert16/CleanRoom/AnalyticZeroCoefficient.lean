import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.PacketCalculus.Pending.RetestTaylorAnalytic
/-! # The constant coefficient of the calculated analytic operation -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PacketCalculus
open scoped Topology

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  (Y : Fin s → PacketCore T F n b) (G : ComplexSpace s → ℂ)

/-- The ordinary values used in the coefficient formula are
the actual representatives chosen by the arguments.
Source: `04-calculus.tex:197–209,245–285,623–652`. -/
def ordinaryTuple (t : Space n) : ComplexSpace s :=
  fun i => ((Y i).coefficient true 0).value (fun j => (t j : ℂ))

end Hilbert16.CleanRoom.Calculation
