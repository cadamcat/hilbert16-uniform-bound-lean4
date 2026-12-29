import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.ChartRoomContinuation.CohortRecipeNativeOperands
/-! # Local germs of ordinary operands with retained representatives -/

noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
  Hilbert16.OrdinaryPacketPackages.FunctionSource

/-- The literal ordinary-function constructor restricts the old raw domains
by the ordinary argument domain and gives one formula at all lifts. At the
same input this restriction is carried by the old representative.
Source: `04-calculus.tex:95–109,223–241,623–652`. -/
theorem literalOrdinaryOperand_sampleGermCopies
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (I : Input n b)
    (sign : Bool) (α : PacketLabel m) (old new : Tag) (x : ComplexSpace (n + k))
    (source : SampleGermCopies (P.core.raw sign α) old new x) :
    SampleGermCopies ((I.core P).raw sign α) old new x := by
  intro r
  obtain ⟨q, _⟩ := source ⟨r.representative, r.contains.1, r.same_lift⟩
  exact ⟨⟨q.representative, ⟨q.contains, r.contains.2⟩, q.same_lift⟩, EventuallyEq.rfl⟩

end Hilbert16.FramePolynomial.ChartRoomAssembly
