import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Existence of finite packet requests

Nested finite-dimensional complex ordinary rooms and empty finite label
demands suffice for an initial request at any ordinary germ.
-/

namespace Hilbert16.EliminationCharts

open Hilbert16.Blueprint

/-- Actual requests, including their nested ordinary rooms with compact
closure and positive slack, exist at every finite ordinary germ.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`. -/
def FinitePacketRequestExistence : Prop :=
  ∀ (m n k : ℕ) (b : Space n), Nonempty (PacketRequest m n k b)

end Hilbert16.EliminationCharts
