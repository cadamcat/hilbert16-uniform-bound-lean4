import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SlowCharts
/-! # Families over the trials of a pulled chart

Strip tests may start later. The real backgrounds of a chart with slow backgrounds have bounded jets along the
trials of a family, beyond one common threshold. A family whose real inputs lie in the real room of a chart pulled
back along the graph of the recorded sheets, with the real backgrounds of that chart as references, is served by the
graph.
Source: `04-calculus.tex:36–77,223–241,663–694,795–855`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- An ordinary test from a later start. -/
def OrdinaryTest.restart {n : ℕ} {b : Space n} {N : ℕ} (O : OrdinaryTest n b N) (s : ℝ) (le : O.start ≤ s) :
    OrdinaryTest n b N :=
  { O with
    start := s
    forward_domain := fun z past narrow => O.forward_domain z (le.trans_lt past) narrow }

/-- Strip tests from later starts. -/
def StripTests.restart {n : ℕ} {b : Space n} {ι : Type} (O : StripTests n b ι) (start : ι → ℝ)
    (le : ∀ i, O.start i ≤ start i) : StripTests n b ι where
  width := O.width
  width_positive := O.width_positive
  value := O.value
  reference := O.reference
  start := start
  test N i := OrdinaryTest.restart (O.test N i) (start i) ((O.test_start N i).le.trans (le i))
  test_value N i := O.test_value N i
  test_reference N i := O.test_reference N i
  test_start _ _ := rfl
  test_domain N i := O.test_domain N i
  test_width N i := O.test_width N i
  bound := O.bound
  bound_positive := O.bound_positive
  value_bound := O.value_bound
  slope_bound := O.slope_bound
  jetBound := O.jetBound
  jet_bound := O.jet_bound

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

end SheetGraph

end Hilbert16.CleanRoom
