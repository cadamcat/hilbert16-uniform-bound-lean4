import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistoryExact
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ZeroDimensional
import Hilbert16.LocalElimination.TestLaws
/-! # The exact base case on the prepared chart -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.PreparedChain

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {RootTag Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField RootTag F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Exact hits transport vanishing of the initial scalar to the
actual distinguished field. Source: `05-elimination.tex:623–626,723–748`. -/
theorem zero_on_anchors (H : PreparedChain later source free Y B) (hit : H.Through)
    (zero : ∀ a, P.value (A.point a) = 0) : ∀ a, (Y 0).value (B.point a) = 0 := by
  intro a
  rw [H.rootMap.actual_pullback (B.point a) (B.admissible a), hit a, zero]

/-- At the selected exact chart with no ordinary coordinate, the
prepared datum law and anchor values force zero formal data.
Source: `05-elimination.tex:623–626,687–708`. -/
theorem exact_at_zero_dimension (H : PreparedChain later source free Y B) (hit : H.Through)
    (zero : ∀ a, P.value (A.point a) = 0) (dim : n = 0) : Nonempty (ExactZeroChart P A) := by
  have vanished := zero_data_no_ordinary (Y 0) (H.solverReady.1 0) B dim (H.zero_on_anchors hit zero)
  exact ⟨H.exactChart hit (by rw [dim]; exact Nat.zero_le _) vanished⟩

#print axioms exact_at_zero_dimension

end Hilbert16.CleanRoom.PreparedChain
