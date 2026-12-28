import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The reverse Taylor comparison at the actual independent input -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
  (w : Fin N)

theorem agrees_on_room {x : Space (N+K)}
    (inside : x ∈ ((H.packet f).get ok).core.realDomain) :
    ((H.packet f).get ok).value =ᶠ[𝓝 x] H.value f := by
  filter_upwards [((H.packet f).get ok).core.realDomain_open.mem_nhds inside] with y hy
  exact (H.packet_result f (Option.some_get ok).symm).2.2.1 hy

theorem analytic_on_room :
    AnalyticOnNhd ℝ (H.value f) ((H.packet f).get ok).core.realDomain :=
  fun x hx => (((H.packet f).get ok).analytic x hx).congr (H.agrees_on_room f ok hx)

theorem reverse_value (J : ℕ) :
    H.value (f.reverseTaylor w J) = reverseTaylor (Fin.castAdd K w) J (H.value f) :=
  funext (f.eval_reverseTaylor w (fun i => (Y i).value) (Y 0).scale J)

/-- Evaluate the corrected formula before substitution. The
current point and every point back to the zero section must
lie in the actual room of this operand. Its radius may
depend on the selected finite formula.
Source: `05-elimination.tex:264–281,307–316,452–474`. -/
theorem reverse_value_bound (J : ℕ) (depth : 0 < J)
    (x : Space (N+K)) (D : ℝ)
    (segment : ∀ t ∈ Icc (0 : ℝ) 1, coordinateLine (Fin.castAdd K w) x
      (-x (Fin.castAdd K w)) t ∈ ((H.packet f).get ok).core.realDomain)
    (jets : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ J (H.value f)
      (coordinateLine (Fin.castAdd K w) x (-x (Fin.castAdd K w)) t)‖ ≤ D) :
    |H.value (f.reverseTaylor w J) x - H.value f (transverseCenter (Fin.castAdd K w) x)| ≤
      D * |x (Fin.castAdd K w)| ^ J / (Nat.factorial (J-1) : ℝ) := by
  rw [H.reverse_value]
  exact reverseTaylor_error_on_segment _ J depth D
    (fun t ht => H.analytic_on_room f ok _ (segment t ht)) jets

#print axioms analytic_on_room
#print axioms reverse_value_bound

end Hilbert16.CleanRoom.StageHistory
