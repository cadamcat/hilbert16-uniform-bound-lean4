import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteFlagComposition
/-! # Exact anchor hits for successive prepared retests -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {D : FlagSaturation S.flag}

/-- The retained ordinary and free coordinates of the second tested
origin hit the first tested origin on its own selected clock.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:233–239`. -/
theorem prepared_nested_retest_hits
    {C : RealFlagCoordinates F n b} {flag : T = FlagLift F} {e : Joint.Presented T C}
    {C' : RealFlagCoordinates F n b} {flag' : T = FlagLift F} {e' : Joint.Presented T C'}
    {u : Fin k ↪o Fin S.freeCount} {v : Fin S.freeCount ↪o Fin D.freeCount}
    (old : Joint.PreparedTested (P := P) (A := A) flag e S u)
    (new : Joint.PreparedTested (P := P) (A := A) flag' e' (prepared_compose_saturation S D) (u.trans v))
    (eligible : FloorPlan.eligible D v)
    (tail : ∀ a, old.offset ≤ D.subsequence (a + new.offset)) :
    let s (a : ℕ) := D.subsequence (a + new.offset) - old.offset
    StrictMono s ∧
    (∀ a, coordinatePullback D.retainedOrdinary v (new.regime.point a) = old.regime.point (s a)) ∧
    new.anchorMap.subsequence = old.anchorMap.subsequence ∘ s := by
  let s (a : ℕ) := D.subsequence (a + new.offset) - old.offset
  have selected (a : ℕ) : s a + old.offset = D.subsequence (a + new.offset) :=
    Nat.sub_add_cancel (tail a)
  refine ⟨?_, ?_, ?_⟩
  · intro a z lt
    have grow := D.strictMono (Nat.add_lt_add_right lt new.offset)
    change s a < s z
    have oldA := selected a
    have oldZ := selected z
    omega
  · intro a
    rw [new.point_eq a, old.point_eq (s a), selected a]
    change coordinatePullback D.retainedOrdinary v (Fin.append (D.flag.ordinary (a + new.offset))
      (fun j => D.flag.sequence.scale (a + new.offset) (D.signature.freeNode j))) =
      Fin.append (S.flag.ordinary (D.subsequence (a + new.offset)))
        (fun j => S.flag.sequence.scale (D.subsequence (a + new.offset)) (S.signature.freeNode j))
    rw [coordinatePullback_append]
    congr 1
    · exact funext (D.retained_values (a + new.offset))
    · funext j
      change D.flag.sequence.scale (a + new.offset) (D.signature.freeNode (v j)) = _
      rw [← eligible.1 j, D.old_scale]
  · funext a
    change S.subsequence (D.subsequence (a + new.offset)) = S.subsequence (s a + old.offset)
    rw [selected a]

end Hilbert16.CleanRoom.Route
