import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteFlagComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteSignedFloor
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.Retest.PrefixSupport
/-! # Exact anchor hits for successive prepared retests -/

set_option autoImplicit false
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

/-- Promote a numerical observation on an already retested flag. The
new residual chain retains all of that flag's scales and inputs, and
the whole insertion is eligible for the original root recipe.
Source: `05-elimination.tex:103–155,233–239,818–852`. -/
theorem prepared_nested_root_promotion
    (old : FlagSaturation (packetOrdinaryFlag P.core A))
    (offset : ℕ) (index : ℕ → ℕ) (strict : StrictMono index) (w : ℕ → ℝ)
    {u : Fin k ↪o Fin old.freeCount} (eligible : FloorPlan.eligible old u)
    (zero : Tendsto w atTop (𝓝 0)) (nonzero : ∀ᶠ a in atTop, w a ≠ 0) :
    ∃ (D : FlagSaturation old.flag) (v : Fin old.freeCount ↪o Fin D.freeCount)
      (ν : Space D.scaleCount) (c : ℝ) (r : Space D.ordinaryCount)
      (sign : Bool) (clock : ℕ → ℕ),
      StrictMono clock ∧ D.subsequence = (fun a => index (clock a) + offset) ∧
      PreparedRetainedFlagChart D ∧ FloorPlan.eligible D v ∧
      FloorPlan.eligible (prepared_compose_saturation old D) (u.trans v) ∧
      D.ordinaryCount + D.freeCount = old.ordinaryCount + old.freeCount + 1 ∧
      0 < exponentOfCoordinates D.scaleCount ν ∧
      (∀ a, w (clock a) = lateralSign sign * Real.exp (-(∑ j, ν j * D.flag.sequence.scale a j) -
        (c + ∑ j, r j * D.flag.ordinary a j))) ∧ Nonempty (PreparedResidualChain D ν c r) := by
  obtain ⟨sign, t, ht, δ, signed⟩ := prepared_signed_width w zero nonzero
  let s (a : ℕ) := index (t a) + offset
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right (strict (ht h)) _
  let G := restrictFlag old.flag s hs
  obtain ⟨D, v, ν, c, r, current, balance, positive, exactWidth, retention, ⟨chain⟩⟩ :=
    prepared_retaining_chain_floor G δ (old.saturated.reindex s hs)
  let next : FlagSaturation old.flag := FloorPlan.overOriginal D
  have keeps : PreparedRetainedFlagChart next := ⟨retention.admits, retention.background⟩
  exact ⟨next, v, ν, c, r, sign, t ∘ D.subsequence, ht.comp D.strictMono, rfl,
    keeps, current, prepared_compose_eligible old next eligible current keeps, balance, positive,
    fun a => (signed (D.subsequence a)).trans (congrArg (lateralSign sign * ·) (exactWidth a)),
    ⟨chain.overOriginal⟩⟩

#print axioms prepared_nested_retest_hits
#print axioms prepared_nested_root_promotion

end Hilbert16.CleanRoom.Route
