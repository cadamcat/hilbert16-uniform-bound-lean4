import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDisplacedRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPairedCorrections
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Correction of the single added coordinate -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.CleanRoom.ScheduledPreparedRetention

variable {p : ScheduledPreparedRetention D E} {s : ℕ → ℕ}
    {compare : SlotComparison source} {ξ : Fin (E.n+E.k)}

/-- Put a single additional input at its reference, retaining
all the old independent coordinates. The new input may be free.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–155,836–849`. -/
theorem scheduled_added_correction (whole : p.Chronological s compare) (old : D.NoCut)
    (fresh : ξ ∉ range p.position) {value : ℕ → ℝ}
    (small : Tendsto (fun a => value a - E.anchors.point a ξ) atTop (𝓝 0)) :
    ∃ (C : D.Correction) (Z : E.Correction), C.index = s ∘ Z.index ∧
      (∀ a, C.result.anchors.point a = D.anchors.point (C.index a)) ∧
      (∀ a, Z.result.anchors.point a ξ = value (Z.index a)) ∧
      (p.corrected C Z).ExactSamples id ∧
      (p.corrected C Z).Chronological id (fun _ _ g => g.zeroCoefficients) := by
  let v (a : ℕ) : Space (E.n+E.k) := Pi.single ξ (value a - E.anchors.point a ξ)
  have limit : Tendsto v atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa only [v, Pi.norm_single, norm_zero] using small.norm
  have off (a i) : v a (p.position i) = 0 :=
    Pi.single_eq_of_ne (show p.position i ≠ ξ from fun eq => fresh ⟨i, eq⟩) _
  have fixed (a i) : v a (Fin.natAdd E.n (E.oldFree i)) = 0 := by
    have h := off a (Fin.natAdd D.n (D.oldFree i))
    rwa [position, Fin.addCases_right, p.originalFree] at h
  obtain ⟨C, Z, clock, move, back, _, exactSamples, retest⟩ :=
    p.paired_corrections whole old v limit fixed (Eventually.of_forall fun _ => True.intro)
  refine ⟨C, Z, clock, ?_, ?_, exactSamples, retest⟩
  · intro a
    have zero : C.offset a = 0 := by
      rw [back, move, Function.comp_apply, p.project_eq]
      exact funext (off _)
    rw [C.point, zero, add_zero]
  · intro a
    simp only [Z.point, move, Pi.add_apply, Function.comp_apply, v, Pi.single_eq_same]
    ring


#print axioms scheduled_added_correction

end Hilbert16.CleanRoom.Route
