import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The transverse line at the lower reference records -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)

/-- Move only the retained transverse coordinate. In particular every
inserted record stays at the value supplied by the lower calculation.
Source: `05-elimination.tex:387–400,750–771`. -/
def referenceLine (z : Fin E.n) (x : Space (D.n + D.k)) (h : ℝ) :=
  coordinateLine (p.position (Fin.castAdd E.k z)) x 1 h

theorem project_line (z : Fin E.n) (x : Space (D.n + D.k)) (h : ℝ) :
    p.project (p.referenceLine z x h) = coordinateLine (Fin.castAdd E.k z) (p.project x) 1 h := by
  rw [p.project_eq]
  funext i
  simp only [coordinateSelector_apply, referenceLine, coordinateLine, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, p.position_injective.eq_iff]

theorem line_fixed (z : Fin E.n) (x : Space (D.n + D.k)) (h : ℝ) (i : Fin (D.n + D.k))
    (different : i ≠ p.position (Fin.castAdd E.k z)) : p.referenceLine z x h i = x i := by
  simp only [referenceLine, coordinateLine, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_of_ne different, smul_eq_mul, mul_zero, add_zero]

theorem line_free (z : Fin E.n) (x : Space (D.n + D.k)) (h : ℝ) (i : Fin D.k) :
    p.referenceLine z x h (Fin.natAdd D.n i) = x (Fin.natAdd D.n i) := by
  apply p.line_fixed
  simp only [position, Fin.addCases_left]
  intro eq
  have := congrArg Fin.val eq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem line_dist (z : Fin E.n) (x : Space (D.n + D.k)) (h : ℝ) :
    dist (p.referenceLine z x h) x = |h| := by
  simp only [referenceLine, coordinateLine, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs]

theorem source_readings {s : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (same : p.SameStage s compare) (uncut : E.NoCut) (refined : D.NoCut) :
    ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, p.AtPoint y := by
  obtain ⟨r, hr, room⟩ := p.component_room same uncut refined
  refine D.source_eventually.mpr ⟨r, hr, ?_⟩
  filter_upwards [room, p.component_readings same] with a inside read x hx
  exact read x (inside hx)

#print axioms project_line
#print axioms line_fixed
#print axioms line_free
#print axioms line_dist
#print axioms source_readings

end Hilbert16.CleanRoom.ScheduledPreparedRetention
