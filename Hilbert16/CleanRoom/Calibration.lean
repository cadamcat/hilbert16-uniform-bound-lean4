import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorPowers
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Calibrating a thickness at the actual reference records -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V Y J D : Endpoint source}

/-- A single extra power of the current width suffices to send
the new ordinary parameter to zero. -/
theorem tendsto_thickness {w ρ : ℕ → ℝ} (p : ℕ)
    (pos : ∀ᶠ i in atTop, 0 < ρ i)
    (lim : Tendsto ρ atTop (𝓝 0)) (small : ∀ᶠ i in atTop, |w i| ≤ ρ i ^ (p + 1)) :
    Tendsto (fun i => w i / ρ i ^ p) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [pos,small] with i hi h
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hi p),
    div_le_iff₀ (pow_pos hi p), mul_comm, ← pow_succ]
  exact h

/-- At the reference points the realized floor is evaluated on
the same old clock as the negligible transverse coordinate.
Source: `05-elimination.tex:593–605,870–898,943–950`. -/
theorem FloorPlan.Realizes.thickness {R : FloorPlan I} {B : Segment X I V}
    {δ : NumericalWidth} (h : R.Realizes B δ) {w : ℕ → ℝ}
    (small : FloorNegligible δ w) (p : ℕ) :
    Tendsto (fun a => w (B.clock (R.extension.subsequence a)) / R.value a ^ p)
      atTop (𝓝 0) :=
  tendsto_thickness p (Eventually.of_forall R.positive) h.1 (h.negligible small (p + 1))

/-- Calibrate with the actual physical coordinate of the augmented
chart, before any inverse displacement, at the corrected hit: one extra
power of the width there sends the ratio to zero.
Source: `05-elimination.tex:389–400,943–950,1009–1010`. -/
theorem LiftRequest.calibrated_of_negligible
    {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
    {d l : ℕ} {b : Space l} (t : ThicknessFloor d l I.m I.k)
    (mode : R.mode = .thickness b 0 t)
    (pos : ∀ᶠ a in atTop, 0 < R.width.current I (R.ambientHit a))
    (lim : Tendsto (fun a => R.width.current I (R.ambientHit a)) atTop (𝓝 0))
    (small : ∀ᶠ a in atTop, |R.physicalWidth (R.referenceIndex a)| ≤
      R.width.current I (R.ambientHit a) ^ (R.mode.power + 1)) :
    R.Calibrated := by
  have hit := tendsto_thickness (w := fun a => R.physicalWidth (R.referenceIndex a))
    (ρ := fun a => R.width.current I (R.ambientHit a)) R.mode.power pos lim small
  unfold Calibrated
  rw [mode]
  exact hit

#print axioms FloorPlan.Realizes.thickness
#print axioms LiftRequest.calibrated_of_negligible

end Hilbert16.CleanRoom
