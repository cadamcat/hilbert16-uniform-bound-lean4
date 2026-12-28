import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRetainedSourceFloor
import Hilbert16.CleanRoom.Calculus.AngularSourceReserve
import Hilbert16.IndependentDerivatives.DerivFixedSourceData
/-! # The common supported rate of derivative seams

The selected derivative retains the original join sources with the same
reserve comparison. On a packet without cutoffs this compares all of the
supported sources. Source: 03-separation.tex:174–205; 04-calculus.tex:407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R O : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b O ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The measured source rate, with the original reserve applied. -/
def HasReservedSourceFloor (B : SourceControlledPacketBounds A E) (rate : ℝ) : Prop :=
  ∀ s : PacketSourceIndex B.toUniformPacketBounds,
    rate ≤ B.joinReserve * (s.term.precision * s.term.costLower)

/-- A positive product floor on a reply gives a fixed reserved floor after
raising its reserve. Both use the same source terms. -/
theorem HasMeasuredSourceFloor.raiseReserve {B : SourceControlledPacketBounds A E} {rate r : ℝ}
    (paid : HasMeasuredSourceFloor B.toUniformPacketBounds rate)
    (r0 : 0 ≤ r) (r1 : r < 1) :
    HasReservedSourceFloor (B.raiseReserve r r1) (r * rate) := by
  intro s
  exact (mul_le_mul_of_nonneg_left (paid s) r0).trans
    (mul_le_mul_of_nonneg_right (B.le_raiseReserve r r1)
      (mul_pos s.term.precision_positive s.term.costLower_positive).le)

/-- The reserved floor is also a floor in the original cost units. -/
theorem HasReservedSourceFloor.measured {B : SourceControlledPacketBounds A E} {rate : ℝ}
    (paid : HasReservedSourceFloor B rate) : HasMeasuredSourceFloor B.toUniformPacketBounds rate := by
  intro s
  exact (paid s).trans (mul_le_of_le_one_left
    (mul_pos s.term.precision_positive s.term.costLower_positive).le B.joinReserve_lt_one.le)

/-- A join term on the actual derivative output pays the original
reserved floor. The floor is independent of the order of the source jet. -/
theorem derivative_join_reservedFloor {hRO : R.Refines O} {B : DifferentiatedPacketBounds A E}
    {core : PacketCore Tag F n b} {hcut : core.Cutoff = C.Cutoff}
    {Eout : ∀ i, PacketEvaluation core ((A.weaken (PacketRequest.overlay_refines_right hRO) rfl).test i)}
    (out : DerivFixedSourceOutput hRO A E B core hcut Eout)
    {rate : ℝ} (paid : HasReservedSourceFloor B rate)
    (s : PacketSourceIndex out.uniform) {band : Fin m}
    (join : s.term.mechanism.joinIndex = some band) :
    rate ≤ out.fixed.joinReserve * (s.term.precision * s.term.costLower) := by
  obtain ⟨parent, _, _, _, _, _, dominates⟩ := out.joins s band join
  exact (paid parent).trans dominates

/-- All source terms of a derivative without cutoffs are join terms, and
therefore keep the original reserved floor. -/
theorem derivative_sourceFloor_of_noCutoffs {hRO : R.Refines O} {B : DifferentiatedPacketBounds A E}
    {core : PacketCore Tag F n b} {hcut : core.Cutoff = C.Cutoff}
    {Eout : ∀ i, PacketEvaluation core ((A.weaken (PacketRequest.overlay_refines_right hRO) rfl).test i)}
    (out : DerivFixedSourceOutput hRO A E B core hcut Eout) (empty : IsEmpty C.Cutoff)
    {rate : ℝ} (paid : HasReservedSourceFloor B rate) :
    ∀ s : PacketSourceIndex out.uniform,
      rate ≤ out.fixed.joinReserve * (s.term.precision * s.term.costLower) := by
  intro s
  cases named : s.term.mechanism with
  | cutoff cutoff _ _ _ _ _ _ => exact (empty.false (cast hcut cutoff)).elim
  | join band earlier =>
    apply derivative_join_reservedFloor out paid s (band := band)
    rw [named]
    rfl

#print axioms HasMeasuredSourceFloor.raiseReserve
#print axioms HasReservedSourceFloor.measured
#print axioms derivative_join_reservedFloor
#print axioms derivative_sourceFloor_of_noCutoffs

end Hilbert16.CleanRoom
