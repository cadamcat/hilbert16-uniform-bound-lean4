import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveInputs
/-! # Calibration of a promoted coordinate on a scheduled graph -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m n k l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace ScheduledPromotionReplay

variable {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  (R : ScheduledPromotionReplay E O w)

/-- The strict width at actual samples with no coefficient in
the retained ordinary variables. The single bounded degree is
kept even when the sampled logarithmic remainder vanishes.
Source: `05-elimination.tex:103–118,138–155`. -/
structure Calibrated where
  weights : Space R.result.n
  zero : ∀ i, weights (R.paired.ordinary i) = 0
  form : (Function.Surjective R.extension.oldNode ∧
        ∃ j, j ∉ range R.paired.ordinary ∧ weights = Pi.single j 1) ∨
        (¬ Function.Surjective R.extension.oldNode ∧ weights = 0)
  exact : ∀ a, w (R.clock (R.selected a)) = lateralSign R.sign *
    (R.result.field.monomial R.actualExponent (R.result.anchors.point a) *
      Real.exp (-(R.constant + ∑ j, weights j * packetOrdinaryInput (R.result.anchors.point a) j)))

variable {R} in
theorem Calibrated.slot (U : R.Calibrated) (i : Fin (E.d + 1))
    (old : ∀ a, (E.slots i).value (E.anchors.point a) = w a) (a : ℕ) :
    (R.result.slots (R.paired.slot i)).value (R.result.anchors.point a) = lateralSign R.sign *
      (R.result.field.monomial R.actualExponent (R.result.anchors.point a) *
        Real.exp (-(R.constant + ∑ j, U.weights j * packetOrdinaryInput (R.result.anchors.point a) j))) :=
  (R.samples.scalar a i).trans ((old _).trans (U.exact a))

theorem calibrated (old : R.RetainedScales) (dep : R.FirstDependent) :
    Nonempty R.Calibrated := by
  obtain ⟨weights, zero, eq, form⟩ := R.signed_monomial old dep
  exact ⟨⟨weights, zero, form, eq⟩⟩

end ScheduledPromotionReplay

variable {recipe : RootCertificate.Recipe P A} (records : ScheduledRootRecords recipe)
  (uniform : UniformRootLaws P.core) (positive : P.Positive)
  {c : Space l} {Y : Fin (d + 1) → RealPacketField Tag F l c}
  {B : PacketRegimeWitness (Y 0).core}

end Hilbert16.CleanRoom.Route
