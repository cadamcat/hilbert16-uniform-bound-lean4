import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInverseBoxes
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixForward
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledProductInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayImage
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Image domains at the original trial centers -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

variable {q d : ℕ}

namespace Coordinates

open ScheduledPreparedEndpoint

variable {R} (C : R.Coordinates q d) (Z : R.result.Correction)

private theorem correction_near {D : ScheduledPreparedEndpoint source} (Z : D.Correction) :
    D.NearSamples Z.index Z.result.anchors.point := by
  intro r hr
  filter_upwards [Z.small.eventually (ball_mem_nhds _ hr)] with a ha
  rw [Z.point]
  exact ⟨mem_ball.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp ha),
    fun i => add_eq_left.mpr (Z.fixed a i)⟩

/-- The inverse on the corrected chart has preimages in all
the required boxes centered at the actual inputs of the uncorrected
trial. Choosing the record accuracy at least as large as the
previous exponent cap leaves room for the shift of each center.
Source: `05-elimination.tex:383–426,486–506,566–590,649–673`. -/
theorem trial_boxes (fixed : C.Frozen) {N t : ℕ} {M : ℝ}
    (points : ∀ a, C.Corrected N t M (Z.index a) (Z.result.anchors.point a))
    (k cap : ℕ) (request : 2 ≤ k) (enough : cap ≤ t)
    (power : ScheduledPreparedPosition source (R.result.n+R.result.k) → ℕ)
    (width : ScheduledPreparedPosition source (R.result.n+R.result.k) → ℝ)
    (sizes : ∀ p ∈ R.result.path, power p ≤ cap ∧ 0 < width p) :
    let w := R.trialWidth ∘ Z.index
    let x := Z.result.anchors.point
    let z := R.pair.comparisonPoint ∘ Z.index
    let f := C.physicalSquare ∘ x
    ∃ (K : ℝ) (B : ℕ → ℝ), 0 < K ∧ (∀ j, 0 < B j) ∧
      ∀ᶠ a in atTop, ∃ G : ScheduledLocalInverse (f a) (w a) N k cap (max 1 M) B,
        ∀ v ∈ ball (f a 0) (w a ^ ((N+1+cap)+N+1)),
          let y := C.inputAt (x a) (G.back v)
          ∀ p ∈ R.result.path, ControlledAt (E := R.result) p (k+1) K y ∧
            p.input y ∈ ball (p.input (z a)) (width p * w a ^ power p) ∩
              frozenSlice p.before.oldFree (p.input ∘ z) a := by
  intro w x z f
  have pos : ∀ᶠ a in atTop, 0 < w a := Eventually.of_forall fun _ => Real.exp_pos _
  have small : Tendsto w atTop (𝓝 0) := R.trial_small.comp Z.strict.tendsto_atTop
  have trial : R.result.NearSamples Z.index z :=
    fun r hr => Z.strict.tendsto_atTop.eventually (R.pair.comparison_near r hr)
  have near : R.result.NearSamples Z.index x := correction_near Z
  have fit := trial.prefix_fit Z.strict R.pair.uncut near pos small
    (by omega : cap+1 < (N+1)+(t+1)) (K := M)
    (Eventually.of_forall fun a => (points a).displacement) power width sizes
  obtain ⟨B, positive, images⟩ := C.image fixed Z.strict near pos small (N := N) (L := M)
    (Eventually.of_forall fun a => ⟨(points a).regular, (points a).inverse⟩) k cap request
  obtain ⟨K, hK, all⟩ := near.image_boxes Z.strict R.pair.uncut k cap N pos small
    (fun p => p.input ∘ z) power width sizes fit C.includeInputs C.unit fixed f images
  exact ⟨K, B, hK, positive, all⟩

end Coordinates

#print axioms Coordinates.trial_boxes

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
