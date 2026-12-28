import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledBandControl
import Hilbert16.CleanRoom.Calculus.ScheduledBandEdges
import Hilbert16.CleanRoom.Calculus.ScheduledBandGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledBandRegion
import Hilbert16.CleanRoom.Calculus.ScheduledFringeEdge
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.RateDefects
/-! # The finite data used in one application of the band comparison

The two edges are read at the same tolerance. Only a safe
column or a sufficiently far column needs a growth bound without
an entering loss. The smoothness and defect estimates always
refer to the actual functions in their own rooms.
Source: `03-separation.tex:115–205,435–499,1199–1209`,
`04-calculus.tex:494–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

structure BandEstimates (O : FlagPacketResponse A seed) (s : Bool) (j : Fin m)
    (f : ι → Fin m → ℂ → ℂ) (H : RateThreshold m) (price K : ℝ) : Prop where
  common : CommonFar A H
  pos : 0 < price
  nonnegative : 0 ≤ K
  smooth : ∀ i z, z ∈ ((O.family.test i).geometry.room s j).belowSide →
    H.Ready (A.test i).path z.re → ContDiffAt ℝ 1 (f i j) z
  defect : ∀ i z, z ∈ ((O.family.test i).geometry.room s j).belowSide →
    H.Ready (A.test i).path z.re →
    Real.exp (((O.family.test i).geometry.determination s j).logarithm j z).re *
      ‖pathDefect (f i j) z‖ ≤ K
  growth : ∀ i z, z ∈ ((O.family.test i).geometry.room s j).belowSide →
    H.Ready (A.test i).path z.re →
    (SafeColumn (O.evaluation i) O.bounds.threshold O.bounds.constant z.re ∨
      (O.family.test i).path.enteringExceptional j ≤ (O.family.test i).path.scale j z.re) →
    ‖f i j z‖ ≤ Real.exp (price * (O.family.test i).path.scale j z.re)

def BandEdge (T : PacketTest F n b R) (s : Bool) (j : Fin m) (z : ℂ) : Prop :=
  z ∈ (T.geometry.room s j).belowSide ∧ z ∉ (T.geometry.room s j).fringe ∧
    0 < signedHeight s z ∧ AtFringeEdge (T.geometry.room s j) z

structure EdgeEstimates (O : FlagPacketResponse A seed) (s : Bool) (p j : Fin m)
    (f : ι → Fin m → ℂ → ℂ) (H : RateThreshold m) (lead η : ℝ) : Prop where
  common : CommonFar A H
  edge : ∀ i z, BandEdge (O.family.test i) s j z → H.Ready (A.test i).path z.re →
    lead ≤ familyLead A i z → ‖f i j z‖ ≤ η
  final : j.val + 1 = m → ∀ i z, z ∈ ((O.family.test i).geometry.room s j).fringe →
    H.Ready (A.test i).path z.re → lead ≤ familyLead A i z → ‖f i j z‖ ≤ η
  lower : ∀ i z, BandEdge (O.family.test i) s p z → H.Ready (A.test i).path z.re →
    lead ≤ familyLead A i z → ContinuousAt (f i p) z ∧ ‖f i p z‖ ≤ η / 3
  gap : ∀ i z, z ∈ ((O.family.test i).geometry.room s p).fringe →
    H.Ready (A.test i).path z.re → lead ≤ familyLead A i z → ‖f i j z - f i p z‖ ≤ η / 3

variable {O : FlagPacketResponse A seed} {s : Bool} {p j : Fin m}
  {f : ι → Fin m → ℂ → ℂ} {H : RateThreshold m} {lead η : ℝ}

theorem EdgeEstimates.slab (est : EdgeEstimates O s p j f H lead η) (next : p.val + 1 = j.val)
    (tol : 0 < η) (i : ι) (a b : ℝ) (start : (O.family.test i).geometry.commonStart < a)
    (past : (A.test i).workingAnchor - R.backstep + lead ≤ a)
    (ready : ∀ u, a ≤ u → H.Ready (A.test i).path u) :
    let B := bandSlab (O.family.test i).geometry s j a b
    B.LowerEstimate (f i j) η ∧
      ∀ z ∈ B.points, signedHeight B.sign z = B.upper z.re → ‖f i j z‖ ≤ η := by
  intro B
  have large (z : ℂ) (h : a ≤ z.re) : lead ≤ familyLead A i z := by
    unfold familyLead
    linarith
  refine ⟨bandSlab_bottom (g := f i p) _ _ start next tol ?_ ?_, bandSlab_top _ _ start ?_ ?_⟩
  · intro w hw below inside pos edge
    exact est.lower i w ⟨below, inside, pos, edge⟩ (ready _ hw.1) (large _ hw.1)
  · intro w hw fringe
    exact est.gap i w fringe (ready _ hw.1.1) (large _ hw.1.1)
  · intro w hw below inside pos edge
    exact est.edge i w ⟨below, inside, pos, edge⟩ (ready _ hw.1) (large _ hw.1)
  · intro last w hw fringe
    exact est.final last i w fringe (ready _ hw.1) (large _ hw.1)

#print axioms EdgeEstimates.slab

end Hilbert16.CleanRoom.Route
