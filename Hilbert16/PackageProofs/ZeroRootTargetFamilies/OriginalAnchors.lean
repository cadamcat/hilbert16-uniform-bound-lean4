import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.Retarget
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RoomPlan
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.TargetSubsequence
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.UniformData
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootRequest
/-!
# Common controls on the original root anchor family

The empty-join request fixes the backstep before the real targets vary.
The original anchor production chooses its tests, bounds, geometry and
continuing histories together. The first-band controls use the same
threshold on the portion of the family after the common start.

Source: 03-separation.tex:91–112,1211–1287,1335–1407.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.RootTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The original anchor family with common first-band controls and its
own continuing histories. -/
structure OriginalRootAnchors (D : PacketData C)
    (T : PacketTargets C (D.plan (rootRequest D)).working) where
  tests : IndependentAnchorTests T (D.plan (rootRequest D)).comparisons
  geometry : UniformAnchorGeometry tests
  bounds : DifferentiatedPacketBounds tests.family tests.evaluation
  uniform : FirstBandUniformData tests.family tests.evaluation bounds
  forward : tests.family.UniformForwardThresholds
  rate_bound : ∀ q (j : Fin m) u, (tests.family.test q).geometry.commonStart < u →
    (tests.family.test q).path.referenceLog j u ≤
      D.uniform_forward_anchors.rateConstant * (tests.family.test q).path.rate j u
  label_growth : ∀ L : PacketRequest m n k b, L.GrowthExtension (rootRequest D) →
    PacketLabelGrowth tests.family tests.evaluation L
      (D.uniform_forward_anchors.growthBound L)
  history : ℕ → D.pathSupply.History
  history_spec : ∀ q,
    (D.pathSupply.state (history q)).request = (D.plan (rootRequest D)).working ∧
    HEq ((D.pathSupply.state (history q)).family.test ()) (tests.family.test q) ∧
    ((D.pathSupply.state (history q)).evaluation ()).lift = (tests.evaluation q).lift ∧
    ∀ L : PacketRequest m n k b, L.GrowthExtension (rootRequest D) →
      PacketLabelGrowth (D.pathSupply.state (history q)).family
        (D.pathSupply.state (history q)).evaluation L
        (D.uniform_forward_anchors.growthBound L)

/-- Produce common first-band data on the same original tests and evaluations. -/
def originalRootAnchors (D : PacketData C)
    (T : PacketTargets C (D.plan (rootRequest D)).working) : OriginalRootAnchors D T :=
  Classical.choice <| by
    obtain ⟨I, ⟨B⟩, ⟨G⟩, hfwd, hrate, hgrowth, history, hhist⟩ :=
      D.uniform_forward_anchors.produce (rootRequest D) T
    let raised := raiseUniform I.family I.evaluation B
      G.polylogPower G.polylog_bound G.bufferPower G.buffer_bound
      G.sideWeight G.side_weight_bound G.epsilon G.epsilon_positive G.epsilon_fixed
      (emptyJoinRoot_working_label D) (emptyJoinRoot_working_zeroth D)
      (emptyJoinRoot_working_first D) (emptyJoinRoot_working_sideWeight D)
      (emptyJoinRoot_working_jetOrder D)
    exact ⟨{
      tests := I
      geometry := G
      bounds := raised.1
      uniform := raised.2
      forward := hfwd
      rate_bound := hrate
      label_growth := hgrowth
      history := history
      history_spec := hhist }⟩

namespace OriginalRootAnchors

variable {D : PacketData C}
  {T : PacketTargets C (D.plan (rootRequest D)).working}

/-- The actual raw-root coupling of the original anchor tests. -/
def coupled (S : OriginalRootAnchors D T) :
    CoupledFamily S.tests.family S.tests.evaluation C.firstBand 0 :=
  rootCoupledFamily S.tests.family S.tests.evaluation C.firstBand_zero
    (emptyJoinRoot_working_label D) S.bounds

/-- One quantitative control for all original family members. -/
def control (S : OriginalRootAnchors D T) : CoupledQuantitativeControl S.coupled :=
  rootQuantitativeControl S.tests.family S.tests.evaluation C.firstBand_zero S.bounds
    S.uniform

end OriginalRootAnchors

/-- Receding indices retain a common original anchor family after one
subsequence and the finite ordinary-room refinement. -/
theorem receding_original_root_anchors (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working)
    (indices : ℕ → ℕ) (hind : Tendsto indices atTop atTop) :
    ∃ (sub : ℕ → ℕ) (_ : StrictMono sub) (hc : StrictMono (indices ∘ sub)),
      Nonempty (OriginalRootAnchors D
        (rootRetargetedTargets D R (targetsComap T hc))) := by
  obtain ⟨sub, hsub, hc⟩ := strictMono_pair_of_tendsto_atTop hind
  exact ⟨sub, hsub, hc, ⟨originalRootAnchors D
    (rootRetargetedTargets D R (targetsComap T hc))⟩⟩

end Hilbert16.PackageProofs.ZeroRootTargetFamilies
