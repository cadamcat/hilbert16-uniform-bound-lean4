import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.AbsentGrowth
import Hilbert16.MixedLayers.Charge.Pending.CentralGrowth
import Hilbert16.MixedLayers.Charge.Pending.PrefixGrowth
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.EventualGrowthOfRoom
import Hilbert16.OneRateLayers.Pending.RoomGrowthCover
/-!
# Raw growth of a charge chart

Source: `08-mixed.tex:209–517,1138–1225`; `07-regular.tex:528–557`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

/-- Raw growth of the jet of a charge chart on whole bands below their sides. -/
theorem roomGrowth (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i)) : RawRoomGrowth T E' :=
  rawRoomGrowth_of_cover T E' (X.centralRoomGrowth array R' T seed E' hE)
    (X.prefixRoomGrowth array R' T seed E' hE)
    (X.absentRoomGrowth array R' T seed E' hE) (X.label_cover array)

/-- Raw growth, its improvement on the band's own fringe, and safety of every column. -/
theorem eventualGrowth (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i)) :
    EventuallyInThreshold T fun K H =>
      (∀ i sign (j : Fin m) (α : Space j.val),
        (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ word' ∈ (X.plan array R').working.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).belowSide →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re +
              K * (T.test i).path.enteringExceptional j) ∧
      (∀ i sign (j : Fin m) (α : Space j.val),
        (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ word' ∈ (X.plan array R').working.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).fringe →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
        RawSafeColumn (E' i) H K u :=
  eventualGrowth_of_roomGrowth T E' (X.roomGrowth array R' T seed E' hE)

end MixedChargeChart

end Hilbert16.MixedLayers
