import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.CleanRoom.Calculus.SolvedThresholds
import Hilbert16.CleanRoom.Calculus.RoomSolvedJets
/-! # Far targets and gaps of the solved determinations over a sheet room

The far upward band points of a family over a sheet room are far targets over the wide branch, from one column on and
beyond one common threshold; there the gaps of the solved determinations to Taylor determinations of a higher order are
of the size of a power of the height, with one constant, as over the room of the graph.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,675–687,795–869,927–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- Beyond one common threshold, the upward points of the usable bands of a family served by the graph are far
targets over the real branch. Source: `04-calculus.tex:46–77,675–687,795–849`. -/
theorem roomFarUpward_threshold {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {V : Set (Space n)} {σ : G.SheetRoom} (fam : G.RoomFamily σ A) (fit : RoomBox σ Q V) {far : RateThreshold m} (common : CommonFar A far)
    {Φ : ι → Bool → Fin m → ℂ → Prop} {distance : ℝ}
    (solved : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      ChartTarget σ.oldFree A far i z → (A.test i).workingAnchor + distance ≤ z.re →
      BranchColumn W.chart G.room G.wide V (A.test i) z.re →
      packetRealSourcePath (A.test i) z.re ∈ σ.realDomain → Φ i sign j z) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i sign j z, H.Ready (A.test i).path z.re →
      (A.test i).workingAnchor + distance ≤ z.re →
      z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → Φ i sign j z := by
  obtain ⟨farP, commonP, points⟩ := fam.exists_points fit
  refine ⟨⟨far.comparisons ++ (farP.comparisons ++ (rateGapPart A.threshold).comparisons)⟩,
    common.append (commonP.append (commonFar_rateGapPart A A.threshold)),
    fun i sign j z ready farther usable upward => ?_⟩
  obtain ⟨readyFar, ready'⟩ := (RateThreshold.ready_append far
    ⟨farP.comparisons ++ (rateGapPart A.threshold).comparisons⟩).mp ready
  obtain ⟨readyP, readyRG⟩ := (RateThreshold.ready_append farP (rateGapPart A.threshold)).mp ready'
  have cut : (A.test i).workingAnchor - Q.backstep < z.re := (A.test i).cut_lt_re_of_mem_room usable.1
  have range : Blueprint.complexify ((A.test i).ordinary.real_reference z.re) ∈ Q.ordinary.larger := by
    have h := (A.test i).room_ordinary_range
      ((A.test i).root_ray_of_cut_lt S.context.firstBand S.context.firstBand_zero sign cut)
    rw [(A.test i).ordinary.real_agreement z.re h.1] at h
    exact h.2
  have point := points far (distance + Q.backstep) i sign j z usable upward readyP readyFar (by linarith) range
  exact solved i sign j z usable upward ⟨⟨cut.le, rateGapPart_ready readyRG, readyFar⟩, range, fam.free i z.re cut.le⟩
    farther point.column point.inside

end SheetGraph

end Hilbert16.CleanRoom
