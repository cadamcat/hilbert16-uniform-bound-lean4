import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.CutColumns
import Hilbert16.CleanRoom.Calculus.EntireFreePath
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TubeRootWith
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.RequestRooms.AngularRooms
/-! # The graph of the recorded sheets on one family over a sheet room

The recorded sheets of the graph read the wide real branch at the tag of the graph over the whole wide room. So the
families of the graph can be taken over any sheet room: an ordinary room in the box of the graph with an old free
room, cut to the far region of the graph. Its far targets lie on the wide branch, and the first-band mark of a member
is the tag of the graph. The room of the graph and the whole wide room are sheet rooms.
Source: `04-calculus.tex:46–77,663–709,795–925`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- A sheet room of the graph: an open ordinary room in the box of the graph and an open old free room. Its real points
are those whose free part also lies in the far region of the graph. Source: `04-calculus.tex:46–77,675–687`. -/
structure SheetRoom where
  ordinary : Set (Space n)
  oldFree : Set (Space k)
  ordinary_open : IsOpen ordinary
  oldFree_open : IsOpen oldFree
  ordinary_box : ordinary ⊆ G.box
  ordinary_contains : b ∈ ordinary

/-- The whole wide room as a sheet room. -/
def wideSheetRoom : G.SheetRoom := ⟨G.box, univ, G.box_open, isOpen_univ, subset_rfl, G.box_contains⟩

namespace SheetRoom

variable {G} (σ : G.SheetRoom)

/-- The real points of a sheet room. -/
def realDomain : Set (Space (n + k)) := productSet σ.ordinary (σ.oldFree ∩ farFree F G.level)

theorem realDomain_open : IsOpen σ.realDomain :=
  productSet_open _ _ σ.ordinary_open (σ.oldFree_open.inter (isOpen_farFree F G.level))

theorem wide {y : Space (n + k)} (hy : y ∈ σ.realDomain) : y ∈ productSet G.box (farFree F G.level) :=
  ⟨σ.ordinary_box hy.1, hy.2.2⟩

theorem source {y : Space (n + k)} (hy : y ∈ σ.realDomain) : y ∈ G.room.problem.sourceDomain :=
  G.wide_source (σ.wide hy)

theorem tagged : ∀ y ∈ σ.realDomain, W.chart.realLift (realOrdinaryGraphInput y (G.wide.value y)) = G.tag :=
  fun y hy => G.wideTagged y (σ.wide hy)

end SheetRoom

variable {G} {Q : PacketRequest m n k b} {ι : Type}

/-- The conditions on a family served over a sheet room: tuned free paths in the old free room, the real backgrounds
of the wide frame at the wide branch, rooms at the join angles of the request and side powers below that of the graph.
Source: `04-calculus.tex:36–57,795–811`. -/
structure RoomFamily (σ : G.SheetRoom) (A : ControlledPacketTests F b Q ι) : Prop where
  tuned : ∀ i, TunedFreeRules (A.test i).path
  references : ∀ i (t : ℝ), (A.test i).workingAnchor - Q.backstep < t →
    packetRealSourcePath (A.test i) t ∈ σ.realDomain →
    (A.test i).path.referenceBackground t = W.chart.realBackgroundFunction
      (realOrdinaryGraphInput (packetRealSourcePath (A.test i) t) (G.wide.value (packetRealSourcePath (A.test i) t)))
  free : ∀ i (t : ℝ), (A.test i).workingAnchor - Q.backstep ≤ t →
    packetFreeInput (packetRealSourcePath (A.test i) t) ∈ σ.oldFree
  angular : A.InAngularRooms
  taylor : Nonempty (OrdinaryTaylorControl A Q.taylorOrder)
  powers : ∀ i, (A.test i).geometry.sidePower ≤ G.outer

/-- The real points of the box of a request lie in a given neighbourhood and in the ordinary room of a sheet room. -/
def RoomBox (σ : G.SheetRoom) (Q : PacketRequest m n k b) (V : Set (Space n)) : Prop :=
  ∀ x : Space n, Blueprint.complexify x ∈ Q.ordinary.larger → x ∈ V ∩ σ.ordinary

variable {σ : G.SheetRoom} {A : ControlledPacketTests F b Q ι} {V : Set (Space n)}

/-- The far real inputs of a family in the box lie in the sheet room. Source: `04-calculus.tex:46–77,675–687`. -/
theorem RoomFamily.exists_inside (fam : G.RoomFamily σ A) (fit : RoomBox σ Q V) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i (t : ℝ), (A.test i).workingAnchor - Q.backstep ≤ t →
      far.Ready (A.test i).path t → Blueprint.complexify ((A.test i).ordinary.real_reference t) ∈ Q.ordinary.larger →
      packetRealSourcePath (A.test i) t ∈ σ.realDomain := by
  obtain ⟨far, common, inside⟩ := controlledFamily_farFree_closed S.contextData.regime.flag_saturated A fam.tuned
    G.level_nonneg
  refine ⟨far, common, fun i t cut ready range => ⟨?_, fam.free i t cut, ?_⟩⟩
  · have ordinary : packetOrdinaryInput (packetRealSourcePath (A.test i) t) = (A.test i).ordinary.real_reference t := by
      funext l
      simp only [packetOrdinaryInput, packetRealSourcePath, Fin.append_left]
    show packetOrdinaryInput (packetRealSourcePath (A.test i) t) ∈ σ.ordinary
    rw [ordinary]
    exact (fit _ range).2
  · have free : packetFreeInput (packetRealSourcePath (A.test i) t) = pathFreePoint (A.test i).path t := by
      funext l
      simp only [packetFreeInput, packetRealSourcePath, Fin.append_right, pathFreePoint]
    show packetFreeInput (packetRealSourcePath (A.test i) t) ∈ farFree F G.level
    rw [free]
    exact inside i t cut ready

/-- The far targets of a family above the real ray lie over the wide branch. Source: `04-calculus.tex:46–77,795–849`. -/
theorem RoomFamily.exists_points (fam : G.RoomFamily σ A) (fit : RoomBox σ Q V) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ (far' : RateThreshold m) (distance : ℝ) i sign (j : Fin m) z,
      z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → far.Ready (A.test i).path z.re →
      far'.Ready (A.test i).path z.re → (A.test i).workingAnchor - Q.backstep + distance ≤ z.re →
      Blueprint.complexify ((A.test i).ordinary.real_reference z.re) ∈ Q.ordinary.larger →
      RoomSheetPoint σ.realDomain W.chart G.room G.wide V A far' distance i sign j z := by
  obtain ⟨far, common, inside⟩ := fam.exists_inside fit
  refine ⟨far, common, fun far' distance i sign j z usable upward ready ready' farther range => ?_⟩
  let T := A.test i
  have cut : T.workingAnchor - Q.backstep < z.re := T.cut_lt_re_of_mem_room usable.1
  have source := inside i z.re cut.le ready range
  refine ⟨usable, upward, ready', farther, ⟨(fit _ range).1, σ.source source, ?_⟩, source⟩
  have continuous := (realTestPath_analyticAt_backstep T ⟨0, T.path.smallestNode.pos⟩ rfl cut).continuousAt
  filter_upwards [continuous.eventually (σ.realDomain_open.mem_nhds source), Ioi_mem_nhds cut] with s hs late
  exact fam.references i s late hs

/-- The first-band mark of a member is the tag of the graph, from the prescribed start on.
Source: `04-calculus.tex:95–109,675–687,905–922`. -/
theorem RoomFamily.exists_firstMark (fam : G.RoomFamily σ A) (fit : RoomBox σ Q V) {N broad M : ℕ}
    {ρ broadRadius C p lead : ℝ}
    (sheets : RoomFamilySheets S σ.realDomain W.chart G.room G.wide G.centre G.old G.tag V A weight G.sidePower N broad
      M ρ broadRadius C p lead) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i sign (t : ℝ), (A.test i).workingAnchor - Q.backstep ≤ t →
      far.Ready (A.test i).path t → Blueprint.complexify ((A.test i).ordinary.real_reference t) ∈ Q.ordinary.larger →
      pathMark G.old S.context.firstBand (A.test i).path.freeLog sign S.context.firstBand =
        ((G.tag, none) : PathLift Tag k) := by
  obtain ⟨far₂, common₂, points⟩ := fam.exists_points fit
  obtain ⟨far₃, common₃, root⟩ := sheets.root
  let far : RateThreshold m := ⟨far₂.comparisons ++ far₃.comparisons⟩
  have common : CommonFar A far := common₂.append common₃
  -- the mark does not depend on the point, so the point is taken far out on a ray where the threshold stays ready
  obtain ⟨H, commonH, ray⟩ := CommonFar.exists_readyRay A common
  refine ⟨H.raise, commonH.raise, fun i sign t cut ready range => ?_⟩
  let T := A.test i
  obtain ⟨own, near⟩ := RateThreshold.raise_near (H := H) commonH T.path ready
  obtain ⟨lo, hi, hit, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  let s₀ := (t + hi) / 2
  have after : t < s₀ := by dsimp only [s₀]; linarith [hit.2]
  have readyH : H.Ready T.path s₀ := sub ⟨hit.1.trans after, by dsimp only [s₀]; linarith [hit.2]⟩
  have cut₀ : T.workingAnchor - Q.backstep < s₀ := cut.trans_lt after
  let s := max s₀ (T.workingAnchor - Q.backstep + lead)
  have ready' : far.Ready T.path s := ray i s₀ cut₀ readyH s (le_max_left _ _)
  have cut' : T.workingAnchor - Q.backstep < s := cut₀.trans_le (le_max_left _ _)
  obtain ⟨z, re, usable, upward⟩ := exists_usable_above T sign S.context.firstBand_zero cut'
  have range' : Blueprint.complexify (T.ordinary.real_reference z.re) ∈ Q.ordinary.larger := by
    have h := T.room_ordinary_range (T.root_ray_of_cut_lt S.context.firstBand S.context.firstBand_zero sign cut')
    rw [T.ordinary.real_agreement s h.1] at h
    rw [re]
    exact h.2
  have readyZ : far.Ready T.path z.re := by rw [re]; exact ready'
  have point := points far₃ lead i sign S.context.firstBand z usable upward
    (fun e he => readyZ e (List.mem_append_left _ he))
    (fun e he => readyZ e (List.mem_append_right _ he)) (by rw [re]; exact le_max_right _ _) range'
  have marks := (root i sign S.context.firstBand z point).1 sign
  change (G.old T.path.freeLog sign S.context.firstBand, _) = (_, none)
  exact Prod.ext marks (if_pos rfl)

end SheetGraph

#print axioms SheetGraph.RoomFamily.exists_points
#print axioms SheetGraph.RoomFamily.exists_firstMark

end Hilbert16.CleanRoom
