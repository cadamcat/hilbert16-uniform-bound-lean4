import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
import Hilbert16.CleanRoom.Calculus.PreparedAtlasFromSelectedReplies
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SelectedWindowNativeReply
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowComparisonNativeGraph
import Hilbert16.CleanRoom.Calculus.WindowServiceTrialOrder
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The marked graph of a square from its selected equation replies -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates
open JointGrowth JointGrowth.ReserveDraft

section Reads

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

/-- For a fixed finite ceiling on the orders, intersect the ordinary
neighbourhoods of the reads through that ceiling.
Source: `04-calculus.tex:34–77,197–241,540–605,675–687`. -/
theorem CoreSquare.RegionReads.oneRoomReads {S : CoreSquare P} (read : S.RegionReads) : S.OneRoomReads := by
  classical
  intro top
  choose N M opened centre positive bounds using read
  let room := ⋂ j : Fin (top + 1), N j.val
  refine ⟨room, isOpen_iInter_of_finite (fun j => opened j.val), mem_iInter.mpr (fun j => centre j.val), ?_⟩
  intro d hd
  refine ⟨M d, positive d, fun weight ε hε => ?_⟩
  obtain ⟨T, T0, reads⟩ := bounds d weight ε hε
  refine ⟨T, T0, fun v hv => reads v ?_⟩
  exact mem_iInter.mp hv ⟨d, Nat.lt_succ_of_le hd⟩

#print axioms CoreSquare.RegionReads.oneRoomReads

end Reads

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {near : ℕ → Set (ComplexSpace (n + q))}

/-- Choose the wide branch and its recorded sheets on the stored chart
from the actual equation atlases and their reserved replies.
Source: `04-calculus.tex:42–77,199–241,540–605,663–694,795–939`. -/
theorem exists_sheetGraph_marked_of_selectedBoundedReplies
    (services : PreparedRoomServices V near) {weight : ℝ} (weight0 : 0 ≤ weight)
    (datum : ∀ c, PacketData (S.tuple.core c))
    (supply : ∀ c, RoomComplexPathSupply (S.tuple.core c) (datum c))
    (full : ∀ c, FullForwardData (datum c))
    (carrier : ∀ c (Q : PacketRequest m (n + q) k (Fin.append b u)) {ι : Type}
      (B : ControlledPacketTests F (Fin.append b u)
        (((datum c).plan Q).working.familyAdmission ((datum c).familyReserve Q)
          ((datum c).familyReserve_nonnegative Q)) ι),
      ChartCarries V.chart V.power B → (datum c).carrier.Carries B)
    (native : ∀ c, SelectedBoundedPreparedRepliesInReservedClasses (datum c) (supply c) V.mark)
    (floor : ℝ) :
    ∃ (X : WideSquare S V.toWideChart) (L : OrdinaryImplicitLimit P) (G : SheetGraph X L weight),
      floor ≤ X.level ∧ X.square.OneRoomReads ∧ G.power = V.power ∧ G.old = V.mark ∧ V.order ≤ G.order := by
  let W := V.toWideChart
  have far (c : Fin q) : AtlasFarReads V.chart (S.tuple.core c).toPacketAtlas :=
    atlasFarReads_of_selectedBoundedReply S.contextData.regime W.level_nonneg W.region
      ((S.tuple.background c).trans W.background.symm)
      ((S.tuple.logarithm c).trans W.logarithm.symm) services (full c) (carrier c) (native c)
  obtain ⟨X, hfloor⟩ := exists_wideSquare_of_farReads S W far floor
  obtain ⟨L⟩ := exists_ordinary_terminal_limit P
  obtain ⟨G, power, marks, order⟩ := exists_sheetGraph_marked X L weight0
  exact ⟨X, L, G, hfloor, X.reads.oneRoomReads, power, marks, order⟩

#print axioms exists_sheetGraph_marked_of_selectedBoundedReplies

/-- The selected regular equations serve the comparison on the same
marked graph that their real first-band reads construct.
Source: `04-calculus.tex:42–77,199–241,663–694,795–1004`. -/
theorem exists_sheetGraph_comparison_of_selectedBoundedReplies
    (services : PreparedRoomServices V near) {weight : ℝ} (weight0 : 0 ≤ weight)
    {depth : RayDepth V.chart}
    (frames : NativeWindowFrameClasses V.toWideChart V.mark V.order V.power depth)
    (datum : ∀ c, PacketData (S.tuple.core c))
    (supply : ∀ c, RoomComplexPathSupply (S.tuple.core c) (datum c))
    (full : ∀ c, FullForwardData (datum c))
    (carrier : ∀ c (Q : PacketRequest m (n + q) k (Fin.append b u)) {ι : Type}
      (B : ControlledPacketTests F (Fin.append b u)
        (((datum c).plan Q).working.familyAdmission ((datum c).familyReserve Q)
          ((datum c).familyReserve_nonnegative Q)) ι),
      ChartCarries V.chart V.power B → (datum c).carrier.Carries B)
    (native : ∀ c, SelectedBoundedPreparedRepliesInReservedClasses (datum c) (supply c) V.mark)
    (floor : ℝ) :
    ∃ (X : WideSquare S V.toWideChart) (L : OrdinaryImplicitLimit P) (G : SheetGraph X L weight),
      floor ≤ X.level ∧ X.square.OneRoomReads ∧ G.power = V.power ∧ G.old = V.mark ∧ V.order ≤ G.order ∧
        WindowComparisonGraph G.graph := by
  obtain ⟨X, L, G, hfloor, reads, power, marks, order⟩ :=
    exists_sheetGraph_marked_of_selectedBoundedReplies services weight0 datum supply full carrier native floor
  have frame : NativeWindowFrameClasses V.toWideChart G.old G.order G.power depth := by
    rw [marks, power]
    exact frames.raiseTrialOrder order
  have equation (words : ℕ) : NativeWindowEquationSelections S V.toWideChart G.old G.power words := by
    rw [marks, power]
    exact nativeWindowEquationSelections_of_admittedPreparedReplies words (fun _ => 1) (fun _ => one_pos)
      datum supply full carrier native
  exact ⟨X, L, G, hfloor, reads, power, marks, order, G.windowComparisonGraph_of_nativeFrameClasses weight0 frame equation⟩

#print axioms exists_sheetGraph_comparison_of_selectedBoundedReplies

end Hilbert16.CleanRoom
