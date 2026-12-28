import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.BranchTubes
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCutChildren
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledGapAssembly
import Hilbert16.CleanRoom.Calculus.ScheduledGapDomains
import Hilbert16.CleanRoom.Calculus.ScheduledGapNormalized
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledGapService
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGaps
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedGaps
import Hilbert16.CleanRoom.Calculus.ScheduledSideReserve
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
/-! # Serving the fixed transitions from the measured scalar list

Choose the growth price at the common model. Increase the side
weight for the child estimates after the working backstep is known.
Source: `04-calculus.tex:34–77,223–231,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {U : Set (ComplexSpace n)}
  {V : ServedChart C} {Y : Fin v → FrameAtom C} {g : Fin v → PacketRequest m n k b → ℝ}
  {D : PreparedListAnswerData V Y g} {delay : ℝ}

set_option maxHeartbeats 3200000 in
theorem UniformFloors.gapsOfChildren (full : D.UniformFloors)
    (shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q)
    (e : Fin v) (data : PacketData (Y e).core) (positive : (Y e).core.tree.array.IsPositive)
    (children : GapChildren (Y e).core V) (delay0 : 0 ≤ delay)
    (interior : GapInterior (Y e).core delay) :
    CommonGapSelections (Y e).core V := by
  obtain ⟨U, openU, inU, domains⟩ := gapDomains data positive
  obtain ⟨area, cap, rate, opened, centre, cap0, rate0, child⟩ := children
  let K := (Y e).core
  let upper j := min (cap j) (gapAngle K rate j)
  have upper0 (j) : 0 < upper j := lt_min (cap0 j) (gapAngle_pos rate0 j)
  apply full.commonGaps e (openU.inter opened) ⟨inU, centre⟩ upper0
  intro O inside words
  obtain ⟨needed, lead, floor, lead0, estimates⟩ := child words
  refine ⟨words, le_rfl, needed, fun paid large B r pos => ?_⟩
  let model := (windowWordRequest m k b words paid 0 Finset.univ upper0).withRoom O
  obtain ⟨η, η0, margin⟩ := exists_cut_margin (sourceCleanupCut K model)
  let price := g e (gapInventory K model)
  let reserve := (B : ℝ) + lead
  have posR : 0 ≤ reserve := by unfold reserve; positivity
  let weight (back : ℝ) := max (floor back) (2 * (price + 1) / η)
  refine ⟨lead + delay + reserve, reserve, posR, weight, le_add_of_nonneg_left (add_nonneg lead0 delay0), ?_⟩
  intro x W active _ _ _ credit room short wide back angles low below Z refines fixed
  let T := (Z.withRoom O).raiseSideWeight (weight W.backstep)
  let R := (windowWordRequest m k b words paid back Finset.univ low).withRoom O
  have pay : (gapInventory K R).Refines T :=
    (refines.onOrdinaryRoom O).trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines
  have priceEq : g e (gapInventory K R) = price := shape e (gapInventory K R) (gapInventory K model) ⟨rfl, rfl, rfl, rfl⟩
  have side : 2 * (g e (gapInventory K R) + 1) / η ≤ T.minimumSideWeight := by
    rw [priceEq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have gaps : GapTransitionsAtBands R := fun s j =>
    wordRequest_gaps (m := m) (k := k) (c := b) (N := words) (β := back)
      (held := Finset.univ) low s j (Finset.mem_univ _)
  have small : ∀ j, T.maximumJoinEpsilon j ≤ gapAngle K rate j := fun j =>
    (congrFun fixed j).le.trans ((below j).trans (min_le_right _ _))
  have neg : GapChildrenAt K V R T rate lead reserve posR :=
    estimates large back low (fun j => (below j).trans (min_le_left _ _)) O (inside.trans inter_subset_right)
      T pay rfl fixed short ((le_max_left _ _).trans (le_max_right _ _)) _ _ (le_add_of_nonneg_left (Nat.cast_nonneg B))
  obtain ⟨_, reply⟩ := gapCutoffsWithReserve (D := D) shape e x active O room low (weight W.backstep)
    posR (credit.trans (le_add_of_nonneg_right lead0))
  have empty : [] ∈ R.derivatives := mem_wordsUpTo.mpr (Nat.zero_le _)
  intro ι X A seed hard tests angular held within marks rates
  have service : AngularPreparedWindowReadsLed K V.chart V.power V.mark R T
      reserve posR (lead + delay + reserve) :=
    domains.angular positive (inside.trans inter_subset_left) pay short wide gaps
      (fun _ h => gapTransition_budget h) empty margin η0 side rate0 small lead0 delay0
      le_rfl neg interior reply
  exact AngularPreparedWindowReadsLed.ofWords (R := R)
    (Q := windowWordRequest m k b words paid back Finset.univ low) (fun _ hw => hw) service
    X A seed tests angular held within marks rates

#print axioms UniformFloors.gapsOfChildren

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
