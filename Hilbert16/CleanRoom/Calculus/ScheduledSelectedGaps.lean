import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledGapProfile
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGaps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # Serving the gap readings on a common model

Intersect the ordinary domain of the fixed transitions with the
domain of the estimates. Higher words enter only after this
intersection and the choice of a common ceiling. The numerical
lead uses the order and precision bounds. The side weight can
then depend on the selected backstep.
Source: `03-separation.tex:91–147,191–205`,
`04-calculus.tex:34–77,223–231,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {D : PreparedListAnswerData V Y g}

set_option maxHeartbeats 1300000 in
theorem UniformFloors.commonGaps (full : D.UniformFloors) (e : Fin v)
    {area : Set (ComplexSpace n)} (opened : IsOpen area) (centre : Blueprint.complexify b ∈ area)
    {upper : Fin m → ℝ} (positive : ∀ j, 0 < upper j)
    (read : ∀ O : OrdinaryRoom n b, closure O.larger ⊆ area →
      ∀ words, ∃ N : ℕ, words ≤ N ∧ ∃ needed : ℕ, ∀ paid : ℕ, needed ≤ paid →
        ∀ (B : ℕ) (r : ℝ) (pos : 0 < r), ∃ (lead reserve : ℝ) (positive : 0 ≤ reserve) (side : ℝ → ℝ), reserve ≤ lead ∧
        ∀ x : D.Answer, let W := (D.working x).member e
          D.On x univ → D.FullFloor x univ r pos →
          W.jetOrder ≤ B → W.taylorOrder ≤ B → D.reserve x ≤ B →
          O.larger ⊆ W.ordinary.larger → W.safeIntervalLength ≤ 1 → 4 ≤ W.collarWindowConstant →
          ∀ (back : ℝ) {angles : Fin m → ℝ} (low : ∀ j, 0 < angles j), (∀ j, angles j ≤ upper j) →
            let Z := W.lowerAngles angles low
            (gapInventory (Y e).core (windowWordRequest m k b N paid back Finset.univ low)).Refines Z →
            Z.maximumJoinEpsilon = angles →
            AngularPreparedWindowReadsLed (Y e).core V.chart V.power V.mark
              (windowWordRequest m k b words paid back Finset.univ low) ((Z.withRoom O).raiseSideWeight (side W.backstep))
              reserve positive lead) :
    CommonGapSelections (Y e).core V := by
  obtain ⟨U, cap, openU, inU, pos, orders⟩ := full.gapOrders e ∅
  let limit j := min (upper j) (cap j)
  have low j : 0 < limit j := lt_min (positive j) (pos j)
  let box := (windowWordRequest m k b 0 0 0 Finset.univ low).ordinary
  obtain ⟨d, hd, fits⟩ := Metric.isOpen_iff.mp ((opened.inter openU).inter box.smaller_open)
    (Blueprint.complexify b) ⟨⟨centre, inU⟩, box.contains_germ⟩
  let O := concentricRoom b (ρ := d / 4) (by linarith)
  have sub : closure O.larger ⊆ (area ∩ U) ∩ box.smaller := by
    refine Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball ?_).trans fits)
    linarith
  have large := subset_closure.trans sub
  have small : O.smaller ⊆ O.larger := subset_closure.trans O.closure_inside
  refine ⟨O.larger, limit, O.larger_open, small O.contains_germ, low, fun words => ?_⟩
  obtain ⟨N, _, needed, atOrder⟩ := read O (sub.trans (inter_subset_left.trans inter_subset_left)) words
  refine ⟨needed, fun paid high => ?_⟩
  obtain ⟨B, r, posR, chooseAt⟩ := orders N paid
  obtain ⟨lead, reserve, feasible, side, covers, estimates⟩ := atOrder paid high B r posR
  let model := (windowWordRequest m k b words paid 0 Finset.univ low).withRoom O
  refine ⟨gapProfile model model B, lead, feasible.trans covers, fun back angles₀ low' below => ?_⟩
  obtain ⟨x, on, floor, jet, taylor, credit, _, room, _, safe, wide, _, choice⟩ := chooseAt back 0
  let W := (D.working x).member e
  let Z := W.lowerAngles angles₀ low'
  have inside : O.larger ⊆ W.ordinary.larger :=
    (large.trans (inter_subset_left.trans inter_subset_right)).trans room.ge
  obtain ⟨refines, angles⟩ := choice low' (fun j => (below j).trans (min_le_right _ _))
  let used := (Z.withRoom O).raiseSideWeight (side W.backstep)
  have actual : AngularPreparedWindowReadsLed (Y e).core V.chart V.power V.mark
      (windowWordRequest m k b words paid back Finset.univ low') used
      reserve feasible lead := estimates x on floor jet taylor credit inside safe wide back low'
    (fun j => (below j).trans (min_le_left _ _)) refines angles
  let Q := windowWordRequest m k b words paid back Finset.univ low'
  let working := gapProfile (Q.withRoom O) used B
  have controls := (refines_iff.mp refines).1
  have fit : Q.Refines working :=
    ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, controls.side.trans (le_max_left _ _), controls.angle,
      fun _ h => h, subset_rfl, controls.jet.trans jet, controls.taylor.trans taylor,
      controls.backstep, small.trans (large.trans inter_subset_right),
      (large.trans inter_subset_right).trans (subset_closure.trans box.closure_inside), fun _ h => h⟩
  exact ⟨working, fit, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    congrFun angles, subset_rfl, reserve, feasible, covers,
    actual.atProfile (Z := Q.withRoom O) jet taylor subset_rfl⟩

#print axioms UniformFloors.commonGaps

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
