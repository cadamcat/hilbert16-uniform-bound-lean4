import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PreparedWindowHistories
import Hilbert16.CleanRoom.Calculus.PreparedWindowRebase
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedOwnAnswers
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowWorkingFirstLabel
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.WindowWorkingNegativeRate
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.PrefixSupport
/-! # The finite negative-label calculation on its selected word frames

Each exact derivative packet serves the same marked inputs and the
same side power. The first request of the word is chosen in the room
of all its finitely many read labels before its family is supplied.
Source: 03-separation.tex:91–112,1236–1264,1335–1392;
04-calculus.tex:34–77,223–241,356–402,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- The selected scalar answers and window service of one word packet. -/
structure PreciseWindowWorkingWordFrame (core : PacketCore Tag F n b) (growth : PacketRequest m n k b → ℝ) where
  chart : ServedChart core
  near : Set (ComplexSpace n)
  rooms : RoomService chart near
  regime : PacketRegimeWitness core
  answers : OwnAnswers chart growth
  roomFits : answers.FirstRoomsIn rooms
  orderTen : ∀ R, 10 ≤ (answers.plan R).working.taylorOrder
  order : ℕ
  coherence : PacketCoherence core order answers.plan
  window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
    (∀ j, Q.maximumJoinEpsilon j ≤ rooms.ceiling T j) →
    ∃ (depth : RayDepth chart.chart) (jets : ℕ),
      WindowServesRoomsWith chart.chart chart.mark chart.order chart.power near depth jets Q
  backgrounds : WindowBackgroundsIn chart.chart near chart.order
  precise : answers.answers.HasPreciseLater

set_option maxHeartbeats 6500000 in
/-- The selected word frames give the whole below-last estimate. -/
theorem negativeRateBelowLastAfter_of_window_word_frames (hm : 0 < m) (power : ℝ) (power4 : power ≤ 4)
    (powers : ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι},
      D.carrier.Carries A → ∀ i, (A.test i).geometry.sidePower ≤ power)
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    (data : ∀ positive (N : ℕ),
      let Dc := retainedChain hm C D positive
      let Words := {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N}
      ∃ (growth : Words → PacketRequest m n k b → ℝ)
        (frames : ∀ w : Words, PreciseWindowWorkingWordFrame (Dc.packet w.val) (growth w)),
        (∀ w, (frames w).chart.mark = mark) ∧ (∀ w, (frames w).chart.power = power) ∧
        ∀ (w : Words) {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι},
          D.carrier.Carries A → (frames w).chart.carrier.Carries A) : NegativeRateBelowLastAfter D S mark := by
  refine negativeRateBelowLastAfter_of_window_word_labels hm power power4 (fun h => powers h) ?_
  intro positive N
  obtain ⟨growth, frames, marks, samePower, carried⟩ := data positive N
  refine ⟨fun w => (frames w).chart.carrier, fun w {_ _ _} h => carried w h, ?_⟩
  intro w label
  let P := frames w
  let Dc := retainedChain hm C D positive
  let req : PacketRequest m n k b := PacketRequest.empty (concentricRoom b one_pos)
  obtain ⟨ν, L₀, _, joins, labels⟩ := exists_labelExponents_room Dc N w.val req
  have joinless : L₀.retainedJoins = ∅ := by rw [joins]; rfl
  obtain ⟨negative, pre, child, fit⟩ := labels label
  have rootFits := fit (P.answers.answers.working (P.answers.first L₀)) (P.answers.paid L₀).1
  have later := OwnAnswers.windowHistories_later (regime := P.regime) (within := P.roomFits) P.window P.backgrounds
  have bound := OwnAnswers.exists_first_window_working_label_values_from (regime := P.regime) (within := P.roomFits)
    later OwnAnswers.trackedHistories_targets OwnAnswers.windowHistories_probesAndAims P.order P.coherence
    P.precise L₀ joinless (Dc.positive w.val) (ν label) negative label.sign label.band label.nonterminal
    label.coefficients pre child rootFits cap cap0 P.window P.backgrounds P.orderTen
  exact (samePower w ▸ (marks w ▸ bound))

#print axioms negativeRateBelowLastAfter_of_window_word_frames

end Hilbert16.CleanRoom.JointGrowth
