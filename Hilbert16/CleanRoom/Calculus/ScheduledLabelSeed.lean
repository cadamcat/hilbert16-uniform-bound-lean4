import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFiniteLabelChoices
import Hilbert16.CleanRoom.Calculus.ScheduledFiniteLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledFinitePhase
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedNativeHistories
import Hilbert16.CleanRoom.Calculus.ScheduledNegativeLabelSelection
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarLater
import Hilbert16.CleanRoom.Calculus.ScheduledWordInitial
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafRootRooms
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The initial answer of a finite label schedule

The working cut of the selected list occurrence is fixed before the
finite schedule is fitted to a bounded chart service.
Source: 03-separation.tex:91–112,142–147,1211–1224;
04-calculus.tex:34–77,199–241,505–534.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- Select the seed of the actual scalar occurrence using only the
finite list's initial selector and the germ neighbourhood. -/
theorem PreparedListAnswerData.exists_finiteScalarSeed (S : PreparedListAnswerData V L G)
    (initial : ∀ R, Nonempty (ScheduledInitialClass S R))
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (R : PacketRequest m n k b) {near : Set (ComplexSpace n)} (opened : IsOpen near) (centre : Blueprint.complexify b ∈ near) :
    let P := S.scheduledScalar shape e
    ∃ a : P.Answer, PaysFiniteRequest R (P.working a) ∧ (P.working a).retainedJoins = R.retainedJoins ∧
      (P.working a).ordinary.larger ⊆ near ∧ 10 ≤ (P.working a).taylorOrder := by
  dsimp only
  let P := S.scheduledScalar shape e
  obtain ⟨U, paidU, joinsU, insideU, orderU, _⟩ :=
    exists_paidRequestIn R opened centre (fun _ => 1) (fun _ => one_pos)
  obtain ⟨cls⟩ := initial U
  let ceiling := cls.ceiling
  have positive := cls.ceiling_positive
  obtain ⟨a, W, on, same, later, joins, _⟩ :=
    cls.select (U.lowerAngles ceiling positive) (U.sameBeforeCeiling_lowerAngles ceiling positive)
      (fun j _ => U.lowerAngles_below ceiling positive j)
  let selected : P.Answer :=
    ⟨(a, (S.working a).controls.ordinary), S.on_subset a _ _ (subset_univ _) on, Subset.rfl, Subset.rfl⟩
  have read : P.working selected = W := same e
  have payment : PaysFiniteRequest U W := (U.pays_lowerAngles ceiling positive).trans (pays_of_later later)
  refine ⟨selected, ?_⟩
  rw [read]
  exact ⟨paidU.trans payment, joins.trans joinsU,
    payment.refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans insideU,
    orderU.trans payment.refines.2.2.2.2.2.2.2.2.2.1⟩

#print axioms PreparedListAnswerData.exists_finiteScalarSeed

set_option maxHeartbeats 6500000 in
/-- Select and fit the entire calculation for one first-negative label
of a retained list member. -/
theorem PreparedListAnswerData.exists_fittedNegativeLabelSchedule (S : PreparedListAnswerData V L G)
    (initial : ∀ R, Nonempty (ScheduledInitialClass S R))
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (source : ScheduledSourceBounds m b)
    (choices : (S.scheduledScalar shape e).GuardedLater ∨ S.InitialWithNames)
    (chart : ServedChart (L e).core) (realRoom : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background) (power : chart.carrier.sidePower = V.carrier.sidePower)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (reachable : reachableRawPrefix (L e).core.tree sign (Nat.succ_le_of_lt p.isLt) α)
    (negative : FirstNegative α) {depth : RayDepth chart.chart}
    (backgrounds : ∃ U : Set (ComplexSpace n), RealNeighbourhood chart.chart U ∧ WindowBackgroundsIn chart.chart U chart.order)
    (windows : ∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood chart.chart U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith chart.chart chart.mark chart.order chart.power U depth jets Q) :
    ∃ (ν : Retest.FlagExponent m),
      (∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0) ∧
      prefixCoefficients (exponentCoordinates m ν) p = Fin.init α ∧
      α (Fin.last p.val) ∈ earlierChildSet (L e).core p (exponentCoordinates m ν) (exponentCoordinates m ν p) ∧
      ∃ (U : Set (ComplexSpace n)) (O : OrdinaryRoom n b) (jets : ℕ) (cap : Fin m → ℝ)
        (positive : ∀ j, 0 < cap j),
        let original := S.scheduledScalar shape e
        let scalar := original.withCarrier chart.carrier realRoom background power
        let P := scalar.withAngularCap (shape e) cap positive
        ∃ (seed : P.Answer)
          (schedule : ScheduledNegativeLabel P seed (exponentCoordinates m ν) p (α (Fin.last p.val))),
          U ⊆ source.area ∧ (∀ j, cap j ≤ source.ceiling j) ∧
          RealNeighbourhood chart.chart U ∧ O.larger ⊆ U ∧ WindowBackgroundsIn chart.chart U chart.order ∧
          (P.working seed).retainedJoins = ∅ ∧ 10 ≤ (P.admission seed).taylorOrder ∧
          ∀ h ∈ schedule.answers, (P.working h).ordinary = O ∧
            WindowServesRoomsWith chart.chart chart.mark chart.order chart.power U depth jets (P.admission h) := by
  let C := (L e).core
  let original := S.scheduledScalar shape e
  let P := original.withCarrier chart.carrier realRoom background power
  obtain ⟨ν, neg, prefixEq, hlt⟩ := exists_exponent_of_firstNegative_label (p := p) negative
  have child : (α (Fin.last p.val)) ∈ (C.tree.children sign p (Fin.init α)) := by
    have reached : reachableRawPrefix C.tree sign (Nat.succ_le_of_lt p.isLt)
        (Fin.snoc (Fin.init α) (α (Fin.last p.val))) := by
      rw [Fin.snoc_init_self]
      exact reachable
    exact ((reachableRawPrefix_snoc_iff C.tree sign p (Fin.init α) (α (Fin.last p.val)) _).mp reached).2
  have earlier : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p) := by
    refine ⟨?_, hlt⟩
    rw [prefixEq]
    cases hs : sign
    · exact Or.inr (by simpa only [hs] using child)
    · exact Or.inl (by simpa only [hs] using child)
  obtain ⟨d, hd, fits⟩ := exists_chainRootFits_room C ν
  let O := concentricRoom b (ρ := d / 4) (by linarith)
  let request : PacketRequest m n k b := PacketRequest.empty O
  have hit : closure request.ordinary.larger ⊆ Metric.closedBall (Blueprint.complexify b) d := by
    refine (closure_mono ?_).trans Metric.closure_ball_subset_closedBall
    change Metric.ball (Blueprint.complexify b) (2 * (d / 4)) ⊆ Metric.ball (Blueprint.complexify b) d
    exact Metric.ball_subset_ball (by linarith)
  obtain ⟨seed, paid, noJoins, _, order⟩ := S.exists_finiteScalarSeed initial shape e request isOpen_univ (Set.mem_univ _)
  have joins : (P.working seed).retainedJoins = ∅ := noJoins
  have within := (closure_mono paid.refines.exceptAngles.larger).trans hit
  have fit : ChainRootFitsAt C (P.working seed) ν := fits _ within
  have rebox (a : P.Answer) (Q : OrdinaryRoom n b)
      (small : Q.smaller ⊆ (P.working a).ordinary.smaller) (large : Q.larger ⊆ (P.working a).ordinary.larger) :
      ∃ h : P.Answer, P.working h = (P.working a).withRoom Q :=
    ⟨⟨⟨a.val.1, Q⟩, a.property.1, small.trans a.property.2.1, large.trans a.property.2.2⟩, rfl⟩
  rcases choices with later | named
  · have serveLater : P.GuardedLater := later.withCarrier chart.carrier realRoom background power
    obtain ⟨schedule⟩ := serveLater.exists_negativeLabelSchedule seed ν fit joins p hp (α (Fin.last p.val)) earlier
    obtain ⟨U, O', cap, jets, positive, seed', schedule', sub, low, room, inside, bounds, joins', order', serve⟩ :=
      schedule.exists_fittedSchedule source (shape e) rebox backgrounds windows
    exact ⟨ν, neg, prefixEq, earlier, U, O', jets, cap, positive, seed', schedule', sub, low, room, inside, bounds,
      joins'.trans joins, order.trans_eq order'.symm, serve⟩
  · have serveInitial : P.InitialFits :=
      (named.scalar shape e).withCarrier chart.carrier realRoom background power
    obtain ⟨choices⟩ := ScheduledScalarData.InitialFits.label serveInitial seed (exponentCoordinates m ν)
      joins p (α (Fin.last p.val))
    obtain ⟨U, O', cap, jets, positive, seed', schedule', sub, low, room, inside, bounds, joins', order', serve⟩ :=
      choices.exists_fittedSchedule source (shape e) rebox backgrounds windows
    exact ⟨ν, neg, prefixEq, earlier, U, O', jets, cap, positive, seed', schedule', sub, low, room, inside, bounds,
      joins'.trans joins, order.trans_eq order'.symm, serve⟩

#print axioms PreparedListAnswerData.exists_fittedNegativeLabelSchedule

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
