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
import Hilbert16.CleanRoom.Calculus.AngularCappedScalarLater
import Hilbert16.CleanRoom.Calculus.AngularFiniteNativeService
import Hilbert16.CleanRoom.Calculus.AngularPreparedNativeWindowDatum
import Hilbert16.CleanRoom.Calculus.AngularReboxedScalarCutoffs
import Hilbert16.CleanRoom.Calculus.AngularScheduledRoomTransport
import Hilbert16.CleanRoom.Calculus.AngularScheduledWindowFit
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.RoomService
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
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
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
theorem PreparedListAnswers.exists_finiteScalarSeed (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (R : PacketRequest m n k b) {near : Set (ComplexSpace n)} (opened : IsOpen near) (centre : Blueprint.complexify b ∈ near) :
    let P := S.scalar (X := V.carrier) shape rfl e
    ∃ a : P.Answer, PaysFiniteRequest R (P.working a) ∧ (P.working a).retainedJoins = R.retainedJoins ∧
      (P.working a).ordinary.larger ⊆ near ∧ 10 ≤ (P.working a).taylorOrder := by
  dsimp only
  let P := S.scalar (X := V.carrier) shape rfl e
  obtain ⟨U, paidU, joinsU, insideU, orderU, _⟩ :=
    exists_paidRequestIn R opened centre (fun _ => 1) (fun _ => one_pos)
  obtain ⟨ceiling, positive, initial⟩ := S.initial U
  obtain ⟨_, _, _, _, _, serve⟩ := initial U (PacketRequest.SameItems.refl U)
  obtain ⟨a, W, on, same, later, joins, _, _, _, _⟩ :=
    serve (U.lowerAngles ceiling positive) (U.sameBeforeCeiling_lowerAngles ceiling positive)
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

#print axioms PreparedListAnswers.exists_finiteScalarSeed

set_option maxHeartbeats 6500000 in
/-- Select and fit the entire calculation for one first-negative label
of a retained list member. -/
theorem PreparedListAnswers.exists_fittedNegativeLabelSchedule (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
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
        let original := S.scalar (X := V.carrier) shape rfl e
        let scalar := original.withCarrier chart.carrier realRoom background power
        let cutoffs := fun a ε => original.withCarrier_cutoffs chart.carrier realRoom background power
          (S.scalar_cutoffs shape e a ε)
        let P := scalar.withAngularCap (shape e) cutoffs cap positive
        ∃ (seed : P.Answer)
          (schedule : PreparedNegativeLabelSchedule P seed (exponentCoordinates m ν) p (α (Fin.last p.val))),
          RealNeighbourhood chart.chart U ∧ O.larger ⊆ U ∧ WindowBackgroundsIn chart.chart U chart.order ∧
          (P.working seed).retainedJoins = ∅ ∧ 10 ≤ (P.admission seed).taylorOrder ∧
          ∀ h ∈ schedule.answers, (P.working h).ordinary = O ∧
            WindowServesRoomsWith chart.chart chart.mark chart.order chart.power U depth jets (P.admission h) := by
  let C := (L e).core
  let original := S.scalar (X := V.carrier) shape rfl e
  let P := original.withCarrier chart.carrier realRoom background power
  have cutoffs (a : P.Answer) (ε : Fin m → ℝ) : P.PreciseAtWithCutoffs a ε 0 0 :=
    original.withCarrier_cutoffs chart.carrier realRoom background power (S.scalar_cutoffs shape e a ε)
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
  obtain ⟨r, hr, fits⟩ := exists_chainRootFits_room C ν
  let O := concentricRoom b (ρ := r / 4) (by linarith)
  let request : PacketRequest m n k b := PacketRequest.empty O
  have hit : closure request.ordinary.larger ⊆ Metric.closedBall (Blueprint.complexify b) r := by
    refine (closure_mono ?_).trans Metric.closure_ball_subset_closedBall
    change Metric.ball (Blueprint.complexify b) (2 * (r / 4)) ⊆ Metric.ball (Blueprint.complexify b) r
    exact Metric.ball_subset_ball (by linarith)
  obtain ⟨seed, paid, noJoins, _, order⟩ := S.exists_finiteScalarSeed shape e request isOpen_univ (Set.mem_univ _)
  have joins : (P.working seed).retainedJoins = ∅ := noJoins
  have fit : ChainRootFitsAt C (P.working seed) ν := fits _ ((closure_mono paid.refines.exceptAngles.larger).trans hit)
  obtain ⟨schedule⟩ := P.exists_negativeLabelSchedule seed ν fit joins p hp (α (Fin.last p.val)) earlier
  obtain ⟨U, O', cap, jets, positive, seed', schedule', room, inside, bounds, joins', order', serve⟩ :=
    schedule.exists_fittedSchedule (shape e) cutoffs
      (fun a Q small large => by
        obtain ⟨h, work, _, _⟩ := S.exists_reboxedScalar_cutoffs shape e a Q small large
        exact ⟨h, work⟩) backgrounds windows
  exact ⟨ν, neg, prefixEq, earlier, U, O', jets, cap, positive, seed', schedule', room, inside, bounds,
    joins'.trans joins, order.trans_eq order'.symm, serve⟩

#print axioms PreparedListAnswers.exists_fittedNegativeLabelSchedule

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
