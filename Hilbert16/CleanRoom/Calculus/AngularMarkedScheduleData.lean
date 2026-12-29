import Hilbert16.CleanRoom.Calculus.AngularNativeScheduleData
import Hilbert16.CleanRoom.Calculus.AngularScheduledLabelValues
import Hilbert16.CleanRoom.Calculus.AngularScheduledScalarSeed
/-! # Native histories for the fitted negative-label schedule

The history data concern one literal finite list calculation in its
selected room. The marked estimate uses those data at the same angles
and working cuts. Source: 03-separation.tex:91–112,142–147,1211–1287;
04-calculus.tex:42–77,504–537,795–817.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6500000 in
/-- The native store is needed only on one selected calculation for
this label. Its cofinal seed and its measured continuations are read at
the recorded contours. -/
theorem PreparedListAnswers.exists_negativeLabelValues_of_certifiedSchedule
    (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (samePower : chart.carrier.sidePower = V.carrier.sidePower)
    (regime : PacketRegimeWitness (L e).core) (positive : (L e).core.tree.array.IsPositive)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (scheduled : S.CertifiedNegativeLabelSchedule shape e chart room background samePower p α)
    (power : ℝ) (low : 2 < power) (high : power ≤ chart.power) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere chart.mark U jets sideFloor ceil
        lead angle weight power decay sign p α (C := (L e).core) (NegativeLabelMarkedAdmission (C := (L e).core) chart.power) := by
  obtain ⟨ν, neg, prefixEq, earlier, near, cap, cap0, seed, schedule, depth, jets, neighbourhood, roomWithin,
    bounds, joins, D, tails, recorded, side, lead, need, lag, lead0, servedSeed, points⟩ := scheduled
  let original := S.scalar (X := V.carrier) shape rfl e
  let scalar := original.withCarrier chart.carrier room background samePower
  have cutoffs (a : scalar.Answer) (ε : Fin m → ℝ) : scalar.PreciseAtWithCutoffs a ε 0 0 :=
    original.withCarrier_cutoffs chart.carrier room background samePower (S.scalar_cutoffs shape e a ε)
  let P := scalar.withAngularCap (shape e) cutoffs cap cap0
  exact exists_negativeLabelValues_of_recordedSchedule chart near D P tails regime
    (scalar.withAngularCap_cutoffs (shape e) cutoffs cap cap0) seed ν positive neg joins sign p hp α prefixEq earlier schedule
    recorded neighbourhood roomWithin (pointOrder := need) (Dfix := lag) lead0 servedSeed bounds (@points) power low high

/-- A fixed window service registers the whole schedule in the same
native datum, including its initial cofinal samples. -/
theorem PreparedWindowWordFrame.fittedScheduleHistoryStore (P : PreparedWindowWordFrame C growth)
    (seed : P.answers.Answer) {ell : Space m} {p : Fin m} {a : ℝ}
    (schedule : PreparedNegativeLabelSchedule P.answers seed ell p a)
    {depth : RayDepth P.chart.chart} {jets : ℕ}
    (service : WindowServesRoomsWith P.chart.chart P.chart.mark P.chart.order P.chart.power P.near
      depth jets (P.answers.admission seed))
    (roomWithin : (P.answers.admission seed).ordinary.larger ⊆ P.near)
    (ten : 10 ≤ (P.answers.admission seed).taylorOrder) :
    FittedScheduleHistoryStore P.chart P.near P.answers seed schedule depth jets := by
  let R := P.answers.admission seed
  obtain ⟨lead, lead0, atClass⟩ := service
  obtain ⟨side, serves⟩ := atClass R (PacketRequest.SameBeforeCeiling.refl _) (fun _ => le_rfl)
  obtain ⟨need, lag, points⟩ := cofinalWindowSeedsWithControls_of_preparedRealPool
    P.answers P.first P.paid P.joins P.service P.regime P.within P.below seed serves lead0
    P.backgrounds roomWithin P.service.neighbourhood ten P.planEq P.supplyEq P.rateEq
  refine ⟨P.datum, PreparedWindowWordFrame.trackedCertificatesOnTails P,
    fun h _ word => PreparedWindowWordFrame.recordedCutoffContinuation P h word, side, lead, need, lag, lead0, serves, ?_⟩
  intro W ι A carried s s0 reference fit weight angles jet taylor buffer explicit marks lifts
  exact (points reference fit weight angles jet taylor buffer explicit marks lifts).withRecord
    (fun S tracked => (P.certify _ _).mpr ⟨seed, rfl, tracked⟩)

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
