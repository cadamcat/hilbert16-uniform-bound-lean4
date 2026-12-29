import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Separation.WideRectanglePackage
import Hilbert16.CleanRoom.Calculus.PreparedNegativeRate
import Hilbert16.CleanRoom.Calculus.ScheduledCutoffSuccessors
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.ScheduledNegativeLabelValues
/-! # The finite negative-label calculation at a scheduled list occurrence

The scalar reads the actual cuts of the selected word on its chart.
The history store uses that scalar with one common angular cap.
Source: `03-separation.tex:1053–1115,1211–1255,1335–1354`;
`04-calculus.tex:42–77,407–432,494–537,795–817`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- One finite negative-label calculation on the selected occurrence.
Its numerical work uses the charts of the literal prepared answers,
and its histories already belong to a common datum. -/
def PreparedListAnswerData.ScheduledLabelHistory (S : PreparedListAnswerData V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (power : chart.carrier.sidePower = V.carrier.sidePower) (p : Fin m) (α : Space (p.val + 1)) : Prop :=
  ∃ ν : Retest.FlagExponent m,
    let ell := exponentCoordinates m ν
    (∃ j : Fin m, (∀ i < j, ell i = 0) ∧ ell j < 0) ∧
      prefixCoefficients ell p = Fin.init α ∧
      α (Fin.last p.val) ∈ earlierChildSet (L e).core p ell (ell p) ∧
      ∃ (near : Set (ComplexSpace n)) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j),
        let original := S.scheduledScalar shape e
        let scalar := original.withCarrier chart.carrier room background power
        let P := scalar.withAngularCap (shape e) cap positive
        ∃ (seed : P.Answer) (schedule : ScheduledNegativeLabel P seed ell p (α (Fin.last p.val)))
          (depth : RayDepth chart.chart) (jets : ℕ),
          RealNeighbourhood chart.chart near ∧ (P.admission seed).ordinary.larger ⊆ near ∧
          WindowBackgroundsIn chart.chart near chart.order ∧ (P.working seed).retainedJoins = ∅ ∧
          ScheduledHistoryStore chart near P seed schedule depth jets

/-- The native store is needed only on one selected calculation for
this label. Its cofinal seed and its measured continuations are read at
the recorded contours. -/
theorem PreparedListAnswerData.exists_negativeLabelValues_of_scheduledHistory
    (S : PreparedListAnswerData V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (samePower : chart.carrier.sidePower = V.carrier.sidePower)
    (regime : PacketRegimeWitness (L e).core) (positive : (L e).core.tree.array.IsPositive)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (scheduled : S.ScheduledLabelHistory shape e chart room background samePower p α)
    (power : ℝ) (low : 2 < power) (high : power ≤ chart.power) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere chart.mark U jets sideFloor ceil
        lead angle weight power decay sign p α (C := (L e).core) (NegativeLabelMarkedAdmission (C := (L e).core) chart.power) := by
  obtain ⟨ν, neg, prefixEq, earlier, near, cap, cap0, seed, schedule, depth, jets, neighbourhood, roomWithin,
    bounds, joins, D, tails, recorded, side, lead, need, lag, lead0, servedSeed, points⟩ := scheduled
  let original := S.scheduledScalar shape e
  let scalar := original.withCarrier chart.carrier room background samePower
  let P := scalar.withAngularCap (shape e) cap cap0
  exact exists_negativeLabelValues_of_scheduledData chart near D P tails regime
    P.cutoffs seed ν positive neg joins sign p hp α prefixEq earlier schedule
    recorded neighbourhood roomWithin (pointOrder := need) (Dfix := lag) lead0 servedSeed bounds (@points) power low high

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}
  {S : RoomComplexPathSupply C D}

/-- The selected word is read on the chart of the original occurrence. -/
def scheduledWordChart (M : ScheduledWordData V C)
    (inside : C.realDomain ⊆ K.realDomain) (hm : 0 < m) (D : PacketData C)
    (w : List (ComplexDerivativeSlot (n + k))) :
    let word := scheduledWordData hm D M w
    ServedChart (word.atoms word.selected).core :=
  let word := scheduledWordData hm D M w
  let atom := word.atoms word.selected
  let wordInside : (retainedWordPacket hm C D w).1.realDomain ⊆ K.realDomain :=
    (retainedWordRestriction hm C D w).real_subset.trans inside
  Series.ServedChart.ofFrame V atom.background_frame atom.logarithm_frame (word.core.symm ▸ wordInside)
    (fun x _ => congrFun atom.realLift_frame x)

/-- For each negative label of a retained packet, the marked
occurrence supplies one scheduled calculation and its native histories.
Source: 03-separation.tex:1053–1115,1211–1255,1335–1354;
04-calculus.tex:42–77,407–432,494–537,795–817. -/
def ScheduledWordHistories (M : ScheduledWordData V C) (inside : C.realDomain ⊆ K.realDomain)
    (hm : 0 < m) (D : PacketData C) : Prop :=
  ∀ (w : List (ComplexDerivativeSlot (n + k))) (sign : Bool) (p : Fin m), p.val + 1 < m →
    ∀ α : Space (p.val + 1),
      let word := scheduledWordData hm D M w
      let chart := scheduledWordChart M inside hm D w
      reachableRawPrefix (word.atoms word.selected).core.tree sign (Nat.succ_le_of_lt p.isLt) α →
      FirstNegative α →
      word.answers.ScheduledLabelHistory word.shapes word.selected chart rfl rfl rfl p α

/-- The actual selected list supplies its native calculations on the
marked chart. Its carrier bounds the side power of the admitted seed.
Source: 03-separation.tex:91–112,142–147,1335–1354;
04-calculus.tex:42–77,223–241,494–537,795–817. -/
def ScheduledMarkedNativeHistories (V : ServedChart K) (D : PacketData C) (hm : 0 < m) : Prop :=
  D.carrier.sidePower ≤ V.power ∧
    ∃ (M : ScheduledWordData V C) (inside : C.realDomain ⊆ K.realDomain),
      M.Selected ∧ ScheduledWordHistories M inside hm D

end Hilbert16.CleanRoom.Route
