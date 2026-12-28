import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.PromotionCalibratedVisible
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.StartRoomWith
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The promoted lift on a closed start

The transverse value dominates the center scale: it is promoted as an
exogenous addition of the lift of the response, at the selected physical hits.
The lift starts on a strict closed start of the physical chart without quiet
stores. The lift keeps the room of its start, read from the start room of
the request through its corrected anchors; its start room is a power of the
promoted scale. The records of the center hit need not be those of the
reference anchor: they are within a power of the promoted scale beyond the power
of the room, and the request is calibrated to that power past its threshold. The statement below is
the one theorem of this step, read by both visible callers: the unbounded case
of the visible center and the visible mode of the promotion case. It ends in the
visible chart, which gives the visible output.
Source: `05-elimination.tex:383–401,439–493,818–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set LiftRequest Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The promoted lift on a closed start: a calibrated promotion of the
transverse value over the physical section, whose request starts on a strict
closed start of the physical chart without quiet stores, has a start room bounded
below by a power of the promoted scale, and whose ambient hit is closer to the
reference anchor than a power of the promoted scale beyond the power of that
room, to which power past its threshold it is calibrated, has the visible chart of
an active visible slot.
Source: `05-elimination.tex:383–401,439–493,818–869,984–1015`. -/
def ClosedPromotedLift (source : RootCertificate P A) : Prop :=
  ∀ (calculus : Packages.FormulaPacketClosure source)
    {X Y W J₀ Z₀ I J D : Endpoint source} {z : Fin Y.n} {r order member : ℕ}
    (i : Fin (X.d+1)) (p l : ℕ), 1 < p → 0 < l → (∀ t, 1 ≤ t → t ≤ p → t ∣ l) →
    ∀ (idx : ℕ → ℕ) (wPhysical : ℕ → ℝ), Tendsto wPhysical atTop (𝓝 0) →
    ∀ (nzX : ¬ (X.slots i).core.tree.array.IsZero) {cLimit : ℝ}, cLimit ≠ 0 →
    Tendsto (fun a => (X.samples i (idx a) / X.leadingSize i nzX (idx a)) / wPhysical a^p) atTop
      (𝓝 cLimit) →
    ∀ {BW : PacketRegimeWitness W.field.core} (HW : StageHistory source W.slots BW)
      {BZ : PacketRegimeWitness Z₀.field.core} (HZ : StageHistory source Z₀.slots BZ)
      {C : Segment HZ.endpoint J D} {L : Layout C 1 r} (R : LiftRequest HW.endpoint I L)
      (physical : W.Earlier HW.endpoint), W.inputAt HW.endpoint physical = id →
    ∀ (sect : SectionOf W J₀) (pick : J₀.Earlier Z₀) (tail : List Instruction),
      Z₀.instructions = J₀.instructions ++ tail → (∀ c ∈ tail, c = .select) →
      axis X i p Y z → ∀ (b : Space J₀.n) (guess : Space 1), Y.n = J₀.n+1 →
    ∀ (j : Fin (Z₀.d+1)), j.val = Y.d+1 → ∀ (start : Y.Earlier W),
      W.instructions = Y.instructions ++
        [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
        Replacement.regular b guess 0 ((PacketFormula.deriv (Fin.last J₀.n))^[p-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J₀.n+1) Y.m Y.k)) →
      HW.endpoint.instructions = W.instructions ++ [.select,.select,.adjust] →
    ∀ (B : Segment X X HW.endpoint), B.Hits → B.Plain → 0 < B.shape.length →
      (∀ c ∈ B.changes, c.Structural) →
    ∀ (s : ℕ → ℕ), StrictMono s → B.index = idx ∘ s →
      (∀ a, HW.endpoint.anchors.point a R.center.transverseIndex = wPhysical (s a)) →
    ∀ {d a : ℕ} {c : Space a} {q : Promotion a I.m I.k} {ξ : Fin 1},
      R.retention.Closed R.clock → R.retention.NoQuietStores → R.mode = .promotion d c q ξ →
    ∀ {old : Powers}, R.Moderate old order → R.SchurAt old (max order 2+1) member →
      promotionThreshold old order ≤ member → R.Calibrated →
    ∀ (ch : C.Hits) (w : StageWidth J),
      (∀ x ∈ J.field.core.realDomain,
        w.current J x = R.width.current I (I.inputAt J R.augmented.2.2.2.1 x)) →
      (∀ x ∈ D.field.core.realDomain,
        0 < w.current J (C.atStart x) ∧ |(D.slots (C.outputSlot j ch.slots)).value x| ≤
          (w.current J (C.atStart x)) ^ (1*(2*l))) →
    ∀ δ, active X i (.visible δ) p → R.NearStartRoom (promotionThreshold old order) → VisibleChart X i

/-- The promoted lift with the output bound of the member near its anchors.
Source: `05-elimination.tex:84–98,233–262,383–401,439–493,818–869`. -/
def ClosedPromotedLiftNear (source : RootCertificate P A) : Prop :=
  ∀ (calculus : Packages.FormulaPacketClosure source)
    {X Y W J₀ Z₀ I J D : Endpoint source} {z : Fin Y.n} {r order member : ℕ}
    (i : Fin (X.d+1)) (p l : ℕ), 1 < p → 0 < l → (∀ t, 1 ≤ t → t ≤ p → t ∣ l) →
    ∀ (idx : ℕ → ℕ) (wPhysical : ℕ → ℝ), Tendsto wPhysical atTop (𝓝 0) →
    ∀ (nzX : ¬ (X.slots i).core.tree.array.IsZero) {cLimit : ℝ}, cLimit ≠ 0 →
    Tendsto (fun a => (X.samples i (idx a) / X.leadingSize i nzX (idx a)) / wPhysical a^p) atTop
      (𝓝 cLimit) →
    ∀ {BW : PacketRegimeWitness W.field.core} (HW : StageHistory source W.slots BW)
      {BZ : PacketRegimeWitness Z₀.field.core} (HZ : StageHistory source Z₀.slots BZ)
      {C : Segment HZ.endpoint J D} {L : Layout C 1 r} (R : LiftRequest HW.endpoint I L)
      (physical : W.Earlier HW.endpoint), W.inputAt HW.endpoint physical = id →
    ∀ (sect : SectionOf W J₀) (pick : J₀.Earlier Z₀) (tail : List Instruction),
      Z₀.instructions = J₀.instructions ++ tail → (∀ c ∈ tail, c = .select) →
      axis X i p Y z → ∀ (b : Space J₀.n) (guess : Space 1), Y.n = J₀.n+1 →
    ∀ (j : Fin (Z₀.d+1)), j.val = Y.d+1 → ∀ (start : Y.Earlier W),
      W.instructions = Y.instructions ++
        [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
        Replacement.regular b guess 0 ((PacketFormula.deriv (Fin.last J₀.n))^[p-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J₀.n+1) Y.m Y.k)) →
      HW.endpoint.instructions = W.instructions ++ [.select,.select,.adjust] →
    ∀ (B : Segment X X HW.endpoint), B.Hits → B.Plain → 0 < B.shape.length →
      (∀ c ∈ B.changes, c.Structural) →
    ∀ (s : ℕ → ℕ), StrictMono s → B.index = idx ∘ s →
      (∀ a, HW.endpoint.anchors.point a R.center.transverseIndex = wPhysical (s a)) →
    ∀ {d a : ℕ} {c : Space a} {q : Promotion a I.m I.k} {ξ : Fin 1},
      R.retention.Closed R.clock → R.retention.NoQuietStores → R.mode = .promotion d c q ξ →
    ∀ {old : Powers}, R.Moderate old order → R.SchurAt old (max order 2+1) member →
      promotionThreshold old order ≤ member → R.Calibrated →
    ∀ (ch : C.Hits) (w : StageWidth J),
      (∀ x ∈ J.field.core.realDomain,
        w.current J x = R.width.current I (I.inputAt J R.augmented.2.2.2.1 x)) →
      C.OutputNear (C.outputSlot j ch.slots) w (1*(2*l)) →
    ∀ δ, active X i (.visible δ) p → R.NearStartRoom (promotionThreshold old order) → VisibleChart X i

/-- The lift with the output bound near the anchors gives the lift with the
bound on the whole domain. -/
theorem ClosedPromotedLiftNear.whole {source : RootCertificate P A} (h : ClosedPromotedLiftNear source) :
    ClosedPromotedLift source := by
  intro calculus X Y W J₀ Z₀ I J D z r order member i p l large lpos multiple idx wPhysical small nzX
    cLimit hLimit lim BW HW BZ HZ C L R physical physicalInput sect pick tail tailSteps only axisH b guess
    dim j slot start stores adjusted B bh plain firstActive structural s hs clock widthRef dd aa cc qq ξ
    recipe quiet mode old moderateR schur threshold cal ch w width field
  exact h calculus i p l large lpos multiple idx wPhysical small nzX hLimit lim HW HZ R physical physicalInput
    sect pick tail tailSteps only axisH b guess dim j slot start stores adjusted B bh plain firstActive structural
    s hs clock widthRef recipe quiet mode moderateR schur threshold cal ch w width (Segment.OutputNear.of_whole field)

#print axioms ClosedPromotedLiftNear.whole

end Hilbert16.CleanRoom.InductionCases
