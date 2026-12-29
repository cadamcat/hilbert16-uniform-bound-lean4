import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.ReservedWindowRetainedComparisons
/-! # Charges on the literal prepared reply

The selected reply supplies its physical charges on the member's
actual reading family and at the prescribed angles.
Source: 04-calculus.tex:40–77,95–127,407–429.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamily Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- Reading a tracked admission preserves a property of the selected
source decomposition on the same estimates and marked lifts. -/
theorem WindowTrackedPath.exists_evaluation_atAdmission_withSourceProperty
    (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι}
    (T : WindowTrackedPath V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (B.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog)
    {ε : Fin m → ℝ} (angles : ∀ i, (B.test i).geometry.epsilon = ε)
    {source join : ℝ}
    (sourceProperty : ∀ {A : ControlledPacketTests F b (P.working a) ι}
      {E : ∀ i, PacketEvaluation C (A.test i)}, DifferentiatedPacketBounds A E → Prop)
    (reply : ∀ (B' : ControlledPacketTests F b (P.admission a) ι),
      B'.InAngularRooms → V.carrier.Carries B' → (∀ i, (B'.test i).geometry.epsilon = ε) →
      ∀ seed' : ∀ i, PacketFlagEvaluation C ((P.reading a B').test i),
        ∃ Y : FlagPacketResponse (P.reading a B') seed',
          (source ≤ Y.bounds.sourcePrecision ∧ join ≤ Y.bounds.joinPrecision) ∧ sourceProperty Y.bounds ∧
          Y.family = P.reading a B' ∧
          ∀ L, L.Refines (P.working a) → PacketLabelGrowth Y.family Y.evaluation L (growth L)) :
    let A := P.reading a B
    ∃ (E : ∀ i, PacketEvaluation C (A.test i)) (D : DifferentiatedPacketBounds (rateFamily A) E),
      WindowTrackedFamily V near growth A E ∧
        (∀ i, (E i).lift = (seed i).lift) ∧
        (∀ L, L.Refines (P.working a) → PacketLabelGrowth (rateFamily A) E L (growth L)) ∧
        CommonFar A D.threshold ∧ source ≤ D.sourcePrecision ∧ join ≤ D.joinPrecision ∧
          sourceProperty D := by
  let A := P.reading a B
  let B' := rateFamily B
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  let A' := P.reading a B'
  have carried : V.carrier.Carries B' := V.carrier_carries.mpr
    ⟨T.rulesTo, fun i => (power i).trans_le high, T.references, taylor⟩
  obtain ⟨Y, bound, paid, family, labels⟩ := reply B' angular carried angles seed
  have tracked : WindowTrackedPath V near A' O box :=
    T.of_later (fun _ => rfl) T.ordinary
      (fun i => sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 (B.test i).workingAnchor)
  have readAngular : A'.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
  have readTaylor : Nonempty (OrdinaryTaylorControl A' (P.working a).taylorOrder) :=
    ordinaryTaylorControl_of_weaken fit (fun _ => rfl) taylor
  have own (i : ι) : (Y.evaluation i).lift = V.mark (Y.family.test i).path.freeLog := by
    have same : (Y.evaluation i).lift = (seed i).lift := funext fun sign => funext fun j => Y.lifts i sign j
    have mark : (seed i).lift = V.mark (A'.test i).path.freeLog := lifts i
    rw [same, mark, (Y.same_inputs i).1]
  have strips : ∃ (O : StripTests n b ι) (box : Set (ComplexSpace n)),
      (∀ i, (A'.test i).path.domain = univ) ∧ FrameReferences V.chart A' ∧
        IsCompact box ∧ box ⊆ near ∧ (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) ∧
        (∀ i, (A'.test i).ordinary = O.test (P.working a).jetOrder i) ∧
        (∀ i, O.start i ≤ (A'.test i).workingAnchor - (P.working a).backstep) ∧
        O.SlowAbout (fun i => (A'.test i).path.anchor) (fun i => (A'.test i).workingAnchor - (P.working a).backstep) :=
    ⟨O, box, tracked.whole, tracked.references, tracked.compact, tracked.inside, tracked.range,
      tracked.ordinary, tracked.started, tracked.slow⟩
  have held : WindowTrackedFamily V near growth Y.family Y.evaluation :=
    ⟨family.symm ▸ strips, family.symm ▸ tracked.explicit, family.symm ▸ readAngular, family.symm ▸ readTaylor,
      own, ⟨p, low, high, fun i => (Y.side_power i).trans (power i)⟩, labels⟩
  have equal : Y.family = rateFamily A := family.trans (RateFamily.weaken_eq B fit rfl)
  have move (X : ControlledPacketTests F b (P.working a) ι) (same : Y.family = X) :
      ∃ (E : ∀ i, PacketEvaluation C (X.test i)) (D : DifferentiatedPacketBounds X E),
        WindowTrackedFamily V near growth X E ∧
          (∀ i, (E i).lift = (seed i).lift) ∧ source ≤ D.sourcePrecision ∧ join ≤ D.joinPrecision ∧
            sourceProperty D := by
    subst X
    exact ⟨Y.evaluation, Y.bounds, held, fun i => funext fun sign => funext fun j => Y.lifts i sign j,
      bound.1, bound.2, paid⟩
  obtain ⟨E, D, tracked, same, sourceLow, joinLow, charges⟩ := move (rateFamily A) equal
  exact ⟨E, D, ⟨tracked.strips, tracked.explicit, tracked.angular, tracked.taylor, tracked.lifts,
    tracked.power, fun L paid => RateFamily.growth (tracked.labels L paid)⟩,
    same, tracked.labels, rates D.threshold_expressions, sourceLow, joinLow, charges⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
