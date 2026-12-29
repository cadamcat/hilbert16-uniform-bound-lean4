import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularNegativeLabelThroughMarks
/-! # Negative-label values on a scheduled bounded window

The finite schedule supplies the cut of each reply at its own contour.
The marked sampler pairs the resulting bound with the point in the
original response. Source: 03-separation.tex:91–112,1236–1287,1335–1427;
04-calculus.tex:42–77,504–537,795–817.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6500000 in
/-- Read the scheduled negative label on the same complex inputs and
marks as the original response. -/
theorem exists_negativeLabelValues_of_recordedSchedule
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth)
    (tails : TrackedCertificatesOnTails V near D growth) (regime : PacketRegimeWitness C)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.Answer) (ν : Retest.FlagExponent m)
    (positive : C.tree.array.IsPositive)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (joinless : (P.working seed).retainedJoins = ∅)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (prefix_eq : prefixCoefficients (exponentCoordinates m ν) p = Fin.init α)
    (earlier : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (schedule : PreparedNegativeLabelSchedule P seed (exponentCoordinates m ν) p (α (Fin.last p.val)))
    (recorded : ∀ answer ∈ schedule.answers, [] ∈ (P.working answer).derivatives → RecordedCutoffContinuation V near D P answer)
    (neighbourhood : RealNeighbourhood V.chart near)
    (roomWithin : (P.admission seed).ordinary.larger ⊆ near)
    {depth : RayDepth V.chart} {serviceJets pointOrder : ℕ} {side oldLead Dfix : ℝ}
    (nonneg : 0 ≤ oldLead)
    (served : WindowServesRoomsAt V.chart V.mark V.order V.power near depth serviceJets (P.admission seed) side oldLead)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (points : ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
        {carried : V.Carries A} {s : ℝ} {s0 : 0 < s}, WindowLiftReference depth A carried s0 →
      W.ordinary.larger ⊆ (P.admission seed).ordinary.smaller → side ≤ W.minimumSideWeight →
      (∀ j, 4 * W.maximumJoinEpsilon j ≤ (P.admission seed).maximumJoinEpsilon j) →
      pointOrder ≤ W.jetOrder → pointOrder ≤ W.taylorOrder → (∀ i, (A.test i).geometry.bufferPower ≤ 8) →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
      ∀ marks : ι → Bool → Fin m → Tag, (∀ i, marks i = V.mark (A.test i).path.freeLog) →
      CofinalWindowSeedsWithControls D.pathSupply D.uniform_forward_anchors.rateConstant V near growth
        A marks (P.working seed) (s + Dfix) side (D.uniform_forward_anchors.certified (P.working seed)))
    (power : ℝ) (low : 2 < power) (high : power ≤ V.power) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere V.mark U jets sideFloor ceil
        lead angle weight power decay sign p α (C := C) (NegativeLabelMarkedAdmission (C := C) V.power) := by
  let R := P.admission seed
  let ceil j := R.maximumJoinEpsilon j / 4
  let ell := exponentCoordinates m ν
  obtain ⟨advance, angle, weight, decay, _, angle0, decay0, selected⟩ :=
    exists_workingNegativeLabel_of_recordedSchedule V near D P tails regime cutoffs seed ν positive negative
      joinless R.maximumJoinEpsilon R.maximumJoinEpsilon_positive side power low high p hp (α (Fin.last p.val))
      earlier schedule recorded
  obtain ⟨U, jets, sideFloor, cutLead, opened, centre, _, cutLead0, read⟩ :=
    exists_fixedPairedLabelValues_of_localSampler V D neighbourhood regime R (P.working seed) roomWithin
      nonneg served backgrounds (@points) sign p ell (α (Fin.last p.val)) hp advance angle weight power decay
      low.le ceil (fun _ => le_rfl) (fun S certified tracked _ clock geo => selected S certified tracked geo clock)
  rw [show prefixCoefficients ell p = Fin.init α from prefix_eq, child_init_last] at read
  refine ⟨U, jets, sideFloor, ceil, cutLead, angle, weight, decay, opened, centre,
    fun j => div_pos (R.maximumJoinEpsilon_positive j) four_pos, cutLead0, angle0, decay0, ?_⟩
  intro W jet taylor side angles fit ι A marks controls within admitted lifts
  obtain ⟨powers, flags, sameMarks⟩ := admitted
  exact read W jet taylor side angles fit ι A marks controls within powers flags sameMarks lifts

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
