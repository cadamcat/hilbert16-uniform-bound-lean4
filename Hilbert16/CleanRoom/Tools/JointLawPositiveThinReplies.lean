import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawDepthPositive
import Hilbert16.CleanRoom.Tools.JointLawThinReplies
import Hilbert16.RequestRooms.AngularRooms
/-! # Thin replies of a carried family at a service

The depth of the first rooms of a service is positive on the real rays of a carried family with explicit paths past the
anchors of its paths, one distance past its cuts, where one common far threshold is ready that distance earlier. When the
backstep of the request is longer than that distance, the planned reply of the family, started past the columns of that
threshold and of a prescribed one, narrowed to thin first rooms read from this depth, is a reply on the family with the
same inputs: past the anchors of its paths and its working anchors its first rooms reach below the real ray only to a part
of the reciprocal of its rate and of the depth at its real inputs, and the prescribed threshold is ready on its rooms. Source: `02-flags.tex:288–291,581–634`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:34–77,95–127,223–241,663–713,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}

/-- A common far threshold reads only the reference logarithms of a path. -/
theorem RateThreshold.ready_of_referenceLog {Θ : RateThreshold m} (common : ∀ e ∈ Θ.comparisons, RateGapExpression e.1)
    {P Q : FreePath F} (same : P.referenceLog = Q.referenceLog) {u : ℝ} (ready : Θ.Ready P u) : Θ.Ready Q u := by
  rintro ⟨e, c⟩ held
  have h := ready ⟨e, c⟩ held
  change c ≤ e.eval Q u
  change c ≤ e.eval P u at h
  rcases common ⟨e, c⟩ held with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩ <;>
    simpa only [RateExpression.eval, FreePath.rate, same] using h

set_option maxHeartbeats 2000000 in
/-- A carried family in the angular rooms with explicit paths, with ordinary values in the smaller box of a request
served in a neighbourhood of its larger box, at a request whose backstep is longer than a bound fixed by the service, has a
planned reply with the same inputs and buffers above eight, whose rooms start where a prescribed common far threshold is
ready, and whose first rooms are thin past the anchors of the paths and the working anchors of the reply.
Source: `02-flags.tex:288–291,581–634`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:34–77,95–127,223–241,663–713,795–855`. -/
theorem exists_positiveThinReplyWith (S : RoomService V near) {depth : RayDepth V.chart}
    (anchors : PacketRegimeWitness C₀)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} {growth : PacketRequest m n k b → ℝ}
    (reply : CarriedForwardReplies V.carrier plan growth) :
    ∃ jets₂ : ℕ, ∀ {jets₁ : ℕ} (W : PacketRequest m n k b),
      ServesRoomsOwn V.chart V.mark V.order V.power near depth jets₁ W → W.ordinary.larger ⊆ near →
      ∃ back : ℝ, 0 ≤ back ∧ ∀ (Q : PacketRequest m n k b) {ι : Type}
        (A : ControlledPacketTests F b (plan Q).working ι),
        max (max jets₂ (2 * jets₁ + 2)) 2 ≤ (plan Q).working.jetOrder →
        max (max jets₂ (2 * jets₁ + 2)) 2 ≤ (plan Q).working.taylorOrder → back < (plan Q).working.backstep →
        (plan Q).working.ordinary.larger ⊆ W.ordinary.smaller → A.InAngularRooms → V.carrier.Carries A →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - (plan Q).working.backstep)) →
        OrdinaryTaylorControl A (plan Q).working.taylorOrder → ∀ (seed : ∀ i, PacketFlagEvaluation C (A.test i))
        (G : RateThreshold m), CommonFar A G →
        ∃ O : FlagPacketResponse A seed, O.KeepsJoins ∧
          O.family.InAngularRooms ∧ V.carrier.Carries O.family ∧
          Nonempty (OrdinaryTaylorControl O.family (plan Q).working.taylorOrder) ∧
          (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
          (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧ PlannedCuts (plan Q) O ∧
          (∀ L, L.Refines (plan Q).working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
          (∀ i, 9 ≤ (O.family.test i).geometry.bufferPower) ∧
          (∀ i u, (O.family.test i).geometry.commonStart < u → G.Ready (O.family.test i).path u) ∧
          ((∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far) ∧ ResponseSourceLosses O) ∧
          ∃ Θ : RateThreshold m, CommonFar O.family Θ ∧ ∀ i sign (j : Fin m), j.val = 0 → ∀ u,
            (O.family.test i).path.anchor ≤ u → (O.family.test i).workingAnchor ≤ u →
            Θ.Ready (O.family.test i).path u →
            -(min (1 / (O.family.test i).path.rate j u) (depth.value (O.family.test i).path.freeLog u
              (packetRealSourcePath (O.family.test i) u)) / (1 + Real.exp u)) ≤
              ((O.family.test i).geometry.room sign j).lower u := by
  obtain ⟨jets₂, positiveW⟩ := exists_depthPositiveWith S (depth := depth) anchors
  refine ⟨jets₂, fun {jets₁} W serves within => ?_⟩
  obtain ⟨c, c0, positiveC⟩ := positiveW W serves within
  refine ⟨c, c0, fun Q ι A jetQ taylorQ short inside angular carried explicit taylor seed G commonG => ?_⟩
  obtain ⟨Θp, commonΘp, deep⟩ := positiveC A jetQ taylorQ (V.carrier_carries.mp carried) explicit inside
  let Θ : RateThreshold m := ⟨Θp.comparisons ++ G.comparisons⟩
  have commonΘ : CommonFar A Θ := fun e held => by
    rcases List.mem_append.mp held with held | held
    · exact commonΘp e held
    · exact commonG e held
  obtain ⟨O, keepsO, angularO, carriedO, taylorO, ordinaryO, laterO, cuts, grows, buffers, readyO, forward, thin⟩ :=
    exists_thinReply reply depth Q A angular carried taylor seed commonΘ short fun i u anchorU late readyU =>
      deep i u anchorU late fun e held => readyU e (List.mem_append_left _ held)
  have same (i : ι) := O.same_inputs i
  have reference (i : ι) : (A.test i).path.referenceLog = (O.family.test i).path.referenceLog := (same i).2.1
  refine ⟨O, keepsO, angularO, carriedO, taylorO, ordinaryO, laterO, cuts, grows, buffers, fun i u late => ?_,
    forward,
    ⟨[]⟩, fun e held => by simp at held, fun i sign j zero u anchorU working _ => ?_⟩
  · exact RateThreshold.ready_of_referenceLog commonG (reference i)
      fun e held => readyO i u late e (List.mem_append_right _ held)
  · have free : (O.family.test i).path.freeLog = (A.test i).path.freeLog := (same i).1.symm
    have rate : (O.family.test i).path.rate j u = (A.test i).path.rate j u := by
      unfold FreePath.rate
      rw [reference i]
    have source : packetRealSourcePath (O.family.test i) u = packetRealSourcePath (A.test i) u := by
      unfold packetRealSourcePath
      rw [ordinaryO i, free]
    rw [rate, source, free]
    exact thin i sign j zero u (by rw [(same i).2.2.2.2.1]; exact anchorU) working

#print axioms RateThreshold.ready_of_referenceLog
/-- A carried family in the angular rooms with explicit paths, with ordinary values in the smaller box of a request
served in a neighbourhood of its larger box, has a planned reply with thin first rooms, at some number of jets and every
backstep beyond a bound. Source: `02-flags.tex:288–291,581–634`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:34–77,95–127,223–241,663–713,795–855`. -/
theorem exists_positiveThinReply (S : RoomService V near) {depth : RayDepth V.chart}
    {ceiling : ℕ → Fin m → ℝ}
    (serve : ∀ W : PacketRequest m n k b, BelowCeilings ceiling W →
      ServesRoomsIn V.chart V.mark V.order V.power near depth W) (anchors : PacketRegimeWitness C₀)
    (W : PacketRequest m n k b) (within : W.ordinary.larger ⊆ near) (below : BelowCeilings ceiling W)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} {growth : PacketRequest m n k b → ℝ}
    (reply : CarriedForwardReplies V.carrier plan growth) :
    ∃ (jets : ℕ) (back : ℝ), 0 ≤ back ∧ ∀ (Q : PacketRequest m n k b) {ι : Type}
      (A : ControlledPacketTests F b (plan Q).working ι),
      jets ≤ (plan Q).working.jetOrder → jets ≤ (plan Q).working.taylorOrder → back < (plan Q).working.backstep →
      (plan Q).working.ordinary.larger ⊆ W.ordinary.smaller → A.InAngularRooms → V.carrier.Carries A →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - (plan Q).working.backstep)) →
      OrdinaryTaylorControl A (plan Q).working.taylorOrder → ∀ (seed : ∀ i, PacketFlagEvaluation C (A.test i))
      (G : RateThreshold m), CommonFar A G →
      ∃ O : FlagPacketResponse A seed, O.KeepsJoins ∧
        O.family.InAngularRooms ∧ V.carrier.Carries O.family ∧
        Nonempty (OrdinaryTaylorControl O.family (plan Q).working.taylorOrder) ∧
        (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
        (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧ PlannedCuts (plan Q) O ∧
        (∀ L, L.Refines (plan Q).working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
        (∀ i, 9 ≤ (O.family.test i).geometry.bufferPower) ∧
        (∀ i u, (O.family.test i).geometry.commonStart < u → G.Ready (O.family.test i).path u) ∧
        ((∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far) ∧ ResponseSourceLosses O) ∧
        ∃ Θ : RateThreshold m, CommonFar O.family Θ ∧ ∀ i sign (j : Fin m), j.val = 0 → ∀ u,
          (O.family.test i).path.anchor ≤ u → (O.family.test i).workingAnchor ≤ u →
          Θ.Ready (O.family.test i).path u →
          -(min (1 / (O.family.test i).path.rate j u) (depth.value (O.family.test i).path.freeLog u
            (packetRealSourcePath (O.family.test i) u)) / (1 + Real.exp u)) ≤
            ((O.family.test i).geometry.room sign j).lower u := by
  obtain ⟨side₀, lead₀, jets₁, lead0, families⟩ := serve _ below
  obtain ⟨jets₂, reply'⟩ := exists_positiveThinReplyWith S (depth := depth) anchors reply
  obtain ⟨back, back0, replies⟩ := reply' (jets₁ := jets₁) W ⟨side₀, lead₀, lead0, families⟩ within
  exact ⟨max (max jets₂ (2 * jets₁ + 2)) 2, back, back0, replies⟩

#print axioms exists_positiveThinReplyWith
#print axioms exists_positiveThinReply

end Hilbert16.CleanRoom.JointGrowth
