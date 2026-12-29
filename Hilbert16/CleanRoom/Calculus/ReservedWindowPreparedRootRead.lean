import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.TerminalWorkingDonor
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedInputs
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingDonorValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedPool
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.TerminalPreciseWorkingChild
import Hilbert16.CleanRoom.Calculus.TerminalTrackedAdvance
/-! # Receding prepared seeds on the selected datum -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {D : PacketData C} {R W : PacketRequest m n k b} {ι : Type}

/-- Selected cofinal histories with room for a prescribed lead at each
of their certified points. Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:42–77,795–817`. -/
def CofinalWindowSeeds {plan : ∀ L, PlannedPacketRequest C L}
    (supply : PacketAvailability C plan) (rate : ℝ)
    (V : ServedChart C) (near : Set (ComplexSpace n)) (growth : PacketRequest m n k b → ℝ)
    (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (R : PacketRequest m n k b) (width : ℝ) : Prop :=
  ∃ buffer : ℕ,
    ∀ (Lc : ℕ → ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
      (∀ r, ∀ᶠ q in atTop,
        (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max (Lc r) 0) ≤ (z q).re) →
      (∀ G : RateThreshold m, (∀ e ∈ G.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, G.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : SelectedHistoryFamily supply rate R),
        StrictMono ψ ∧ S.Exact ∧ S.family.threshold.ClockFree ∧
        WindowTrackedFamily V near growth S.family S.evaluation ∧
        (∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        (∀ q, (S.family.test q).workingAnchor - R.backstep + Lc q ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q)))
          (S.family.test q) (S.evaluation q) sign j (z (ψ q))

/-- The selected working histories keep the angles, side power and
ordinary strip of their admitted trials. -/
structure PreparedWindowSeedControls (V : ServedChart C) (near : Set (ComplexSpace n))
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ) (sideWeight : ℝ) : Prop where
  angles : ∀ i, (A.test i).geometry.epsilon = R.maximumJoinEpsilon
  power : ∀ i, (A.test i).geometry.sidePower = V.power
  side : ∀ i, (A.test i).geometry.sideWeight ≤ sideWeight
  strip : ∃ (O : StripTests n b ℕ) (box : Set (ComplexSpace n)),
    WindowTrackedPath V near A O box ∧ box ⊆ R.ordinary.larger

/-- Selected cofinal histories with prescribed geometry and a fitted strip. Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:42–77,795–817`. -/
def CofinalWindowSeedsWithControls {plan : ∀ L, PlannedPacketRequest C L}
    (supply : PacketAvailability C plan) (rate : ℝ)
    (V : ServedChart C) (near : Set (ComplexSpace n)) (growth : PacketRequest m n k b → ℝ)
    (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (R : PacketRequest m n k b) (width sideWeight : ℝ)
    (record : SelectedHistoryFamily supply rate R → Prop := fun _ => True) : Prop :=
  ∃ buffer : ℕ,
    ∀ (Lc : ℕ → ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
      (∀ r, ∀ᶠ q in atTop,
        (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max (Lc r) 0) ≤ (z q).re) →
      (∀ G : RateThreshold m, (∀ e ∈ G.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, G.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : SelectedHistoryFamily supply rate R),
        StrictMono ψ ∧ S.Exact ∧ S.family.threshold.ClockFree ∧
        WindowTrackedFamily V near growth S.family S.evaluation ∧
        PreparedWindowSeedControls V near S.family sideWeight ∧
        (∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        (∀ q, (S.family.test q).workingAnchor - R.backstep + Lc q ≤ (z (ψ q)).re) ∧
        (∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q)))
          (S.family.test q) (S.evaluation q) sign j (z (ψ q))) ∧ record S

theorem CofinalWindowSeedsWithControls.withRecord {plan : ∀ L, PlannedPacketRequest C L}
    {supply : PacketAvailability C plan} {rate : ℝ} {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {marks : ι → Bool → Fin m → Tag} {width sideWeight : ℝ}
    {record : SelectedHistoryFamily supply rate R → Prop}
    (sample : CofinalWindowSeedsWithControls supply rate V near growth A marks R width sideWeight)
    (certify : ∀ S : SelectedHistoryFamily supply rate R,
      WindowTrackedFamily V near growth S.family S.evaluation → record S) :
    CofinalWindowSeedsWithControls supply rate V near growth A marks R width sideWeight record := by
  obtain ⟨buffer, points⟩ := sample
  refine ⟨buffer, fun Lc sign j i z room height side past far => ?_⟩
  obtain ⟨ψ, S, mono, exactS, clock, tracked, geometry, bounded, behind, read, _⟩ :=
    points Lc sign j i z room height side past far
  exact ⟨ψ, S, mono, exactS, clock, tracked, geometry, bounded, behind, read, certify S tracked⟩

/-- Transport a selected family between equal rate constants. Its
stored histories, tests and evaluations have the same indices. -/
def _root_.Hilbert16.Blueprint.SelectedHistoryFamily.castRate {plan : ∀ L, PlannedPacketRequest C L}
    {supply : PacketAvailability C plan} {old rate : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily supply old R) (equal : old = rate) : SelectedHistoryFamily supply rate R :=
  equal ▸ S

@[simp] theorem _root_.Hilbert16.Blueprint.SelectedHistoryFamily.castRate_history {plan : ∀ L, PlannedPacketRequest C L}
    {supply : PacketAvailability C plan} {old rate : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily supply old R) (equal : old = rate) : (S.castRate equal).history = S.history := by
  subst rate
  rfl

theorem CofinalWindowSeedsWithControls.ofRateEq {plan : ∀ L, PlannedPacketRequest C L}
    {supply : PacketAvailability C plan} {old rate : ℝ} {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {marks : ι → Bool → Fin m → Tag} {width sideWeight : ℝ}
    {record : SelectedHistoryFamily supply rate R → Prop} (equal : rate = old)
    (sample : CofinalWindowSeedsWithControls supply old V near growth A marks R width sideWeight
      (fun S => record (S.castRate equal.symm))) :
    CofinalWindowSeedsWithControls supply rate V near growth A marks R width sideWeight record := by
  subst old
  exact sample

private theorem CofinalWindowSeedsWithControls.congr {plan plan' : ∀ L, PlannedPacketRequest C L}
    {supply : PacketAvailability C plan} {supply' : PacketAvailability C plan'} {rate rate' : ℝ}
    {A : ControlledPacketTests F b W ι} {marks : ι → Bool → Fin m → Tag} {width sideWeight : ℝ}
    (samePlan : plan = plan') (same : HEq supply supply') (sameRate : rate = rate') :
    CofinalWindowSeedsWithControls supply rate V near growth A marks R width sideWeight →
      CofinalWindowSeedsWithControls supply' rate' V near growth A marks R width sideWeight := by
  subst plan'
  subst rate'
  have eq := eq_of_heq same
  subst supply'
  exact id

/-- At the prepared answer, the common real pool pays these leads with
the same plan and path supply as the datum. Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:42–77,795–817`. -/
theorem cofinalWindowSeedsWithControls_of_preparedRealPool
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (roomsService : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, roomsService.Below (P.admission a)) (a : P.Answer)
    {depth : RayDepth V.chart} {side lead : ℝ} {jets : ℕ}
    (service : WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.admission a) side lead)
    (lead0 : 0 ≤ lead) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (roomWithin : (P.admission a).ordinary.larger ⊆ near) (realRoom : RealNeighbourhood V.chart near)
    (outputTaylor : 10 ≤ (P.admission a).taylorOrder)
    (planEq : (fun R => (P.cuts (first R)).plan (paid R)) = D.plan)
    (supplyEq : HEq (P.windowHistoryStates first paid joins roomsService regime within below).availability D.pathSupply)
    (rateEq : D.uniform_forward_anchors.rateConstant = 2) :
    ∃ (need : ℕ) (Dfix : ℝ),
      ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι} {carried : V.Carries A}
        {s : ℝ} {s0 : 0 < s}, WindowLiftReference depth A carried s0 →
        W.ordinary.larger ⊆ (P.admission a).ordinary.smaller → side ≤ W.minimumSideWeight →
        (∀ j, 4 * W.maximumJoinEpsilon j ≤ (P.admission a).maximumJoinEpsilon j) →
        need ≤ W.jetOrder → need ≤ W.taylorOrder → (∀ i, (A.test i).geometry.bufferPower ≤ 8) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
        ∀ marks : ι → Bool → Fin m → Tag, (∀ i, marks i = V.mark (A.test i).path.freeLog) →
        CofinalWindowSeedsWithControls D.pathSupply D.uniform_forward_anchors.rateConstant V near growth A marks
          (P.working a) (s + Dfix) side := by
  obtain ⟨need, Dfix, make⟩ :=
    exists_preparedWindowSeeds_along_realPool_withTrack P first paid joins roomsService regime within below a
      service lead0 backgrounds roomWithin realRoom outputTaylor
  refine ⟨need, Dfix, fun {_W} {_ι} {_A} {_carried} {_s} {_s0} reference fit weight angle jets taylor
    buffer explicit marks lifts => ?_⟩
  apply CofinalWindowSeedsWithControls.congr planEq supplyEq rateEq.symm
  obtain ⟨bound, points⟩ := make reference fit weight angle jets taylor buffer explicit marks lifts
  refine ⟨bound, fun Lc sign j i z room height underSide past far => ?_⟩
  obtain ⟨ψ, S, mono, exactS, _, clock, _, _, tracked, strip, withinBound, controls, behind, _, read, _⟩ :=
    points Lc sign j i z room height underSide past far
  have geometry : PreparedWindowSeedControls V near S.family side :=
    ⟨fun q => (controls q).1, fun q => (controls q).2.1, fun q => (controls q).2.2, strip⟩
  exact ⟨ψ, S, mono, exactS, clock, tracked, geometry, withinBound, behind, read, trivial⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
