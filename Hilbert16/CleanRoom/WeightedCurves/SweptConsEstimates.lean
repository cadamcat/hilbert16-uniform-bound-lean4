import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.ColumnLaw
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.WeightedCurves.CarriedSweepColumns
/-! # Joint cutoff estimates at a swept column

The two original estimates keep their evaluations and thresholds. A
column safe for both is chosen within the ready interval using the
short windows of their common sweeps.
Source: `03-separation.tex:149–205`; `04-calculus.tex:101–127,223–241,407–429`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k u : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {ι : Type} {W : ListRequest m n k u b}
  {A : ControlledPacketTests F b W.controls ι} {L : Fin u → FrameAtom C}
  {Z : FrameAtom C} {J : PacketRequest m n k b}
  {E : ∀ i, PacketEvaluation Z.core ((A.withItems J).test i)} {V : ServedChart C}

/-- The selected short windows pay a common safe column of the old
estimates and the new packet. The combined threshold contains the
native estimates, the comparison floor of the union and the old
good-window gate. -/
def OwnEstimates.consSwept (B : OwnEstimates W A L) (D : DifferentiatedPacketBounds (A.withItems J) E)
    (rates : CommonFar A A.threshold) (names : ∀ d ∈ D.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1)
    (cutoffs : ∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none)
    (control : NumericalChartFrameCrossControl (A.withItems J) D) (angular : A.InAngularRooms)
    (old new : GoodSweeps V.chart) (δ : ℝ) (H₀ H : RateThreshold m)
    (common₀ : CommonFar A H₀) (common : CommonFar A H)
    (columns : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), H.Ready (A.test i).path u) →
      ∃ u ∈ Icc a (a + W.controls.safeIntervalLength),
        GoodWindows (A.test i) W.controls.collarWindowConstant
          (Icc (u - W.controls.safeIntervalLength / 3) (u + W.controls.safeIntervalLength / 3))
          (packetRealSourcePath (A.test i)) ((old.append new).sets δ) u)
    (oldSafe : ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A H₀ i u →
      GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - W.controls.safeIntervalLength / 3) (u + W.controls.safeIntervalLength / 3))
        (packetRealSourcePath (A.test i)) (old.sets δ) u →
      SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant u)
    (newSafe : ∀ i (u : ℝ), (A.test i).geometry.commonStart < u → D.threshold.Ready (A.test i).path u →
      GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - W.controls.safeIntervalLength / 3) (u + W.controls.safeIntervalLength / 3))
        (packetRealSourcePath (A.test i)) (new.sets δ) u → SafeColumn (E i) D.threshold D.constant u) :
    OwnEstimates (⟨W.controls, Fin.cons J W.items⟩ : ListRequest m n k (u + 1) b) A
      (Fin.cons Z L : Fin (u + 1) → FrameAtom C) := by
  let threshold : RateThreshold m := ⟨B.threshold.comparisons ++
    (D.threshold.comparisons ++ (A.threshold.comparisons ++ (H₀.comparisons ++ H.comparisons)))⟩
  have numericalB : CommonFar A B.threshold := fun d hd => by
    obtain ⟨t, ht, same⟩ := B.threshold_expressions d hd
    exact same ▸ rates t ht
  have numericalD : CommonFar A D.threshold := fun d hd => by
    obtain ⟨t, ht, same⟩ := names d hd
    exact same ▸ rates t ht
  have numerical : CommonFar A threshold :=
    numericalB.append (numericalD.append (rates.append (common₀.append common)))
  have oldInside : B.threshold.comparisons ⊆ threshold.comparisons := fun _ h => List.mem_append_left _ h
  have newInside : D.threshold.comparisons ⊆ threshold.comparisons := fun _ h =>
    List.mem_append_right _ (List.mem_append_left _ h)
  refine B.consOwnWithColumns D rates cutoffs threshold numerical oldInside newInside ?_
    (NumericalChartFrameCrossControl.cutoffControl control)
    (ownCrossLosses Z B J D rates angular names cutoffs control)
  intro i a start ready
  have read i x (h : threshold.Ready (A.test i).path x) :
      D.threshold.Ready (A.test i).path x ∧ A.threshold.Ready (A.test i).path x ∧
        H₀.Ready (A.test i).path x ∧ H.Ready (A.test i).path x := by
    exact ⟨fun d hd => h d (newInside hd),
      fun d hd => h d (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hd))),
      fun d hd => h d (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hd)))),
      fun d hd => h d (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hd))))⟩
  obtain ⟨x, hit, good⟩ := columns i a start fun x hx => (read i x (ready x hx)).2.2.2
  have after := start.trans_le hit.1
  obtain ⟨newReady, familyReady, oldReady, _⟩ := read i x (ready x hit)
  have oldTarget : ForwardTarget A H₀ i (x : ℂ) :=
    ⟨((A.test i).geometry_backstep.symm.trans_lt after).le, (RateThreshold.Ready.rateReady familyReady), oldReady⟩
  refine ⟨x, hit, newSafe i x after newReady (good.mono fun j => ?_),
    fun e => oldSafe e i x after oldTarget (good.mono fun j => ?_)⟩
  · rw [GoodSweeps.sets_append]
    exact inter_subset_right
  · rw [GoodSweeps.sets_append]
    exact inter_subset_left

end Hilbert16.CleanRoom.JointGrowth
