import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
/-! # Band reads at anchor-window trials -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

def JointWindowBandReadsIn (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (K : Fin s → PacketCore Tag F n b) (R : PacketRequest m n k b) (side back : ℝ) (join : Fin m → ℝ) (jets : ℕ)
    (room : Set (ComplexSpace n)) (lead : ℝ) : Prop :=
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, R₁.maximumJoinEpsilon j ≤ join j) → jets ≤ R₁.jetOrder →
        jets ≤ R₁.taylorOrder → R₁.backstep < R.backstep → A.InAngularRooms →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ {near : Set (ComplexSpace n)} (X : WindowFrameTrials C near order A), X.box ⊆ room →
          ∃ (start : RateThreshold m) (M p : ℝ), CommonFar A start ∧ 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i, far.Ready (A.test i).path (X.point i).re →
              ∀ step : ℝ, back ≤ step → X.LeadsBy start step i →
              (∀ sign, mark (A.test i).path.freeLog sign C.firstBand =
                C.realLift (freePathInput (A.test i).path (X.tests.reference i) (X.point i).re)) ∧
              (X.start i + lead < (X.point i).re →
                ∀ e,
                ∃ r : RepresentativeAt ((K e).raw (X.sign i) ⟨(X.band i).castSucc, 0⟩)
                    (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
                  BandRead (K e) R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re) r ∧
                  (((A.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
                      ((A.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re <
                        signedHeight (X.sign i) (X.point i) →
                    BandSeam (K e) R (ε * Real.exp (-weight * (A.test i).path.referenceLog (X.band i) (X.point i).re))
                      (mark (A.test i).path.freeLog) r ∧ OwnSeam C (K e) R M p (mark (A.test i).path.freeLog) r))

/-- Finitely many scalars, each read in its own room at the points of all trials, are read together in the meet of
the rooms with the room of the first band: the thresholds of the starts are joined and the leads added.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–122,494–605,795–855`. -/
theorem JointGrowth.WindowServesRequestAt.bandReads_at {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (K : Fin s → PacketCore Tag F n b) (R : PacketRequest m n k b) {near₀ : Set (ComplexSpace n)}
    {jets₀ : ℕ} {side₀ lead₀ : ℝ} (lead₀0 : 0 ≤ lead₀)
    (families₀ : JointGrowth.WindowServesRequestAt C mark order power near₀ jets₀ (jointReadRequest R) side₀ lead₀)
    {room : Fin s → Set (ComplexSpace n)} (jets : Fin s → ℕ) (lead : Fin s → ℝ) (lead0 : ∀ e, 0 ≤ lead e)
    (back : Fin s → ℝ) (back0 : ∀ e, 0 ≤ back e)
    (single : ∀ e, ∃ (side : ℝ) (join : Fin m → ℝ),
      (∀ j, 0 < join j ∧ (j ∈ R.retainedJoins → R.maximumJoinEpsilon j ≤ 16 * join j)) ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, R₁.maximumJoinEpsilon j ≤ join j) → jets e ≤ R₁.jetOrder →
        jets e ≤ R₁.taylorOrder → R₁.backstep < R.backstep → A.InAngularRooms →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ {near : Set (ComplexSpace n)} (X : WindowFrameTrials C near order A), X.box ⊆ room e →
          ∃ (start : RateThreshold m) (M p : ℝ), CommonFar A start ∧ 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i, far.Ready (A.test i).path (X.point i).re →
              ∀ step : ℝ, back e ≤ step → X.LeadsBy start step i →
              X.start i + lead e < (X.point i).re →
              ∃ r : RepresentativeAt ((K e).raw (X.sign i) ⟨(X.band i).castSucc, 0⟩)
                  (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
                BandRead (K e) R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re) r ∧
                (((A.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
                    ((A.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re <
                      signedHeight (X.sign i) (X.point i) →
                  BandSeam (K e) R (ε * Real.exp (-weight * (A.test i).path.referenceLog (X.band i) (X.point i).re))
                    (mark (A.test i).path.freeLog) r ∧ OwnSeam C (K e) R M p (mark (A.test i).path.freeLog) r)) :
    ∃ (side : ℝ) (join : Fin m → ℝ),
      (∀ j, 0 < join j ∧ (j ∈ R.retainedJoins → R.maximumJoinEpsilon j ≤ 16 * join j)) ∧
      JointWindowBandReadsIn C mark order power K R side (∑ e, back e + lead₀) join (jets₀ + ∑ e, jets e)
        (((jointReadRequest R).ordinary.larger ∩ near₀) ∩ ⋂ e, room e) (∑ e, lead e) := by
  classical
  choose side join positive reads using single
  let all : Finset (Fin s) := Finset.univ
  have sumLe {f : Fin s → ℝ} (nonneg : ∀ e, 0 ≤ f e) (e : Fin s) : f e ≤ ∑ e, f e :=
    Finset.single_le_sum (fun e _ => nonneg e) (Finset.mem_univ e)
  -- a positive number below finitely many positive ones
  have low (x₀ : ℝ) (f : Fin s → ℝ) (h₀ : 0 < x₀) (h : ∀ e, 0 < f e) : ∃ x : ℝ, 0 < x ∧ x ≤ x₀ ∧ ∀ e, x ≤ f e := by
    have small : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ x₀ ∧ ∀ e, x ≤ f e :=
      nhdsWithin_le_nhds ((eventually_le_nhds h₀).and (eventually_all.mpr fun e => eventually_le_nhds (h e)))
    obtain ⟨x, hx, here⟩ := (small.and self_mem_nhdsWithin).exists
    exact ⟨x, here, hx⟩
  let J (j : Fin m) : ℝ := all.fold min (R.maximumJoinEpsilon j / 4) fun e => join e j
  have J0 (j : Fin m) : 0 < J j ∧ (j ∈ R.retainedJoins → R.maximumJoinEpsilon j ≤ 16 * J j) := by
    refine ⟨(Finset.lt_fold_min _).mpr ⟨div_pos (R.maximumJoinEpsilon_positive j) four_pos, fun e _ => (positive e j).1⟩,
      fun h => ?_⟩
    have least : R.maximumJoinEpsilon j / 16 ≤ J j :=
      (Finset.le_fold_min _).mpr ⟨by linarith [R.maximumJoinEpsilon_positive j], fun e _ => by linarith [(positive e j).2 h]⟩
    linarith
  have Jle₀ (j : Fin m) : J j ≤ R.maximumJoinEpsilon j / 4 := (Finset.fold_min_le _).mpr (Or.inl le_rfl)
  have Jle (j : Fin m) (e : Fin s) : J j ≤ join e j := (Finset.fold_min_le _).mpr (Or.inr ⟨e, Finset.mem_univ e, le_rfl⟩)
  refine ⟨|side₀| + ∑ e, |side e|, J, J0, ?_⟩
  intro n₁ b₁ R₁ ι A weight joins jet taylor shorter angular tuned explicit inner less powers near X fit
  have jetsLe (e : Fin s) : jets e ≤ jets₀ + ∑ e, jets e :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans (Nat.le_add_left _ _)
  have sums : 0 ≤ ∑ e, |side e| := Finset.sum_nonneg fun e _ => abs_nonneg _
  have sideLe (e : Fin s) : side e ≤ |side₀| + ∑ e, |side e| :=
    (le_abs_self _).trans ((sumLe (f := fun e => |side e|) (fun e => abs_nonneg _) e).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨far₀, common₀, admits₀⟩ := families₀ A ((le_abs_self _).trans ((le_add_of_nonneg_right sums).trans weight))
    (fun j => by change _ ≤ R.maximumJoinEpsilon j; linarith [(joins j).trans (Jle₀ j)]) ((Nat.le_add_right _ _).trans jet) ((Nat.le_add_right _ _).trans taylor)
    shorter angular explicit inner less powers X (fit.trans (inter_subset_left.trans inter_subset_right))
    (fit.trans (inter_subset_left.trans inter_subset_left))
  choose start M p commonStart M0 p0 final using fun e => reads e A ((sideLe e).trans weight)
    (fun j => (joins j).trans (Jle j e)) ((jetsLe e).trans jet) ((jetsLe e).trans taylor) shorter angular tuned explicit inner less
    powers X (fit.trans (inter_subset_right.trans (iInter_subset _ e)))
  obtain ⟨first, commonFirst, useStart⟩ := exists_commonFar_finite A start commonStart
  have boundPositive : 0 < 1 + ∑ e, M e := by
    have := Finset.sum_nonneg fun e (_ : e ∈ (Finset.univ : Finset (Fin s))) => (M0 e).le
    linarith
  have Mle (e : Fin s) : M e ≤ 1 + ∑ e, M e :=
    (sumLe (fun e => (M0 e).le) e).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨c, c0, _, slower⟩ := low 1 p one_pos p0
  refine ⟨⟨far₀.comparisons ++ first.comparisons⟩, 1 + ∑ e, M e, c,
    common₀.append commonFirst, boundPositive, c0, fun weight ε hε => ?_⟩
  choose far common read using fun e => final e weight ε hε
  obtain ⟨H, commonH, use⟩ := exists_commonFar_finite A (fun e : Option (Fin s) => e.elim far₀ far)
    (fun e => by cases e with
      | none => exact common₀
      | some e => exact common e)
  refine ⟨H, commonH, fun i ready step le leads => ⟨fun sign => ?_, fun before e => ?_⟩⟩
  · have backs : 0 ≤ ∑ e, back e := Finset.sum_nonneg fun e _ => back0 e
    obtain ⟨S⟩ := admits₀ Unit (fun _ => i) fun _ =>
      WindowFrameTrials.ServedWith.of_leads (use none _ _ ready) (by linarith) (leads.weaken fun e he => List.mem_append_left _ he)
    exact S.firstBand_mark () sign
  · have leadLe : lead e ≤ ∑ e, lead e := sumLe lead0 e
    have le' : ∑ e, back e ≤ step := by linarith
    obtain ⟨r, good, seam⟩ := read e i (use (some e) _ _ ready) step ((sumLe back0 e).trans le')
      ((leads.weaken fun e he => List.mem_append_right _ he).mono (useStart e)) (by linarith)
    exact ⟨r, good.weaken (Mle e), fun high => ⟨(seam high).1, (seam high).2.weaken (M0 e).le (Mle e) (slower e)⟩⟩

end Hilbert16.CleanRoom
