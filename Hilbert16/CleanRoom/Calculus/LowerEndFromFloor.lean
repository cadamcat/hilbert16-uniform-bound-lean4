import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutColumns
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
import Hilbert16.CleanRoom.Calculus.LeftSlackSteps
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
/-! # Lower ends a lead before a column from the consecutive floor

On a family whose consecutive gaps are at least one after its common starts, every common far threshold is read a fixed
step before the columns past the working anchors, for a signature with the block shape. Repeating the step, one common
far threshold at a column which lies far enough past the working anchor gives a lower end a lead before the column, past
the cut, where a given common threshold is ready and from one unit before which the free point lies in a far region.
Source: `02-flags.tex:305–336,409–419`; `04-calculus.tex:34–77,223–241,663–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- From the consecutive floor after the common starts: for a common threshold and a lead, one common far threshold and a
distance past the working anchors such that every column which passes it, that far past the working anchor of its
member, has a lower end past the cut and a lead before it, where the threshold is ready and from one unit before which
the free point lies in the far region of a level.
Source: `02-flags.tex:305–336,409–419`; `04-calculus.tex:34–77,223–241,663–713`. -/
theorem exists_lowerEnds_of_floor {S : FlagSequence F} (sat : Saturated S) (A : ControlledPacketTests F b R ι)
    (tuned : ∀ i, TunedFreeRules (A.test i).path)
    (floor : ∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u)
    {level : ℝ} (level0 : 0 ≤ level) {start : RateThreshold m} (common : CommonFar A start) {lead : ℝ}
    (lead0 : 0 ≤ lead) :
    ∃ (H : RateThreshold m) (distance : ℝ), CommonFar A H ∧ 0 ≤ distance ∧ ∀ i u, H.Ready (A.test i).path u →
      (A.test i).workingAnchor + distance ≤ u →
      ∃ lower : ℝ, (A.test i).workingAnchor - R.backstep < lower ∧ start.Ready (A.test i).path lower ∧
        (∀ t, lower - 1 < t → pathFreePoint (A.test i).path t ∈ farFree F level) ∧ lower + lead < u := by
  have shape : LeftSlack.BlockShape F := LeftSlack.blockShape_of_saturated sat
  set c : ℝ := R.backstep / 2 with hc
  have c0 : 0 < c := half_pos R.backstep_positive
  have short : c < R.backstep := half_lt_self R.backstep_positive
  have gaps := LeftSlack.back_consecutive (A := A) shape c0.le short floor
  set N : ℕ := ⌈(lead + 1) / c⌉₊ with hN
  set N' : ℕ := N + ⌈1 / c⌉₊ with hN'
  have stepN : lead + 1 ≤ (N : ℝ) * c := by
    have h := Nat.le_ceil ((lead + 1) / c)
    rw [← hN] at h
    rwa [div_le_iff₀ c0] at h
  have stepOne : 1 ≤ ((⌈1 / c⌉₊ : ℕ) : ℝ) * c := by
    have h := Nat.le_ceil (1 / c)
    rwa [div_le_iff₀ c0] at h
  have stepN' : (N : ℝ) * c + 1 ≤ (N' : ℝ) * c := by
    rw [hN']
    push_cast
    nlinarith
  have Nc0 : 0 ≤ (N : ℝ) * c := mul_nonneg (Nat.cast_nonneg N) c0.le
  obtain ⟨Hs, commonS, backS⟩ := LeftSlack.far_ready_before_steps c0.le short gaps start common N
  obtain ⟨F₁, common₁, inside⟩ := controlledFamily_farFree_closed sat A tuned level0
  obtain ⟨F₂, common₂, ray⟩ := common₁.exists_readyRay A
  obtain ⟨Hf, commonF, backF⟩ := LeftSlack.far_ready_before_steps c0.le short gaps F₂ common₂ N'
  refine ⟨⟨Hs.comparisons ++ Hf.comparisons⟩, (N' : ℝ) * c, commonS.append commonF,
    mul_nonneg (Nat.cast_nonneg N') c0.le, fun i u ready far => ?_⟩
  obtain ⟨readyS, readyF⟩ := (RateThreshold.ready_append Hs Hf).mp ready
  have backstep0 := R.backstep_positive
  refine ⟨u - (N : ℝ) * c, by linarith, backS i u (by linarith) readyS, fun t past => ?_, by linarith⟩
  have readyF₂ := backF i u far readyF
  have cutF : (A.test i).workingAnchor - R.backstep < u - (N' : ℝ) * c := by linarith
  exact inside i t (by linarith) (ray i _ cutF readyF₂ t (by linarith))

/-- From the consecutive floor after the common starts: for a common threshold and a lead, one common far threshold such
that every column at least the lead and six past the cut of its member has a lower end past the cut and the lead before
it, where the threshold is ready and from one unit before which the free point lies in the far region of a level. The
steps are at most one and shorter than the backstep, so the length reads only the lead, not the backstep.
Source: `02-flags.tex:305–336,409–419`; `03-separation.tex:1376–1394`; `04-calculus.tex:34–77,223–241,663–713`. -/
theorem exists_lowerEnds_from_cut {S : FlagSequence F} (sat : Saturated S) (A : ControlledPacketTests F b R ι)
    (tuned : ∀ i, TunedFreeRules (A.test i).path)
    (floor : ∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u)
    {level : ℝ} (level0 : 0 ≤ level) {start : RateThreshold m} (common : CommonFar A start) {lead : ℝ}
    (lead0 : 0 ≤ lead) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i u, H.Ready (A.test i).path u →
      (A.test i).workingAnchor - R.backstep + (lead + 6) ≤ u →
      ∃ lower : ℝ, (A.test i).workingAnchor - R.backstep < lower ∧ start.Ready (A.test i).path lower ∧
        (∀ t, lower - 1 < t → pathFreePoint (A.test i).path t ∈ farFree F level) ∧ lower + lead < u := by
  have shape : LeftSlack.BlockShape F := LeftSlack.blockShape_of_saturated sat
  set c : ℝ := min (R.backstep / 2) 1 with hc
  have c0 : 0 < c := lt_min (half_pos R.backstep_positive) one_pos
  have c1 : c ≤ 1 := min_le_right _ _
  have short : c < R.backstep := (min_le_left _ _).trans_lt (half_lt_self R.backstep_positive)
  have gaps := LeftSlack.back_consecutive (A := A) shape c0.le short floor
  set N : ℕ := ⌈(lead + 1) / c⌉₊ with hN
  set N' : ℕ := N + ⌈1 / c⌉₊ with hN'
  have stepN : lead + 1 ≤ (N : ℝ) * c := by
    have h := Nat.le_ceil ((lead + 1) / c)
    rw [← hN] at h
    rwa [div_le_iff₀ c0] at h
  have stepOne : 1 ≤ ((⌈1 / c⌉₊ : ℕ) : ℝ) * c := by
    have h := Nat.le_ceil (1 / c)
    rwa [div_le_iff₀ c0] at h
  have upN : (N : ℝ) * c < lead + 2 := by
    have h := Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ lead + 1) c0.le)
    rw [← hN] at h
    have h' := mul_lt_mul_of_pos_right h c0
    rw [add_mul, div_mul_cancel₀ _ c0.ne', one_mul] at h'
    linarith
  have upOne : ((⌈1 / c⌉₊ : ℕ) : ℝ) * c < 2 := by
    have h := Nat.ceil_lt_add_one (div_nonneg zero_le_one c0.le : (0 : ℝ) ≤ 1 / c)
    have h' := mul_lt_mul_of_pos_right h c0
    rw [add_mul, div_mul_cancel₀ _ c0.ne', one_mul] at h'
    linarith
  have castN' : (N' : ℝ) * c = (N : ℝ) * c + ((⌈1 / c⌉₊ : ℕ) : ℝ) * c := by
    rw [hN']
    push_cast
    ring
  obtain ⟨Hs, commonS, backS⟩ := LeftSlack.far_ready_before_steps_cut c0.le short gaps start common N
  obtain ⟨F₁, common₁, inside⟩ := controlledFamily_farFree_closed sat A tuned level0
  obtain ⟨F₂, common₂, ray⟩ := common₁.exists_readyRay A
  obtain ⟨Hf, commonF, backF⟩ := LeftSlack.far_ready_before_steps_cut c0.le short gaps F₂ common₂ N'
  refine ⟨⟨Hs.comparisons ++ Hf.comparisons⟩, commonS.append commonF, fun i u ready far => ?_⟩
  obtain ⟨readyS, readyF⟩ := (RateThreshold.ready_append Hs Hf).mp ready
  have cutEq := (A.test i).geometry_backstep
  refine ⟨u - (N : ℝ) * c, by linarith, backS i u (by linarith) readyS, fun t past => ?_, by linarith⟩
  have readyF₂ := backF i u (by linarith) readyF
  have cutF : (A.test i).workingAnchor - R.backstep < u - (N' : ℝ) * c := by linarith
  exact inside i t (by linarith) (ray i _ cutF readyF₂ t (by linarith))

#print axioms exists_lowerEnds_of_floor
#print axioms exists_lowerEnds_from_cut

end Hilbert16.CleanRoom
