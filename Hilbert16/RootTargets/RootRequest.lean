import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.PacketRequestWitness
/-
An empty-join request that asks for both root labels.

Joins cannot be deleted by a refinement, and a root prefix admits no retained
join. The request below keeps the empty join list and names the root label
on each side. It also asks for the empty jet and every first-order jet, as a
quantitative control requires of its request. Its ordinary room is an
existing finite room at the same germ. Its jet order is two, so every test
of the working request has a second-order angular jet.
Source: 03-separation.tex:89–112,114–120,1211–1224.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

variable {m k : ℕ}

/-- Both lateral root labels. -/
def rootLabels (m : ℕ) : Finset (Bool × PacketLabel m) :=
  haveI : DecidableEq (Bool × PacketLabel m) := Classical.decEq _
  {(true, PacketLabel.root m), (false, PacketLabel.root m)}

theorem rootLabels_mem (m : ℕ) (sign : Bool) :
    (sign, PacketLabel.root m) ∈ rootLabels m := by
  classical
  cases sign <;> simp [rootLabels]

/-- The empty jet and every first-order jet. -/
def rootDerivativeWords (d : ℕ) : Finset (List (ComplexDerivativeSlot d)) :=
  insert [] (Finset.univ.image (fun slot : ComplexDerivativeSlot d => [slot]))

theorem rootDerivativeWords_zeroth (d : ℕ) : [] ∈ rootDerivativeWords d := by
  simp [rootDerivativeWords]

theorem rootDerivativeWords_first (d : ℕ) (slot : ComplexDerivativeSlot d) :
    [slot] ∈ rootDerivativeWords d := by
  simp [rootDerivativeWords]

/-- The root words (the value and every first derivative) are closed under subwords. -/
theorem rootDerivativeWords_sublistClosed (d : ℕ) :
    Hilbert16.Blueprint.SublistClosed (rootDerivativeWords d) := by
  intro w hw v hv
  simp only [rootDerivativeWords, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and] at hw
  rcases hw with rfl | ⟨slot, rfl⟩
  · rw [List.sublist_nil.mp hv]
    exact rootDerivativeWords_zeroth d
  · rcases List.sublist_singleton.mp hv with rfl | rfl
    · exact rootDerivativeWords_zeroth d
    · exact rootDerivativeWords_first d slot

/-- A dependent node and the first index at which its coefficient is positive. -/
def leadingPair (F : FlagSignature m k) (r child : Fin m) : Prop :=
  r ∉ Set.range F.freeNode ∧ r < child ∧ 0 < F.coefficient r child ∧
    ∀ l, l < child → F.coefficient r l = 0

noncomputable instance leadingPair.decidable (F : FlagSignature m k) (r child : Fin m) :
    Decidable (leadingPair F r child) :=
  Classical.propDecidable _

/-- The side weight that makes the leading-buffer inequality an equality. -/
noncomputable def leadingBufferRatio (F : FlagSignature m k) (r child : Fin m) : ℝ :=
  2 * (1 + ∑ l, |F.coefficient r l|) / F.coefficient r child

/-- One side weight large enough for every leading pair of this signature.
The empty maximum is two, which is the side weight already required of a
geometry. -/
noncomputable def leadingSideWeight (F : FlagSignature m k) : ℝ :=
  max 2 <|
    ((Finset.univ : Finset (Fin m × Fin m)).image fun p =>
      if leadingPair F p.1 p.2 then leadingBufferRatio F p.1 p.2 else 0).sum
      (fun x => x)

theorem leadingSideWeight_two_le (F : FlagSignature m k) : 2 ≤ leadingSideWeight F :=
  le_max_left _ _

/-- A finite request with no retained join and both root labels.
Its minimum side weight meets every leading pair of the signature.
The backstep dominates `log 4` plus the safe-interval length, so the
single-band weak column gap holds on every planned working refinement. -/
def emptyJoinRootRequest (F : FlagSignature m k) {n : ℕ} (b : Space n) :
    PacketRequest m n k b :=
  let R0 := Classical.choice (Hilbert16.ExactZeroCharts.packet_request_nonempty m n k b)
  { labels := rootLabels m
    retainedJoins := ∅
    domainUses := []
    minimumSideWeight := max R0.minimumSideWeight (leadingSideWeight F)
    minimumSideWeight_positive :=
      lt_of_lt_of_le R0.minimumSideWeight_positive (le_max_left _ _)
    maximumJoinEpsilon := R0.maximumJoinEpsilon
    maximumJoinEpsilon_positive := R0.maximumJoinEpsilon_positive
    derivatives := rootDerivativeWords (n + k)
    derivatives_sublist := rootDerivativeWords_sublistClosed (n + k)
    transitions := []
    normalizations := ∅
    jetOrder := 2
    taylorOrder := 0
    backstep := 10
    backstep_positive := by norm_num
    angularBufferPowers := []
    safeIntervalLength := 1
    safeIntervalLength_positive := by norm_num
    collarWindowConstant := R0.collarWindowConstant
    collarWindowConstant_positive := R0.collarWindowConstant_positive
    ordinary := R0.ordinary }

theorem emptyJoinRootRequest_joins (F : FlagSignature m k) {n : ℕ} (b : Space n) :
    (emptyJoinRootRequest F b).retainedJoins = ∅ := rfl

theorem emptyJoinRootRequest_label (F : FlagSignature m k) {n : ℕ} (b : Space n)
    (sign : Bool) :
    (sign, PacketLabel.root m) ∈ (emptyJoinRootRequest F b).labels :=
  rootLabels_mem m sign

theorem emptyJoinRootRequest_sideWeight (F : FlagSignature m k) {n : ℕ} (b : Space n) :
    leadingSideWeight F ≤ (emptyJoinRootRequest F b).minimumSideWeight :=
  le_max_right _ _

variable {Tag : Type} {n : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The root backstep, fixed before any family: the old backstep `10`, the
safe search length `1`, and the reduction length `rateConstant · log 4` of the
packet data's request-independent real rate constant.
Source: 03-separation.tex:1378–1395; 02-flags.tex:382–387. -/
def rootBackstep (D : PacketData C) : ℝ :=
  11 + D.uniform_forward_anchors.rateConstant * Real.log 4

theorem emptyJoinRootRequest_backstep_le (D : PacketData C) :
    (emptyJoinRootRequest F b).backstep ≤ rootBackstep D := by
  have hK := D.uniform_forward_anchors.rateConstant_positive
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hm : 0 ≤ D.uniform_forward_anchors.rateConstant * Real.log 4 := mul_nonneg hK.le hl
  change (10 : ℝ) ≤ 11 + D.uniform_forward_anchors.rateConstant * Real.log 4
  linarith

/-- The empty-join root request with its backstep fixed in advance. Only the
backstep differs from `emptyJoinRootRequest`.
Source: 03-separation.tex:91–112,1335–1395; 04-calculus.tex:36–52. -/
def rootRequest (D : PacketData C) : PacketRequest m n k b :=
  (emptyJoinRootRequest F b).withBackstep (rootBackstep D)
    (emptyJoinRootRequest_backstep_le D)

/-- The planned root working request clears the reduction length and the safe
search length: `rateConstant · log 4 + safeIntervalLength ≤ backstep`. -/
theorem rootRequest_working_gap (D : PacketData C) :
    D.uniform_forward_anchors.rateConstant * Real.log 4 +
        (D.plan (rootRequest D)).working.safeIntervalLength ≤
      (D.plan (rootRequest D)).working.backstep := by
  have hlen : (D.plan (rootRequest D)).working.safeIntervalLength ≤ 1 :=
    (D.plan (rootRequest D)).safe_interval
  have hback : rootBackstep D ≤ (D.plan (rootRequest D)).working.backstep :=
    (D.plan (rootRequest D)).refines.2.2.2.2.2.2.2.2.2.2.1
  unfold rootBackstep at hback
  linarith

/-- The planned root working request also leaves one spare unit before the safe
search: `rateConstant · log 4 + safeIntervalLength + 1 ≤ backstep`. -/
theorem rootRequest_working_gap_unit (D : PacketData C) :
    D.uniform_forward_anchors.rateConstant * Real.log 4 +
        (D.plan (rootRequest D)).working.safeIntervalLength + 1 ≤
      (D.plan (rootRequest D)).working.backstep := by
  have hlen : (D.plan (rootRequest D)).working.safeIntervalLength ≤ 1 :=
    (D.plan (rootRequest D)).safe_interval
  have hback : rootBackstep D ≤ (D.plan (rootRequest D)).working.backstep :=
    (D.plan (rootRequest D)).refines.2.2.2.2.2.2.2.2.2.2.1
  unfold rootBackstep at hback
  linarith

/-- The planned working request keeps the empty join list. -/
theorem emptyJoinRoot_working_joins (D : PacketData C) :
    (D.plan (rootRequest D)).working.retainedJoins = ∅ := by
  rw [D.availability.initial_joins]
  exact emptyJoinRootRequest_joins F b

/-- The planned working request still asks for each root label. -/
theorem emptyJoinRoot_working_label (D : PacketData C) (sign : Bool) :
    (sign, PacketLabel.root m) ∈
      (D.plan (rootRequest D)).working.labels :=
  (D.plan (rootRequest D)).refines.1
    (emptyJoinRootRequest_label F b sign)

/-- The planned working request asks for the empty jet. -/
theorem emptyJoinRoot_working_zeroth (D : PacketData C) :
    [] ∈ (D.plan (rootRequest D)).working.derivatives :=
  (D.plan (rootRequest D)).refines.2.2.1
    (rootDerivativeWords_zeroth (n + k))

/-- The planned working request asks for every first-order jet. -/
theorem emptyJoinRoot_working_first (D : PacketData C)
    (slot : ComplexDerivativeSlot (n + k)) :
    [slot] ∈ (D.plan (rootRequest D)).working.derivatives :=
  (D.plan (rootRequest D)).refines.2.2.1
    (rootDerivativeWords_first (n + k) slot)

/-- The planned working request has jet order at least two. -/
theorem emptyJoinRoot_working_jetOrder (D : PacketData C) :
    2 ≤ (D.plan (rootRequest D)).working.jetOrder :=
  (D.plan (rootRequest D)).refines.2.2.2.2.2.2.2.2.1

/-- Every test on that working request has a second-order angular jet. -/
theorem emptyJoinRoot_test_second_order {ι : Type} (D : PacketData C)
    (A : ControlledPacketTests F b (D.plan (rootRequest D)).working ι)
    (i : ι) : 2 ≤ (A.test i).geometry.jetOrder := by
  have hjet := emptyJoinRoot_working_jetOrder (C := C) (m := m) (n := n) (k := k) (b := b) D
  have horder := (A.test i).geometry_order
  exact le_trans (le_trans hjet (Nat.le_add_right _ _)) horder

/-- The logarithm of four is at most three. -/
theorem real_log_four_le_three : Real.log 4 ≤ 3 := by
  have h := Real.add_one_le_exp (Real.log 4)
  rw [Real.exp_log (by norm_num)] at h
  linarith

/-- The planned empty-join working request satisfies the numeric weak gap,
so the single-band reference reduction applies on every refinement. -/
theorem emptyJoinRoot_working_weak_gap (D : PacketData C) :
    Real.log 4 + (D.plan (rootRequest D)).working.safeIntervalLength ≤
      (D.plan (rootRequest D)).working.backstep := by
  have hlen : (D.plan (rootRequest D)).working.safeIntervalLength ≤ 1 :=
    (D.plan (rootRequest D)).safe_interval
  have hback : rootBackstep D ≤ (D.plan (rootRequest D)).working.backstep :=
    (D.plan (rootRequest D)).refines.2.2.2.2.2.2.2.2.2.2.1
  have hK := D.uniform_forward_anchors.rateConstant_positive
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hm : 0 ≤ D.uniform_forward_anchors.rateConstant * Real.log 4 := mul_nonneg hK.le hl
  unfold rootBackstep at hback
  linarith [real_log_four_le_three, hlen, hback]

/-- The planned working request meets the leading side weight. -/
theorem emptyJoinRoot_working_sideWeight (D : PacketData C) :
    leadingSideWeight F ≤
      (D.plan (rootRequest D)).working.minimumSideWeight :=
  (emptyJoinRootRequest_sideWeight F b).trans
    (D.plan (rootRequest D)).refines.2.2.2.2.1

/-- A side weight at least `leadingSideWeight` satisfies the leading-buffer
inequality at every leading pair. -/
theorem leading_buffer_of_sideWeight (F : FlagSignature m k) {P : FreePath F}
    (G : AngularGeometry P) (hW : leadingSideWeight F ≤ G.sideWeight)
    (r child : Fin m) (hfree : r ∉ Set.range F.freeNode) (hlt : r < child)
    (hpos : 0 < F.coefficient r child)
    (hzero : ∀ l, l < child → F.coefficient r l = 0) :
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      G.sideWeight * F.coefficient r child := by
  let ratios := ((Finset.univ : Finset (Fin m × Fin m)).image fun p =>
    if leadingPair F p.1 p.2 then leadingBufferRatio F p.1 p.2 else 0)
  have hpair : leadingPair F r child := ⟨hfree, hlt, hpos, hzero⟩
  have hmem : leadingBufferRatio F r child ∈ ratios := by
    have hraw :
        (if leadingPair F r child then leadingBufferRatio F r child else 0) ∈ ratios :=
      Finset.mem_image.mpr ⟨(r, child), Finset.mem_univ _, rfl⟩
    simpa [hpair] using hraw
  have hnn : ∀ x ∈ ratios, 0 ≤ x := by
    intro x hx
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hx
    rw [← hp]
    by_cases hpair' : leadingPair F p.1 p.2
    · simp only [hpair', ite_true]
      exact div_nonneg
        (mul_nonneg (by norm_num)
          (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
        hpair'.2.2.1.le
    · simp only [hpair', ite_false]
      exact le_rfl
  have hsingle : leadingBufferRatio F r child ≤ ratios.sum (fun x => x) :=
    Finset.single_le_sum hnn hmem
  have hle : leadingBufferRatio F r child ≤ leadingSideWeight F :=
    hsingle.trans (le_max_right _ _)
  rw [leadingBufferRatio, div_le_iff₀ hpos] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right hW hpos.le)

/-- Every test of the empty-join working request satisfies the leading buffer. -/
theorem emptyJoinRoot_test_leading_buffer {ι : Type} (D : PacketData C)
    (A : ControlledPacketTests F b (D.plan (rootRequest D)).working ι)
    (i : ι) (r child : Fin m) (hfree : r ∉ Set.range F.freeNode) (hlt : r < child)
    (hpos : 0 < F.coefficient r child)
    (hzero : ∀ l, l < child → F.coefficient r l = 0) :
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      (A.test i).geometry.sideWeight * F.coefficient r child :=
  leading_buffer_of_sideWeight F (A.test i).geometry
    ((emptyJoinRoot_working_sideWeight D).trans (A.test i).side_weight_guard)
    r child hfree hlt hpos hzero

#print axioms rootLabels_mem
#print axioms rootDerivativeWords_zeroth
#print axioms rootDerivativeWords_first
#print axioms emptyJoinRootRequest_joins
#print axioms emptyJoinRootRequest_label
#print axioms emptyJoinRoot_working_joins
#print axioms emptyJoinRoot_working_label
#print axioms emptyJoinRoot_working_zeroth
#print axioms emptyJoinRoot_working_first
#print axioms emptyJoinRoot_working_jetOrder
#print axioms emptyJoinRoot_test_second_order
#print axioms leadingSideWeight_two_le
#print axioms emptyJoinRootRequest_sideWeight
#print axioms emptyJoinRoot_working_sideWeight
#print axioms leading_buffer_of_sideWeight
#print axioms emptyJoinRoot_test_leading_buffer

end Hilbert16.RootTargets
