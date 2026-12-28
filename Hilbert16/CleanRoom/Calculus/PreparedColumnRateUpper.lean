import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedLeadingPolylog
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.PreparedReferenceTail
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Common upper real rates on the prepared flag -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

private def PreparedRateBoundAt (common : ℝ) (polylog : ℕ) (i : Fin m) (M : ℝ) : Prop :=
  ∃ (K : ℝ) (power : ℕ), 0 < K ∧ ∀ {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι), A.commonBound ≤ common → A.polylogBound ≤ polylog →
    ∃ H : RateThreshold m, CommonFar A H ∧
    ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
      ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
        (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
        let P := FreePath.withReferenceBackground (A.test a).path β smooth
        1 ≤ P.referenceLog i t ∧
        P.rate i t ≤ K * P.referenceLog i t * (1 + Real.log (P.referenceLog i t)) ^ power

private theorem preparedRateBoundAt_node (anchors : PacketRegimeWitness C) {M : ℝ} (hM : 0 < M) (common : ℝ)
    (polylog : ℕ) (i : Fin m) : PreparedRateBoundAt (F := F) common polylog i M := by
  suffices all : ∀ distance (i : Fin m), m - i.val = distance → PreparedRateBoundAt (F := F) common polylog i M from
    all _ i rfl
  intro distance
  induction distance using Nat.strong_induction_on with
  | h distance earlier =>
    intro i depth
    by_cases independent : i ∈ range F.freeNode
    · refine ⟨max 1 common, polylog, lt_max_of_lt_left one_pos, fun {n b R ι} A commonLe polylogLe =>
        ⟨⟨[]⟩, CommonFar.nil, ?_⟩⟩
      intro a t late ready β smooth bg P
      let T := A.test a
      have inside := ((T.geometry.common_start true i).trans T.geometry_backstep).trans_lt late
      have same : P.referenceLog i = T.path.referenceLog i :=
        FreePath.withReferenceBackground_log_eq T.path β smooth independent
      have sameSpeed : P.rate i = T.path.rate i := congrArg deriv same
      rw [same, sameSpeed]
      have one := (T.geometry.reference_positive true i i t inside).le
      have logBase : 1 ≤ 1 + Real.log (T.path.referenceLog i t) := by
        linarith only [Real.log_nonneg one]
      refine ⟨one, (T.geometry.real_rate_bounds true i i t inside).2.trans ?_⟩
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right ((A.geometry_bound a).trans (commonLe.trans (le_max_right _ _)))
          (zero_le_one.trans one))
        (pow_le_pow_right₀ logBase ((A.polylog_bound a).trans polylogLe))
        (pow_nonneg (zero_le_one.trans logBase) _)
        (mul_nonneg (lt_max_of_lt_left one_pos).le (zero_le_one.trans one))
    · obtain ⟨c, later, positive, first⟩ := F.leading i independent
      have child : LeadingChild F i c := ⟨independent, later, positive, first⟩
      have less : m - c.val < distance := by
        have := Fin.lt_def.mp later
        have := c.isLt
        omega
      obtain ⟨K, power, Kpos, previousAll⟩ := earlier _ less c rfl
      obtain ⟨floor, leading⟩ := dependentRow_of_referenceTailBounds child hM one_pos
      let K' := 6 * K * (1 + |Real.log (F.coefficient i c / 4)|) ^ (power + 1)
      refine ⟨K', power + 1, by dsimp only [K']; positivity, fun {n b R ι} A commonLe polylogLe => ?_⟩
      obtain ⟨H₀, common₀, previous⟩ := previousAll A commonLe polylogLe
      obtain ⟨H₁, common₁, floors⟩ := controlledFamily_preparedAllFloors anchors A hM
        (show 0 < max 1 floor from zero_lt_one.trans_le (le_max_left _ _))
      refine ⟨⟨H₀.comparisons ++ H₁.comparisons⟩, common₀.append common₁, ?_⟩
      intro a t late ready β smooth bg P
      obtain ⟨h₀, h₁⟩ := (RateThreshold.ready_append H₀ H₁).mp ready
      obtain ⟨rows, gaps⟩ := floors a t late h₁ β smooth bg
      have suffix : ReferenceTailBounds P i t floor := by
        refine ⟨fun l _ => ⟨(le_max_right _ _).trans (rows l).1, (le_max_right _ _).trans (rows l).2⟩,
          fun l j _ order => ⟨(le_max_right _ _).trans (gaps l j order).1,
            (le_max_right _ _).trans (gaps l j order).2⟩⟩
      let T := A.test a
      have inside := ((T.geometry.common_start true i).trans T.geometry_backstep).trans_lt late
      have started : P.start < t := T.geometry.path_start.trans_lt ((T.geometry.common_start true i) ▸ inside)
      have terms := leading P t started suffix (bg i).1 (bg i).2
      have cRate := previous a t late h₀ β smooth bg
      have iOne : 1 ≤ P.referenceLog i t := (le_max_left _ _).trans (rows i).1
      have vOne : 1 ≤ P.rate c t := (le_max_left _ _).trans (rows c).2
      have lowerValue : F.coefficient i c * P.scale c t / 4 ≤ P.referenceLog i t := by
        linarith only [terms.1.1, terms.1.2.1]
      have relation := leadingValue_speedBounds positive vOne lowerValue terms.1.2.2
        (show F.coefficient i c * (P.scale c t * P.rate c t) / 4 ≤ P.rate i t by
          linarith only [terms.2.1, terms.2.2.1]) terms.2.2.2
      exact ⟨iOne, leadingValue_polylogBound positive Kpos.le cRate.1 iOne power cRate.2
        lowerValue relation.2⟩

/-- The selected flag has a common finite upper polylogarithmic speed bound after one numerical threshold in every family
with a given common bound and polylog exponent; the constant and the power are fixed by these before the family.
Source: `02-flags.tex:369–385,409–424`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_preparedRateUpper_uniform (anchors : PacketRegimeWitness C) {M : ℝ} (hM : 0 < M)
    (common : ℝ) (polylog : ℕ) :
    ∃ (K : ℝ) (power : ℕ), 0 < K ∧ ∀ {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b R ι), A.commonBound ≤ common → A.polylogBound ≤ polylog →
      ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i, P.rate i t ≤ K * P.referenceLog i t * (1 + Real.log (P.referenceLog i t)) ^ power := by
  classical
  choose K power Kpos bounds using fun i => preparedRateBoundAt_node (F := F) anchors hM common polylog i
  let commonK := 1 + ∑ i, K i
  let commonPower := ∑ i, power i
  have commonKpos : 0 < commonK := by
    have nonnegative : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => (Kpos i).le
    dsimp only [commonK]
    linarith
  refine ⟨commonK, commonPower, commonKpos, fun {n b R ι} A commonLe polylogLe => ?_⟩
  choose threshold common₀ estimates using fun i => bounds i A commonLe polylogLe
  let H : RateThreshold m := ⟨(List.finRange m).flatMap (fun i => (threshold i).comparisons)⟩
  refine ⟨H, ?_, ?_⟩
  · intro test member
    obtain ⟨i, _, used⟩ := List.mem_flatMap.mp member
    exact common₀ i test used
  intro a t late ready β smooth bg P i
  have requested : (threshold i).Ready (A.test a).path t :=
    fun e he => ready e (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩)
  obtain ⟨one, estimate⟩ := estimates i a t late requested β smooth bg
  have constant : K i ≤ commonK := calc
    _ ≤ ∑ j, K j := Finset.single_le_sum (fun j _ => (Kpos j).le) (Finset.mem_univ i)
    _ ≤ _ := by dsimp only [commonK]; linarith
  have exponent : power i ≤ commonPower :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have fNonnegative := zero_le_one.trans one
  have polylog : 1 ≤ 1 + Real.log (P.referenceLog i t) := by linarith only [Real.log_nonneg one]
  exact estimate.trans (mul_le_mul (mul_le_mul_of_nonneg_right constant fNonnegative)
    (pow_le_pow_right₀ polylog exponent) (pow_nonneg (zero_le_one.trans polylog) _)
    (mul_nonneg commonKpos.le fNonnegative))

/-- The selected flag has a common finite upper polylogarithmic speed
bound after one numerical threshold in the original family.
Source: `02-flags.tex:369–385,409–424`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_preparedRateUpper (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) :
    ∃ (K : ℝ) (power : ℕ) (H : RateThreshold m), 0 < K ∧ CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i, P.rate i t ≤ K * P.referenceLog i t * (1 + Real.log (P.referenceLog i t)) ^ power := by
  obtain ⟨K, power, Kpos, uniform⟩ :=
    controlledFamily_preparedRateUpper_uniform (F := F) anchors hM A.commonBound A.polylogBound
  obtain ⟨H, common, bound⟩ := uniform A le_rfl le_rfl
  exact ⟨K, power, H, Kpos, common, bound⟩

#print axioms controlledFamily_preparedRateUpper_uniform
#print axioms controlledFamily_preparedRateUpper

end Hilbert16.CleanRoom
