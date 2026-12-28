import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedColumnRateUpper
import Hilbert16.CleanRoom.Calculus.PreparedDependentOrdering
import Hilbert16.CleanRoom.Calculus.PreparedFreeBoundaryFloor
import Hilbert16.CleanRoom.Calculus.PreparedLeadingPolylog
import Hilbert16.CleanRoom.Calculus.PreparedNonadjacentGapBounds
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.PreparedReferenceTail
import Hilbert16.CleanRoom.Calculus.PreparedSaturatedBoundary
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Common polylogarithmic upper bounds for the prepared real gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

private def PreparedAdjacentGapBoundAt (common : ℝ) (polylog : ℕ) (i : Fin m) (M : ℝ) : Prop :=
  ∃ (K : ℝ) (power : ℕ), 0 < K ∧ ∀ {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι), A.commonBound ≤ common → A.polylogBound ≤ polylog →
    ∃ (floor : ℝ) (H : RateThreshold m), CommonFar A H ∧
    ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
      ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
        (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
        let P := FreePath.withReferenceBackground (A.test a).path β smooth
        ReferenceTailBounds P i t floor →
        ∀ j : Fin m, j.val = i.val + 1 →
          let gap := P.referenceLog i t - P.referenceLog j t
          1 ≤ gap → P.rate i t - P.rate j t ≤ K * gap * (1 + Real.log gap) ^ power

private theorem preparedAdjacentGapBoundAt_seed (anchors : PacketRegimeWitness C) {M : ℝ} (hM : 0 < M)
    (common : ℝ) (polylog : ℕ) : ∀ i, PreparedAdjacentGapBoundAt (F := F) common polylog i M := by
  obtain ⟨K, power, Kpos, ratesAll⟩ :=
    controlledFamily_preparedRateUpper_uniform (F := F) anchors hM common polylog
  intro i
  by_cases next : i.val + 1 < m
  swap
  · refine ⟨1, 0, one_pos, fun {n b R ι} A _ _ => ⟨0, ⟨[]⟩, CommonFar.nil, ?_⟩⟩
    intro a t late ready β smooth bg P tail j hj
    exact (next (hj ▸ j.isLt)).elim
  let j : Fin m := ⟨i.val + 1, next⟩
  have after : i < j := Fin.lt_def.mpr (by dsimp only [j]; omega)
  have reduce {P : FreePath F} {t K : ℝ} {power : ℕ}
      (bound : 1 ≤ P.referenceLog i t - P.referenceLog j t → P.rate i t - P.rate j t ≤
        K * (P.referenceLog i t - P.referenceLog j t) *
          (1 + Real.log (P.referenceLog i t - P.referenceLog j t)) ^ power) :
      ∀ l : Fin m, l.val = i.val + 1 → 1 ≤ P.referenceLog i t - P.referenceLog l t →
        P.rate i t - P.rate l t ≤
          K * (P.referenceLog i t - P.referenceLog l t) *
            (1 + Real.log (P.referenceLog i t - P.referenceLog l t)) ^ power := by
    intro l eq
    obtain rfl : l = j := Fin.ext eq
    exact bound
  have restrict {P : FreePath F} {t floor : ℝ}
      (tail : ReferenceTailBounds P i t (max 1 floor)) : ReferenceTailBounds P i t floor := by
    refine ⟨fun l hl => ?_, fun l l' hl order => ?_⟩
    · exact ⟨(le_max_right _ _).trans (tail.1 l hl).1, (le_max_right _ _).trans (tail.1 l hl).2⟩
    · exact ⟨(le_max_right _ _).trans (tail.2 l l' hl order).1,
        (le_max_right _ _).trans (tail.2 l l' hl order).2⟩
  have unit : (0 : ℝ) < max 1 common := lt_max_of_lt_left one_pos
  by_cases freeI : i ∈ range F.freeNode
  · by_cases freeJ : j ∈ range F.freeNode
    · refine ⟨max 1 common, polylog, unit, fun {n b R ι} A commonLe polylogLe => ?_⟩
      obtain ⟨H, commonH, serve⟩ := controlledFamily_freeGapFloor A after freeI freeJ 1
      refine ⟨0, H, commonH, ?_⟩
      intro a t late ready β smooth bg P tail
      refine reduce fun _ => ?_
      let T := A.test a
      have inside := ((T.geometry.common_start true i).trans T.geometry_backstep).trans_lt late
      have same (l : Fin m) (free : l ∈ range F.freeNode) : P.referenceLog l = T.path.referenceLog l :=
        FreePath.withReferenceBackground_log_eq T.path β smooth free
      have rateEq (l : Fin m) (free : l ∈ range F.freeNode) : P.rate l = T.path.rate l :=
        congrArg deriv (same l free)
      have one := (serve a t ready β smooth).1
      change 1 ≤ P.referenceLog i t - P.referenceLog j t at one
      rw [same i freeI, same j freeJ] at one
      have logOne : 1 ≤ 1 + Real.log (T.path.referenceLog i t - T.path.referenceLog j t) := by
        linarith only [Real.log_nonneg one]
      rw [same i freeI, same j freeJ, rateEq i freeI, rateEq j freeJ]
      exact (T.geometry.real_gap_bounds true i i j t inside after).2.trans
        (mul_le_mul (mul_le_mul_of_nonneg_right ((A.geometry_bound a).trans (commonLe.trans (le_max_right _ _)))
            (zero_le_one.trans one))
          (pow_le_pow_right₀ logOne ((A.polylog_bound a).trans polylogLe))
          (pow_nonneg (zero_le_one.trans logOne) _)
          (mul_nonneg unit.le (zero_le_one.trans one)))
    · obtain ⟨l, rfl⟩ := freeI
      refine ⟨8 * max 1 common + 1, polylog + 1 + m, by positivity, fun {n b R ι} A commonLe polylogLe => ?_⟩
      obtain ⟨floor, serve⟩ := controlledFamily_freeBoundary_rateBounds A (l := l) (i := j) rfl freeJ hM
      refine ⟨floor, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late _ β smooth bg P tail
      refine reduce fun gapOne => ?_
      have h := (serve a t late β smooth bg tail).2
      have logOne : 1 ≤ 1 + Real.log (P.referenceLog (F.freeNode l) t - P.referenceLog j t) := by
        linarith only [Real.log_nonneg gapOne]
      have constant : 8 * A.commonBound + 1 ≤ 8 * max 1 common + 1 := by
        linarith [commonLe.trans (le_max_right 1 common)]
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right constant (zero_le_one.trans gapOne))
        (pow_le_pow_right₀ logOne (by omega)) (pow_nonneg (zero_le_one.trans logOne) _)
        (mul_nonneg (by positivity) (zero_le_one.trans gapOne)))
  · by_cases freeJ : j ∈ range F.freeNode
    · obtain ⟨c, strict, positive, earlier⟩ := F.leading i freeI
      have child : LeadingChild F i c := ⟨freeI, strict, positive, earlier⟩
      let C' := 6 * K * (1 + |Real.log (F.coefficient i c / 4)|) ^ (power + 1)
      refine ⟨C', power + 1, by dsimp only [C']; positivity, fun {n b R ι} A commonLe polylogLe => ?_⟩
      obtain ⟨H₀, common₀, rates⟩ := ratesAll A commonLe polylogLe
      obtain ⟨floor, H, common, serve⟩ := controlledFamily_preparedSaturatedBoundaryLeading
        anchors A rfl child freeJ hM one_pos
      refine ⟨max 1 floor, ⟨H₀.comparisons ++ H.comparisons⟩, common₀.append common, ?_⟩
      intro a t late ready β smooth bg P tail
      refine reduce fun _ => ?_
      obtain ⟨h₀, h⟩ := (RateThreshold.ready_append H₀ H).mp ready
      have actual := serve a t late h β smooth (bg i).1 (bg i).2 (restrict tail)
      have fOne : 1 ≤ P.referenceLog c t := (le_max_left _ _).trans (tail.1 c strict).1
      exact leadingValue_polylogBound positive Kpos.le fOne actual.1 power
        (rates a t late h₀ β smooth bg c) actual.2.2.2.2.1 actual.2.2.2.2.2
    · obtain ⟨c, later, positive, earlier, _⟩ :=
        FlagSequence.dependentGapLeading anchors.flag after freeI freeJ
      obtain ⟨floor, serve⟩ := dependentGap_of_referenceTailBounds freeI freeJ later positive earlier
        (show 0 < 2 * M by positivity) one_pos
      let C' := 6 * K * (1 + |Real.log ((F.coefficient i c - F.coefficient j c) / 4)|) ^ (power + 1)
      refine ⟨C', power + 1, by dsimp only [C']; positivity, fun {n b R ι} A commonLe polylogLe => ?_⟩
      obtain ⟨H₀, common₀, rates⟩ := ratesAll A commonLe polylogLe
      refine ⟨max 1 floor, H₀, common₀, ?_⟩
      intro a t late ready β smooth bg P tail
      refine reduce fun _ => ?_
      let T := A.test a
      have inside := ((T.geometry.common_start true i).trans T.geometry_backstep).trans_lt late
      have started : P.start < t := T.geometry.path_start.trans_lt ((T.geometry.common_start true i) ▸ inside)
      have bgGap : |β t i - β t j| ≤ 2 * M :=
        ((abs_sub _ _).trans (add_le_add (bg i).1 (bg j).1)).trans_eq (by ring)
      have bgRate : |deriv (fun u => β u i) t - deriv (fun u => β u j) t| ≤ 2 * M :=
        ((abs_sub _ _).trans (add_le_add (bg i).2 (bg j).2)).trans_eq (by ring)
      have actual := serve P t started (restrict tail) bgGap bgRate
      let coefficient := F.coefficient i c - F.coefficient j c
      let gap := P.referenceLog i t - P.referenceLog j t
      let speed := P.rate i t - P.rate j t
      have floorValue : coefficient * P.scale c t / 4 ≤ gap := by
        linarith only [actual.1.1, actual.1.2.1]
      have floorSpeed : coefficient * (P.scale c t * P.rate c t) / 4 ≤ speed := by
        linarith only [actual.2.1, actual.2.2.1]
      have vOne : 1 ≤ P.rate c t := (le_max_left _ _).trans (tail.1 c later).2
      have fOne : 1 ≤ P.referenceLog c t := (le_max_left _ _).trans (tail.1 c later).1
      have gOne : 1 ≤ gap := actual.1.1.trans floorValue
      have bound := leadingValue_speedBounds positive vOne floorValue actual.1.2.2 floorSpeed actual.2.2.2
      exact leadingValue_polylogBound positive Kpos.le fOne gOne power
        (rates a t late ready β smooth bg c) floorValue bound.2

/-- The actual prepared paths of every family with a given common bound and polylog exponent have a common upper
polylogarithmic bound for every real speed gap; the constant and the power are fixed by these before the family.
Source: `02-flags.tex:369–385,409–505`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_preparedGapUpper_uniform (anchors : PacketRegimeWitness C) {M : ℝ} (hM : 0 < M)
    (common : ℝ) (polylog : ℕ) :
    ∃ (K : ℝ) (power : ℕ), 0 < K ∧ ∀ {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b R ι), A.commonBound ≤ common → A.polylogBound ≤ polylog →
      ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i j, i < j →
            let gap := P.referenceLog i t - P.referenceLog j t
            P.rate i t - P.rate j t ≤ K * gap * (1 + Real.log gap) ^ power := by
  classical
  choose K power Kpos bounds using preparedAdjacentGapBoundAt_seed (F := F) anchors hM common polylog
  let commonK := 1 + ∑ i, K i
  let commonPower := ∑ i, power i
  have Kpositive : 0 < commonK := by
    have nonnegative : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => (Kpos i).le
    dsimp only [commonK]
    linarith
  refine ⟨commonK, commonPower, Kpositive, fun {n b R ι} A commonLe polylogLe => ?_⟩
  choose floor cut common bounds using fun i => bounds i A commonLe polylogLe
  let commonFloor := 1 + ∑ i, max (floor i) 0
  let H₁ : RateThreshold m := ⟨(List.finRange m).flatMap (fun i => (cut i).comparisons)⟩
  have one : 1 ≤ commonFloor := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => le_max_right (floor i) 0)
  obtain ⟨H₀, common₀, allFloors⟩ :=
    controlledFamily_preparedAllFloors anchors A hM (zero_lt_one.trans_le one)
  have common₁ : CommonFar A H₁ := by
    intro test member
    obtain ⟨i, _, used⟩ := List.mem_flatMap.mp member
    exact common i test used
  refine ⟨⟨H₀.comparisons ++ H₁.comparisons⟩, common₀.append common₁, ?_⟩
  intro a t late ready β smooth bg P
  obtain ⟨h₀, h₁⟩ := (RateThreshold.ready_append H₀ H₁).mp ready
  obtain ⟨rows, gaps⟩ := allFloors a t late h₀ β smooth bg
  have gOne (i j : Fin m) (order : i < j) : 1 ≤ P.referenceLog i t - P.referenceLog j t :=
    one.trans (gaps i j order).1
  apply realGap_polylog_of_adjacent (fun i => P.referenceLog i t) (fun i j => P.rate i t - P.rate j t)
    Kpositive.le commonPower gOne
  · intro i k j _ _
    linarith
  · intro i j next
    have ready : (cut i).Ready (A.test a).path t :=
      fun test member => h₁ test (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, member⟩)
    have cutFloor : floor i ≤ commonFloor := calc
      _ ≤ max (floor i) 0 := le_max_left _ _
      _ ≤ ∑ j, max (floor j) 0 :=
        Finset.single_le_sum (fun j _ => le_max_right _ _) (Finset.mem_univ i)
      _ ≤ _ := by dsimp only [commonFloor]; linarith
    have tail : ReferenceTailBounds P i t (floor i) := by
      exact ⟨fun l _ => ⟨cutFloor.trans (rows l).1, cutFloor.trans (rows l).2⟩,
        fun l l' _ order => ⟨cutFloor.trans (gaps l l' order).1, cutFloor.trans (gaps l l' order).2⟩⟩
    have large : 1 ≤ P.referenceLog i t - P.referenceLog j t := gOne i j (Fin.lt_def.mpr (by omega))
    have estimate := bounds i a t late ready β smooth bg tail j next large
    have constant : K i ≤ commonK := calc
      _ ≤ ∑ j, K j := Finset.single_le_sum (fun j _ => (Kpos j).le) (Finset.mem_univ i)
      _ ≤ _ := by dsimp only [commonK]; linarith
    have powerLe : power i ≤ commonPower :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    let gap := P.referenceLog i t - P.referenceLog j t
    have logBase : 1 ≤ 1 + Real.log gap := by linarith only [Real.log_nonneg large]
    exact estimate.trans (mul_le_mul (mul_le_mul_of_nonneg_right constant (zero_le_one.trans large))
      (pow_le_pow_right₀ logBase powerLe) (pow_nonneg (zero_le_one.trans logBase) _)
      (mul_nonneg Kpositive.le (zero_le_one.trans large)))

/-- A finite family of actual prepared paths has a common upper
polylogarithmic bound for every real speed gap. Source:
`02-flags.tex:369–385,409–505`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_preparedGapUpper (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) :
    ∃ (K : ℝ) (power : ℕ) (H : RateThreshold m), 0 < K ∧ CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i j, i < j →
            let gap := P.referenceLog i t - P.referenceLog j t
            P.rate i t - P.rate j t ≤ K * gap * (1 + Real.log gap) ^ power := by
  obtain ⟨K, power, Kpos, uniform⟩ :=
    controlledFamily_preparedGapUpper_uniform (F := F) anchors hM A.commonBound A.polylogBound
  obtain ⟨H, common, bound⟩ := uniform A le_rfl le_rfl
  exact ⟨K, power, H, Kpos, common, bound⟩

#print axioms controlledFamily_preparedGapUpper_uniform
#print axioms controlledFamily_preparedGapUpper

end Hilbert16.CleanRoom
