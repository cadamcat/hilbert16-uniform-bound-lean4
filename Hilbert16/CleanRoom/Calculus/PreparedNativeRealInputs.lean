import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedColumnGapUpper
import Hilbert16.CleanRoom.Calculus.PreparedColumnRateLower
import Hilbert16.CleanRoom.Calculus.PreparedColumnRateUpper
import Hilbert16.CleanRoom.Calculus.PreparedNativeExceptionalRates
import Hilbert16.CleanRoom.Calculus.PreparedNativePathEstimates
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Common numerical real inputs for native paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- One numerical threshold on the original tests supplies all
the real inputs of native angular preparation. It also pays the
leading affine rows, adjacent gap scales and any prescribed floor.
Source: `02-flags.tex:366–387,409–505,793–835`;
`04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_preparedNativeRealInputs (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M width : ℝ} (hM : 0 < M) (widthPositive : 0 < width)
    (requested : ℝ) :
    ∃ (H : RateThreshold m) (K : ℝ) (power : ℕ) (exceptionalError : ℕ → VanishingModulus),
      CommonFar A H ∧ 0 < K ∧
      ∀ a (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
        (∀ t l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
        let P := FreePath.withReferenceBackground (A.test a).path β smooth
        ∀ (A₀ : FlagSequence F) (q : ℕ) (B : ℝ) (η : Fin k → ℝ),
          (∀ l, GlobalFreeNodeRule A₀ q P B η l) → (∀ l, η l ≤ 1) →
          (∀ i, i ∉ range F.freeNode → P.uncappedAnchor i = none) →
          ∀ start : ℝ, (A.test a).workingAnchor - R.backstep ≤ start →
            (∀ u, start < u → H.Ready (A.test a).path u) →
            PreparedNativeRealBounds P start width K power exceptionalError ∧
              ∀ u, start < u →
                (∀ i, requested ≤ P.referenceLog i u) ∧
                (∀ i j, i < j → requested ≤ P.referenceLog i u - P.referenceLog j u) ∧
                (∀ i c, LeadingChild F i c → F.coefficient i c * P.scale c u / 4 ≤ P.referenceLog i u) ∧
                ∀ i j, j.val = i.val + 1 → PreparedAdjacentGapScale P i j u := by
  let T := max requested (max 2 (8 / width + 1))
  have TPositive : 0 < T := (by norm_num : (0 : ℝ) < 2).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨H₁, c₁, floors⟩ := controlledFamily_preparedAllFloors anchors A hM TPositive
  obtain ⟨H₂, c₂, lowerRates⟩ := controlledFamily_preparedRateLower anchors A hM
  obtain ⟨Kr, pr, H₃, KrPositive, c₃, upperRates⟩ := controlledFamily_preparedRateUpper anchors A hM
  obtain ⟨H₄, c₄, lowerGaps⟩ := controlledFamily_preparedGapLower anchors A hM
  obtain ⟨Kg, pg, H₅, KgPositive, c₅, upperGaps⟩ := controlledFamily_preparedGapUpper anchors A hM
  obtain ⟨H₆, c₆, relative⟩ := controlledFamily_preparedRelativeSpeed anchors A hM
  obtain ⟨H₇, c₇, leading⟩ := controlledFamily_preparedLeadingValues anchors A hM
  obtain ⟨H₈, c₈, signed⟩ := controlledFamily_preparedAdjacentGapScales anchors A hM
  obtain ⟨H₉, c₉, source⟩ := controlledFamily_preparedExceptionalRateSources anchors A hM
  obtain ⟨Ke, E, KeLarge, exceptional⟩ := nativeExceptionalEstimates F KrPositive.le
    (abs_nonneg A.anchorFloor) pr
  let cuts := [H₁, H₂, H₃, H₄, H₅, H₆, H₇, H₈, H₉]
  let H : RateThreshold m := ⟨cuts.flatMap RateThreshold.comparisons⟩
  let K := max Kr (max Kg (max (max 6 A.commonBound) Ke))
  let power := max pr pg
  have KPositive := KrPositive.trans_le (le_max_left Kr (max Kg (max (max 6 A.commonBound) Ke)))
  have KeLe : Ke ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have common : CommonFar A H := by
    intro comparison mem
    obtain ⟨threshold, inList, used⟩ := List.mem_flatMap.mp mem
    simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c₁ _ used
    · exact c₂ _ used
    · exact c₃ _ used
    · exact c₄ _ used
    · exact c₅ _ used
    · exact c₆ _ used
    · exact c₇ _ used
    · exact c₈ _ used
    · exact c₉ _ used
  refine ⟨H, K, power, E, common, KPositive, ?_⟩
  intro a β smooth bg P A₀ q B η rules tuningSmall dependent start backstep ready
  let old := A.test a
  have late (u : ℝ) (past : start < u) : old.workingAnchor - R.backstep < u := backstep.trans_lt past
  have started (u : ℝ) (past : start < u) : P.start < u :=
    (old.geometry.path_start.trans old.geometry_backstep.le).trans_lt (late u past)
  have use (threshold : RateThreshold m) (included : threshold ∈ cuts) (u : ℝ) (past : start < u) :
      threshold.Ready old.path u := by
    intro comparison mem
    exact ready u past comparison (List.mem_flatMap.mpr ⟨threshold, included, mem⟩)
  have read (u : ℝ) (past : start < u) := floors a u (late u past) (use H₁ (by simp [cuts]) u past) β smooth (bg u)
  have readUpper (u : ℝ) (past : start < u) :=
    upperRates a u (late u past) (use H₃ (by simp [cuts]) u past) β smooth (bg u)
  have readGapLower (u : ℝ) (past : start < u) :=
    lowerGaps a u (late u past) (use H₄ (by simp [cuts]) u past) β smooth (bg u)
  have enlarge {x D : ℝ} {e : ℕ} (one : 1 ≤ x) (Dn : 0 ≤ D) (bound : D ≤ K) (exponent : e ≤ power) :
      D * x * (1 + Real.log x) ^ e ≤ K * x * (1 + Real.log x) ^ power := by
    have logOne : 1 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg one]
    have xNonnegative := zero_le_one.trans one
    exact mul_le_mul (mul_le_mul_of_nonneg_right bound xNonnegative) (pow_le_pow_right₀ logOne exponent)
      (pow_nonneg (zero_le_one.trans logOne) _) (mul_nonneg KPositive.le xNonnegative)
  have two : 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have ordered (u : ℝ) (past : start < u) (i j : Fin m) (order : i ≤ j) :
      P.referenceLog j u ≤ P.referenceLog i u ∧ P.rate j u ≤ P.rate i u := by
    rcases order.lt_or_eq with strict | same
    · have h := (read u past).2 i j strict
      exact ⟨sub_nonneg.mp (TPositive.le.trans h.1), sub_nonneg.mp (TPositive.le.trans h.2)⟩
    · rw [same]
      exact ⟨le_rfl, le_rfl⟩
  have divergence := controlledFamily_preparedRealDivergence anchors A a hM β smooth (Eventually.of_forall bg)
  have exceptionalAt (u : ℝ) (past : start < u) :=
    exceptional P A₀ q B η rules tuningSmall dependent
      ((neg_le_neg (le_abs_self A.anchorFloor)).trans (A.anchor_floor a))
      u (started u past) (fun i => ⟨(by norm_num : (1 : ℝ) ≤ 2).trans (two.trans ((read u past).1 i).1),
        (by norm_num : (1 : ℝ) ≤ 2).trans (two.trans ((read u past).1 i).2)⟩)
      (ordered u past) (readUpper u past)
      (source a u (late u past) (use H₉ (by simp [cuts]) u past) β smooth (bg u))
  have markNonnegative (j : Fin m) : 0 ≤ P.enteringExceptional j := by
    unfold FreePath.enteringExceptional
    split
    · unfold FreePath.exceptional
      split
      · norm_num
      · rename_i x mark
        exact Real.log_nonneg (by linarith only [P.uncapped_positive _ _ mark])
    · exact le_rfl
  refine ⟨{
    positive := ?_
    width_rate := ?_
    clock := ?_
    diverges := fun i => (divergence.1 i).1
    rate_diverges := fun i => (divergence.1 i).2
    gap_diverges := fun i j ord => (divergence.2 i j ord).1
    first := ?_
    gaps := ?_
    adjacent := ?_
    exceptional := ?_
    exceptional_speed := ?_ }, ?_⟩
  · intro i u past
    have h := (read u past).1 i
    exact ⟨(by norm_num : (1 : ℝ) < 2).trans_le (two.trans h.1), TPositive.trans_le h.2⟩
  · intro i u past
    have large : 8 / width + 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    linarith only [large, ((read u past).1 i).2]
  · intro i u past
    have terminal : i ≤ P.smallestNode := Fin.le_def.mpr (by have := P.smallest_last; have := i.isLt; omega)
    exact (P.smallest_log u (started u past)).symm.le.trans (ordered u past i _ terminal).1
  · intro i u past
    have low := lowerRates a u (late u past) (use H₂ (by simp [cuts]) u past) β smooth (bg u) i
    exact ⟨low, (readUpper u past i).trans (enlarge
      ((by norm_num : (1 : ℝ) ≤ 2).trans (two.trans ((read u past).1 i).1)) KrPositive.le
      (le_max_left _ _) (le_max_left _ _))⟩
  · intro i j u ij past gap
    have one : 1 ≤ gap := (by norm_num : (1 : ℝ) ≤ 2).trans (two.trans ((read u past).2 i j ij).1)
    have upper := upperGaps a u (late u past) (use H₅ (by simp [cuts]) u past) β smooth (bg u) i j ij
    exact ⟨one, readGapLower u past i j ij, upper.trans (enlarge one KgPositive.le
      ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _))⟩
  · intro i h u past
    let j : Fin m := ⟨i.val + 1, h⟩
    have bound := relative a u (late u past) (use H₆ (by simp [cuts]) u past) β smooth (bg u) i j rfl
    exact bound.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))) (TPositive.le.trans ((read u past).1 j).2))
  · intro j pos loss u past
    have bound := (exceptionalAt u past j pos).1 loss
    exact bound.trans (add_le_add (mul_le_mul_of_nonneg_right KeLe (markNonnegative j)) le_rfl)
  · intro j pos u past large
    exact (div_le_div_of_nonneg_left (by positivity) (zero_lt_two.trans_le KeLarge) KeLe).trans
      ((exceptionalAt u past j pos).2 (KeLe.trans_lt large))
  · intro u past
    have data := read u past
    exact ⟨fun i => (le_max_left _ _).trans (data.1 i).1,
      fun i j ord => (le_max_left _ _).trans (data.2 i j ord).1,
      leading a u (late u past) (use H₇ (by simp [cuts]) u past) β smooth (bg u),
      signed a u (late u past) (use H₈ (by simp [cuts]) u past) β smooth (bg u)⟩

#print axioms controlledFamily_preparedNativeRealInputs

end Hilbert16.CleanRoom
