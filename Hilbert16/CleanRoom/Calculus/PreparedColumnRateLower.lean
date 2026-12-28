import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedFreeRealRate
import Hilbert16.CleanRoom.Calculus.PreparedRealLowerRate
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.PreparedReferenceTail
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The common lower logarithmic rate on a prepared column -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- Every prepared reference logarithm has rate at least one half its
value after one common numerical threshold. Free nodes use their
unchanged rule, and dependent nodes use the actual first positive
coefficient. Source: `02-flags.tex:366–387,409–424,501–507`;
`04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_preparedRateLower (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i, P.referenceLog i t / 2 ≤ P.rate i t := by
  classical
  let estimate (i c : Fin m) (child : LeadingChild F i c) :=
    dependentRow_of_referenceTailBounds child hM one_pos
  let floor (i c : Fin m) : ℝ := if child : LeadingChild F i c then (estimate i c child).choose else 0
  let bound := 3 + ∑ i, ∑ c, max (floor i c) 0
  have rowNonnegative (i : Fin m) : 0 ≤ ∑ c, max (floor i c) 0 :=
    Finset.sum_nonneg fun c _ => le_max_right _ _
  have boundThree : 3 ≤ bound := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => rowNonnegative i)
  have dominates (i c : Fin m) : floor i c ≤ bound := calc
    _ ≤ max (floor i c) 0 := le_max_left _ _
    _ ≤ ∑ k, max (floor i k) 0 := Finset.single_le_sum (fun k _ => le_max_right _ _) (Finset.mem_univ c)
    _ ≤ ∑ j, ∑ k, max (floor j k) 0 := Finset.single_le_sum
      (fun j _ => rowNonnegative j) (Finset.mem_univ i)
    _ ≤ _ := by dsimp only [bound]; linarith
  obtain ⟨H, common, all⟩ := controlledFamily_preparedAllFloors anchors A hM
    ((by norm_num : (0 : ℝ) < 3).trans_le boundThree)
  refine ⟨H, common, ?_⟩
  intro a t late ready β smooth bg P i
  obtain ⟨rows, gaps⟩ := all a t late ready β smooth bg
  let T := A.test a
  have past : P.start < t := T.geometry.path_start.trans_lt
    ((T.geometry.common_start true i) ▸ (((T.geometry.common_start true i).trans T.geometry_backstep).trans_lt late))
  by_cases free : i ∈ range F.freeNode
  · obtain ⟨l, rfl⟩ := free
    have rules := FreePath.withReferenceBackground_followsFreeRules T.path β smooth (A.free_rules a)
    have one : 1 ≤ bound := (by norm_num : (1 : ℝ) ≤ 3).trans boundThree
    have positive (j : Fin k) : 1 ≤ P.referenceLog (F.freeNode j) t ∧ 1 ≤ P.rate (F.freeNode j) t :=
      ⟨one.trans (rows _).1, one.trans (rows _).2⟩
    have ordered (j k : Fin k) (order : F.freeNode j ≤ F.freeNode k) :
        P.rate (F.freeNode k) t ≤ P.rate (F.freeNode j) t := by
      rcases order.lt_or_eq with strict | same
      · exact sub_nonneg.mp ((zero_le_one.trans one).trans (gaps _ _ strict).2)
      · rw [same]
    have lower := FreePath.freeRate_ge_referenceLog P rules past positive ordered l
    linarith only [lower, (positive l).1]
  · obtain ⟨c, later, positive, earlier⟩ := F.leading i free
    have child : LeadingChild F i c := ⟨free, later, positive, earlier⟩
    have numerical : (estimate i c child).choose ≤ bound := by
      simpa only [floor, dif_pos child] using dominates i c
    have suffix : ReferenceTailBounds P i t (estimate i c child).choose := by
      refine ⟨fun l _ => ⟨numerical.trans (rows l).1, numerical.trans (rows l).2⟩,
        fun l j _ order => ⟨numerical.trans (gaps l j order).1, numerical.trans (gaps l j order).2⟩⟩
    have row := (estimate i c child).choose_spec P t past suffix (bg i).1 (bg i).2
    have speed : 3 ≤ P.rate c t := boundThree.trans (rows c).2
    have base := row.2.1
    have rateLower : F.coefficient i c * (P.scale c t * P.rate c t) / 4 ≤ P.rate i t := by
      linarith only [base, row.2.2.1]
    exact leadingValue_half_le_speed positive speed row.1.2.2 rateLower

#print axioms controlledFamily_preparedRateLower

end Hilbert16.CleanRoom
