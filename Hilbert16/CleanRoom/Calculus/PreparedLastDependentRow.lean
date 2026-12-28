import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedDependentGap
import Hilbert16.CleanRoom.Calculus.PreparedFreeRun
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Common leading-term estimates at the last dependent node -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped ContDiff Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The leading term of the last dependent row pays its reference logarithm
and speed after recomputing the actual ordinary backgrounds. Its later
inputs are free, so a common list of numerical comparisons on the original
tests bounds the relative remainders for every member.
Source: `02-flags.tex:366–387,409–424,470–493`; `04-calculus.tex:46–57,795–812`. -/
theorem controlledFamily_preparedLastDependentRow (A : ControlledPacketTests F b R ι)
    {d c : Fin m} (child : LeadingChild F d c) (suffix : ∀ l, d < l → l ∈ range F.freeNode)
    {η M : ℝ} (hη : 0 < η) (hM : 0 < M) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i t, (A.test i).workingAnchor - R.backstep < t → H.Ready (A.test i).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          |β t d| ≤ M → |deriv (fun u => β u d) t| ≤ M →
          let P := FreePath.withReferenceBackground (A.test i).path β smooth
          let x := P.scale c t
          let a := F.coefficient d c
          |P.referenceLog d t - a * x| ≤ 2 * η * x ∧
          |P.rate d t - a * (x * P.rate c t)| ≤ 2 * η * (x * P.rate c t) := by
  let total := ∑ l, |F.coefficient d l|
  have totalNonneg : 0 ≤ total := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ε := η / (total + 1)
  have positive : 0 < total + 1 := by linarith only [totalNonneg]
  have hε : 0 < ε := div_pos hη positive
  have expense : total * ε ≤ η := by
    have budget : ε * (total + 1) = η := div_mul_cancel₀ _ positive.ne'
    nlinarith only [budget, hε]
  let clockFloor : RateExpression m × ℝ := (.logarithm c, Real.log (M / η))
  let speedFloor : RateExpression m × ℝ := (.speed c, 1)
  let gapFloor (l : Fin m) : RateExpression m × ℝ :=
    (.add (.logarithm c) (.mul (.constant (-1)) (.logarithm l)), Real.log (1 / ε))
  let later := (List.finRange m).filter (fun l => c < l)
  let H : RateThreshold m := ⟨clockFloor :: speedFloor :: later.map gapFloor⟩
  refine ⟨H, ?_, ?_⟩
  · intro test mem
    simp only [H, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inr (Or.inl ⟨c, rfl⟩)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp mem
      have order : c < l := of_decide_eq_true (List.mem_filter.mp hl).2
      exact Or.inr (Or.inr (Or.inl ⟨c, l, order, rfl⟩))
  intro i t work ready β smooth hValue hRate P x a
  let T := A.test i
  have room (l : Fin m) : (T.geometry.room true l).start < t :=
    ((T.geometry.common_start true l).trans T.geometry_backstep).trans_lt work
  have started : P.start < t := T.geometry.path_start.trans_lt
    ((T.geometry.common_start true c) ▸ room c)
  have logEq (l : Fin m) (hl : d < l) : P.referenceLog l = T.path.referenceLog l :=
    FreePath.withReferenceBackground_log_eq T.path β smooth (suffix l hl)
  have rateEq (l : Fin m) (hl : d < l) : P.rate l = T.path.rate l := congrArg deriv (logEq l hl)
  have logFloor : Real.log (M / η) ≤ T.path.referenceLog c t := ready clockFloor (by simp [H])
  have oneSpeed : 1 ≤ P.rate c t := by
    rw [rateEq c child.2.1]
    exact ready speedFloor (by simp [H])
  have speedNonneg : 0 ≤ P.rate c t := zero_le_one.trans oneSpeed
  have gap (l : Fin m) (hl : c < l) : Real.log (1 / ε) ≤ P.referenceLog c t - P.referenceLog l t := by
    have mem : l ∈ later := List.mem_filter.mpr ⟨List.mem_finRange l, decide_eq_true hl⟩
    have big := ready (gapFloor l) (by
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, mem, rfl⟩)))
    change Real.log (1 / ε) ≤ T.path.referenceLog c t + -1 * T.path.referenceLog l t at big
    rw [logEq c child.2.1, logEq l (child.2.1.trans hl)]
    linarith only [big]
  have speeds (l : Fin m) (hl : c < l) : 0 ≤ P.rate l t ∧ P.rate l t ≤ P.rate c t := by
    rw [rateEq l (child.2.1.trans hl), rateEq c child.2.1]
    exact ⟨(T.geometry.rates_positive true l t (room l)).le,
      (T.geometry.real_rate_order true c c l t (room c) hl).le⟩
  have xpos : 0 < x := Real.exp_pos _
  have scaleLower : M / η ≤ x := by
    change M / η ≤ Real.exp (P.referenceLog c t)
    rw [logEq c child.2.1, ← Real.exp_log (div_pos hM hη)]
    exact Real.exp_le_exp.mpr logFloor
  have valueCost : M ≤ η * x := calc
    M = η * (M / η) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left scaleLower hη.le
  have rateCost : M ≤ η * (x * P.rate c t) := valueCost.trans (by
    rw [← mul_assoc]
    calc
      η * x = (η * x) * 1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left oneSpeed (mul_nonneg hη.le xpos.le))
  have row := FreePath.dependentRow_remainder P started child.1 hε child.2.2.2 gap speedNonneg speeds
    hValue hRate
  change |P.referenceLog d t - a * x| ≤ total * (ε * x) + M ∧
    |P.rate d t - a * (x * P.rate c t)| ≤ total * (ε * (x * P.rate c t)) + M at row
  constructor
  · refine row.1.trans ?_
    rw [← mul_assoc total ε x]
    exact (add_le_add (mul_le_mul_of_nonneg_right expense xpos.le) valueCost).trans_eq (by ring)
  · refine row.2.trans ?_
    rw [← mul_assoc total ε (x * P.rate c t)]
    exact (add_le_add (mul_le_mul_of_nonneg_right expense (mul_nonneg xpos.le speedNonneg))
      rateCost).trans_eq (by ring)

#print axioms controlledFamily_preparedLastDependentRow

/-- At the first free row following a dependent node, the common cap
bound and the terminal logarithm pay the two lower-order free contributions.
Source: `02-flags.tex:470–493`; `04-calculus.tex:46–57`. -/
theorem controlledFamily_preparedFirstFree_small (A : ControlledPacketTests F b R ι)
    {d e c : Fin m} (next : e.val = d.val + 1) (order : e ≤ c) (child : LeadingChild F d c)
    (run : ∀ j, e ≤ j → j ≤ c → j ∈ range F.freeNode) {η : ℝ} (hη : 0 < η) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i t, (A.test i).workingAnchor - R.backstep < t → H.Ready (A.test i).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          let P := FreePath.withReferenceBackground (A.test i).path β smooth
          P.referenceLog e t ≤ η * P.scale c t ∧ P.rate e t ≤ η * P.scale c t * P.rate c t := by
  rcases order.lt_or_eq with strict | same
  · exact controlledFamily_preparedFreeRun_small A next strict child run hη
  subst e
  obtain ⟨L, small⟩ := eventually_atTop.mp
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually (Iio_mem_nhds hη))
  let floor : RateExpression m × ℝ := (.logarithm c, max L (Real.log (1 / η)))
  let H : RateThreshold m := ⟨[floor]⟩
  refine ⟨H, ?_, ?_⟩
  · intro test mem
    simp only [H, List.mem_singleton] at mem
    exact Or.inl ⟨c, congrArg Prod.fst mem⟩
  intro i t work ready β smooth P
  let T := A.test i
  have eqLog : P.referenceLog c = T.path.referenceLog c :=
    FreePath.withReferenceBackground_log_eq T.path β smooth (run c le_rfl le_rfl)
  have eqRate : P.rate c = T.path.rate c := congrArg deriv eqLog
  have hL : max L (Real.log (1 / η)) ≤ T.path.referenceLog c t := ready floor (by simp [H])
  have rate : 0 ≤ T.path.rate c t :=
    (T.geometry.rates_positive true c t (((T.geometry.common_start true c).trans T.geometry_backstep).trans_lt work)).le
  rw [FreePath.scale, eqLog, eqRate]
  constructor
  · have hsmall := small (T.path.referenceLog c t) ((le_max_left _ _).trans hL)
    rw [pow_one, Real.exp_neg, ← div_eq_mul_inv] at hsmall
    exact ((div_lt_iff₀ (Real.exp_pos _)).mp hsmall).le
  · have big := Real.exp_le_exp.mpr ((le_max_right L (Real.log (1 / η))).trans hL)
    rw [Real.exp_log (div_pos one_pos hη)] at big
    have cost : 1 ≤ η * Real.exp (T.path.referenceLog c t) := calc
      _ = η * (1 / η) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left big hη.le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right cost rate

/-- One common numerical gate pays the real adjacent gap at the last
dependent-to-free boundary for the actual new backgrounds. The free suffix
uses the original flag paths and their common cap control. Source:
`02-flags.tex:470–493`; `04-calculus.tex:46–57,795–812`. -/
theorem controlledFamily_preparedLastDependentBoundary (A : ControlledPacketTests F b R ι)
    {d e c : Fin m} (next : e.val = d.val + 1) (child : LeadingChild F d c)
    (suffix : ∀ l, d < l → l ∈ range F.freeNode) {M : ℝ} (hM : 0 < M) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i t, (A.test i).workingAnchor - R.backstep < t → H.Ready (A.test i).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          |β t d| ≤ M → |deriv (fun u => β u d) t| ≤ M →
          let P := FreePath.withReferenceBackground (A.test i).path β smooth
          let gap := P.referenceLog d t - P.referenceLog e t
          let speedGap := P.rate d t - P.rate e t
          0 < gap ∧ 0 < speedGap ∧
            P.rate c t / 3 ≤ speedGap / gap ∧ speedGap / gap ≤ 3 * P.rate e t := by
  let η := F.coefficient d c / 6
  have hη : 0 < η := div_pos child.2.2.1 (by norm_num)
  have order : e ≤ c := Fin.le_def.mpr (by have lt := Fin.lt_def.mp child.2.1; omega)
  have step : d < e := Fin.lt_def.mpr (by omega)
  obtain ⟨H₁, common₁, rows⟩ := controlledFamily_preparedLastDependentRow A child suffix hη hM
  obtain ⟨H₂, common₂, starts⟩ := controlledFamily_preparedFirstFree_small A next order child
    (fun l hl _ => suffix l (step.trans_le hl)) hη
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, common₁.append common₂, ?_⟩
  intro i t work ready β smooth hValue hRate P gap speedGap
  obtain ⟨ready₁, ready₂⟩ := (RateThreshold.ready_append H₁ H₂).mp ready
  have row := rows i t work ready₁ β smooth hValue hRate
  have bound := starts i t work ready₂ β smooth
  let T := A.test i
  have room (l : Fin m) : (T.geometry.room true l).start < t :=
    ((T.geometry.common_start true l).trans T.geometry_backstep).trans_lt work
  have logEq (l : Fin m) (hl : d < l) : P.referenceLog l = T.path.referenceLog l :=
    FreePath.withReferenceBackground_log_eq T.path β smooth (suffix l hl)
  have rateEq (l : Fin m) (hl : d < l) : P.rate l = T.path.rate l := congrArg deriv (logEq l hl)
  have eValue : 0 ≤ P.referenceLog e t := by
    rw [logEq e step]
    exact zero_le_one.trans (T.geometry.reference_positive true e e t (room e)).le
  have eRate : 0 ≤ P.rate e t := by
    rw [rateEq e step]
    exact (T.geometry.rates_positive true e t (room e)).le
  have cRate : 0 < P.rate c t := by
    rw [rateEq c child.2.1]
    exact T.geometry.rates_positive true c t (room c)
  have cLeE : P.rate c t ≤ P.rate e t := by
    rw [rateEq c child.2.1, rateEq e step]
    rcases order.lt_or_eq with strict | same
    · exact (T.geometry.real_rate_order true e e c t (room e) strict).le
    · rw [same]
  have paired := FreePath.dependentToFree_remainder P (d := d) (e := e) (c := c) row.1 row.2
    ⟨eValue, bound.1⟩ ⟨eRate, bound.2⟩
  apply FreePath.dependentToFree_rateRatio P (d := d) (e := e) (c := c) child.2.2.1 cRate cLeE
  · exact paired.1.trans_eq (by dsimp only [η]; ring)
  · exact paired.2.trans_eq (by dsimp only [η]; ring)

#print axioms controlledFamily_preparedFirstFree_small
#print axioms controlledFamily_preparedLastDependentBoundary

end Hilbert16.CleanRoom
