import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedDependentGap
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Real estimates from the already ordered reference suffix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint
open scoped ContDiff

variable {m k : ℕ} {F : FlagSignature m k}

/-- Lower numerical bounds for the already treated later real logarithms,
positive speeds, and their differences. Source: `02-flags.tex:366–387,409–424`. -/
def ReferenceTailBounds (P : FreePath F) (i : Fin m) (t floor : ℝ) : Prop :=
  (∀ l, i < l → floor ≤ P.referenceLog l t ∧ floor ≤ P.rate l t) ∧
  ∀ l j, i < l → l < j →
    floor ≤ P.referenceLog l t - P.referenceLog j t ∧ floor ≤ P.rate l t - P.rate j t

/-- After one more row is prepared, adjacent lower bounds give every new
gap to the suffix by adding the previously prepared gaps.
Source: `02-flags.tex:495–505`. -/
theorem ReferenceTailBounds.prepend {P : FreePath F} {d e : Fin m} {t floor : ℝ}
    (next : e.val = d.val + 1) (nonnegative : 0 ≤ floor)
    (old : ReferenceTailBounds P e t floor)
    (head : floor ≤ P.referenceLog e t ∧ floor ≤ P.rate e t)
    (adjacent : ∀ l : Fin m, l.val = e.val + 1 →
      floor ≤ P.referenceLog e t - P.referenceLog l t ∧ floor ≤ P.rate e t - P.rate l t) :
    ReferenceTailBounds P d t floor := by
  have starts (l : Fin m) (hl : d < l) : e ≤ l := Fin.le_def.mpr (by
    have := Fin.lt_def.mp hl
    omega)
  constructor
  · intro l hl
    rcases lt_or_eq_of_le (starts l hl) with further | same
    · exact old.1 l further
    · exact same ▸ head
  · intro l j hl ordered
    rcases lt_or_eq_of_le (starts l hl) with further | same
    · exact old.2 l j further ordered
    subst l
    have after := Fin.lt_def.mp ordered
    let k : Fin m := ⟨e.val + 1, by have := j.isLt; omega⟩
    have kLe : k ≤ j := Fin.le_def.mpr (by dsimp only [k]; omega)
    rcases lt_or_eq_of_le kLe with distinct | eq
    · have h₁ := adjacent k rfl
      have h₂ := old.2 k j (Fin.lt_def.mpr (by dsimp only [k]; omega)) distinct
      exact ⟨by linarith only [nonnegative, h₁.1, h₂.1], by linarith only [nonnegative, h₁.2, h₂.2]⟩
    · exact eq ▸ adjacent k rfl

private theorem leadingRemainder_floor {a total M T : ℝ} (ha : 0 < a) (hS : 0 ≤ total)
    (hM : 0 < M) (hT : 0 < T) :
    ∃ ε floor : ℝ, 0 < ε ∧ 1 ≤ floor ∧ Real.log (1 / ε) ≤ floor ∧
      ∀ f v g s : ℝ, floor ≤ f → floor ≤ v →
        |g - a * Real.exp f| ≤ total * (ε * Real.exp f) + M →
        |s - a * (Real.exp f * v)| ≤ total * (ε * (Real.exp f * v)) + M →
        (T ≤ a * Real.exp f / 4 ∧ a * Real.exp f / 2 ≤ g ∧ g ≤ 3 * a * Real.exp f / 2) ∧
        (T ≤ a * (Real.exp f * v) / 4 ∧ a * (Real.exp f * v) / 2 ≤ s ∧
          s ≤ 3 * a * (Real.exp f * v) / 2) := by
  let η := a / 4
  have hη : 0 < η := div_pos ha (by norm_num)
  let ε := η / (total + 1)
  have totalPos : 0 < total + 1 := by linarith only [hS]
  have hε : 0 < ε := div_pos hη totalPos
  have expense : total * ε ≤ η := by
    have bound : ε * (total + 1) = η := div_mul_cancel₀ _ totalPos.ne'
    nlinarith only [bound, hε]
  let ratio := (M + T + 1) / η
  have ratioPos : 0 < ratio := div_pos (by linarith only [hM, hT]) hη
  let floor := max 1 (max (Real.log (1 / ε)) (Real.log ratio))
  refine ⟨ε, floor, hε, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro f v g s hf hv value rate
  let x := Real.exp f
  have xPos : 0 < x := Real.exp_pos _
  have hvOne : 1 ≤ v := (le_max_left _ _).trans hv
  have hvNonneg : 0 ≤ v := zero_le_one.trans hvOne
  have expLarge : ratio ≤ x := by
    have h := Real.exp_le_exp.mpr ((le_max_right (Real.log (1 / ε)) (Real.log ratio)).trans
      ((le_max_right _ _).trans hf))
    rwa [Real.exp_log ratioPos] at h
  have budget : M + T + 1 ≤ η * x := calc
    _ = η * ratio := by dsimp only [ratio]; field_simp [hη.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left expLarge hη.le
  have grown : η * x ≤ η * (x * v) := by
    rw [← mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hvOne (mul_nonneg hη.le xPos.le)
  have vCost : M ≤ η * x := by linarith only [budget, hT]
  have sCost : M ≤ η * (x * v) := vCost.trans grown
  have smallValue : |g - a * x| ≤ a * x / 2 := by
    apply value.trans
    rw [← mul_assoc total ε x]
    exact (add_le_add (mul_le_mul_of_nonneg_right expense xPos.le) vCost).trans_eq
      (by dsimp only [η]; ring)
  have smallRate : |s - a * (x * v)| ≤ a * (x * v) / 2 := by
    apply rate.trans
    rw [← mul_assoc total ε (x * v)]
    exact (add_le_add (mul_le_mul_of_nonneg_right expense (mul_nonneg xPos.le hvNonneg)) sCost).trans_eq
      (by dsimp only [η]; ring)
  obtain ⟨vLower, vUpper⟩ := abs_le.mp smallValue
  obtain ⟨sLower, sUpper⟩ := abs_le.mp smallRate
  change M + T + 1 ≤ a / 4 * x at budget
  change a / 4 * x ≤ a / 4 * (x * v) at grown
  exact ⟨⟨by linarith only [budget, hM], by linarith only [vLower], by linarith only [vUpper]⟩,
    ⟨by linarith only [budget, grown, hM], by linarith only [sLower], by linarith only [sUpper]⟩⟩

/-- The order bounds of the later suffix pay absolute lower bounds for a
new dependent row, uniformly over bounded background values and first jets.
Source: `02-flags.tex:366–387,409–424`. -/
theorem dependentRow_of_referenceTailBounds {i c : Fin m} (child : LeadingChild F i c)
    {M T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (t : ℝ), P.start < t → ReferenceTailBounds P i t floor →
      |P.referenceBackground t i| ≤ M → |deriv (fun u => P.referenceBackground u i) t| ≤ M →
      let a := F.coefficient i c
      let z := P.scale c t
      let v := P.rate c t
      (T ≤ a * z / 4 ∧ a * z / 2 ≤ P.referenceLog i t ∧ P.referenceLog i t ≤ 3 * a * z / 2) ∧
      (T ≤ a * (z * v) / 4 ∧ a * (z * v) / 2 ≤ P.rate i t ∧ P.rate i t ≤ 3 * a * (z * v) / 2) := by
  let total := ∑ l, |F.coefficient i l|
  have totalNonneg : 0 ≤ total := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨ε, floor, hε, one, logFloor, finish⟩ := leadingRemainder_floor child.2.2.1 totalNonneg hM hT
  refine ⟨floor, fun P t started ready bg dBg => ?_⟩
  have later : i < c := child.2.1
  have hc := ready.1 c later
  have gaps l (hl : c < l) := logFloor.trans (ready.2 c l later hl).1
  have speeds l (hl : c < l) : 0 ≤ P.rate l t ∧ P.rate l t ≤ P.rate c t := by
    have nonneg := zero_le_one.trans one
    exact ⟨nonneg.trans (ready.1 l (later.trans hl)).2,
      sub_nonneg.mp (nonneg.trans (ready.2 c l later hl).2)⟩
  have row := FreePath.dependentRow_remainder P started child.1 hε child.2.2.2 gaps
    (zero_le_one.trans (one.trans hc.2)) speeds bg dBg
  exact finish _ _ _ _ hc.1 hc.2 row.1 row.2

/-- Bounds for the already ordered later suffix also pay a new dependent
logarithmic gap. The first nonzero coefficient is fixed by the original
selected flag. Source: `02-flags.tex:240–247,409–424,495–505`. -/
theorem dependentGap_of_referenceTailBounds {i j c : Fin m}
    (depI : i ∉ range F.freeNode) (depJ : j ∉ range F.freeNode) (later : i < c)
    (positive : 0 < F.coefficient i c - F.coefficient j c)
    (earlier : ∀ l, l < c → F.coefficient i l - F.coefficient j l = 0)
    {M T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (t : ℝ), P.start < t → ReferenceTailBounds P i t floor →
      |P.referenceBackground t i - P.referenceBackground t j| ≤ M →
      |deriv (fun u => P.referenceBackground u i) t - deriv (fun u => P.referenceBackground u j) t| ≤ M →
      let a := F.coefficient i c - F.coefficient j c
      let z := P.scale c t
      let v := P.rate c t
      let gap := P.referenceLog i t - P.referenceLog j t
      let rate := P.rate i t - P.rate j t
      (T ≤ a * z / 4 ∧ a * z / 2 ≤ gap ∧ gap ≤ 3 * a * z / 2) ∧
      (T ≤ a * (z * v) / 4 ∧ a * (z * v) / 2 ≤ rate ∧ rate ≤ 3 * a * (z * v) / 2) := by
  let total := ∑ l, |F.coefficient i l - F.coefficient j l|
  have totalNonneg : 0 ≤ total := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨ε, floor, hε, one, logFloor, finish⟩ := leadingRemainder_floor positive totalNonneg hM hT
  refine ⟨floor, fun P t started ready bg dBg => ?_⟩
  have hc := ready.1 c later
  have gaps l (hl : c < l) := logFloor.trans (ready.2 c l later hl).1
  have speeds l (hl : c < l) : 0 ≤ P.rate l t ∧ P.rate l t ≤ P.rate c t := by
    have nonneg := zero_le_one.trans one
    exact ⟨nonneg.trans (ready.1 l (later.trans hl)).2,
      sub_nonneg.mp (nonneg.trans (ready.2 c l later hl).2)⟩
  have gap := FreePath.dependentGap_remainder P started depI depJ hε earlier gaps
    (zero_le_one.trans (one.trans hc.2)) speeds bg dBg
  exact finish _ _ _ _ hc.1 hc.2 gap.1 gap.2

#print axioms dependentRow_of_referenceTailBounds
#print axioms dependentGap_of_referenceTailBounds
#print axioms ReferenceTailBounds.prepend

variable {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The retained free logarithm and its speed read their original numerical
floors after any smooth replacement of the actual ordinary backgrounds.
Source: `02-flags.tex:288–336,366–387`; `04-calculus.tex:46–57,795–812`. -/
theorem controlledFamily_freeReferenceFloor (A : ControlledPacketTests F b R ι)
    {i : Fin m} (free : i ∈ range F.freeNode) (floor : ℝ) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, H.Ready (A.test a).path t → ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
        let P := FreePath.withReferenceBackground (A.test a).path β smooth
        floor ≤ P.referenceLog i t ∧ floor ≤ P.rate i t := by
  let logFloor : RateExpression m × ℝ := (.logarithm i, floor)
  let speedFloor : RateExpression m × ℝ := (.speed i, floor)
  let H : RateThreshold m := ⟨[logFloor, speedFloor]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e mem
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
  intro a t ready β smooth P
  have sameLog : P.referenceLog i = (A.test a).path.referenceLog i :=
    FreePath.withReferenceBackground_log_eq (A.test a).path β smooth free
  have sameRate : P.rate i = (A.test a).path.rate i := congrArg deriv sameLog
  rw [sameLog, sameRate]
  exact ⟨ready logFloor (by simp [H]), ready speedFloor (by simp [H])⟩

/-- Both gap floors between two retained free logarithms are also
unchanged when the backgrounds are replaced. Source:
`02-flags.tex:288–336,366–387`; `04-calculus.tex:46–57,795–812`. -/
theorem controlledFamily_freeGapFloor (A : ControlledPacketTests F b R ι)
    {i j : Fin m} (order : i < j) (freeI : i ∈ range F.freeNode) (freeJ : j ∈ range F.freeNode) (floor : ℝ) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, H.Ready (A.test a).path t → ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
        let P := FreePath.withReferenceBackground (A.test a).path β smooth
        floor ≤ P.referenceLog i t - P.referenceLog j t ∧ floor ≤ P.rate i t - P.rate j t := by
  let logFloor : RateExpression m × ℝ := (.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)), floor)
  let speedFloor : RateExpression m × ℝ := (.add (.speed i) (.mul (.constant (-1)) (.speed j)), floor)
  let H : RateThreshold m := ⟨[logFloor, speedFloor]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e mem
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨i, j, order, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, order, rfl⟩))
  intro a t ready β smooth P
  let old := (A.test a).path
  have sameLog (l : Fin m) (free : l ∈ range F.freeNode) : P.referenceLog l = old.referenceLog l :=
    FreePath.withReferenceBackground_log_eq old β smooth free
  have sameRate (l : Fin m) (free : l ∈ range F.freeNode) : P.rate l = old.rate l :=
    congrArg deriv (sameLog l free)
  have logReady : floor ≤ old.referenceLog i t + -1 * old.referenceLog j t := ready logFloor (by simp [H])
  have speedReady : floor ≤ old.rate i t + -1 * old.rate j t := ready speedFloor (by simp [H])
  rw [sameLog i freeI, sameLog j freeJ, sameRate i freeI, sameRate j freeJ]
  exact ⟨by linarith only [logReady], by linarith only [speedReady]⟩

#print axioms controlledFamily_freeReferenceFloor
#print axioms controlledFamily_freeGapFloor

end Hilbert16.CleanRoom
