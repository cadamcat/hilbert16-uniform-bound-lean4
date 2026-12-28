import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogRates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
/-!
# Finite rate thresholds for triangular sensitivity

Source: 02-flags.tex:735–760; 03-separation.tex:1080–1092,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

def ulog_lead_speed (F : FlagSignature m k) (M : ℝ) (i : Fin m) : List (RateExpression m × ℝ) :=
  if hi : i ∈ Set.range F.freeNode then []
  else
    let j₀ := Classical.choose (F.leading i hi)
    let c := F.coefficient i j₀
    [(RateExpression.speed j₀, 4 * M / c)]

def ulog_lead_gaps (F : FlagSignature m k) (i : Fin m) : List (RateExpression m × ℝ) :=
  if hi : i ∈ Set.range F.freeNode then []
  else
    let j₀ := Classical.choose (F.leading i hi)
    let c := F.coefficient i j₀
    let S := ∑ l, |F.coefficient i l|
    let ε := c / (2 * (S + 1))
    (Finset.univ.filter (fun l : Fin m => j₀ < l)).toList.map
      (fun l => (RateExpression.add (.logarithm j₀) (.mul (.constant (-1)) (.logarithm l)), Real.log (1 / ε)))

def ulog_comparisons (F : FlagSignature m k) (M : ℝ) : List (RateExpression m × ℝ) :=
  ((Finset.univ : Finset (Fin m)).toList.map (fun j => (RateExpression.speed j, (1 : ℝ)))) ++
  ((Finset.univ : Finset (Fin m)).toList.flatMap (ulog_lead_speed F M)) ++
  ((Finset.univ : Finset (Fin m)).toList.flatMap (ulog_lead_gaps F))

def ulog_threshold (F : FlagSignature m k) (M : ℝ) : RateThreshold m :=
  ⟨ulog_comparisons F M⟩

theorem ulog_clockFree (F : FlagSignature m k) (M : ℝ) : (ulog_threshold F M).ClockFree := by
  intro e he
  change e ∈ ulog_comparisons F M at he
  simp only [ulog_comparisons, List.mem_append] at he
  rcases he with (h1 | h2) | h3
  · rw [List.mem_map] at h1
    obtain ⟨j, -, rfl⟩ := h1
    simp [RateExpression.ClockFree]
  · rw [List.mem_flatMap] at h2
    obtain ⟨i, -, hi⟩ := h2
    unfold ulog_lead_speed at hi
    split_ifs at hi with hfree
    · contradiction
    · simp only [List.mem_singleton] at hi
      obtain rfl := hi
      simp [RateExpression.ClockFree]
  · rw [List.mem_flatMap] at h3
    obtain ⟨i, -, hi⟩ := h3
    unfold ulog_lead_gaps at hi
    split_ifs at hi with hfree
    · contradiction
    · rw [List.mem_map] at hi
      obtain ⟨l, -, rfl⟩ := hi
      simp [RateExpression.ClockFree]

theorem ulog_familyGate {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ) (M : ℝ) :
    familyGate A (ulog_threshold F M) := by
  intro e he
  change e ∈ ulog_comparisons F M at he
  simp only [ulog_comparisons, List.mem_append] at he
  rcases he with (h1 | h2) | h3
  · rw [List.mem_map] at h1
    obtain ⟨j, -, rfl⟩ := h1
    obtain ⟨t, ht, heq⟩ := A.speed_comparisons j
    exact ⟨t, ht, heq.symm⟩
  · rw [List.mem_flatMap] at h2
    obtain ⟨i, -, hi⟩ := h2
    unfold ulog_lead_speed at hi
    split_ifs at hi with hfree
    · contradiction
    · simp only [List.mem_singleton] at hi
      obtain rfl := hi
      let j₀ := Classical.choose (F.leading i hfree)
      obtain ⟨t, ht, heq⟩ := A.speed_comparisons j₀
      exact ⟨t, ht, heq.symm⟩
  · rw [List.mem_flatMap] at h3
    obtain ⟨i, -, hi⟩ := h3
    unfold ulog_lead_gaps at hi
    split_ifs at hi with hfree
    · contradiction
    · rw [List.mem_map] at hi
      obtain ⟨l, hl, rfl⟩ := hi
      rw [Finset.mem_toList, Finset.mem_filter] at hl
      let j₀ := Classical.choose (F.leading i hfree)
      obtain ⟨t, ht, heq⟩ := A.gap_comparisons j₀ l hl.2
      exact ⟨t, ht, heq.symm⟩

theorem ulog_ready_rate {P : FreePath F} {M : ℝ} {u : ℝ}
    (hready : (ulog_threshold F M).Ready P u) (j : Fin m) :
    1 ≤ P.rate j u := by
  have hmem : (RateExpression.speed j, (1 : ℝ)) ∈ (ulog_threshold F M).comparisons := by
    change (RateExpression.speed j, (1 : ℝ)) ∈ ulog_comparisons F M
    simp only [ulog_comparisons, List.mem_append]
    left; left
    rw [List.mem_map]
    exact ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩
  exact hready (RateExpression.speed j, 1) hmem

set_option linter.deprecated false in
theorem ulog_ready_lead_speed {P : FreePath F} {M : ℝ} {u : ℝ}
    (hready : (ulog_threshold F M).Ready P u) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    let j₀ := Classical.choose (F.leading i hi)
    let c := F.coefficient i j₀
    4 * M / c ≤ P.rate j₀ u := by
  intro j₀ c
  have hmem : (RateExpression.speed j₀, 4 * M / c) ∈ (ulog_threshold F M).comparisons := by
    change (RateExpression.speed j₀, 4 * M / c) ∈ ulog_comparisons F M
    simp only [ulog_comparisons, List.mem_append]
    left; right
    rw [List.mem_flatMap]
    refine ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), ?_⟩
    unfold ulog_lead_speed
    rw [dif_neg hi]
    exact List.mem_singleton_self _
  exact hready (RateExpression.speed j₀, 4 * M / c) hmem

set_option linter.deprecated false in
theorem ulog_ready_gap {P : FreePath F} {M : ℝ} {u : ℝ}
    (hready : (ulog_threshold F M).Ready P u) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    let j₀ := Classical.choose (F.leading i hi)
    let c := F.coefficient i j₀
    let S := ∑ l, |F.coefficient i l|
    let ε := c / (2 * (S + 1))
    ∀ l, j₀ < l → Real.exp (P.referenceLog l u) ≤ ε * Real.exp (P.referenceLog j₀ u) := by
  intro j₀ c S ε l hjl
  have hmem : (RateExpression.add (.logarithm j₀) (.mul (.constant (-1)) (.logarithm l)), Real.log (1 / ε)) ∈
      (ulog_threshold F M).comparisons := by
    change _ ∈ ulog_comparisons F M
    simp only [ulog_comparisons, List.mem_append]
    right
    rw [List.mem_flatMap]
    refine ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), ?_⟩
    unfold ulog_lead_gaps
    rw [dif_neg hi]
    rw [List.mem_map]
    refine ⟨l, ?_, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ l, hjl⟩
  have heval := hready _ hmem
  dsimp [RateExpression.eval] at heval
  have h1 : Real.exp (P.referenceLog l u - P.referenceLog j₀ u) ≤ ε := by
    have hε_pos : 0 < ε := by
      have hc : 0 < F.coefficient i j₀ := (Classical.choose_spec (F.leading i hi)).2.1
      have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      positivity
    calc Real.exp (P.referenceLog l u - P.referenceLog j₀ u)
        ≤ Real.exp (-Real.log (1 / ε)) := by
          refine Real.exp_le_exp.mpr ?_
          linarith [heval]
      _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  calc Real.exp (P.referenceLog l u)
      = Real.exp (P.referenceLog l u - P.referenceLog j₀ u) * Real.exp (P.referenceLog j₀ u) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ ε * Real.exp (P.referenceLog j₀ u) := by gcongr

def ulog_Kd (F : FlagSignature m k) (i : Fin m) : ℝ :=
  if hi : i ∈ Set.range F.freeNode then 0
  else
    let j₀ := Classical.choose (F.leading i hi)
    let c := F.coefficient i j₀
    let S := ∑ l, |F.coefficient i l|
    4 * S / c

theorem ulog_Kd_nonneg (F : FlagSignature m k) (i : Fin m) : 0 ≤ ulog_Kd F i := by
  unfold ulog_Kd
  split_ifs with h
  · rfl
  · have hc : 0 < F.coefficient _ _ := (Classical.choose_spec (F.leading _ h)).2.1
    have hS : 0 ≤ ∑ l, |F.coefficient i l| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    positivity

def ulog_K (F : FlagSignature m k) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if hn : n + 1 ≤ m then
      if ⟨m - (n + 1), by omega⟩ ∈ Set.range F.freeNode then
        ulog_K F n
      else
        ulog_K F n + 1 + Real.exp 1 * ulog_K F n * ulog_Kd F ⟨m - (n + 1), by omega⟩
    else
      ulog_K F n

theorem ulog_K_nonneg (F : FlagSignature m k) (n : ℕ) : 0 ≤ ulog_K F n := by
  induction n with
  | zero => simp [ulog_K]
  | succ n ih =>
    unfold ulog_K
    split_ifs with hn hfree
    · exact ih
    · have := ulog_Kd_nonneg F ⟨m - (n + 1), by omega⟩
      positivity
    · exact ih

theorem ulog_K_mono (F : FlagSignature m k) (n : ℕ) :
    ulog_K F n ≤ ulog_K F (n + 1) := by
  change ulog_K F n ≤ if hn : n + 1 ≤ m then
      if ⟨m - (n + 1), by omega⟩ ∈ Set.range F.freeNode then
        ulog_K F n
      else
        ulog_K F n + 1 + Real.exp 1 * ulog_K F n * ulog_Kd F ⟨m - (n + 1), by omega⟩
    else
      ulog_K F n
  split_ifs with hn hfree
  · rfl
  · have hK := ulog_K_nonneg F n
    have hKd := ulog_Kd_nonneg F ⟨m - (n + 1), by omega⟩
    have : (0 : ℝ) ≤ 1 + Real.exp 1 * ulog_K F n * ulog_Kd F ⟨m - (n + 1), by omega⟩ := by
      positivity
    linarith
  · rfl

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
