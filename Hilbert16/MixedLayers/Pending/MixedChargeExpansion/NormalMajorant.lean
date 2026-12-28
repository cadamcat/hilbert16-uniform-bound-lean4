import Mathlib.Analysis.SpecificLimits.Normed
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Numbering
/-! # Summable majorants for charge-indexed inverse-clock series -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem summable_cut_pair (φ : ℕ → ℝ) (hφ0 : ∀ q, 0 ≤ φ q) (hφ : Summable φ) (A : ℕ) :
    Summable (fun p : ℕ × ℕ => if p.1 ≤ A then φ p.2 else 0) := by
  have hf0 : (0 : ℕ × ℕ → ℝ) ≤ fun p => if p.1 ≤ A then φ p.2 else 0 := fun p => by
    dsimp only
    split_ifs
    · exact hφ0 _
    · exact le_refl _
  rw [summable_prod_of_nonneg hf0]
  constructor
  · intro x
    by_cases hx : x ≤ A
    · simpa [hx] using hφ
    · simp [hx]
  · refine summable_of_ne_finset_zero (s := Finset.range (A + 1)) (fun x hx => ?_)
    have hxA : ¬ x ≤ A := by
      rw [Finset.mem_range] at hx
      omega
    simp [hxA]

theorem summable_shift_poly (L : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun q : ℕ => (C + (q : ℝ)) ^ L * (1 / 4 : ℝ) ^ q) := by
  have hf := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) L (r := (1 / 4 : ℝ))
    (by norm_num)
  have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ L * (1 / 4 : ℝ) ^ n) := by
    have h2 := ((summable_nat_add_iff 1).mpr hf).mul_left 4
    refine h2.congr (fun n => ?_)
    push_cast
    field_simp
    ring
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) (h1.mul_left ((C + 1) ^ L))
  · have : (0 : ℝ) ≤ C + (q : ℝ) := by positivity
    positivity
  · have hle : C + (q : ℝ) ≤ (C + 1) * ((q : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    calc (C + (q : ℝ)) ^ L * (1 / 4 : ℝ) ^ q
        ≤ ((C + 1) * ((q : ℝ) + 1)) ^ L * (1 / 4 : ℝ) ^ q :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle L) (by positivity)
      _ = (C + 1) ^ L * (((q : ℝ) + 1) ^ L * (1 / 4 : ℝ) ^ q) := by
          rw [mul_pow]
          ring

def optMajorant {T : Type*} (P : T → Prop) [DecidablePred P] (φ : ℕ → ℝ) (A : ℕ) :
    Option (T × ℕ × ℕ) → ℝ
  | none => φ 0
  | some (t, a, q) => if P t ∧ a ≤ A then φ q else 0

/-- A majorant over the indices of a countable family of terms, which is supported on the terms whose
charge predicate holds (a predicate with at most one solution), is summable. -/
theorem summable_option_majorant {T : Type*} (P : T → Prop) [DecidablePred P]
    (hP : ∀ t t', P t → P t' → t = t') (φ : ℕ → ℝ) (hφ0 : ∀ q, 0 ≤ φ q) (hφ : Summable φ) (A : ℕ) :
    Summable (optMajorant P φ A) := by
  classical
  have hsplit : optMajorant P φ A =
      fun i => (if i = none then φ 0 else 0) +
        (match i with
          | none => 0
          | some (t, a, q) => if P t ∧ a ≤ A then φ q else 0) := by
    funext i
    cases i with
    | none => simp [optMajorant]
    | some x => simp [optMajorant]
  rw [hsplit]
  refine Summable.add ?_ ?_
  · exact summable_of_ne_finset_zero (s := {none}) (fun i hi => by
      have : i ≠ none := fun h => hi (by simp [h])
      simp [this])
  · by_cases hT : ∃ t0, P t0
    · obtain ⟨t0, ht0⟩ := hT
      let ψ : ℕ × ℕ → Option (T × ℕ × ℕ) := fun p => some (t0, p.1, p.2)
      have hψ : Function.Injective ψ := by
        intro p q h
        simp only [ψ, Option.some.injEq, Prod.mk.injEq] at h
        exact Prod.ext h.2.1 h.2.2
      have hzero : ∀ x ∉ Set.range ψ,
          (match x with
            | none => (0 : ℝ)
            | some (t, a, q) => if P t ∧ a ≤ A then φ q else 0) = 0 := by
        intro x hx
        cases x with
        | none => rfl
        | some y =>
          obtain ⟨t, a, q⟩ := y
          by_cases hc : P t ∧ a ≤ A
          · exfalso
            apply hx
            refine ⟨(a, q), ?_⟩
            have : t = t0 := hP t t0 hc.1 ht0
            simp [ψ, this]
          · simp [hc]
      refine (hψ.summable_iff hzero).1 ?_
      have hcomp : (fun p : ℕ × ℕ => (match ψ p with
            | none => (0 : ℝ)
            | some (t, a, q) => if P t ∧ a ≤ A then φ q else 0)) =
          fun p : ℕ × ℕ => if p.1 ≤ A then φ p.2 else 0 := by
        funext p
        simp [ψ, ht0]
      rw [Function.comp_def, hcomp]
      exact summable_cut_pair φ hφ0 hφ A
    · refine (summable_zero : Summable (fun _ : Option (T × ℕ × ℕ) => (0 : ℝ))).congr (fun i => ?_)
      cases i with
      | none => rfl
      | some y =>
        obtain ⟨t, a, q⟩ := y
        have : ¬ P t := fun h => hT ⟨t, h⟩
        simp [this]

/-- The cutoff majorant is nonnegative. -/
theorem optMajorant_nonneg {T : Type*} (P : T → Prop) [DecidablePred P] (φ : ℕ → ℝ)
    (hφ0 : ∀ q, 0 ≤ φ q) (A : ℕ) (i : Option (T × ℕ × ℕ)) : 0 ≤ optMajorant P φ A i := by
  cases i with
  | none => exact hφ0 0
  | some x =>
    obtain ⟨t, a, q⟩ := x
    simp only [optMajorant]
    split_ifs
    · exact hφ0 _
    · exact le_refl _

/-- The cutoff majorant transported to the natural numbers of the comparable numbering. -/
theorem exists_numbering_majorant {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ ν : ℝ) (φ : ℕ → ℝ) (hφ0 : ∀ q, 0 ≤ φ q) (hφ : Summable φ) (A : ℕ) :
    ∃ W : ℕ → ℝ, (∀ n, 0 ≤ W n) ∧ Summable W ∧
      ∀ i : MixedComparableIndex S c₀,
        W (mixedComparableNumbering S c₀ i) =
          optMajorant (fun t : mixedTreeChargeSet S c₀ => (t : ℝ) = ν) φ A i := by
  classical
  let P : mixedTreeChargeSet S c₀ → Prop := fun t => (t : ℝ) = ν
  have hP : ∀ t t', P t → P t' → t = t' := fun t t' h h' => Subtype.ext (h.trans h'.symm)
  have hm := summable_option_majorant P hP φ hφ0 hφ A
  let m : MixedComparableIndex S c₀ → ℝ := optMajorant P φ A
  let W : ℕ → ℝ := fun n => if h : ∃ i, mixedComparableNumbering S c₀ i = n then m h.choose else 0
  have hinj := numbering_injective (S := S) c₀
  have hW : ∀ i, W (mixedComparableNumbering S c₀ i) = m i := by
    intro i
    have hex : ∃ j, mixedComparableNumbering S c₀ j = mixedComparableNumbering S c₀ i := ⟨i, rfl⟩
    have hch : hex.choose = i := hinj hex.choose_spec
    simp only [W, dif_pos hex]
    rw [hch]
  have hzero : ∀ x ∉ Set.range (mixedComparableNumbering S c₀), W x = 0 := by
    intro x hx
    have hnot : ¬ ∃ i, mixedComparableNumbering S c₀ i = x := fun ⟨i, hi⟩ => hx ⟨i, hi⟩
    simp only [W, dif_neg hnot]
  refine ⟨W, fun n => ?_, ?_, fun i => hW i⟩
  · by_cases h : ∃ i, mixedComparableNumbering S c₀ i = n
    · simp only [W, dif_pos h]
      exact optMajorant_nonneg P φ hφ0 A _
    · simp only [W, dif_neg h, le_refl]
  · refine (hinj.summable_iff hzero).1 ?_
    have hfun : W ∘ mixedComparableNumbering S c₀ = m := funext hW
    rw [hfun]
    exact hm

/-- A nonnegative summable sequence composed with the quotient by `M ≥ 1` stays summable: every value is
taken at most `M` times. -/
theorem summable_nat_div (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf : Summable f) (M : ℕ)
    (hM : 0 < M) : Summable (fun p : ℕ => f (p / M)) := by
  refine summable_of_sum_range_le (fun p => hf0 _) (c := M * ∑' n, f n) ?_
  intro N
  have hmaps : ∀ p ∈ Finset.range N, p / M ∈ (Finset.range N).image (fun p => p / M) := fun p hp =>
    Finset.mem_image_of_mem _ hp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ y ∈ (Finset.range N).image (fun p => p / M),
      ∑ p ∈ (Finset.range N).filter (fun p => p / M = y), f (p / M) ≤ M * f y := by
    intro y _
    have hcard : ((Finset.range N).filter (fun p => p / M = y)).card ≤ M := by
      have hsub : (Finset.range N).filter (fun p => p / M = y) ⊆ Finset.Ico (y * M) (y * M + M) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_Ico]
        have h1 := Nat.div_add_mod p M
        have h2 := Nat.mod_lt p hM
        rw [hp.2] at h1
        constructor <;> linarith [Nat.zero_le (p % M), mul_comm M y]
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    have hconst : ∑ p ∈ (Finset.range N).filter (fun p => p / M = y), f (p / M) =
        ((Finset.range N).filter (fun p => p / M = y)).card * f y := by
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2])]
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf0 y)
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun n _ => hf0 n)) (by positivity)

end Hilbert16.MixedLayers.MixedChargeExpansion
