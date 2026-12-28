import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.Retest.JetProduct
/-!
# Quantitative products of independent jets

The finite positional Leibniz formula gives explicit constants for products.
Exponential orders add, including a negative order representing growth of a
raw factor. Thus extra transition depth pays the loss from that factor.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.Retest Set

variable {d : ℕ}

theorem norm_listSum_le {ι : Type} (L : List ι) (f : ι → ℂ) (K : ℝ)
    (hf : ∀ i ∈ L, ‖f i‖ ≤ K) : ‖(L.map f).sum‖ ≤ (L.length : ℝ) * K := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc
      ‖f i + (L.map f).sum‖ ≤ ‖f i‖ + ‖(L.map f).sum‖ := norm_add_le _ _
      _ ≤ K + (L.length : ℝ) * K :=
        add_le_add (hf i List.mem_cons_self) (ih (fun j hj => hf j (List.mem_cons_of_mem i hj)))
      _ = _ := by push_cast; ring

/-- A derivative word of length r produces exactly 2^r positional
terms, each bounded by the two actual subword bounds. -/
theorem norm_independentJet_mul_le {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U)
    {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hfj : ∀ w, w.Sublist word → ‖complexIndependentJet w f x‖ ≤ A)
    (hgj : ∀ w, w.Sublist word → ‖complexIndependentJet w g x‖ ≤ B) :
    ‖complexIndependentJet word (fun y => f y * g y) x‖ ≤
      (2 : ℝ) ^ word.length * A * B := by
  rw [independentJet_mul hU hf hg word hx]
  calc
    _ ≤ ((derivativePartitions word).length : ℝ) * (A * B) := by
      apply norm_listSum_le
      intro p hp
      rw [norm_mul]
      have hw := derivativePartitions_sublist word hp
      exact mul_le_mul (hfj p.1 hw.1) (hgj p.2 hw.2) (norm_nonneg _) hA
    _ = _ := by
      simp only [length_derivativePartitions, Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- The two exponential orders can be arbitrary real numbers. A
growing raw factor is represented by a negative order.
Source: 04-calculus.tex:280–313. -/
theorem independentJet_product_exponential_bound
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U)
    {Kf Kg Mf Mg s : ℝ} (hKf : 0 ≤ Kf) (hKg : 0 ≤ Kg)
    (hfj : ∀ w, w.Sublist word →
      ‖complexIndependentJet w f x‖ ≤ Kf * Real.exp (-Mf * s))
    (hgj : ∀ w, w.Sublist word →
      ‖complexIndependentJet w g x‖ ≤ Kg * Real.exp (-Mg * s)) :
    ‖complexIndependentJet word (fun y => f y * g y) x‖ ≤
      (2 : ℝ) ^ word.length * Kf * Kg * Real.exp (-(Mf + Mg) * s) := by
  calc
    _ ≤ (2 : ℝ) ^ word.length * (Kf * Real.exp (-Mf * s)) *
        (Kg * Real.exp (-Mg * s)) :=
      norm_independentJet_mul_le hU hf hg word hx
        (mul_nonneg hKf (Real.exp_pos _).le) (mul_nonneg hKg (Real.exp_pos _).le) hfj hgj
    _ = _ := by
      rw [show -(Mf + Mg) * s = -Mf * s + -Mg * s by ring, Real.exp_add]
      ring

/-- A raw growing factor costs exactly its growth order. Additional
depth is chosen before any later outer-label narrowing. -/
theorem independentJet_remainder_times_raw_bound
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U)
    {Kf Kg M C s : ℝ} (hKf : 0 ≤ Kf) (hKg : 0 ≤ Kg)
    (hfj : ∀ w, w.Sublist word →
      ‖complexIndependentJet w f x‖ ≤ Kf * Real.exp (-M * s))
    (hgj : ∀ w, w.Sublist word →
      ‖complexIndependentJet w g x‖ ≤ Kg * Real.exp (C * s)) :
    ‖complexIndependentJet word (fun y => f y * g y) x‖ ≤
      (2 : ℝ) ^ word.length * Kf * Kg * Real.exp (-(M - C) * s) := by
  simpa only [neg_neg, sub_eq_add_neg] using
    independentJet_product_exponential_bound hU hf hg word hx hKf hKg hfj
      (Mg := -C) (by simpa only [neg_neg] using hgj)

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.norm_independentJet_mul_le
#print axioms Hilbert16.PacketCalculus.independentJet_product_exponential_bound
#print axioms Hilbert16.PacketCalculus.independentJet_remainder_times_raw_bound
