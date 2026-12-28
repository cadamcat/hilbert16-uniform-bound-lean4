import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.SubJetBounds
/-! # Product errors with separate bounds for each factor -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {q : ℕ}

/-- Separate bounds retain the sum of the factors' exponent lower bounds. -/
theorem subJetBound_list_prod_separate {ι : Type*} {L : List ι}
    {F : ι → ComplexSpace q → ℂ} {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hF : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    {x : ComplexSpace q} (hx : x ∈ U) {w : List (ComplexDerivativeSlot q)}
    {M : ι → ℝ} (hM : ∀ i ∈ L, 0 ≤ M i)
    (hFB : ∀ i ∈ L, SubJetBound (F i) x w (M i)) :
    SubJetBound (fun y => (L.map fun i => F i y).prod) x w
      (((2 : ℝ) ^ w.length) ^ L.length * (L.map M).prod) := by
  induction L with
  | nil => simpa using subJetBound_const (1 : ℂ) x w
  | cons a L ih =>
    have htail := ih (fun i hi => hF i (List.mem_cons_of_mem a hi))
      (fun i hi => hM i (List.mem_cons_of_mem a hi))
      (fun i hi => hFB i (List.mem_cons_of_mem a hi))
    have hprod := subJetBound_mul hU (hF a List.mem_cons_self)
      (list_prod_contDiffOn_local F fun i hi => hF i (List.mem_cons_of_mem a hi)) hx
      (hFB a List.mem_cons_self) htail
    simp only [List.map_cons, List.prod_cons]
    convert hprod using 1 <;> simp [List.length_cons, pow_succ] <;> ring

/-- Relative errors multiply the separate factor bounds, so negative
support exponents are added rather than replaced by their worst value. -/
theorem subJetBound_list_prod_relative_error {ι : Type*} {L : List ι}
    {F G : ι → ComplexSpace q → ℂ} {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hF : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    (hG : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (G i) U)
    {x : ComplexSpace q} (hx : x ∈ U) {w : List (ComplexDerivativeSlot q)}
    {M : ι → ℝ} {E : ℝ} (hM : ∀ i ∈ L, 0 ≤ M i) (hE : 0 ≤ E)
    (hFB : ∀ i ∈ L, SubJetBound (F i) x w (M i))
    (hGB : ∀ i ∈ L, SubJetBound (G i) x w (M i))
    (herr : ∀ i ∈ L, SubJetBound (fun y => F i y - G i y) x w (M i * E)) :
    SubJetBound (fun y => (L.map fun i => F i y).prod - (L.map fun i => G i y).prod) x w
      ((L.length : ℝ) * ((2 : ℝ) ^ w.length) ^ L.length * (L.map M).prod * E) := by
  induction L with
  | nil => simpa using subJetBound_const (0 : ℂ) x w
  | cons a L ih =>
    have htail := ih (fun i hi => hF i (List.mem_cons_of_mem a hi))
      (fun i hi => hG i (List.mem_cons_of_mem a hi))
      (fun i hi => hM i (List.mem_cons_of_mem a hi))
      (fun i hi => hFB i (List.mem_cons_of_mem a hi))
      (fun i hi => hGB i (List.mem_cons_of_mem a hi))
      (fun i hi => herr i (List.mem_cons_of_mem a hi))
    have hstep := subJetBound_product_error hU
      (hF a List.mem_cons_self)
      (list_prod_contDiffOn_local F fun i hi => hF i (List.mem_cons_of_mem a hi))
      (hG a List.mem_cons_self)
      (list_prod_contDiffOn_local G fun i hi => hG i (List.mem_cons_of_mem a hi)) hx
      (subJetBound_list_prod_separate hU
        (fun i hi => hF i (List.mem_cons_of_mem a hi)) hx
        (fun i hi => hM i (List.mem_cons_of_mem a hi))
        (fun i hi => hFB i (List.mem_cons_of_mem a hi)))
      (hGB a List.mem_cons_self) (herr a List.mem_cons_self) htail
    simp only [List.map_cons, List.prod_cons]
    convert hstep using 1 <;> simp [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ] <;> ring

end Hilbert16.ExponentialMonomial
