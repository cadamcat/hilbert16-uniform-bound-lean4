import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.TerminalIsolation.JetExponential
import Hilbert16.PackageProofs.TerminalIsolation.JetProducts
/-!
# Product jet norm bounds on finite derivative words

Source: 03-separation.tex:132–147,1065–1116; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem terminalListNormSum_le (xs : List ℂ) :
    ‖xs.sum‖ ≤ (xs.map fun z => ‖z‖).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
      simp only [List.sum_cons, List.map_cons, List.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem terminalDerivativePartitions_sublist {α : Type}
    (word : List α) :
    ∀ q ∈ terminalDerivativePartitions word, q.1.Sublist word ∧ q.2.Sublist word := by
  induction word with
  | nil =>
      intro q hq
      simp only [terminalDerivativePartitions, List.mem_singleton] at hq
      subst hq
      exact ⟨List.nil_sublist [], List.nil_sublist []⟩
  | cons slot rest ih =>
      intro q hq
      simp only [terminalDerivativePartitions, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨q0, hq0, rfl⟩ | ⟨q0, hq0, rfl⟩
      · obtain ⟨h1, h2⟩ := ih q0 hq0
        exact ⟨h1.cons_cons slot, h2.cons slot⟩
      · obtain ⟨h1, h2⟩ := ih q0 hq0
        exact ⟨h1.cons slot, h2.cons_cons slot⟩

theorem terminalMulJet_norm_le {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U)
    {Af Ag : ℝ}
    (hfB : ∀ q, q.Sublist word → ‖complexIndependentJet q f x‖ ≤ Af)
    (hgB : ∀ q, q.Sublist word → ‖complexIndependentJet q g x‖ ≤ Ag) :
    ‖complexIndependentJet word (fun y => f y * g y) x‖ ≤
      (2 : ℝ) ^ word.length * Af * Ag := by
  rw [terminalIndependentJet_mul hU hf hg word hx]
  have hAf : 0 ≤ Af := le_trans (norm_nonneg _) (hfB [] (List.nil_sublist word))
  have hterm : ∀ q ∈ terminalDerivativePartitions word,
      ‖complexIndependentJet q.1 f x * complexIndependentJet q.2 g x‖ ≤ Af * Ag := by
    intro q hq
    obtain ⟨h1, h2⟩ := terminalDerivativePartitions_sublist word q hq
    calc
      ‖complexIndependentJet q.1 f x * complexIndependentJet q.2 g x‖ ≤
          ‖complexIndependentJet q.1 f x‖ * ‖complexIndependentJet q.2 g x‖ :=
        norm_mul_le _ _
      _ ≤ Af * Ag :=
        mul_le_mul (hfB q.1 h1) (hgB q.2 h2) (norm_nonneg _) hAf
  calc
    ‖((terminalDerivativePartitions word).map fun q =>
        complexIndependentJet q.1 f x * complexIndependentJet q.2 g x).sum‖ ≤
        (((terminalDerivativePartitions word).map fun q =>
          complexIndependentJet q.1 f x * complexIndependentJet q.2 g x).map
          fun z => ‖z‖).sum :=
      terminalListNormSum_le _
    _ = ((terminalDerivativePartitions word).map fun q =>
        ‖complexIndependentJet q.1 f x * complexIndependentJet q.2 g x‖).sum := by
      simp only [List.map_map, Function.comp_def]
    _ ≤ ((terminalDerivativePartitions word).map fun q =>
          ‖complexIndependentJet q.1 f x * complexIndependentJet q.2 g x‖).length •
        (Af * Ag) := by
      apply List.sum_le_length_nsmul
      intro z hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
      exact hterm q hq
    _ = (terminalDerivativePartitions word).length • (Af * Ag) := by
      rw [List.length_map]
    _ = (2 : ℝ) ^ word.length * Af * Ag := by
      rw [nsmul_eq_mul, terminalDerivativePartitions_length, Nat.cast_pow]
      ring

/-- A coordinate exponential multiplier costs only a finite word factor. -/
theorem terminalExpMul_jet_norm_le {d : ℕ} (j : Fin d) (a : ℝ)
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U)
    {M : ℝ} (hM : ∀ q, q.Sublist word → ‖complexIndependentJet q f x‖ ≤ M) :
    ‖complexIndependentJet word (fun y => Complex.exp ((a : ℂ) * y j) * f y) x‖ ≤
      ((2 : ℝ) ^ word.length * max 1 |a| ^ word.length) * M * Real.exp (a * (x j).re) := by
  have he : ∀ q, q.Sublist word →
      ‖complexIndependentJet q (fun y => Complex.exp ((a : ℂ) * y j)) x‖ ≤
        max 1 |a| ^ word.length * Real.exp (a * (x j).re) := by
    intro q hq
    simpa [Complex.re_ofReal_mul] using terminalExpSubword_norm_le j (a : ℂ) word q hq x
  have hmul := terminalMulJet_norm_le hU (terminalExpCoord_contDiff j (a : ℂ)).contDiffOn
    hf word hx he hM
  calc
    _ ≤ (2 : ℝ) ^ word.length *
        (max 1 |a| ^ word.length * Real.exp (a * (x j).re)) * M := hmul
    _ = _ := by ring

end Hilbert16.PackageProofs.TerminalIsolation
