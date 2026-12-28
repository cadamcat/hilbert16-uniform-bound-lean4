import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Defects
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Formulas
import Hilbert16.OrdinaryPacketPackages.Affine.Growth
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Sources
/-!
# Coefficient bounds and absorbed growth under an affine change

Over a finite set of new words, the expansion coefficients of words and of
defects are bounded by one constant. On the band proper, where the real part of
the current scale is at least one, the logarithm of that constant is absorbed by
the growth constant.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {n k : ℕ} (L : Space n ≃L[ℝ] Space n)

local notation "Slot" => ComplexDerivativeSlot (n + k)

/-- The total size of the expansion coefficients of a word. -/
def wordMass (w : List Slot) : ℝ :=
  ∑ σ : Fin w.length → Slot, ‖(wordCoeff L w (List.ofFn σ) : ℂ)‖

theorem wordMass_nonneg (w : List Slot) : 0 ≤ wordMass L w :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem abs_wordCoeff_le_wordMass (w : List Slot) (τ : Fin w.length → Slot) :
    |wordCoeff L w (List.ofFn τ)| ≤ wordMass L w := by
  have h := Finset.single_le_sum (f := fun σ : Fin w.length → Slot =>
    ‖(wordCoeff L w (List.ofFn σ) : ℂ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)
  simpa [wordMass, Complex.norm_real, Real.norm_eq_abs] using h

/-- One bound for all word and defect coefficients over a finite set of words. -/
def coeffBound (W : Finset (List Slot)) : ℝ :=
  (1 + ∑ j : Fin (n + k), ∑ j' : Fin (n + k), |indexCoeff L j j'|) *
    (1 + ∑ w ∈ W, wordMass L w)

theorem one_le_indexFactor :
    (1 : ℝ) ≤ 1 + ∑ j : Fin (n + k), ∑ j' : Fin (n + k), |indexCoeff L j j'| := by
  have : 0 ≤ ∑ j : Fin (n + k), ∑ j' : Fin (n + k), |indexCoeff L j j'| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem one_le_wordFactor (W : Finset (List Slot)) : (1 : ℝ) ≤ 1 + ∑ w ∈ W, wordMass L w := by
  have : 0 ≤ ∑ w ∈ W, wordMass L w := Finset.sum_nonneg fun w _ => wordMass_nonneg L w
  linarith

theorem one_le_coeffBound (W : Finset (List Slot)) : 1 ≤ coeffBound L W :=
  one_le_mul_of_one_le_of_one_le (one_le_indexFactor L) (one_le_wordFactor L W)

theorem wordMass_le_wordFactor {W : Finset (List Slot)} {w : List Slot} (hw : w ∈ W) :
    wordMass L w ≤ 1 + ∑ w ∈ W, wordMass L w := by
  have := Finset.single_le_sum (fun w _ => wordMass_nonneg L w) hw
  linarith

theorem wordFactor_le_coeffBound (W : Finset (List Slot)) :
    1 + ∑ w ∈ W, wordMass L w ≤ coeffBound L W :=
  le_mul_of_one_le_left (by linarith [one_le_wordFactor L W]) (one_le_indexFactor L)

theorem max_wordMass_le {W : Finset (List Slot)} {w : List Slot} (hw : w ∈ W) :
    max 1 (wordMass L w) ≤ coeffBound L W :=
  max_le (one_le_coeffBound L W) ((wordMass_le_wordFactor L hw).trans (wordFactor_le_coeffBound L W))

theorem abs_indexCoeff_le (j j' : Fin (n + k)) :
    |indexCoeff L j j'| ≤ 1 + ∑ j : Fin (n + k), ∑ j' : Fin (n + k), |indexCoeff L j j'| := by
  have h1 := Finset.single_le_sum (f := fun j' => |indexCoeff L j j'|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j')
  have h2 := Finset.single_le_sum (f := fun j => ∑ j' : Fin (n + k), |indexCoeff L j j'|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  linarith

theorem abs_defectCoeff_le {W : Finset (List Slot)} {w : List Slot} (hw : w ∈ W)
    (d : DefectDirection (n + k)) (p : Option (Fin (n + k)) × (Fin w.length → Slot)) :
    |defectCoeff L d w p| ≤ coeffBound L W := by
  have hword : |wordCoeff L w (List.ofFn p.2)| ≤ 1 + ∑ w ∈ W, wordMass L w :=
    (abs_wordCoeff_le_wordMass L w p.2).trans (wordMass_le_wordFactor L hw)
  have hW := one_le_wordFactor L W
  have hI := one_le_indexFactor (k := k) L
  obtain ⟨o, τ⟩ := p
  cases d with
  | independent j =>
    cases o with
    | none => simp only [defectCoeff, abs_zero]; linarith [one_le_coeffBound L W]
    | some j' =>
      simp only [defectCoeff, abs_mul]
      exact mul_le_mul (abs_indexCoeff_le L j j') hword (abs_nonneg _) (by linarith)
  | path =>
    cases o with
    | none =>
      simp only [defectCoeff]
      exact hword.trans (wordFactor_le_coeffBound L W)
    | some j' => simp only [defectCoeff, abs_zero]; linarith [one_le_coeffBound L W]

/-- A norm bound for an expanded jet. -/
theorem norm_expandJet_le (J : List Slot → ℂ → ℂ) (w : List Slot) (z : ℂ) {B : ℝ}
    (hJ : ∀ σ : Fin w.length → Slot, wordCoeff L w (List.ofFn σ) ≠ 0 →
      ‖J (List.ofFn σ) z‖ ≤ B) :
    ‖expandJet L J w z‖ ≤ wordMass L w * B := by
  unfold expandJet wordMass
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul]
  by_cases hc : wordCoeff L w (List.ofFn σ) = 0
  · simp [hc]
  · exact mul_le_mul_of_nonneg_left (hJ σ hc) (norm_nonneg _)

/-- Absorbed growth of an expanded jet. -/
theorem logPlusNorm_expand_absorb (J : List Slot → ℂ → ℂ) (w : List Slot) (z : ℂ)
    {K s e M K' : ℝ} (hK : 0 < K) (hs : 1 ≤ s) (he : 0 ≤ e)
    (hM : max 1 (wordMass L w) ≤ M) (hK' : K + Real.log M ≤ K')
    (hJ : ∀ σ : Fin w.length → Slot, wordCoeff L w (List.ofFn σ) ≠ 0 →
      logPlusNorm (J (List.ofFn σ) z) ≤ K * s + K * e) :
    logPlusNorm (expandJet L J w z) ≤ K' * s + K' * e := by
  have h := logPlusNorm_expand_le L J w z hK hs he hM hJ
  have hs0 : 0 ≤ s := by linarith
  nlinarith

theorem logPlusNorm_expand_absorb_zero (J : List Slot → ℂ → ℂ) (w : List Slot) (z : ℂ)
    {K s M K' : ℝ} (hK : 0 < K) (hs : 1 ≤ s)
    (hM : max 1 (wordMass L w) ≤ M) (hK' : K + Real.log M ≤ K')
    (hJ : ∀ σ : Fin w.length → Slot, wordCoeff L w (List.ofFn σ) ≠ 0 →
      logPlusNorm (J (List.ofFn σ) z) ≤ K * s) :
    logPlusNorm (expandJet L J w z) ≤ K' * s := by
  have h := logPlusNorm_expand_absorb L J w z hK hs le_rfl hM hK'
    (fun σ hσ => by rw [mul_zero, add_zero]; exact hJ σ hσ)
  rwa [mul_zero, add_zero] at h

/-- The absorbed constant of a pulled bound. -/
def pulledConstant (W : Finset (List Slot)) (K : ℝ) : ℝ :=
  coeffBound L W * K + Real.log (coeffBound L W)

theorem pulledConstant_positive (W : Finset (List Slot)) {K : ℝ} (hK : 0 < K) :
    0 < pulledConstant L W K := by
  have h1 := one_le_coeffBound L W
  have := Real.log_nonneg h1
  unfold pulledConstant
  nlinarith

theorem add_log_le_pulledConstant (W : Finset (List Slot)) {K : ℝ} (hK : 0 < K) :
    K + Real.log (coeffBound L W) ≤ pulledConstant L W K := by
  have h1 := one_le_coeffBound L W
  unfold pulledConstant
  nlinarith

theorem mul_le_pulledConstant (W : Finset (List Slot)) (K : ℝ) :
    coeffBound L W * K ≤ pulledConstant L W K := by
  have := Real.log_nonneg (one_le_coeffBound L W)
  unfold pulledConstant
  linarith

theorem le_pulledConstant (W : Finset (List Slot)) {K : ℝ} (hK : 0 < K) :
    K ≤ pulledConstant L W K := by
  have h1 := one_le_coeffBound L W
  have := mul_le_pulledConstant L W K
  nlinarith

end Hilbert16.OrdinaryPacketPackages
