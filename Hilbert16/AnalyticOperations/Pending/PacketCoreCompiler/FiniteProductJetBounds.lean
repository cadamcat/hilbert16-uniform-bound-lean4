import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Finite product jet bounds retaining one small difference -/

noncomputable section

namespace Hilbert16.AnalyticOperations.ArgumentTaylor

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
open scoped BigOperators

variable {d : ℕ} {U : Set (ComplexSpace d)} {x : ComplexSpace d}

/-- Subtraction retains the original independent jets on a common smooth room. -/
theorem independentJet_sub_smooth (hU : IsOpen U)
    {f g : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y - g y) x =
      complexIndependentJet word f x - complexIndependentJet word g x := by
  simpa using remainder_jet_expand f ({0} : Finset ℝ) (fun _ => g) word U hU
    (smooth_jets_differentiable f U hU hf)
    (fun _ _ => smooth_jets_differentiable g U hU hg) x hx

/-- A uniform finite-word bound pays the explicit number of Leibniz splits. -/
theorem norm_independentJet_mul_uniform (hU : IsOpen U)
    {f g : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {r : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ∈ U)
    (hfa : ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w f x‖ ≤ a)
    (hgb : ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w g x‖ ≤ b)
    (word : List (ComplexDerivativeSlot d)) (hw : word.length ≤ r) :
    ‖complexIndependentJet word (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ r * a * b := by
  apply (complexIndependentJet_mul_all_norm word f g U hU
    (smooth_jets_differentiable f U hU hf)
    (smooth_jets_differentiable g U hU hg) x hx).trans
  have hterm : ∀ uv ∈ wordSplits word,
      ‖complexIndependentJet uv.1 f x‖ * ‖complexIndependentJet uv.2 g x‖ ≤ a * b := by
    intro uv huv
    have hs := wordSplits_sublist word uv huv
    exact mul_le_mul (hfa _ (hs.1.length_le.trans hw))
      (hgb _ (hs.2.length_le.trans hw)) (norm_nonneg _) ha
  have hsum := list_sum_le_length_mul
    ((wordSplits word).map fun uv =>
      ‖complexIndependentJet uv.1 f x‖ * ‖complexIndependentJet uv.2 g x‖) (a * b) (by
        intro v hv
        obtain ⟨uv, huv, rfl⟩ := List.mem_map.mp hv
        exact hterm uv huv)
  have hpow : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ r :=
    pow_le_pow_right₀ (by norm_num) hw
  exact hsum.trans (by
    simp only [List.length_map, wordSplits_card, Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right hpow (mul_nonneg ha hb)).trans_eq (by ring))

/-- Every finite product has one common bound for all requested words. -/
theorem norm_independentJet_finprod_uniform {ι : Type*} (I : Finset ι)
    (F : ι → ComplexSpace d → ℂ) (hU : IsOpen U)
    (hF : ∀ i ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    {r : ℕ} {M : ℝ} (hM : 1 ≤ M) (hx : x ∈ U)
    (hbound : ∀ i ∈ I, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (F i) x‖ ≤ M) :
    ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun y => ∏ i ∈ I, F i y) x‖ ≤
        ((2 : ℝ) ^ r * M) ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro w _
    by_cases hw : w = []
    · subst w; simp [complexIndependentJet]
    · simpa only [Finset.prod_empty, Finset.card_empty, pow_zero,
        complexIndependentJet_const w 1 x hw, norm_zero] using (zero_le_one : (0 : ℝ) ≤ 1)
  | @insert i I hi ih =>
    intro w hw
    have hFI : ∀ j ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (F j) U :=
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hBI : ∀ j ∈ I, ∀ v : List (ComplexDerivativeSlot d), v.length ≤ r →
        ‖complexIndependentJet v (F j) x‖ ≤ M :=
      fun j hj => hbound j (Finset.mem_insert_of_mem hj)
    have hprod := ih hFI hBI
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    exact (norm_independentJet_mul_uniform hU (hF i (Finset.mem_insert_self _ _))
      (contDiffOn_prod hFI) (by linarith) (by positivity) hx
      (hbound i (Finset.mem_insert_self _ _)) hprod w hw).trans_eq (by ring)

/-- Product subtraction keeps a small difference jet in every Leibniz term.
The bound is uniform in the word, with no negative power of the jet envelope. -/
theorem norm_independentJet_finprod_sub_uniform {ι : Type*} (I : Finset ι)
    (F G : ι → ComplexSpace d → ℂ) (hU : IsOpen U)
    (hF : ∀ i ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    (hG : ∀ i ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (G i) U)
    {r : ℕ} {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε) (hx : x ∈ U)
    (hboundF : ∀ i ∈ I, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (F i) x‖ ≤ M)
    (hboundG : ∀ i ∈ I, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (G i) x‖ ≤ M)
    (hdiff : ∀ i ∈ I, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun y => F i y - G i y) x‖ ≤ ε) :
    ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun y => (∏ i ∈ I, F i y) - ∏ i ∈ I, G i y) x‖ ≤
        I.card * ((2 : ℝ) ^ r * M) ^ I.card * ε := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro w _
    simp only [Finset.prod_empty, sub_self, Finset.card_empty, Nat.cast_zero, zero_mul]
    by_cases hw : w = []
    · subst w; simp [complexIndependentJet]
    · rw [complexIndependentJet_const w 0 x hw]
      simp
  | @insert i I hi ih =>
    intro w hw
    have hFI := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hGI := fun j hj => hG j (Finset.mem_insert_of_mem hj)
    have hBF := fun j hj => hboundF j (Finset.mem_insert_of_mem hj)
    have hBG := fun j hj => hboundG j (Finset.mem_insert_of_mem hj)
    have hDI := fun j hj => hdiff j (Finset.mem_insert_of_mem hj)
    have hPiF := contDiffOn_prod hFI
    have hPiG := contDiffOn_prod hGI
    have hFi := hF i (Finset.mem_insert_self _ _)
    have hGi := hG i (Finset.mem_insert_self _ _)
    have hprod := norm_independentJet_finprod_uniform I F hU hFI hM hx hBF
    have hsub := ih hFI hGI hBF hBG hDI
    have hid : (fun y => (∏ j ∈ insert i I, F j y) - ∏ j ∈ insert i I, G j y) =
        fun y => (F i y - G i y) * (∏ j ∈ I, F j y) +
          G i y * ((∏ j ∈ I, F j y) - ∏ j ∈ I, G j y) := by
      funext y
      simp only [Finset.prod_insert hi]
      ring
    rw [hid]
    apply (complexIndependentJet_add_all_norm w _ _ U hU
      (smooth_jets_differentiable _ _ hU ((hFi.sub hGi).mul hPiF))
      (smooth_jets_differentiable _ _ hU (hGi.mul (hPiF.sub hPiG))) x hx).trans
    have hleft := norm_independentJet_mul_uniform hU (hFi.sub hGi) hPiF hε
      (by positivity : 0 ≤ ((2 : ℝ) ^ r * M) ^ I.card) hx
      (hdiff i (Finset.mem_insert_self _ _)) hprod w hw
    have hright := norm_independentJet_mul_uniform hU hGi (hPiF.sub hPiG)
      (by linarith : 0 ≤ M) (by positivity : 0 ≤ (I.card : ℝ) *
        ((2 : ℝ) ^ r * M) ^ I.card * ε) hx
      (hboundG i (Finset.mem_insert_self _ _)) hsub w hw
    apply (add_le_add hleft hright).trans
    have hp : 0 ≤ (2 : ℝ) ^ r := by positivity
    have hfirst : (2 : ℝ) ^ r * ε * ((2 : ℝ) ^ r * M) ^ I.card ≤
        ((2 : ℝ) ^ r * M) * ε * ((2 : ℝ) ^ r * M) ^ I.card := by
      gcongr
      exact le_mul_of_one_le_right hp hM
    simp only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith [hfirst]

end Hilbert16.AnalyticOperations.ArgumentTaylor
