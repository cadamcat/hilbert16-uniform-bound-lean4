import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.PolynomialSubstitutionJets
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RemainderComposition
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedProductJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSplitBounds
/-! # Derivatives of recentering changes

A finite Taylor polynomial along a tuple is bounded in every requested derivative by its
coefficients and its increments. The terms of degree at least `M` are exponentially small when
the increments are. The change of an analytic function from its Taylor polynomial at a shifted
increment is therefore bounded by a Taylor remainder of a fixed depth, the terms between that
depth and the actual depth, and the change of the increment.
Source: `04-calculus.tex:288–306,632–647`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Finset Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {d s : ℕ} {V : Set (ComplexSpace d)} {U : Set (ComplexSpace s)}
  {g : ComplexSpace s → ℂ}

/-- A finite Taylor polynomial as a sum of normalized coefficients times colored products. -/
theorem polynomial_eq_sum (N : ℕ) (g : ComplexSpace s → ℂ) (y v : ComplexSpace s) :
    polynomial N g y v = ∑ p ∈ range N, ∑ col : Fin p → Fin s,
      ((1 / (p.factorial : ℂ)) * analyticCoordinateJet (List.ofFn col) g y) *
        ∏ q, v (col q) := by
  unfold polynomial
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro col _
  ring

theorem polynomial_sub_eq_sum_Ico {M M' : ℕ} (h : M ≤ M') (g : ComplexSpace s → ℂ)
    (y v : ComplexSpace s) :
    polynomial M' g y v - polynomial M g y v = ∑ p ∈ Finset.Ico M M', ∑ col : Fin p → Fin s,
      ((1 / (p.factorial : ℂ)) * analyticCoordinateJet (List.ofFn col) g y) *
        ∏ q, v (col q) := by
  rw [polynomial_eq_sum, polynomial_eq_sum, Finset.sum_Ico_eq_sub _ h]

/-- The constant of the tail estimate. -/
def tailConstant (s M r : ℕ) (K : ℝ) : ℝ :=
  ∑ p ∈ range M, (s : ℝ) ^ p * ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ p)

theorem tailConstant_nonneg (s M r : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ tailConstant s M r K := by
  unfold tailConstant
  exact Finset.sum_nonneg fun p _ => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) hK) (by positivity))

theorem coefficient_smooth (hg : AnalyticOnNhd ℂ g U) (p : ℕ) (col : Fin p → Fin s)
    {y : ComplexSpace d → ComplexSpace s} (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V)
    (hyU : MapsTo y V U) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (1 / (p.factorial : ℂ)) * analyticCoordinateJet (List.ofFn col) g (y x)) V :=
  contDiffOn_const.mul (coordinateJet_smooth hg _ hy hyU)

/-- **The tail of a Taylor polynomial.** The terms of degree at least `M` are bounded by the
increments to the power `M`. -/
theorem polynomial_tail_jet_le (hV : IsOpen V) (hg : AnalyticOnNhd ℂ g U) {M M' : ℕ}
    (hMM : M ≤ M') {y v : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V) (hyU : MapsTo y V U)
    (hv : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => v x i) V)
    {x : ComplexSpace d} (hx : x ∈ V) {r : ℕ} {K γ T : ℝ} (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hT : 0 ≤ T)
    (hcoeff : ∀ p < M', ∀ col : Fin p → Fin s, ∀ w : List (ComplexDerivativeSlot d),
      w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn col) g (y x)) x‖ ≤ K)
    (hvb : ∀ i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun x => v x i) x‖ ≤ Real.exp (-γ * T))
    (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ r) :
    ‖complexIndependentJet w
        (fun x => polynomial M' g (y x) (v x) - polynomial M g (y x) (v x)) x‖ ≤
      tailConstant s M' r K * Real.exp (-((M : ℝ) * γ) * T) := by
  classical
  let term (p : ℕ) (col : Fin p → Fin s) : ComplexSpace d → ℂ := fun x =>
    ((1 / (p.factorial : ℂ)) * analyticCoordinateJet (List.ofFn col) g (y x)) *
      ∏ q, v x (col q)
  have hterm_s : ∀ p (col : Fin p → Fin s), ContDiffOn ℝ (⊤ : ℕ∞) (term p col) V :=
    fun p col => (coefficient_smooth hg p col hy hyU).mul (contDiffOn_prod fun q _ => hv (col q))
  have hfun : (fun x => polynomial M' g (y x) (v x) - polynomial M g (y x) (v x)) =
      fun x => ∑ p ∈ Finset.Ico M M', ∑ col : Fin p → Fin s, term p col x := by
    funext x
    exact polynomial_sub_eq_sum_Ico hMM g (y x) (v x)
  rw [hfun, jet_sum hV _ _ (fun p _ => ContDiffOn.sum fun col _ => hterm_s p col) w hx]
  refine (norm_sum_le _ _).trans ?_
  have hp_bound : ∀ p ∈ Finset.Ico M M', ‖complexIndependentJet w
      (fun x => ∑ col : Fin p → Fin s, term p col x) x‖ ≤
        (s : ℝ) ^ p * ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ p) * Real.exp (-((M : ℝ) * γ) * T) := by
    intro p hp
    obtain ⟨hMp, hpM'⟩ := Finset.mem_Ico.mp hp
    rw [jet_sum hV _ _ (fun col _ => hterm_s p col) w hx]
    refine (norm_sum_le _ _).trans ?_
    have hcol : ∀ col : Fin p → Fin s, ‖complexIndependentJet w (term p col) x‖ ≤
        (2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ p * Real.exp (-((M : ℝ) * γ) * T) := by
      intro col
      have hprod := norm_independentJet_finprod_exponential (Finset.univ : Finset (Fin p))
        (fun q => fun x => v x (col q)) (fun _ => γ) hV (fun q _ => hv (col q)) hx
        (M := 1) (η := 0) (S := T) zero_le_one
        (fun q _ w hw => by simpa using hvb (col q) w hw)
      have hprod' : ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
          ‖complexIndependentJet w (fun x => ∏ q, v x (col q)) x‖ ≤
            ((2 : ℝ) ^ r) ^ p * Real.exp (-((p : ℝ) * γ) * T) := by
        intro w hw
        have h := hprod w hw
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          mul_zero, sub_zero] at h
        exact h
      have hmul := norm_independentJet_mul_uniform hV (coefficient_smooth hg p col hy hyU)
        (contDiffOn_prod fun q _ => hv (col q)) hK (by positivity) hx (hcoeff p hpM' col)
        hprod' w hw
      refine hmul.trans ?_
      have hexp : Real.exp (-((p : ℝ) * γ) * T) ≤ Real.exp (-((M : ℝ) * γ) * T) := by
        apply Real.exp_le_exp.mpr
        have hMp' : (M : ℝ) ≤ p := by exact_mod_cast hMp
        nlinarith [mul_nonneg hγ hT]
      calc (2 : ℝ) ^ r * K * (((2 : ℝ) ^ r) ^ p * Real.exp (-((p : ℝ) * γ) * T))
          ≤ (2 : ℝ) ^ r * K * (((2 : ℝ) ^ r) ^ p * Real.exp (-((M : ℝ) * γ) * T)) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hK)
            exact mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by ring
    calc ∑ col : Fin p → Fin s, ‖complexIndependentJet w (term p col) x‖
        ≤ ∑ _col : Fin p → Fin s,
            (2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ p * Real.exp (-((M : ℝ) * γ) * T) :=
          Finset.sum_le_sum fun col _ => hcol col
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin]
          push_cast
          ring
  calc ∑ p ∈ Finset.Ico M M', ‖complexIndependentJet w
        (fun x => ∑ col : Fin p → Fin s, term p col x) x‖
      ≤ ∑ p ∈ Finset.Ico M M', (s : ℝ) ^ p * ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ p) *
          Real.exp (-((M : ℝ) * γ) * T) := Finset.sum_le_sum hp_bound
    _ ≤ ∑ p ∈ range M', (s : ℝ) ^ p * ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ p) *
          Real.exp (-((M : ℝ) * γ) * T) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hp).2
        · intro p _ _
          exact mul_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (by positivity) hK) (by positivity))) (Real.exp_pos _).le
    _ = _ := by rw [tailConstant, Finset.sum_mul]

/-- The constant of the polynomial estimate. -/
def polyConstant (s M r : ℕ) (K B : ℝ) : ℝ :=
  ∑ p ∈ range M, (s : ℝ) ^ p * ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r * B) ^ p)

theorem polyConstant_nonneg (s M r : ℕ) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) :
    0 ≤ polyConstant s M r K B := by
  unfold polyConstant
  exact Finset.sum_nonneg fun p _ => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) hK) (pow_nonneg (mul_nonneg (by positivity) hB) p))

/-- **A finite Taylor polynomial along a tuple.** -/
theorem polynomial_jet_le (hV : IsOpen V) (hg : AnalyticOnNhd ℂ g U) (M : ℕ)
    {y v : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V) (hyU : MapsTo y V U)
    (hv : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => v x i) V)
    {x : ComplexSpace d} (hx : x ∈ V) {r : ℕ} {K B : ℝ} (hK : 0 ≤ K) (hB : 1 ≤ B)
    (hcoeff : ∀ p < M, ∀ col : Fin p → Fin s, ∀ w : List (ComplexDerivativeSlot d),
      w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn col) g (y x)) x‖ ≤ K)
    (hvb : ∀ i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun x => v x i) x‖ ≤ B)
    (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ r) :
    ‖complexIndependentJet w (fun x => polynomial M g (y x) (v x)) x‖ ≤
      polyConstant s M r K B := by
  classical
  have h2B : 0 ≤ (2 : ℝ) ^ r * B := mul_nonneg (by positivity) (by linarith)
  let term (p : ℕ) (col : Fin p → Fin s) : ComplexSpace d → ℂ := fun x =>
    ((1 / (p.factorial : ℂ)) * analyticCoordinateJet (List.ofFn col) g (y x)) *
      ∏ q, v x (col q)
  have hterm_s : ∀ p (col : Fin p → Fin s), ContDiffOn ℝ (⊤ : ℕ∞) (term p col) V :=
    fun p col => (coefficient_smooth hg p col hy hyU).mul (contDiffOn_prod fun q _ => hv (col q))
  have hfun : (fun x => polynomial M g (y x) (v x)) =
      fun x => ∑ p ∈ range M, ∑ col : Fin p → Fin s, term p col x := by
    funext x
    exact polynomial_eq_sum M g (y x) (v x)
  rw [hfun, jet_sum hV _ _ (fun p _ => ContDiffOn.sum fun col _ => hterm_s p col) w hx]
  refine (norm_sum_le _ _).trans ?_
  unfold polyConstant
  apply Finset.sum_le_sum
  intro p hp
  rw [jet_sum hV _ _ (fun col _ => hterm_s p col) w hx]
  refine (norm_sum_le _ _).trans ?_
  have hcol : ∀ col : Fin p → Fin s, ‖complexIndependentJet w (term p col) x‖ ≤
      (2 : ℝ) ^ r * K * ((2 : ℝ) ^ r * B) ^ p := by
    intro col
    have hprod := norm_independentJet_finprod_uniform (Finset.univ : Finset (Fin p))
      (fun q => fun x => v x (col q)) hV (fun q _ => hv (col q)) hB hx
      (fun q _ w hw => hvb (col q) w hw)
    have hprod' : ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
        ‖complexIndependentJet w (fun x => ∏ q, v x (col q)) x‖ ≤ ((2 : ℝ) ^ r * B) ^ p := by
      intro w hw
      simpa only [Finset.card_univ, Fintype.card_fin] using hprod w hw
    exact norm_independentJet_mul_uniform hV (coefficient_smooth hg p col hy hyU)
      (contDiffOn_prod fun q _ => hv (col q)) hK (pow_nonneg h2B p) hx
      (hcoeff p (Finset.mem_range.mp hp) col) hprod' w hw
  calc ∑ col : Fin p → Fin s, ‖complexIndependentJet w (term p col) x‖
      ≤ ∑ _col : Fin p → Fin s, (2 : ℝ) ^ r * K * ((2 : ℝ) ^ r * B) ^ p :=
        Finset.sum_le_sum fun col _ => hcol col
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
        push_cast
        ring

/-- The change from a Taylor polynomial at a shifted increment, exactly. -/
theorem recentering_identity (M₀ M : ℕ) (g : ComplexSpace s → ℂ) (yj y' δ : ComplexSpace s) :
    g yj - polynomial M g y' δ =
      remainder M₀ g (argument y' (yj - y')) -
        (polynomial M g y' (yj - y') - polynomial M₀ g y' (yj - y')) +
          (polynomial M g y' (yj - y') - polynomial M g y' δ) := by
  unfold remainder
  rw [base_argument, increment_argument, show y' + (yj - y') = yj by abel]
  ring

/-- **The recentering change.** The change of an analytic function from its Taylor polynomial at
a shifted increment is bounded by the Taylor remainder at a fixed depth `M₀`, the tail between
`M₀` and the actual depth, and the change of the increment.
Source: `04-calculus.tex:288–306,632–647`. -/
theorem recentering_jet_le (hV : IsOpen V) (hg : AnalyticOnNhd ℂ g U) {M₀ M : ℕ}
    (hM : M₀ ≤ M) {yj y' δ : ComplexSpace d → ComplexSpace s}
    (hyj : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => yj x i) V)
    (hy' : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y' x i) V) (hy'U : MapsTo y' V U)
    (hδ : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => δ x i) V)
    (hroom : MapsTo (fun x => argument (y' x) (yj x - y' x)) V (room U))
    {x : ComplexSpace d} (hx : x ∈ V) {r : ℕ} {K γ T budget B ε : ℝ} (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hT : 0 ≤ T) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hcoeff : ∀ p < M, ∀ col : Fin p → Fin s, ∀ w : List (ComplexDerivativeSlot d),
      w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn col) g (y' x)) x‖ ≤ K)
    (hinc : ∀ i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun x => yj x i - y' x i) x‖ ≤ Real.exp (-γ * T))
    (hδb : ∀ i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun x => δ x i) x‖ ≤ B)
    (hdiff : ∀ i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun x => (yj x i - y' x i) - δ x i) x‖ ≤ ε)
    (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ r)
    (hrem : ‖complexIndependentJet w
      (remainder M₀ g ∘ fun x => argument (y' x) (yj x - y' x)) x‖ ≤ Real.exp (-budget * T)) :
    ‖complexIndependentJet w (fun x => g (yj x) - polynomial M g (y' x) (δ x)) x‖ ≤
      Real.exp (-budget * T) + tailConstant s M r K * Real.exp (-((M₀ : ℝ) * γ) * T) +
        substitutionJetConstant s M r K B * ε := by
  have hv' : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => yj x i - y' x i) V := fun i =>
    (hyj i).sub (hy' i)
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (remainder M₀ g ∘ fun x => argument (y' x) (yj x - y' x)) V :=
    remainder_smooth hg M₀ hy' hv' hroom
  have hP : ∀ N, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => polynomial N g (y' x) (yj x - y' x)) V :=
    fun N => polynomial_smooth hg N hy' hy'U hv'
  have hPδ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => polynomial M g (y' x) (δ x)) V :=
    polynomial_smooth hg M hy' hy'U hδ
  have hfun : (fun x => g (yj x) - polynomial M g (y' x) (δ x)) = fun x =>
      ((remainder M₀ g ∘ fun x => argument (y' x) (yj x - y' x)) x -
        (polynomial M g (y' x) (yj x - y' x) - polynomial M₀ g (y' x) (yj x - y' x))) +
      (polynomial M g (y' x) (yj x - y' x) - polynomial M g (y' x) (δ x)) := by
    funext x
    exact recentering_identity M₀ M g (yj x) (y' x) (δ x)
  rw [hfun, jet_add hV (hA.sub ((hP M).sub (hP M₀))) ((hP M).sub hPδ) w hx,
    independentJet_sub_smooth hV hA ((hP M).sub (hP M₀)) w hx]
  have htail := polynomial_tail_jet_le hV hg hM hy' hy'U hv' hx hK hγ hT
    (fun p hp col w hw => hcoeff p hp col w hw) hinc w hw
  have hsub := norm_independentJet_polynomial_substitution M r g y' (fun x i => yj x i - y' x i) δ
    hV hx hv' hδ (fun p _ col => coefficient_smooth hg p col hy' hy'U) hK hB hε hcoeff
    (fun i w hw => (hinc i w hw).trans (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hγ hT]) |>.trans hB))
    hδb hdiff w hw
  calc ‖complexIndependentJet w (remainder M₀ g ∘ fun x => argument (y' x) (yj x - y' x)) x -
        complexIndependentJet w (fun x => polynomial M g (y' x) (yj x - y' x) -
          polynomial M₀ g (y' x) (yj x - y' x)) x +
        complexIndependentJet w (fun x => polynomial M g (y' x) (yj x - y' x) -
          polynomial M g (y' x) (δ x)) x‖
      ≤ ‖complexIndependentJet w (remainder M₀ g ∘ fun x => argument (y' x) (yj x - y' x)) x‖ +
        ‖complexIndependentJet w (fun x => polynomial M g (y' x) (yj x - y' x) -
          polynomial M₀ g (y' x) (yj x - y' x)) x‖ +
        ‖complexIndependentJet w (fun x => polynomial M g (y' x) (yj x - y' x) -
          polynomial M g (y' x) (δ x)) x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hrem htail) hsub

#print axioms polynomial_tail_jet_le
#print axioms polynomial_jet_le
#print axioms recentering_jet_le

end Hilbert16.CleanRoom.PositiveAnalytic
