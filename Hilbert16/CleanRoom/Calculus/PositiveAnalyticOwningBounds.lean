import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SmoothJetNorm
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorExpansion
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorFibers
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedProductJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
/-! # Estimates for the pieces of the owning transition

A weighted output fiber is a finite sum of products of one operation coefficient and weighted
input children. Each weighted child loses at most a fixed fraction of its own exponent, so a
fiber beyond the retained exponents is exponentially small. With the Taylor remainder and the
polynomial change this bounds every requested derivative of the owning transition remainder.
Source: `04-calculus.tex:291–306,632–647`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {s d : ℕ}

/-- The total exponent of a colored child word is the sum of its child exponents. -/
theorem exponent_eq (children : Fin s → Finset ℝ) (N : ℕ) (u : FiniteTaylorIndex children N) :
    finiteTaylorExponent u = ∑ q, (u.2.2 q).val := rfl

/-- A weighted fiber is the sum, over its colored words, of one operation coefficient times
the product of the weighted children of the word. -/
theorem weightedFiber_eq (children : Fin s → Finset ℝ) (N : ℕ) (f : ComplexSpace s → ℂ)
    (y : ComplexSpace s) (value : Fin s → ℝ → ℂ) (Z : ℂ) (a : ℝ) :
    Complex.exp (-(a : ℂ) * Z) * finiteTaylorFiberCoefficient children N f y value a =
      ∑ u ∈ (Finset.univ : Finset (FiniteTaylorIndex children N)).filter
          (fun u => finiteTaylorExponent u = a),
        ((1 / (u.1.val.factorial : ℂ)) * analyticCoordinateJet (List.ofFn u.2.1) f y) *
          ∏ q, (Complex.exp (-((u.2.2 q).val : ℂ) * Z) * value (u.2.1 q) (u.2.2 q).val) := by
  classical
  unfold finiteTaylorFiberCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr (Finset.filter_congr_decidable _ _ _).symm
  intro u hu
  have hexp : finiteTaylorExponent u = a := (Finset.mem_filter.mp hu).2
  rw [Finset.prod_mul_distrib, prod_child_weights, ← exponent_eq, hexp]
  unfold finiteTaylorCoefficient
  ring

variable {V : Set (ComplexSpace d)} {U : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ}

/-- A weighted fiber of exponent `a` loses at most `N η` of its exponent, with the explicit
finite count of colored words. -/
theorem weightedFiber_jet_le (hV : IsOpen V) (hf : AnalyticOnNhd ℂ f U)
    (children : Fin s → Finset ℝ) (N : ℕ)
    {y : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V) (hyU : MapsTo y V U)
    {Z : ComplexSpace d → ℂ} (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V)
    {value : Fin s → ℝ → ComplexSpace d → ℂ}
    (hval : ∀ i, ∀ a ∈ children i, ContDiffOn ℝ (⊤ : ℕ∞) (value i a) V)
    {x : ComplexSpace d} (hx : x ∈ V) {r : ℕ} {K M η T : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hη : 0 ≤ η) (hT : 0 ≤ T)
    (hcoeff : ∀ p < N, ∀ color : Fin p → Fin s, ∀ w : List (ComplexDerivativeSlot d),
      w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn color) f (y x)) x‖ ≤ K)
    (hchild : ∀ i, ∀ c ∈ children i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun x => Complex.exp (-(c : ℂ) * Z x) * value i c x) x‖ ≤
        M * Real.exp (-(c - η) * T))
    (a : ℝ) (word : List (ComplexDerivativeSlot d)) (hw : word.length ≤ r) :
    ‖complexIndependentJet word (fun x => Complex.exp (-(a : ℂ) * Z x) *
        finiteTaylorFiberCoefficient children N f (y x) (fun i c => value i c x) a) x‖ ≤
      (Fintype.card (FiniteTaylorIndex children N) : ℝ) *
        ((2 : ℝ) ^ r * K * (max 1 ((2 : ℝ) ^ r * M)) ^ N) *
          Real.exp (-(a - (N : ℝ) * η) * T) := by
  classical
  let I := (Finset.univ : Finset (FiniteTaylorIndex children N)).filter
    (fun u => finiteTaylorExponent u = a)
  let coeff (u : FiniteTaylorIndex children N) : ComplexSpace d → ℂ := fun x =>
    (1 / (u.1.val.factorial : ℂ)) * analyticCoordinateJet (List.ofFn u.2.1) f (y x)
  let factor (u : FiniteTaylorIndex children N) (q : Fin u.1.val) : ComplexSpace d → ℂ :=
    fun x => Complex.exp (-((u.2.2 q).val : ℂ) * Z x) * value (u.2.1 q) (u.2.2 q).val x
  let term (u : FiniteTaylorIndex children N) : ComplexSpace d → ℂ :=
    fun x => coeff u x * ∏ q, factor u q x
  have hcoeffSmooth : ∀ u, ContDiffOn ℝ (⊤ : ℕ∞) (coeff u) V := fun u =>
    contDiffOn_const.mul (coordinateJet_smooth hf _ hy hyU)
  have hfactorSmooth : ∀ u q, ContDiffOn ℝ (⊤ : ℕ∞) (factor u q) V := fun u q =>
    ((contDiffOn_const.mul hZ).cexp).mul (hval _ _ (u.2.2 q).property)
  have htermSmooth : ∀ u ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (term u) V := fun u _ =>
    (hcoeffSmooth u).mul (contDiffOn_prod fun q _ => hfactorSmooth u q)
  have heq : EqOn (fun x => Complex.exp (-(a : ℂ) * Z x) *
      finiteTaylorFiberCoefficient children N f (y x) (fun i c => value i c x) a)
      (fun x => ∑ u ∈ I, term u x) V := fun x _ =>
    weightedFiber_eq children N f (y x) (fun i c => value i c x) (Z x) a
  rw [jet_congr hV heq word hx, jet_sum hV I term htermSmooth word hx]
  have hbase : 1 ≤ max 1 ((2 : ℝ) ^ r * M) := le_max_left _ _
  have hterm : ∀ u ∈ I, ‖complexIndependentJet word (term u) x‖ ≤
      (2 : ℝ) ^ r * K * (max 1 ((2 : ℝ) ^ r * M)) ^ N *
        Real.exp (-(a - (N : ℝ) * η) * T) := by
    intro u hu
    have hexp : ∑ q, (u.2.2 q).val = a := (Finset.mem_filter.mp hu).2
    have hprod := norm_independentJet_finprod_exponential (Finset.univ : Finset (Fin u.1.val))
      (factor u) (fun q => (u.2.2 q).val) hV (fun q _ => hfactorSmooth u q) hx hM
      (fun q _ w hw' => hchild _ _ (u.2.2 q).property w hw')
    simp only [Finset.card_univ, Fintype.card_fin, hexp] at hprod
    have hb : 0 ≤ ((2 : ℝ) ^ r * M) ^ u.1.val *
        Real.exp (-(a - (u.1.val : ℝ) * η) * T) := by positivity
    have hmul := norm_independentJet_mul_uniform hV (hcoeffSmooth u)
      (contDiffOn_prod fun q _ => hfactorSmooth u q) hK hb hx
      (fun w hw' => hcoeff u.1.val u.1.isLt u.2.1 w hw') hprod word hw
    refine hmul.trans ?_
    have hpow : ((2 : ℝ) ^ r * M) ^ u.1.val ≤ (max 1 ((2 : ℝ) ^ r * M)) ^ N :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ hbase u.1.isLt.le)
    have hexpLe : Real.exp (-(a - (u.1.val : ℝ) * η) * T) ≤
        Real.exp (-(a - (N : ℝ) * η) * T) := by
      apply Real.exp_le_exp.mpr
      have hp : (u.1.val : ℝ) ≤ N := by exact_mod_cast u.1.isLt.le
      have : (u.1.val : ℝ) * η * T ≤ (N : ℝ) * η * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hη) hT
      nlinarith
    calc (2 : ℝ) ^ r * K * (((2 : ℝ) ^ r * M) ^ u.1.val *
          Real.exp (-(a - (u.1.val : ℝ) * η) * T))
        ≤ (2 : ℝ) ^ r * K * ((max 1 ((2 : ℝ) ^ r * M)) ^ N *
          Real.exp (-(a - (N : ℝ) * η) * T)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hpow hexpLe (by positivity) (by positivity)
      _ = _ := by ring
  calc ‖∑ u ∈ I, complexIndependentJet word (term u) x‖
      ≤ ∑ u ∈ I, ‖complexIndependentJet word (term u) x‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ I, (2 : ℝ) ^ r * K * (max 1 ((2 : ℝ) ^ r * M)) ^ N *
          Real.exp (-(a - (N : ℝ) * η) * T) := Finset.sum_le_sum hterm
    _ = (I.card : ℝ) * ((2 : ℝ) ^ r * K * (max 1 ((2 : ℝ) ^ r * M)) ^ N *
          Real.exp (-(a - (N : ℝ) * η) * T)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card (FiniteTaylorIndex children N) : ℝ) *
          ((2 : ℝ) ^ r * K * (max 1 ((2 : ℝ) ^ r * M)) ^ N *
            Real.exp (-(a - (N : ℝ) * η) * T)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    _ = _ := by ring

/-- The constant of the fibers beyond the retained exponents. -/
def fiberConstant (children : Fin s → Finset ℝ) (N r : ℕ) (K M : ℝ) : ℝ :=
  ((finiteTaylorExponents children N).card : ℝ) *
    ((Fintype.card (FiniteTaylorIndex children N) : ℝ) *
      ((2 : ℝ) ^ r * K * (max 1 ((2 : ℝ) ^ r * M)) ^ N))

theorem fiberConstant_nonneg (children : Fin s → Finset ℝ) (N r : ℕ) {K M : ℝ} (hK : 0 ≤ K) :
    0 ≤ fiberConstant children N r K M := by
  unfold fiberConstant
  have : 0 ≤ max 1 ((2 : ℝ) ^ r * M) := le_trans zero_le_one (le_max_left _ _)
  positivity

/-- **The owning estimate at one point.** Suppose that the Taylor remainder is bounded by
`e^{-budget T}`, that the increments with and without the input remainders differ by at most
`ε` in every requested derivative, and that each weighted child loses at most `η` of its
exponent, with `N η ≤ 1`. If every exponent beyond the retained ones is at least `budget + 1`,
then every requested derivative of the owning transition remainder is at most
`(1 + fiberConstant) e^{-budget T}` plus the polynomial change.
Source: `04-calculus.tex:291–306,632–647`. -/
theorem owning_jet_le (hV : IsOpen V) (hf : AnalyticOnNhd ℂ f U)
    (children : Fin s → Finset ℝ) (N : ℕ) (S : Finset ℝ)
    {y u : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V)
    (hu : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => u x i) V)
    (hyU : MapsTo y V U) (huU : MapsTo u V U)
    {Z : ComplexSpace d → ℂ} (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V)
    {value : Fin s → ℝ → ComplexSpace d → ℂ}
    (hval : ∀ i, ∀ a ∈ children i, ContDiffOn ℝ (⊤ : ℕ∞) (value i a) V)
    {x : ComplexSpace d} (hx : x ∈ V) {r : ℕ} {K M η T budget P : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hη : 0 ≤ η) (hT : 0 ≤ T) (hNη : (N : ℝ) * η ≤ 1)
    (hcoeff : ∀ p < N, ∀ color : Fin p → Fin s, ∀ w : List (ComplexDerivativeSlot d),
      w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn color) f (y x)) x‖ ≤ K)
    (hchild : ∀ i, ∀ c ∈ children i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun x => Complex.exp (-(c : ℂ) * Z x) * value i c x) x‖ ≤
        M * Real.exp (-(c - η) * T))
    (hhigh : ∀ a ∈ finiteTaylorExponents children N, a ∉ S → budget + 1 ≤ a)
    (word : List (ComplexDerivativeSlot d)) (hw : word.length ≤ r)
    (hrem : ‖complexIndependentJet word
      (remainder N f ∘ fun x => argument (y x) (u x - y x)) x‖ ≤ Real.exp (-budget * T))
    (hpoly : ‖complexIndependentJet word (fun x => polynomial N f (y x) (u x - y x) -
      polynomial N f (y x) (weightedIncrement children (Z x) (fun i c => value i c x))) x‖ ≤ P) :
    ‖complexIndependentJet word (fun x => f (u x) - ∑ a ∈ S, Complex.exp (-(a : ℂ) * Z x) *
        finiteTaylorFiberCoefficient children N f (y x) (fun i c => value i c x) a) x‖ ≤
      (1 + fiberConstant children N r K M) * Real.exp (-budget * T) + P := by
  classical
  rw [owning_jet hV hf children N S hy hu hyU huU hZ hval word hx]
  let high := (finiteTaylorExponents children N).filter (· ∉ S)
  have hfib : ∀ a ∈ high, ‖complexIndependentJet word (fun x => Complex.exp (-(a : ℂ) * Z x) *
      finiteTaylorFiberCoefficient children N f (y x) (fun i c => value i c x) a) x‖ ≤
        (Fintype.card (FiniteTaylorIndex children N) : ℝ) *
          ((2 : ℝ) ^ r * K * (max 1 ((2 : ℝ) ^ r * M)) ^ N) * Real.exp (-budget * T) := by
    intro a ha
    obtain ⟨haE, haS⟩ := Finset.mem_filter.mp ha
    refine (weightedFiber_jet_le hV hf children N hy hyU hZ hval hx hK hM hη hT hcoeff hchild
      a word hw).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by
      have : 0 ≤ max 1 ((2 : ℝ) ^ r * M) := le_trans zero_le_one (le_max_left _ _)
      positivity)
    apply Real.exp_le_exp.mpr
    have h1 := hhigh a haE haS
    nlinarith
  have hsum : ‖∑ a ∈ high, complexIndependentJet word (fun x => Complex.exp (-(a : ℂ) * Z x) *
      finiteTaylorFiberCoefficient children N f (y x) (fun i c => value i c x) a) x‖ ≤
        fiberConstant children N r K M * Real.exp (-budget * T) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (high.card : ℝ) ≤ ((finiteTaylorExponents children N).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    unfold fiberConstant
    have : 0 ≤ (Fintype.card (FiniteTaylorIndex children N) : ℝ) *
        ((2 : ℝ) ^ r * K * (max 1 ((2 : ℝ) ^ r * M)) ^ N) * Real.exp (-budget * T) := by
      have : 0 ≤ max 1 ((2 : ℝ) ^ r * M) := le_trans zero_le_one (le_max_left _ _)
      positivity
    nlinarith
  calc _ ≤ ‖complexIndependentJet word
          (remainder N f ∘ fun x => argument (y x) (u x - y x)) x +
        complexIndependentJet word (fun x => polynomial N f (y x) (u x - y x) -
          polynomial N f (y x)
            (weightedIncrement children (Z x) (fun i c => value i c x))) x‖ +
        ‖∑ a ∈ high, complexIndependentJet word (fun x => Complex.exp (-(a : ℂ) * Z x) *
          finiteTaylorFiberCoefficient children N f (y x) (fun i c => value i c x) a) x‖ :=
        norm_add_le _ _
    _ ≤ (Real.exp (-budget * T) + P) +
        fiberConstant children N r K M * Real.exp (-budget * T) :=
        add_le_add ((norm_add_le _ _).trans (add_le_add hrem hpoly)) hsum
    _ = _ := by ring

#print axioms weightedFiber_eq
#print axioms weightedFiber_jet_le
#print axioms owning_jet_le

end Hilbert16.CleanRoom.PositiveAnalytic
