import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorExpansion
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedProductJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRecenter
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRecenterBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSeries
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSplitBounds
/-! # The non-owning transition of a composed series

On an open room, a parent coefficient of the composed series minus the retained weighted
coefficients of the next layer is the transition split plus the weighted next coefficients
beyond the retained exponents. The split is bounded by the recentering changes and the letter
changes; each weighted next coefficient beyond the retained exponents is exponentially small.
Source: `04-calculus.tex:280–306,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Finset Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {d s : ℕ} {Γ Γ' : Type} [AddCommMonoid Γ] [AddCommMonoid Γ'] [DecidableEq Γ]
  [DecidableEq Γ'] {V : Set (ComplexSpace d)} {U : Set (ComplexSpace s)}
  {f : ComplexSpace s → ℂ}

/-! ## Weighted letters -/

/-- A letter weighted by the exponential of its scalar exponent times the scale. -/
def weightedLetter (c : Γ' →+ ℝ) (Z : ComplexSpace d → ℂ) (a : Fin s → Γ' → ComplexSpace d → ℂ)
    (i : Fin s) (l : Γ') (x : ComplexSpace d) : ℂ :=
  Complex.exp (-(c l : ℂ) * Z x) * a i l x

/-- The scalar shift of the next layer as a tuple. -/
def shiftTuple (π : Γ' →+ Γ) (c : Γ' →+ ℝ) (Z : ComplexSpace d → ℂ) (L' : Fin s → Finset Γ')
    (a : Fin s → Γ' → ComplexSpace d → ℂ) (x : ComplexSpace d) : ComplexSpace s :=
  fun i => scaleShift π c (Z x) (L' i) (fun l => a i l x)

/-- The weighted next letters over a projected letter. -/
def fiberLetter (π : Γ' →+ Γ) (c : Γ' →+ ℝ) (Z : ComplexSpace d → ℂ) (L' : Fin s → Finset Γ')
    (a : Fin s → Γ' → ComplexSpace d → ℂ) (i : Fin s) (ν : Γ) (x : ComplexSpace d) : ℂ :=
  scaleFiber π c (Z x) (L' i) (fun l => a i l x) ν

theorem weightedLetter_smooth (c : Γ' →+ ℝ) {Z : ComplexSpace d → ℂ}
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V) {L' : Fin s → Finset Γ'}
    {a : Fin s → Γ' → ComplexSpace d → ℂ} (has : ∀ i, ∀ l ∈ L' i, ContDiffOn ℝ (⊤ : ℕ∞) (a i l) V) :
    ∀ i, ∀ l ∈ L' i, ContDiffOn ℝ (⊤ : ℕ∞) (weightedLetter c Z a i l) V := fun i l hl =>
  ((contDiffOn_const.mul hZ).cexp).mul (has i l hl)

theorem shiftTuple_smooth (π : Γ' →+ Γ) (c : Γ' →+ ℝ) {Z : ComplexSpace d → ℂ}
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V) {L' : Fin s → Finset Γ'}
    {a : Fin s → Γ' → ComplexSpace d → ℂ} (has : ∀ i, ∀ l ∈ L' i, ContDiffOn ℝ (⊤ : ℕ∞) (a i l) V)
    (i : Fin s) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => shiftTuple π c Z L' a x i) V := by
  show ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ l ∈ (L' i).filter (fun l => π l = 0),
    weightedLetter c Z a i l x) V
  exact ContDiffOn.sum fun l hl =>
    weightedLetter_smooth c hZ has i l (Finset.mem_filter.mp hl).1

theorem fiberLetter_smooth (π : Γ' →+ Γ) (c : Γ' →+ ℝ) {Z : ComplexSpace d → ℂ}
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V) {L' : Fin s → Finset Γ'}
    {a : Fin s → Γ' → ComplexSpace d → ℂ} (has : ∀ i, ∀ l ∈ L' i, ContDiffOn ℝ (⊤ : ℕ∞) (a i l) V)
    (i : Fin s) (ν : Γ) : ContDiffOn ℝ (⊤ : ℕ∞) (fiberLetter π c Z L' a i ν) V := by
  show ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ l ∈ (L' i).filter (fun l => π l = ν),
    weightedLetter c Z a i l x) V
  exact ContDiffOn.sum fun l hl =>
    weightedLetter_smooth c hZ has i l (Finset.mem_filter.mp hl).1

/-- A weighted next coefficient as a finite sum over colored weighted letter sequences. -/
theorem weighted_coeff_eq (N : ℕ) (f : ComplexSpace s → ℂ) (y' : ComplexSpace s)
    (L' : Fin s → Finset Γ') (a : Fin s → Γ' → ComplexSpace d → ℂ) (c : Γ' →+ ℝ)
    (Z : ComplexSpace d → ℂ) (l₀ : Γ') (x : ComplexSpace d) :
    Complex.exp (-(c l₀ : ℂ) * Z x) *
        (polyAlg N f y' (fun i => letterSeries (L' i) (fun l => a i l x))).coeff l₀ =
      ∑ p ∈ range N, ∑ col : Fin p → Fin s,
        ((1 / (p.factorial : ℂ)) * analyticCoordinateJet (List.ofFn col) f y') *
          seqCoeff L' (weightedLetter c Z a) col l₀ x := by
  have hseq : ∀ (p : ℕ) (col : Fin p → Fin s),
      Complex.exp (-(c l₀ : ℂ) * Z x) * ∑ ν ∈ Fintype.piFinset (fun q => L' (col q)),
        (if ∑ q, ν q = l₀ then ∏ q, a (col q) (ν q) x else 0) =
          seqCoeff L' (weightedLetter c Z a) col l₀ x := by
    intro p col
    rw [← Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν hν
    have hsum : ∑ q, ν q = l₀ := (Finset.mem_filter.mp hν).2
    unfold weightedLetter
    rw [Finset.prod_mul_distrib, prod_child_weights, ← map_sum c, hsum]
  rw [polyAlg_letterSeries_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro col _
  rw [← hseq p col]
  ring

/-! ## Weighted next coefficients beyond the retained exponents -/

/-- Derivatives of a colored coefficient of weighted letters. -/
theorem seqCoeff_exp_jet_le (hV : IsOpen V) {x : ComplexSpace d} (hx : x ∈ V) {k r : ℕ}
    (L' : Fin s → Finset Γ') {v : Fin s → Γ' → ComplexSpace d → ℂ}
    (hv : ∀ i, ∀ l ∈ L' i, ContDiffOn ℝ (⊤ : ℕ∞) (v i l) V) (c : Γ' →+ ℝ)
    (col : Fin k → Fin s) (l₀ : Γ') {Mw η T : ℝ} (hMw : 0 ≤ Mw)
    (hb : ∀ i, ∀ l ∈ L' i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (v i l) x‖ ≤ Mw * Real.exp (-(c l - η) * T))
    (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ r) :
    ‖complexIndependentJet w (seqCoeff L' v col l₀) x‖ ≤
      (∑ i, ((L' i).card : ℝ)) ^ k *
        (((2 : ℝ) ^ r * Mw) ^ k * Real.exp (-(c l₀ - (k : ℝ) * η) * T)) := by
  have hsm : ∀ ν ∈ sequences L' col l₀,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ q, v (col q) (ν q) x) V := fun ν hν =>
    contDiffOn_prod fun q _ => hv _ _ ((mem_sequences hν).1 q)
  rw [show seqCoeff L' v col l₀ = fun x => ∑ ν ∈ sequences L' col l₀, ∏ q, v (col q) (ν q) x
    from rfl, jet_sum hV _ _ hsm w hx]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ν ∈ sequences L' col l₀,
      ‖complexIndependentJet w (fun x => ∏ q, v (col q) (ν q) x) x‖ ≤
        ((2 : ℝ) ^ r * Mw) ^ k * Real.exp (-(c l₀ - (k : ℝ) * η) * T) := by
    intro ν hν
    have h := norm_independentJet_finprod_exponential (Finset.univ : Finset (Fin k))
      (fun q => v (col q) (ν q)) (fun q => c (ν q)) hV
      (fun q _ => hv _ _ ((mem_sequences hν).1 q)) hx hMw
      (fun q _ => hb _ _ ((mem_sequences hν).1 q)) w hw
    have hsum : ∑ q, c (ν q) = c l₀ := by rw [← map_sum c, (mem_sequences hν).2]
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rw [hsum] at h
    exact h
  calc ∑ ν ∈ sequences L' col l₀, ‖complexIndependentJet w (fun x => ∏ q, v (col q) (ν q) x) x‖
      ≤ ∑ _ν ∈ sequences L' col l₀,
          ((2 : ℝ) ^ r * Mw) ^ k * Real.exp (-(c l₀ - (k : ℝ) * η) * T) :=
        Finset.sum_le_sum hterm
    _ = ((sequences L' col l₀).card : ℝ) *
          (((2 : ℝ) ^ r * Mw) ^ k * Real.exp (-(c l₀ - (k : ℝ) * η) * T)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_sequences_le L' col l₀)
        (mul_nonneg (pow_nonneg (mul_nonneg (by positivity) hMw) k) (Real.exp_pos _).le)

/-- The constant of the estimate of a weighted next coefficient. -/
def highConstant (s N r : ℕ) (K ℓ Mw : ℝ) : ℝ :=
  ∑ p ∈ range N, (s : ℝ) ^ p * ((2 : ℝ) ^ r * K * (ℓ ^ p * (max 1 ((2 : ℝ) ^ r * Mw)) ^ N))

theorem highConstant_nonneg (s N r : ℕ) {K ℓ Mw : ℝ} (hK : 0 ≤ K) (hℓ : 0 ≤ ℓ) :
    0 ≤ highConstant s N r K ℓ Mw := by
  unfold highConstant
  have hm : 0 ≤ max 1 ((2 : ℝ) ^ r * Mw) := le_trans zero_le_one (le_max_left _ _)
  exact Finset.sum_nonneg fun p _ => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) hK) (mul_nonneg (pow_nonneg hℓ p) (pow_nonneg hm N)))

/-- The weighted next coefficient, as a finite sum. -/
def weightedCoeff (N : ℕ) (f : ComplexSpace s → ℂ) (y' : ComplexSpace d → ComplexSpace s)
    (L' : Fin s → Finset Γ') (c : Γ' →+ ℝ) (Z : ComplexSpace d → ℂ)
    (a : Fin s → Γ' → ComplexSpace d → ℂ) (l₀ : Γ') (x : ComplexSpace d) : ℂ :=
  ∑ p ∈ range N, ∑ col : Fin p → Fin s,
    ((1 / (p.factorial : ℂ)) * analyticCoordinateJet (List.ofFn col) f (y' x)) *
      seqCoeff L' (weightedLetter c Z a) col l₀ x

theorem weightedCoeff_smooth (hf : AnalyticOnNhd ℂ f U) (N : ℕ)
    {y' : ComplexSpace d → ComplexSpace s} (hy' : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y' x i) V)
    (hy'U : MapsTo y' V U) (L' : Fin s → Finset Γ') (c : Γ' →+ ℝ) {Z : ComplexSpace d → ℂ}
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V) {a : Fin s → Γ' → ComplexSpace d → ℂ}
    (has : ∀ i, ∀ l ∈ L' i, ContDiffOn ℝ (⊤ : ℕ∞) (a i l) V) (l₀ : Γ') :
    ContDiffOn ℝ (⊤ : ℕ∞) (weightedCoeff N f y' L' c Z a l₀) V := by
  show ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ p ∈ range N, ∑ col : Fin p → Fin s,
    ((1 / (p.factorial : ℂ)) * analyticCoordinateJet (List.ofFn col) f (y' x)) *
      seqCoeff L' (weightedLetter c Z a) col l₀ x) V
  exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun col _ =>
    (coefficient_smooth hf p col hy' hy'U).mul
      (seqCoeff_smooth L' (weightedLetter_smooth c hZ has) col l₀)

/-- **A weighted next coefficient.** It loses at most `N η` of its scalar exponent. -/
theorem weightedCoeff_jet_le (hV : IsOpen V) (hf : AnalyticOnNhd ℂ f U) (N : ℕ)
    {y' : ComplexSpace d → ComplexSpace s} (hy' : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y' x i) V)
    (hy'U : MapsTo y' V U) (L' : Fin s → Finset Γ') (c : Γ' →+ ℝ) {Z : ComplexSpace d → ℂ}
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V) {a : Fin s → Γ' → ComplexSpace d → ℂ}
    (has : ∀ i, ∀ l ∈ L' i, ContDiffOn ℝ (⊤ : ℕ∞) (a i l) V)
    {x : ComplexSpace d} (hx : x ∈ V) {r : ℕ} {K Mw η T : ℝ}
    (hK : 0 ≤ K) (hMw : 0 ≤ Mw) (hη : 0 ≤ η) (hT : 0 ≤ T)
    (hcoeff : ∀ p < N, ∀ col : Fin p → Fin s, ∀ w : List (ComplexDerivativeSlot d),
      w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn col) f (y' x)) x‖ ≤ K)
    (hwb : ∀ i, ∀ l ∈ L' i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (weightedLetter c Z a i l) x‖ ≤ Mw * Real.exp (-(c l - η) * T))
    (l₀ : Γ') (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ r) :
    ‖complexIndependentJet w (weightedCoeff N f y' L' c Z a l₀) x‖ ≤
      highConstant s N r K (∑ i, ((L' i).card : ℝ)) Mw *
        Real.exp (-(c l₀ - (N : ℝ) * η) * T) := by
  classical
  set ℓ : ℝ := ∑ i, ((L' i).card : ℝ) with hℓdef
  have hℓ : 0 ≤ ℓ := Finset.sum_nonneg fun i _ => by positivity
  have hm : 1 ≤ max 1 ((2 : ℝ) ^ r * Mw) := le_max_left _ _
  have h2M : 0 ≤ (2 : ℝ) ^ r * Mw := mul_nonneg (by positivity) hMw
  let term (p : ℕ) (col : Fin p → Fin s) : ComplexSpace d → ℂ := fun x =>
    ((1 / (p.factorial : ℂ)) * analyticCoordinateJet (List.ofFn col) f (y' x)) *
      seqCoeff L' (weightedLetter c Z a) col l₀ x
  have hterm_s : ∀ p (col : Fin p → Fin s), ContDiffOn ℝ (⊤ : ℕ∞) (term p col) V :=
    fun p col => (coefficient_smooth hf p col hy' hy'U).mul
      (seqCoeff_smooth L' (weightedLetter_smooth c hZ has) col l₀)
  rw [show weightedCoeff N f y' L' c Z a l₀ = fun x => ∑ p ∈ range N, ∑ col : Fin p → Fin s,
    term p col x from rfl, jet_sum hV _ _ (fun p _ => ContDiffOn.sum fun col _ => hterm_s p col) w hx]
  refine (norm_sum_le _ _).trans ?_
  unfold highConstant
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have hpN : p ≤ N := (Finset.mem_range.mp hp).le
  rw [jet_sum hV _ _ (fun col _ => hterm_s p col) w hx]
  refine (norm_sum_le _ _).trans ?_
  have hcol : ∀ col : Fin p → Fin s, ‖complexIndependentJet w (term p col) x‖ ≤
      (2 : ℝ) ^ r * K * (ℓ ^ p * (max 1 ((2 : ℝ) ^ r * Mw)) ^ N) *
        Real.exp (-(c l₀ - (N : ℝ) * η) * T) := by
    intro col
    have hseq := seqCoeff_exp_jet_le hV hx L' (weightedLetter_smooth c hZ has) c col l₀ hMw hwb
    have hmul := norm_independentJet_mul_uniform hV (coefficient_smooth hf p col hy' hy'U)
      (seqCoeff_smooth L' (weightedLetter_smooth c hZ has) col l₀) hK
      (mul_nonneg (pow_nonneg hℓ p) (mul_nonneg (pow_nonneg h2M p) (Real.exp_pos _).le)) hx
      (hcoeff p (Finset.mem_range.mp hp) col) hseq w hw
    refine hmul.trans ?_
    have hpow : ((2 : ℝ) ^ r * Mw) ^ p ≤ (max 1 ((2 : ℝ) ^ r * Mw)) ^ N :=
      (pow_le_pow_left₀ h2M (le_max_right _ _) p).trans (pow_le_pow_right₀ hm hpN)
    have hexp : Real.exp (-(c l₀ - (p : ℝ) * η) * T) ≤ Real.exp (-(c l₀ - (N : ℝ) * η) * T) := by
      apply Real.exp_le_exp.mpr
      have hpN' : (p : ℝ) ≤ N := by exact_mod_cast hpN
      nlinarith [mul_nonneg hη hT, mul_le_mul_of_nonneg_right hpN' (mul_nonneg hη hT)]
    calc (2 : ℝ) ^ r * K * (ℓ ^ p * (((2 : ℝ) ^ r * Mw) ^ p *
          Real.exp (-(c l₀ - (p : ℝ) * η) * T)))
        ≤ (2 : ℝ) ^ r * K * (ℓ ^ p * ((max 1 ((2 : ℝ) ^ r * Mw)) ^ N *
          Real.exp (-(c l₀ - (N : ℝ) * η) * T))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hK)
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hℓ p)
          exact mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg (le_trans zero_le_one hm) N)
      _ = _ := by ring
  calc ∑ col : Fin p → Fin s, ‖complexIndependentJet w (term p col) x‖
      ≤ ∑ _col : Fin p → Fin s, (2 : ℝ) ^ r * K * (ℓ ^ p * (max 1 ((2 : ℝ) ^ r * Mw)) ^ N) *
          Real.exp (-(c l₀ - (N : ℝ) * η) * T) := Finset.sum_le_sum fun col _ => hcol col
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
        push_cast
        ring

/-! ## The non-owning transition -/

/-- **The non-owning transition identity on a room.** At every point of the room the parent
coefficient minus the retained weighted next coefficients is the split plus the weighted next
coefficients over the prefix with exponents outside the retained ones.
Source: `04-calculus.tex:280–306,616–652`. -/
theorem nonowning_identity (N : ℕ) (π : Γ' →+ Γ) (c : Γ' →+ ℝ) (Z : ComplexSpace d → ℂ)
    {yj y' : ComplexSpace d → ComplexSpace s} (hfy : ∀ x ∈ V, AnalyticAt ℂ f (y' x))
    (L : Fin s → Finset Γ) (h0 : ∀ i, (0 : Γ) ∉ L i) (b : Fin s → Γ → ComplexSpace d → ℂ)
    (L' : Fin s → Finset Γ') (a : Fin s → Γ' → ComplexSpace d → ℂ)
    (hL : ∀ i, ∀ l ∈ L' i, π l ≠ 0 → π l ∈ L i) (μ : Γ) (S : Finset ℝ) (ι : ℝ → Γ')
    (hι : ∀ c' ∈ S, π (ι c') = μ ∧ c (ι c') = c')
    (hιinv : ∀ l, π l = μ → c l ∈ S → l = ι (c l))
    {parent : ComplexSpace d → ℂ} {child : ℝ → ComplexSpace d → ℂ}
    (hparent : ∀ x ∈ V,
      parent x = (polyAlg N f (yj x) (fun i => letterSeries (L i) (fun ν => b i ν x))).coeff μ)
    (hchild : ∀ c' ∈ S, ∀ x ∈ V, child c' x =
      (polyAlg N f (y' x) (fun i => letterSeries (L' i) (fun l => a i l x))).coeff (ι c')) :
    EqOn (fun x => parent x - ∑ c' ∈ S, Complex.exp (-(c' : ℂ) * Z x) * child c' x)
      (fun x => splitSum N L b (fiberLetter π c Z L' a) μ
          (fun k c₁ x => analyticCoordinateJet (List.ofFn c₁) f (yj x) -
            polynomial (N - k) (analyticCoordinateJet (List.ofFn c₁) f) (y' x)
              (shiftTuple π c Z L' a x))
          (fun k c₁ x => polynomial (N - k) (analyticCoordinateJet (List.ofFn c₁) f) (y' x)
              (shiftTuple π c Z L' a x)) x +
        ∑ l ∈ ((letterSums L' N).filter (fun l => π l = μ)).filter (fun l => c l ∉ S),
          weightedCoeff N f y' L' c Z a l x) V := by
  classical
  intro x hx
  set Q : AddMonoidAlgebra ℂ Γ' :=
    polyAlg N f (y' x) (fun i => letterSeries (L' i) (fun l => a i l x)) with hQ
  set F := (letterSums L' N).filter (fun l => π l = μ) with hF
  have hQzero : ∀ l ∉ letterSums L' N, Q.coeff l = 0 := fun l hl =>
    polyAlg_letterSeries_coeff_eq_zero N f (y' x) L' (fun i l => a i l x) hl
  /- The retained weighted coefficients over the fiber. -/
  have hS : ∑ c' ∈ S, Complex.exp (-(c' : ℂ) * Z x) * child c' x =
      ∑ l ∈ F.filter (fun l => c l ∈ S), Complex.exp (-(c l : ℂ) * Z x) * Q.coeff l := by
    have h1 : ∑ c' ∈ S, Complex.exp (-(c' : ℂ) * Z x) * child c' x =
        ∑ c' ∈ S.filter (fun c' => ι c' ∈ letterSums L' N),
          Complex.exp (-(c' : ℂ) * Z x) * Q.coeff (ι c') := by
      rw [Finset.sum_filter_of_ne]
      · apply Finset.sum_congr rfl
        intro c' hc'
        rw [hchild c' hc' x hx]
      · intro c' _ hne
        by_contra hnot
        exact hne (by rw [hQzero _ hnot, mul_zero])
    rw [h1]
    have hinj : Set.InjOn ι (S.filter (fun c' => ι c' ∈ letterSums L' N) : Set ℝ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have e1 := (hι c₁ (Finset.mem_filter.mp hc₁).1).2
      have e2 := (hι c₂ (Finset.mem_filter.mp hc₂).1).2
      rw [← e1, ← e2, heq]
    have himage : (S.filter (fun c' => ι c' ∈ letterSums L' N)).image ι =
        F.filter (fun l => c l ∈ S) := by
      ext l
      simp only [Finset.mem_image, Finset.mem_filter, hF]
      constructor
      · rintro ⟨c', ⟨hc'S, hc'L⟩, rfl⟩
        obtain ⟨hπ, hc⟩ := hι c' hc'S
        exact ⟨⟨hc'L, hπ⟩, by rw [hc]; exact hc'S⟩
      · rintro ⟨⟨hlL, hlπ⟩, hlS⟩
        have hl := hιinv l hlπ hlS
        refine ⟨c l, ⟨hlS, ?_⟩, hl.symm⟩
        rw [← hl]
        exact hlL
    rw [← himage, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro c' hc'
    rw [(hι c' (Finset.mem_filter.mp hc').1).2]
  /- The fiber splits into retained and other exponents. -/
  have hsplitF : ∑ l ∈ F, Complex.exp (-(c l : ℂ) * Z x) * Q.coeff l =
      ∑ l ∈ F.filter (fun l => c l ∈ S), Complex.exp (-(c l : ℂ) * Z x) * Q.coeff l +
        ∑ l ∈ F.filter (fun l => c l ∉ S), Complex.exp (-(c l : ℂ) * Z x) * Q.coeff l :=
    (Finset.sum_filter_add_sum_filter_not F (fun l => c l ∈ S) _).symm
  /- The transition identity at the point. -/
  have hid := transition_identity π c (Z x) N (hfy x hx) (yj x) L h0 (fun i ν => b i ν x)
    L' (fun i l => a i l x) hL μ
  have hsplitEq : (polyAlg N f (yj x) (fun i => letterSeries (L i) (fun ν => b i ν x))).coeff μ -
      ∑ l ∈ F, Complex.exp (-(c l : ℂ) * Z x) * Q.coeff l =
        splitSum N L b (fiberLetter π c Z L' a) μ
          (fun k c₁ x => analyticCoordinateJet (List.ofFn c₁) f (yj x) -
            polynomial (N - k) (analyticCoordinateJet (List.ofFn c₁) f) (y' x)
              (shiftTuple π c Z L' a x))
          (fun k c₁ x => polynomial (N - k) (analyticCoordinateJet (List.ofFn c₁) f) (y' x)
              (shiftTuple π c Z L' a x)) x := by
    rw [hid]
    unfold splitSum
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply Finset.sum_congr rfl
    intro c₁ _
    rw [prod_letterSeries_coeff_eq_seqCoeff L b c₁ μ x,
      show (∏ q, letterSeries (L (c₁ q))
          (scaleFiber π c (Z x) (L' (c₁ q)) fun l => a (c₁ q) l x)).coeff μ =
        seqCoeff L (fiberLetter π c Z L' a) c₁ μ x from
      prod_letterSeries_coeff_eq_seqCoeff L (fiberLetter π c Z L' a) c₁ μ x]
    rfl
  have hhighEq : ∀ l ∈ F.filter (fun l => c l ∉ S),
      Complex.exp (-(c l : ℂ) * Z x) * Q.coeff l = weightedCoeff N f y' L' c Z a l x :=
    fun l _ => weighted_coeff_eq N f (y' x) L' a c Z l x
  simp only
  rw [hparent x hx, hS, ← hsplitEq, hsplitF, Finset.sum_congr rfl hhighEq]
  ring

#print axioms weighted_coeff_eq
#print axioms weightedCoeff_jet_le
#print axioms nonowning_identity

end Hilbert16.CleanRoom.PositiveAnalytic
