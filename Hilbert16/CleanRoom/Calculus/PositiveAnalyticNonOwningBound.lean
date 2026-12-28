import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRecenter
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSeries
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSplitBounds
/-! # The non-owning transition estimate of a composed series

Every requested derivative of a parent coefficient of the composed series minus the retained
weighted coefficients of the next layer is bounded by the recentering changes, the letter
changes, and an exponentially small contribution of the weighted next coefficients beyond the
retained exponents.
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

theorem splitSum_smooth (N : ℕ) (L : Fin s → Finset Γ) {b t : Fin s → Γ → ComplexSpace d → ℂ}
    (μ : Γ) {gap poly : (k : ℕ) → (Fin k → Fin s) → ComplexSpace d → ℂ}
    (hgaps : ∀ k c₁, ContDiffOn ℝ (⊤ : ℕ∞) (gap k c₁) V)
    (hpolys : ∀ k c₁, ContDiffOn ℝ (⊤ : ℕ∞) (poly k c₁) V)
    (hbs : ∀ i, ∀ ν ∈ L i, ContDiffOn ℝ (⊤ : ℕ∞) (b i ν) V)
    (hts : ∀ i, ∀ ν ∈ L i, ContDiffOn ℝ (⊤ : ℕ∞) (t i ν) V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (splitSum N L b t μ gap poly) V := by
  show ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ k ∈ range N, (1 / (k.factorial : ℂ)) *
    ∑ c₁ : Fin k → Fin s, (gap k c₁ x * seqCoeff L b c₁ μ x +
      poly k c₁ x * (seqCoeff L b c₁ μ x - seqCoeff L t c₁ μ x))) V
  exact ContDiffOn.sum fun k _ => contDiffOn_const.mul (ContDiffOn.sum fun c₁ _ =>
    ((hgaps k c₁).mul (seqCoeff_smooth L hbs c₁ μ)).add
      ((hpolys k c₁).mul ((seqCoeff_smooth L hbs c₁ μ).sub (seqCoeff_smooth L hts c₁ μ))))

/-- **The non-owning transition estimate of a composed series.** On an open room where the
parent is the coefficient at `μ` of the composed series of the parent letters, and every
retained child is the coefficient of the composed series of the next letters at its exponent,
every requested derivative of the parent minus the weighted retained children is bounded by the
split estimate and by the weighted next coefficients beyond the retained exponents.
Source: `04-calculus.tex:280–306,616–652`. -/
theorem nonowning_jet_le (hV : IsOpen V) (hf : AnalyticOnNhd ℂ f U) (N K₀ : ℕ)
    (π : Γ' →+ Γ) (c : Γ' →+ ℝ) {Z : ComplexSpace d → ℂ} (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V)
    {yj y' : ComplexSpace d → ComplexSpace s}
    (hyj : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => yj x i) V) (hyjU : MapsTo yj V U)
    (hy' : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y' x i) V) (hy'U : MapsTo y' V U)
    (L : Fin s → Finset Γ) (h0 : ∀ i, (0 : Γ) ∉ L i) {b : Fin s → Γ → ComplexSpace d → ℂ}
    (hbs : ∀ i, ∀ ν ∈ L i, ContDiffOn ℝ (⊤ : ℕ∞) (b i ν) V)
    (L' : Fin s → Finset Γ') {a : Fin s → Γ' → ComplexSpace d → ℂ}
    (has : ∀ i, ∀ l ∈ L' i, ContDiffOn ℝ (⊤ : ℕ∞) (a i l) V)
    (hL : ∀ i, ∀ l ∈ L' i, π l ≠ 0 → π l ∈ L i) (μ : Γ) (S : Finset ℝ) (ι : ℝ → Γ')
    (hι : ∀ c' ∈ S, π (ι c') = μ ∧ c (ι c') = c')
    (hιinv : ∀ l, π l = μ → c l ∈ S → l = ι (c l))
    {parent : ComplexSpace d → ℂ} {child : ℝ → ComplexSpace d → ℂ}
    (hparent : ∀ x ∈ V,
      parent x = (polyAlg N f (yj x) (fun i => letterSeries (L i) (fun ν => b i ν x))).coeff μ)
    (hchild : ∀ c' ∈ S, ∀ x ∈ V, child c' x =
      (polyAlg N f (y' x) (fun i => letterSeries (L' i) (fun l => a i l x))).coeff (ι c'))
    (hK₀ : ∀ k, K₀ < k → ∀ c₁ : Fin k → Fin s, sequences L c₁ μ = ∅)
    {x : ComplexSpace d} (hx : x ∈ V) {r : ℕ} {G H M ε K Mw η T budget : ℝ}
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hM : 1 ≤ M) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hMw : 0 ≤ Mw)
    (hη : 0 ≤ η) (hT : 0 ≤ T) (hNη : (N : ℝ) * η ≤ 1)
    (hgap : ∀ k ≤ K₀, ∀ c₁ : Fin k → Fin s, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun x => analyticCoordinateJet (List.ofFn c₁) f (yj x) -
        polynomial (N - k) (analyticCoordinateJet (List.ofFn c₁) f) (y' x)
          (shiftTuple π c Z L' a x)) x‖ ≤ G)
    (hpoly : ∀ k ≤ K₀, ∀ c₁ : Fin k → Fin s, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun x => polynomial (N - k)
        (analyticCoordinateJet (List.ofFn c₁) f) (y' x) (shiftTuple π c Z L' a x)) x‖ ≤ H)
    (hb : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (b i ν) x‖ ≤ M)
    (ht : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fiberLetter π c Z L' a i ν) x‖ ≤ M)
    (hd : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun x => b i ν x - fiberLetter π c Z L' a i ν x) x‖ ≤ ε)
    (hcoeff : ∀ p < N, ∀ col : Fin p → Fin s, ∀ w : List (ComplexDerivativeSlot d),
      w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn col) f (y' x)) x‖ ≤ K)
    (hwb : ∀ i, ∀ l ∈ L' i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (weightedLetter c Z a i l) x‖ ≤ Mw * Real.exp (-(c l - η) * T))
    (hhigh : ∀ l ∈ (letterSums L' N).filter (fun l => π l = μ), c l ∉ S → budget + 1 ≤ c l)
    (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ r) :
    ‖complexIndependentJet w
        (fun x => parent x - ∑ c' ∈ S, Complex.exp (-(c' : ℂ) * Z x) * child c' x) x‖ ≤
      splitConstant s r K₀ (∑ i, ((L i).card : ℝ)) M * (G + H * ε) +
        ((((letterSums L' N).filter (fun l => π l = μ)).filter (fun l => c l ∉ S)).card : ℝ) *
          (highConstant s N r K (∑ i, ((L' i).card : ℝ)) Mw * Real.exp (-budget * T)) := by
  classical
  have hfy : ∀ x ∈ V, AnalyticAt ℂ f (y' x) := fun x hx => hf _ (hy'U hx)
  set Hs := ((letterSums L' N).filter (fun l => π l = μ)).filter (fun l => c l ∉ S) with hHs
  have hgaps : ∀ k (c₁ : Fin k → Fin s), ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => analyticCoordinateJet (List.ofFn c₁) f (yj x) -
        polynomial (N - k) (analyticCoordinateJet (List.ofFn c₁) f) (y' x)
          (shiftTuple π c Z L' a x)) V := fun k c₁ =>
    (coordinateJet_smooth hf _ hyj hyjU).sub
      (polynomial_smooth (analyticCoordinateJet_on (List.ofFn c₁) hf) (N - k) hy' hy'U
        (shiftTuple_smooth π c hZ has))
  have hpolys : ∀ k (c₁ : Fin k → Fin s), ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => polynomial (N - k) (analyticCoordinateJet (List.ofFn c₁) f) (y' x)
        (shiftTuple π c Z L' a x)) V := fun k c₁ =>
    polynomial_smooth (analyticCoordinateJet_on (List.ofFn c₁) hf) (N - k) hy' hy'U
      (shiftTuple_smooth π c hZ has)
  have hts : ∀ i, ∀ ν ∈ L i, ContDiffOn ℝ (⊤ : ℕ∞) (fiberLetter π c Z L' a i ν) V :=
    fun i ν _ => fiberLetter_smooth π c hZ has i ν
  have hsplit_s := splitSum_smooth N L μ hgaps hpolys hbs hts
  have hhigh_s : ∀ l ∈ Hs, ContDiffOn ℝ (⊤ : ℕ∞) (weightedCoeff N f y' L' c Z a l) V :=
    fun l _ => weightedCoeff_smooth hf N hy' hy'U L' c hZ has l
  rw [jet_congr hV (nonowning_identity N π c Z hfy L h0 b L' a hL μ S ι hι hιinv hparent hchild)
    w hx, jet_add hV hsplit_s (ContDiffOn.sum fun l hl => hhigh_s l hl) w hx,
    jet_sum hV _ _ hhigh_s w hx]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact splitSum_jet_le hV hx N r K₀ L μ hgaps hpolys hbs hts hK₀ hG hH hM hε hgap hpoly hb ht
      hd w hw
  · refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ l ∈ Hs, ‖complexIndependentJet w (weightedCoeff N f y' L' c Z a l) x‖ ≤
        highConstant s N r K (∑ i, ((L' i).card : ℝ)) Mw * Real.exp (-budget * T) := by
      intro l hl
      have hcl := hhigh l (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2
      refine (weightedCoeff_jet_le hV hf N hy' hy'U L' c hZ has hx hK hMw hη hT hcoeff hwb l w
        hw).trans ?_
      apply mul_le_mul_of_nonneg_left _
        (highConstant_nonneg s N r hK (Finset.sum_nonneg fun i _ => by positivity))
      apply Real.exp_le_exp.mpr
      nlinarith
    calc ∑ l ∈ Hs, ‖complexIndependentJet w (weightedCoeff N f y' L' c Z a l) x‖
        ≤ ∑ _l ∈ Hs, highConstant s N r K (∑ i, ((L' i).card : ℝ)) Mw *
            Real.exp (-budget * T) := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

#print axioms nonowning_jet_le

end Hilbert16.CleanRoom.PositiveAnalytic
