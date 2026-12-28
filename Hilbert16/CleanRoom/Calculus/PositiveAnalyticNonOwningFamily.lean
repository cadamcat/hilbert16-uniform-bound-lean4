import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.PolynomialSubstitutionJets
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RemainderComposition
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticExponents
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFiberSums
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticJetBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRecenterBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSeries
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSplitBounds
import Hilbert16.CleanRoom.IndependentRemainder
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The non-owning transitions of the analytic output on a controlled family

At a prefix of a band, the output's transition has one finite truncation, the source truncation
of the output tree, and one differentiated estimate at the requested budget. The parent letters
grow at most exponentially. The depth of the composed series, the Taylor depths of the
derivatives of the operation and the fraction of the exponents that the members' next letters
may lose are chosen from the closed ball of the operation, the increment rate, the growth rate,
the budget and the order of the request, before the members' next letters are used. The members'
transitions are requested at a budget that exceeds the requested one by the growth of the
longest completed word of the prefix.
Source: `03-separation.tex:132–147`; `04-calculus.tex:245–313,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.AnalyticOperations.ArgumentTaylor
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- The colored coordinate words of length at most `K`. -/
abbrev ColorWord (s K : ℕ) := Σ p : Fin (K + 1), (Fin p.val → Fin s)

/-- A transition remainder does not read the budget of its request. -/
theorem transitionRemainderJet_budget {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T) (sign : Bool) (j : Fin m)
    (α : Space j.val) (b₁ b₂ : ℝ) (terms : Finset ℝ) (w : List (ComplexDerivativeSlot (n + k)))
    (z : ℂ) :
    transitionRemainderJet E ⟨sign, j, α, b₁⟩ terms w z =
      transitionRemainderJet E ⟨sign, j, α, b₂⟩ terms w z := rfl

/-- The numerical consequences of the scale threshold. -/
theorem scale_numerics {gap ρ Cinc D₀ T : ℝ} (hgap : 0 < gap) (hρ : 0 < ρ) (hD₀ : 1 ≤ D₀)
    (hTlog : Real.log D₀ ≤ T) (hTinc : 2 * Real.log (max 1 Cinc) / gap ≤ T)
    (hTmar : 2 * (|Real.log (6 / ρ)| + 1) / gap ≤ T) (hT0 : 0 ≤ T) :
    D₀ ≤ Real.exp (1 * T) ∧ Cinc * Real.exp (-gap * T) ≤ Real.exp (-(gap / 2) * T) ∧
      3 * Real.exp (-(gap / 2) * T) < ρ / 2 ∧ Real.exp (-(gap / 2) * T) ≤ ρ / 2 ∧
        Real.exp (-(gap / 2) * T) ≤ 1 := by
  have hD₀exp : D₀ ≤ Real.exp (1 * T) := by
    rw [one_mul]
    calc D₀ = Real.exp (Real.log D₀) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp T := Real.exp_le_exp.mpr hTlog
  have hincSmall : Cinc * Real.exp (-gap * T) ≤ Real.exp (-(gap / 2) * T) := by
    have h1 : Cinc ≤ max 1 Cinc := le_max_right _ _
    have h2 : max 1 Cinc ≤ Real.exp ((gap / 2) * T) := by
      calc max 1 Cinc = Real.exp (Real.log (max 1 Cinc)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((gap / 2) * T) := by
            apply Real.exp_le_exp.mpr
            have := (div_le_iff₀ hgap).mp hTinc
            nlinarith
    calc Cinc * Real.exp (-gap * T) ≤ Real.exp ((gap / 2) * T) * Real.exp (-gap * T) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg _)
      _ = Real.exp (-(gap / 2) * T) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(gap / 2) * T) < ρ / 6 := by
    have h1 : Real.log (6 / ρ) < (gap / 2) * T := by
      have := (div_le_iff₀ hgap).mp hTmar
      have habs := le_abs_self (Real.log (6 / ρ))
      nlinarith
    have h3 : Real.exp (-(gap / 2) * T) = (Real.exp ((gap / 2) * T))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h3]
    have h4 : 6 / ρ < Real.exp ((gap / 2) * T) := by
      calc 6 / ρ = Real.exp (Real.log (6 / ρ)) := (Real.exp_log (by positivity)).symm
        _ < _ := Real.exp_lt_exp.mpr h1
    have h5 : (Real.exp ((gap / 2) * T))⁻¹ < (6 / ρ)⁻¹ :=
      inv_strictAnti₀ (by positivity) h4
    calc (Real.exp ((gap / 2) * T))⁻¹ < (6 / ρ)⁻¹ := h5
      _ = ρ / 6 := by rw [inv_div]
  have h1 : Real.exp (-(gap / 2) * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  refine ⟨hD₀exp, hincSmall, by linarith, by linarith, h1⟩

theorem exp_neg_le_one {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) : Real.exp (-a * T) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith)

theorem exp_neg_anti {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) :
    Real.exp (-b * T) ≤ Real.exp (-a * T) :=
  Real.exp_le_exp.mpr (by nlinarith)

theorem growth_combine {K₀ : ℕ} {γ M T : ℝ} (hT : 0 ≤ T) :
    Real.exp (γ * T) ^ K₀ * Real.exp (-(max 0 M + (K₀ : ℝ) * γ) * T) ≤ Real.exp (-M * T) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right (le_max_right 0 M) hT
  nlinarith

theorem growth_bounds {Mg Kρ E : ℝ} (hMg : 1 ≤ Mg) (hKρ : 0 ≤ Kρ) (hE : 1 ≤ E) :
    1 ≤ Mg * E + Kρ ∧ Mg * E + Kρ ≤ (Mg + Kρ) * E := by
  constructor <;> nlinarith

set_option maxHeartbeats 1000000 in
/-- A Taylor depth of the derivative of the operation along a colored word: a depth of the
independent remainder of that derivative on a closed ball inside the domain, at half the increment
rate, beyond the budget over half the rate. -/
def nonowningWordDepth (H : RegularOperation A B) {y₀ : ComplexSpace s} {ρ : ℝ}
    (ball : closedBall y₀ ρ ⊆ H.domain) {gap : ℝ} (hgap : 0 < gap) (Mrem : ℝ) (r : ℕ) {K₀ : ℕ}
    (pc : ColorWord s K₀) : ℕ :=
  Classical.choose (Calculation.independent_remainder ⌈Mrem / (gap / 2)⌉₊ H.domain_open
    (fun z hz => analyticCoordinateJet_on (List.ofFn pc.2) H.analytic z hz) ball (half_pos hgap)
    zero_le_one Mrem r (n + k))

/-- The Taylor depth of a non-owning transition at the prefix `μ` with the retained exponents
`S`: the length of the longest completed word at `μ`, the longest completed word of a retained
child, and the depths of the derivatives along all colored words of the first length, at the
budget raised by the growth rate `γg` of the parent letters. -/
def nonowningDepth (H : RegularOperation A B) (S : Finset ℝ) (sign : Bool) (j : Fin m)
    (μ : Space j.val) (M γg : ℝ) (r : ℕ) {y₀ : ComplexSpace s} {ρ : ℝ}
    (ball : closedBall y₀ ρ ⊆ H.domain) {gap : ℝ} (hgap : 0 < gap) : ℕ :=
  maxWordLength A sign j.castSucc μ +
    (S.sup fun c => maxWordLength A sign ⟨j.val + 1, by omega⟩ (Fin.snoc μ c)) +
    Finset.univ.sup (fun pc : ColorWord s (maxWordLength A sign j.castSucc μ) =>
      nonowningWordDepth H ball hgap (max 0 M + (maxWordLength A sign j.castSucc μ : ℝ) * γg) r pc)
    + 1

open Classical in
/-- **The loss rate of a non-owning transition**: the fraction of their last exponents which the
members' weighted next letters may lose. It is fixed by the operation, a closed ball inside its
domain, the prefix, the retained exponents, the budget, the growth rate of the parent letters, the
order of the request and the increment rate, before any family. -/
def nonowningLossRate (H : RegularOperation A B) (S : Finset ℝ) (sign : Bool) (j : Fin m)
    (μ : Space j.val) (M γg : ℝ) (r : ℕ) (y₀ : ComplexSpace s) (ρ gap : ℝ) : ℝ :=
  if h : 0 < gap ∧ closedBall y₀ ρ ⊆ H.domain then
    1 / ((nonowningDepth H S sign j μ M γg r h.2 h.1 : ℝ) + 1)
  else 1

theorem nonowningLossRate_eq (H : RegularOperation A B) (S : Finset ℝ) (sign : Bool)
    (j : Fin m) (μ : Space j.val) (M γg : ℝ) (r : ℕ) {y₀ : ComplexSpace s} {ρ : ℝ}
    (ball : closedBall y₀ ρ ⊆ H.domain) {gap : ℝ} (hgap : 0 < gap) :
    nonowningLossRate H S sign j μ M γg r y₀ ρ gap =
      1 / ((nonowningDepth H S sign j μ M γg r ball hgap : ℝ) + 1) := by
  unfold nonowningLossRate
  exact dif_pos ⟨hgap, ball⟩

theorem nonowningLossRate_pos (H : RegularOperation A B) (S : Finset ℝ) (sign : Bool)
    (j : Fin m) (μ : Space j.val) (M γg : ℝ) (r : ℕ) (y₀ : ComplexSpace s) (ρ gap : ℝ) :
    0 < nonowningLossRate H S sign j μ M γg r y₀ ρ gap := by
  unfold nonowningLossRate
  split_ifs <;> positivity

/-- **The non-owning transitions of the analytic output on a family.** Fix a prefix `μ` of the
band `j` and the requested budget `M`. The parent letters `L` are the letters of the completed
words at `μ` and the nonzero prefixes of the letters of the completed words of the output's
retained children; the next letters `L'` are the letters of those child words, the members'
retained terms over every parent letter and their positive retained terms over the zero prefix.
Let the members cover their zero prefixes and these letters on the admitted owning fringe, at
the frame's determinations, and let the output cover its parent and its retained children there.
Suppose that on the admitted fringe the next zero-prefix jets are bounded and lie in the inner
half of a closed ball inside the operation's domain, the jets of the zero-prefix increment are
exponentially small, the parent letters grow at most at the rate `γg`, and the members'
transition remainders over the fibers of `L'` are bounded at the budget `Mb`, which exceeds `M`
by `γg` times the length of the longest completed word at `μ`. Then, once the members' weighted
next letters lose at most the loss rate `nonowningLossRate` of their last exponents, a rate fixed
before the family, the output has a uniform transition at `μ` with the requested budget, cut at
the source truncation of the output tree.
Source: `03-separation.tex:132–147`; `04-calculus.tex:245–313,623–652`. -/
theorem nonowning_uniformTransition (H : RegularOperation A B) (rm : Room A H.domain)
    {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
    (Eout : ∀ q, PacketEvaluation (core H rm) (fam.test q))
    (Emem : ∀ i q, PacketEvaluation (A.core i) (fam.test q))
    (sign : Bool) (j : Fin m) (μ : Space j.val) (M : ℝ) (Hth : RateThreshold m)
    (hHth : ∀ e ∈ Hth.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
    (termsν : Fin s → Retest.FlagExponent j.val → Finset ℝ) (terms0 : Fin s → Finset ℝ)
    (htermsν : ∀ i ν c, c ∈ termsν i ν →
      c ∈ (A.core i).tree.children sign j (exponentCoordinates j.val ν))
    (hterms0 : ∀ i c, c ∈ terms0 i → c ∈ (A.core i).tree.children sign j 0)
    (L : Fin s → Finset (Retest.FlagExponent j.val))
    (hLdef : L = parentLetters A sign j μ (sourcePrefixTruncation (core H rm).tree sign j μ M).terms)
    (L' : Fin s → Finset (Retest.FlagExponent (j.val + 1)))
    (hL'def : L' = nextLetters A sign j μ (sourcePrefixTruncation (core H rm).tree sign j μ M).terms
      termsν terms0)
    (hLpar : ∀ q i (ν : Space j.val), ((Emem i q).raw sign ⟨j.castSucc, ν⟩).lift =
      ((Eout q).raw sign ⟨j.castSucc, μ⟩).lift)
    (hLchild : ∀ q i (lc : Space (j.val + 1)) (c : ℝ),
      ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, lc⟩).lift =
        ((Eout q).raw sign (PacketLabel.child j μ c)).lift)
    (hlog : ∀ q i u z, z ∈ ((fam.test q).geometry.room sign j).domain →
      ((Emem i q).logarithm sign j j).jet u z = ((Eout q).logarithm sign j j).jet u z)
    (hzP : ∀ q, (fam.test q).admittedRegion Hth sign j .fringe ⊆
      (Eout q).domain sign ⟨j.castSucc, μ⟩)
    (hzS : ∀ q, ∀ c ∈ (sourcePrefixTruncation (core H rm).tree sign j μ M).terms,
      (fam.test q).admittedRegion Hth sign j .fringe ⊆
        (Eout q).domain sign (PacketLabel.child j μ c))
    (hz0 : ∀ q i, (fam.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign ⟨j.castSucc, 0⟩)
    (hz1 : ∀ q i, (fam.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign ⟨⟨j.val + 1, by omega⟩, 0⟩)
    (hzb : ∀ q i, ∀ ν ∈ L i, (fam.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩)
    (hza : ∀ q i, ∀ l ∈ L' i, (fam.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign ⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) l⟩)
    {y₀ : ComplexSpace s} {ρ : ℝ} (hρ0 : 0 < ρ) (ball : closedBall y₀ ρ ⊆ H.domain)
    {D₀ Cinc gap Kρ Mg γg Mb : ℝ} (hD₀ : 1 ≤ D₀) (hgap0 : 0 < gap) (hKρ : 0 ≤ Kρ)
    (hMg : 1 ≤ Mg) (hγg : 0 ≤ γg)
    (hMb : max 0 M + (maxWordLength A sign j.castSucc μ : ℝ) * γg ≤ Mb)
    (hbase : ∀ q i, ∀ z ∈ (fam.test q).admittedRegion Hth sign j .fringe,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ O.derivatives.sup List.length →
        ‖((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z‖ ≤ D₀)
    (hadmit : ∀ q, ∀ z ∈ (fam.test q).admittedRegion Hth sign j .fringe,
      (fun i => ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet [] z) ∈
        closedBall y₀ (ρ / 2))
    (hinc : ∀ q i, ∀ z ∈ (fam.test q).admittedRegion Hth sign j .fringe,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ O.derivatives.sup List.length →
        ‖((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet w z -
          ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z‖ ≤
            Cinc * Real.exp (-gap *
              (((fam.test q).geometry.determination sign j).scale j z).re))
    (hρz : ∀ q i, ∀ z ∈ (fam.test q).admittedRegion Hth sign j .fringe,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ O.derivatives.sup List.length →
        ‖transitionRemainderJet (Emem i q) ⟨sign, j, 0, Mb⟩
          (insert 0 (fiberTerms (L' i) 0)) w z‖ ≤
            Kρ * Real.exp (-Mb * (((fam.test q).geometry.determination sign j).scale j z).re))
    (hρν : ∀ q i, ∀ ν ∈ L i, ∀ z ∈ (fam.test q).admittedRegion Hth sign j .fringe,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ O.derivatives.sup List.length →
        ‖transitionRemainderJet (Emem i q) ⟨sign, j, exponentCoordinates j.val ν, Mb⟩
          (fiberTerms (L' i) ν) w z‖ ≤
            Kρ * Real.exp (-Mb * (((fam.test q).geometry.determination sign j).scale j z).re))
    (hgrow : ∀ q i, ∀ ν ∈ L i, ∀ z ∈ (fam.test q).admittedRegion Hth sign j .fringe,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ O.derivatives.sup List.length →
        ‖((Emem i q).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z‖ ≤
          Mg * Real.exp (γg * (((fam.test q).geometry.determination sign j).scale j z).re)) :
    ∀ (Mc : ℝ) (Hc : RateThreshold m), 0 ≤ Mc →
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) →
      (∀ q i, ∀ l ∈ L' i, ∀ z ∈ (fam.test q).admittedRegion Hth sign j .fringe,
        Hc.Ready (fam.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ O.derivatives.sup List.length →
          ‖weightedJet (Emem i q) sign j l w z‖ ≤
            Mc * Real.exp (-(lastExponent j.val l - nonowningLossRate H
              (sourcePrefixTruncation (core H rm).tree sign j μ M).terms sign j μ M γg
              (O.derivatives.sup List.length) y₀ ρ gap) *
              (((fam.test q).geometry.determination sign j).scale j z).re)) →
      ∃ (Hout : RateThreshold m) (Kout : ℝ),
        (∀ e ∈ Hout.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
        ∃ V : UniformTransition fam Eout ⟨sign, j, μ, M⟩ Hout Kout,
          V.truncation = sourcePrefixTruncation (core H rm).tree sign j μ M := by
  subst hLdef
  subst hL'def
  set r := O.derivatives.sup List.length with hr
  have hwr : ∀ w ∈ O.derivatives, w.length ≤ r := fun w hw => Finset.le_sup (f := List.length) hw
  set S := (sourcePrefixTruncation (core H rm).tree sign j μ M).terms with hSdef
  set K₀ := maxWordLength A sign j.castSucc μ with hK₀def
  let Lc : ℕ := S.sup fun c => maxWordLength A sign ⟨j.val + 1, by omega⟩ (Fin.snoc μ c)
  have hpos' : ∀ i, ∀ l ∈ nextLetters A sign j μ S termsν terms0 i, 0 < l := fun i l hl =>
    (nextLetters_spec htermsν hterms0 hl).1.1
  /- The Taylor budget and the Taylor depths of the derivatives of the operation. -/
  set Mrem : ℝ := max 0 M + (K₀ : ℝ) * γg with hMrem
  have hMrem0 : 0 ≤ Mrem := add_nonneg (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) hγg)
  have hMremb : Mrem ≤ Mb := hMb
  have hgap2 : 0 < gap / 2 := half_pos hgap0
  let minimum : ℕ := ⌈Mrem / (gap / 2)⌉₊
  have hIR := fun pc : ColorWord s K₀ => Classical.choose_spec
    (Calculation.independent_remainder minimum H.domain_open
      (fun z hz => analyticCoordinateJet_on (List.ofFn pc.2) H.analytic z hz) ball
      (half_pos hgap0) zero_le_one Mrem r (n + k))
  let Nc : ColorWord s K₀ → ℕ := fun pc => Classical.choose
    (Calculation.independent_remainder minimum H.domain_open
      (fun z hz => analyticCoordinateJet_on (List.ofFn pc.2) H.analytic z hz) ball
      (half_pos hgap0) zero_le_one Mrem r (n + k))
  have hNc : ∀ pc, max minimum r < Nc pc := fun pc => (hIR pc).1
  choose Tc hTc0 hremc using fun pc => (hIR pc).2
  let Nmax : ℕ := Finset.univ.sup Nc
  let N : ℕ := K₀ + Lc + Nmax + 1
  have hK₀N : K₀ < N := by show K₀ < K₀ + Lc + Nmax + 1; omega
  have hLcN : Lc < N := by show Lc < K₀ + Lc + Nmax + 1; omega
  have hNcN : ∀ pc : ColorWord s K₀, Nc pc ≤ N - pc.1.val := by
    intro pc
    have h1 : Nc pc ≤ Nmax := Finset.le_sup (f := Nc) (Finset.mem_univ pc)
    have h2 : pc.1.val ≤ K₀ := Nat.lt_succ_iff.mp pc.1.isLt
    show Nc pc ≤ K₀ + Lc + Nmax + 1 - pc.1.val
    omega
  have hNcγ : ∀ pc : ColorWord s K₀, Mrem ≤ (Nc pc : ℝ) * (gap / 2) := by
    intro pc
    have h1 : minimum < Nc pc := (le_max_left minimum r).trans_lt (hNc pc)
    have h2 : Mrem / (gap / 2) ≤ (minimum : ℝ) := Nat.le_ceil _
    have h3 : (minimum : ℝ) ≤ Nc pc := by exact_mod_cast h1.le
    exact (div_le_iff₀ hgap2).mp (h2.trans h3)
  /- The coefficient constants. -/
  have hD₀0 : 0 ≤ D₀ := zero_le_one.trans hD₀
  obtain ⟨K, hK0, hKbound⟩ := exists_coefficient_jet_bound H.domain_open H.analytic ball N r
    (n + k) (M := D₀) hD₀0
  have hKc := fun pc : ColorWord s K₀ => exists_coefficient_jet_bound H.domain_open
    (fun z hz => analyticCoordinateJet_on (List.ofFn pc.2) H.analytic z hz) ball N r (n + k)
    (M := D₀) hD₀0
  choose Kc hKc0 hKcbound using hKc
  obtain ⟨B₁, hB₁def⟩ : ∃ x : ℝ, x = 1 + Kρ := ⟨_, rfl⟩
  have hB₁1 : 1 ≤ B₁ := by rw [hB₁def]; exact le_add_of_nonneg_right hKρ
  have hB₁0 : 0 ≤ B₁ := zero_le_one.trans hB₁1
  obtain ⟨Ctail, hCtaildef⟩ : ∃ x : ℝ,
      x = ∑ pc : ColorWord s K₀, tailConstant s (N - pc.1.val) r (Kc pc) := ⟨_, rfl⟩
  obtain ⟨Csub, hCsubdef⟩ : ∃ x : ℝ,
      x = ∑ pc : ColorWord s K₀, substitutionJetConstant s (N - pc.1.val) r (Kc pc) B₁ :=
    ⟨_, rfl⟩
  obtain ⟨Cpoly, hCpolydef⟩ : ∃ x : ℝ,
      x = ∑ pc : ColorWord s K₀, polyConstant s (N - pc.1.val) r (Kc pc) B₁ := ⟨_, rfl⟩
  have hCtail : ∀ pc : ColorWord s K₀, tailConstant s (N - pc.1.val) r (Kc pc) ≤ Ctail := by
    intro pc
    rw [hCtaildef]
    exact Finset.single_le_sum
      (f := fun pc : ColorWord s K₀ => tailConstant s (N - pc.1.val) r (Kc pc))
      (fun pc _ => tailConstant_nonneg _ _ _ (hKc0 pc)) (Finset.mem_univ pc)
  have hCsub : ∀ pc : ColorWord s K₀,
      substitutionJetConstant s (N - pc.1.val) r (Kc pc) B₁ ≤ Csub := by
    intro pc
    rw [hCsubdef]
    exact Finset.single_le_sum
      (f := fun pc : ColorWord s K₀ => substitutionJetConstant s (N - pc.1.val) r (Kc pc) B₁)
      (fun pc _ => (substitutionJetConstant_positive (hKc0 pc) hB₁0).le) (Finset.mem_univ pc)
  have hCpoly : ∀ pc : ColorWord s K₀, polyConstant s (N - pc.1.val) r (Kc pc) B₁ ≤ Cpoly := by
    intro pc
    rw [hCpolydef]
    exact Finset.single_le_sum
      (f := fun pc : ColorWord s K₀ => polyConstant s (N - pc.1.val) r (Kc pc) B₁)
      (fun pc _ => polyConstant_nonneg _ _ _ (hKc0 pc) hB₁0) (Finset.mem_univ pc)
  have hCtail0 : 0 ≤ Ctail := by
    rw [hCtaildef]
    exact Finset.sum_nonneg fun pc _ => tailConstant_nonneg _ _ _ (hKc0 pc)
  have hCsub0 : 0 ≤ Csub := by
    rw [hCsubdef]
    exact Finset.sum_nonneg fun pc _ => (substitutionJetConstant_positive (hKc0 pc) hB₁0).le
  have hCpoly0 : 0 ≤ Cpoly := by
    rw [hCpolydef]
    exact Finset.sum_nonneg fun pc _ => polyConstant_nonneg _ _ _ (hKc0 pc) hB₁0
  obtain ⟨Cg, hCgdef⟩ : ∃ x : ℝ, x = 1 + Ctail + Csub * Kρ := ⟨_, rfl⟩
  have hCg0 : 0 ≤ Cg := by
    rw [hCgdef]
    exact add_nonneg (add_nonneg zero_le_one hCtail0) (mul_nonneg hCsub0 hKρ)
  /- The fraction of the exponents the next letters may lose. -/
  obtain ⟨η, hηdef⟩ : ∃ x : ℝ, x = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; positivity
  have hrate : nonowningLossRate H S sign j μ M γg r y₀ ρ gap = η := by
    rw [hηdef]
    exact nonowningLossRate_eq H S sign j μ M γg r ball hgap0
  intro Mc Hc hMc hHc hwb
  rw [hrate] at hwb
  have hη : 0 ≤ η := hη0.le
  have hNη : (N : ℝ) * η ≤ 1 := by
    rw [hηdef, mul_one_div, div_le_one (by positivity)]
    exact le_add_of_nonneg_right zero_le_one
  /- The retained exponents of the output. -/
  let St := sourcePrefixTruncation (core H rm).tree sign j μ M
  have hcut : St.cutoff = max 0 M + 1 := rfl
  have hSlt : ∀ a ∈ St.terms, a < max 0 M + 1 := fun a ha => by
    have := ((St.exact_terms a).mp ha).2
    rwa [hcut] at this
  /- The scale threshold. -/
  obtain ⟨T₀, hT₀def⟩ : ∃ x : ℝ, x = max (∑ pc : ColorWord s K₀, Tc pc)
      (max (Real.log D₀) (max (2 * Real.log (max 1 Cinc) / gap)
        (max (2 * (|Real.log (6 / ρ)| + 1) / gap) 0))) := ⟨_, rfl⟩
  obtain ⟨Hs, hHs, hscale⟩ := exists_scale_threshold fam T₀
  let Hout : RateThreshold m := ⟨Hth.comparisons ++ Hc.comparisons ++ Hs.comparisons⟩
  /- The constant. -/
  obtain ⟨ℓ, hℓdef⟩ : ∃ x : ℝ, x = ∑ i, ((parentLetters A sign j μ S i).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨ℓ', hℓ'def⟩ : ∃ x : ℝ,
      x = ∑ i, ((nextLetters A sign j μ S termsν terms0 i).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨hcard, hcarddef⟩ : ∃ x : ℝ, x = ((((letterSums (nextLetters A sign j μ S termsν terms0)
      N).filter (fun l => prefixProjection j.val l = exponentOfCoordinates j.val μ)).filter
        (fun l => lastExponent j.val l ∉ S)).card : ℝ) := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓdef]
    exact Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  obtain ⟨Kout, hKoutdef⟩ : ∃ x : ℝ, x = splitConstant s r K₀ ℓ (Mg + Kρ) * (Cg + Cpoly * Kρ) +
      hcard * highConstant s N r K ℓ' Mc := ⟨_, rfl⟩
  have hsub : ∀ q, (fam.test q).admittedRegion Hout sign j .fringe ⊆
      (fam.test q).admittedRegion Hth sign j .fringe := fun q z hz =>
    ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ (List.mem_append_left _ he))⟩
  have hfringe : ∀ q, (fam.test q).admittedRegion Hout sign j .fringe ⊆
      ((fam.test q).geometry.room sign j).fringe := fun q z hz => hz.1
  refine ⟨Hout, Kout, ?_, ⟨{
    truncation := St
    truncation_terms := hSlt
    evaluation := fun q => transitionFormulaEvaluationOn (Eout q) ⟨sign, j, μ, M⟩ St.terms
      (hfringe q) ((hsub q).trans (hzP q)) (fun a ha => (hsub q).trans (hzS q a ha))
    estimate := ?_ }, rfl⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hHth e he
      · exact hHc e he
    · exact hHs e he
  intro q word hw z hz
  have hzth := hsub q hz
  have hzroom : z ∈ ((fam.test q).geometry.room sign j).domain := (hfringe q hz).1
  have hcReady : Hc.Ready (fam.test q).path z.re := fun e he =>
    hz.2.2 e (List.mem_append_left _ (List.mem_append_right _ he))
  have hsReady : Hs.Ready (fam.test q).path z.re := fun e he =>
    hz.2.2 e (List.mem_append_right _ he)
  set Tsc := (((fam.test q).geometry.determination sign j).scale j z).re with hTsc
  have hT₀ : T₀ ≤ Tsc := hscale q sign j z hzroom hsReady
  rw [hT₀def] at hT₀
  have hTsum : ∑ pc : ColorWord s K₀, Tc pc ≤ Tsc := (le_max_left _ _).trans hT₀
  have hTlog : Real.log D₀ ≤ Tsc := (le_max_left _ _).trans ((le_max_right _ _).trans hT₀)
  have hTinc : 2 * Real.log (max 1 Cinc) / gap ≤ Tsc :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hT₀))
  have hTmar : 2 * (|Real.log (6 / ρ)| + 1) / gap ≤ Tsc :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hT₀)))
  have hT0 : 0 ≤ Tsc :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hT₀)))
  have hTc : ∀ pc : ColorWord s K₀, Tc pc ≤ Tsc := fun pc =>
    (Finset.single_le_sum (f := Tc) (fun pc _ => hTc0 pc) (Finset.mem_univ pc)).trans hTsum
  have hwlen : word.length ≤ r := hwr word hw
  /- Numerical consequences of the threshold. -/
  obtain ⟨hD₀exp, hincSmall, hmarSmall, hexpρ, hexpγ1⟩ :=
    scale_numerics hgap0 hρ0 hD₀ hTlog hTinc hTmar hT0
  have hMb0 : 0 ≤ Mb := hMrem0.trans hMremb
  have hexpMb1 : Real.exp (-Mb * Tsc) ≤ 1 := exp_neg_le_one hMb0 hT0
  have hexpMbrem : Real.exp (-Mb * Tsc) ≤ Real.exp (-Mrem * Tsc) := exp_neg_anti hMremb hT0
  have hε0 : 0 ≤ Kρ * Real.exp (-Mb * Tsc) := mul_nonneg hKρ (Real.exp_nonneg _)
  have hεle : Kρ * Real.exp (-Mb * Tsc) ≤ Kρ := mul_le_of_le_one_right hKρ hexpMb1
  /- The zero-prefix increment and the admission of both zero-prefix tuples. -/
  have hinc' : ∀ i, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
      ‖((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet w z -
        ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z‖ ≤
          Real.exp (-(gap / 2) * Tsc) :=
    fun i w hw => (hinc q i z hzth w hw).trans hincSmall
  have hincvec : ‖(fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z -
      ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet [] z)‖ ≤
        Real.exp (-(gap / 2) * Tsc) :=
    (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr fun i => hinc' i [] (Nat.zero_le _)
  have hincvec' : ‖(fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z) -
      (fun i => ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet [] z)‖ ≤
        Real.exp (-(gap / 2) * Tsc) := hincvec
  have hyball := hadmit q z hzth
  have hU1 : (fun i => ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet [] z) ∈ H.domain :=
    ball (closedBall_subset_closedBall (half_le_self hρ0.le) hyball)
  have hU0 : (fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈ H.domain := by
    apply ball
    rw [mem_closedBall]
    have hsplit : (fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z) =
        (fun i => ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet [] z) +
          (fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z -
            ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet [] z) := by
      funext i
      simp
    rw [hsplit]
    calc dist (_ + _) y₀ ≤
          dist (fun i => ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet [] z) y₀ +
          ‖(fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z -
            ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet [] z)‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
          exact norm_add_le _ _
      _ ≤ ρ / 2 + ρ / 2 := by
          exact add_le_add (mem_closedBall.mp hyball) (hincvec.trans hexpρ)
      _ = ρ := by ring
  /- The weighted next letters over the zero prefix and over the parent letters. -/
  have hfib0 : ∀ i (w : List (ComplexDerivativeSlot (n + k))),
      ∑ l ∈ (nextLetters A sign j μ S termsν terms0 i).filter
          (fun l => prefixProjection j.val l = 0), weightedJet (Emem i q) sign j l w z =
        (((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet w z -
          ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z) -
        transitionRemainderJet (Emem i q) ⟨sign, j, 0, Mb⟩
          (insert 0 (fiberTerms (nextLetters A sign j μ S termsν terms0 i) 0)) w z := by
    intro i w
    rw [transitionRemainderJet_zero_fiber (Emem i q) sign j _ (hpos' i) Mb w z]
    ring
  have hfib0b : ∀ i (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ r →
      ‖∑ l ∈ (nextLetters A sign j μ S termsν terms0 i).filter
          (fun l => prefixProjection j.val l = 0), weightedJet (Emem i q) sign j l w z‖ ≤ B₁ := by
    intro i w hw
    rw [hfib0 i w, hB₁def]
    exact (norm_sub_le _ _).trans
      (add_le_add ((hinc' i w hw).trans hexpγ1) ((hρz q i z hzth w hw).trans hεle))
  have hfibν : ∀ i, ∀ ν ∈ parentLetters A sign j μ S i,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
      ‖∑ l ∈ (nextLetters A sign j μ S termsν terms0 i).filter
          (fun l => prefixProjection j.val l = ν), weightedJet (Emem i q) sign j l w z‖ ≤
        Mg * Real.exp (γg * Tsc) + Kρ := by
    intro i ν hν w hw
    have h := transitionRemainderJet_fiber (Emem i q) sign j
      (nextLetters A sign j μ S termsν terms0 i) ν Mb w z
    have hsum : ∑ l ∈ (nextLetters A sign j μ S termsν terms0 i).filter
          (fun l => prefixProjection j.val l = ν), weightedJet (Emem i q) sign j l w z =
        ((Emem i q).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z -
          transitionRemainderJet (Emem i q) ⟨sign, j, exponentCoordinates j.val ν, Mb⟩
            (fiberTerms (nextLetters A sign j μ S termsν terms0 i) ν) w z := by
      rw [h]
      ring
    rw [hsum]
    exact (norm_sub_le _ _).trans (add_le_add (hgrow q i ν hν z hzth w hw)
      ((hρν q i ν hν z hzth w hw).trans hεle))
  /- The output's jet as its transition remainder, and the non-owning estimate. -/
  rw [transitionFormula_jet_eq_on ⟨sign, j, μ, M⟩ St.terms (hfringe q) _ word hz]
  have hE1 : 1 ≤ Real.exp (γg * Tsc) := Real.one_le_exp (mul_nonneg hγg hT0)
  obtain ⟨hM1, hM'le⟩ := growth_bounds hMg hKρ hE1
  have hmain := nonowning_transition_at H rm (Eout q) (fun i => Emem i q) sign j μ M S
    (parentLetters A sign j μ S) (nextLetters A sign j μ S termsν terms0) N K₀
    (fun i ν hν => parentLetters_spec hν) (fun p q' => mem_parentLetters_of_word p q')
    (fun p => length_le_maxWordLength p) hK₀N
    (fun i l hl => nextLetters_spec htermsν hterms0 hl)
    (fun c hc p q' => mem_nextLetters_of_child (mem_childLetters hc p q'))
    (fun c hc p => lt_of_le_of_lt ((length_le_maxWordLength p).trans
      (Finset.le_sup (f := fun c => maxWordLength A sign ⟨j.val + 1, by omega⟩ (Fin.snoc μ c))
        hc)) hLcN)
    (fun i l hl hne => nextLetters_prefix hl hne)
    (high_of_letterSums H rm M htermsν hterms0 N) hzroom
    (hLpar q) (hLchild q) (fun i u => hlog q i u z hzroom)
    (hzP q hzth) (fun c hc => hzS q c hc hzth) (fun i => hz0 q i hzth) (fun i => hz1 q i hzth)
    (fun i ν hν => hzb q i ν hν hzth) (fun i l hl => hza q i l hl hzth) hU0 hU1
    (r := r) (G := Cg * Real.exp (-Mrem * Tsc)) (Hb := Cpoly)
    (M := Mg * Real.exp (γg * Tsc) + Kρ) (ε := Kρ * Real.exp (-Mb * Tsc)) (K := K) (Mw := Mc)
    (η := η) (Tsc := Tsc)
    (mul_nonneg hCg0 (Real.exp_nonneg _)) hCpoly0 hM1 hε0 hK0 hMc hη hT0 hNη
    (fun yj y' δ V hV hxV hyj hy' hδ hyjU hy'U hjyj hjy' hjδ p hp c₁ w' hw' => by
      let pc : ColorWord s K₀ := ⟨⟨p, Nat.lt_succ_of_le hp⟩, c₁⟩
      have hy'x : y' ((fam.test q).input z) =
          fun i => ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet [] z :=
        funext fun i => hjy' i []
      have hyjx : yj ((fam.test q).input z) =
          fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z :=
        funext fun i => hjyj i []
      have hv : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => yj x i - y' x i) V := fun i =>
        (hyj i).sub (hy' i)
      have hroomArg : MapsTo (fun x => argument (y' x) (yj x - y' x)) V
          (ArgumentTaylor.room H.domain) := by
        intro x' hx'
        refine ⟨?_, ?_⟩
        · rw [base_argument]
          exact hy'U hx'
        · rw [base_argument, increment_argument, add_sub_cancel]
          exact hyjU hx'
      have hjv : ∀ i (w'' : List (ComplexDerivativeSlot (n + k))),
          complexIndependentJet w'' (fun x => yj x i - y' x i) ((fam.test q).input z) =
            ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet w'' z -
              ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w'' z := by
        intro i w''
        rw [independentJet_sub_smooth hV (hyj i) (hy' i) w'' hxV, hjyj i w'', hjy' i w'']
      have hy'ball : y' ((fam.test q).input z) ∈ closedBall y₀ ρ := by
        rw [hy'x]
        exact closedBall_subset_closedBall (half_le_self hρ0.le) hyball
      have hy'jets : ∀ i (w'' : List (ComplexDerivativeSlot (n + k))), 1 ≤ w''.length →
          w''.length ≤ r →
            ‖complexIndependentJet w'' (fun x => y' x i) ((fam.test q).input z)‖ ≤ D₀ := by
        intro i w'' _ hw''
        rw [hjy' i w'']
        exact hbase q i z hzth w'' hw''
      have hrem := hremc pc Tsc (hTc pc) (fun x => argument (y' x) (yj x - y' x)) V
        ((fam.test q).input z) hV hxV (argument_smooth hy' hv) hroomArg
        (fun j' w'' h1 h2 => by
          refine Fin.addCases (fun i => ?_) (fun i => ?_) j'
          · have h : (fun x => argument (y' x) (yj x - y' x) (Fin.castAdd s i)) =
                fun x => y' x i :=
              funext fun x' => Fin.append_left (y' x') (yj x' - y' x') i
            rw [h]
            exact (hy'jets i w'' h1 h2).trans hD₀exp
          · have h : (fun x => argument (y' x) (yj x - y' x) (Fin.natAdd s i)) =
                fun x => yj x i - y' x i :=
              funext fun x' => Fin.append_right (y' x') (yj x' - y' x') i
            rw [h, hjv i w'']
            exact ((hinc' i w'' h2).trans hexpγ1).trans (hD₀.trans hD₀exp))
        (by
          show ‖increment (argument (y' ((fam.test q).input z))
            (yj ((fam.test q).input z) - y' ((fam.test q).input z)))‖ ≤ _
          rw [increment_argument, hyjx, hy'x]
          exact hincvec')
        (by
          show dist (base (argument (y' ((fam.test q).input z))
              (yj ((fam.test q).input z) - y' ((fam.test q).input z)))) y₀ +
            3 * ‖increment (argument (y' ((fam.test q).input z))
              (yj ((fam.test q).input z) - y' ((fam.test q).input z)))‖ < ρ
          rw [base_argument, increment_argument, hyjx, hy'x]
          exact lt_of_le_of_lt (add_le_add (mem_closedBall.mp hyball)
            (mul_le_mul_of_nonneg_left hincvec' (by norm_num)))
            ((add_lt_add_right hmarSmall (ρ / 2)).trans_eq (add_halves ρ)))
        w' hw'
      have hrec := recentering_jet_le (g := analyticCoordinateJet (List.ofFn c₁) H.value)
        (U := H.domain) hV (fun z' hz' => analyticCoordinateJet_on (List.ofFn c₁) H.analytic z' hz')
        (hNcN pc) hyj hy' hy'U hδ hroomArg hxV (r := r) (K := Kc pc) (γ := gap / 2) (T := Tsc)
        (budget := Mrem) (B := B₁) (ε := Kρ * Real.exp (-Mb * Tsc))
        (hKc0 pc) hgap2.le hT0 hB₁1 hε0
        (fun p' hp' col w'' hw'' => hKcbound pc y' V ((fam.test q).input z) hV hxV hy' hy'U
          hy'ball hy'jets p' (by omega) col w'' hw'')
        (fun i w'' hw'' => by
          rw [hjv i w'']
          exact hinc' i w'' hw'')
        (fun i w'' hw'' => by
          rw [hjδ i w'']
          exact hfib0b i w'' hw'')
        (fun i w'' hw'' => by
          rw [independentJet_sub_smooth hV (hv i) (hδ i) w'' hxV, hjv i w'', hjδ i w'',
            hfib0 i w'', sub_sub_cancel]
          exact hρz q i z hzth w'' hw'')
        w' hw' hrem
      refine hrec.trans ?_
      have he1 : Real.exp (-((Nc pc : ℝ) * (gap / 2)) * Tsc) ≤ Real.exp (-Mrem * Tsc) :=
        exp_neg_anti (hNcγ pc) hT0
      have h1 : tailConstant s (N - pc.1.val) r (Kc pc) *
          Real.exp (-((Nc pc : ℝ) * (gap / 2)) * Tsc) ≤ Ctail * Real.exp (-Mrem * Tsc) :=
        mul_le_mul (hCtail pc) he1 (Real.exp_nonneg _) hCtail0
      have h2 : substitutionJetConstant s (N - pc.1.val) r (Kc pc) B₁ *
          (Kρ * Real.exp (-Mb * Tsc)) ≤ Csub * (Kρ * Real.exp (-Mrem * Tsc)) :=
        mul_le_mul (hCsub pc) (mul_le_mul_of_nonneg_left hexpMbrem hKρ) hε0 hCsub0
      calc _ ≤ Real.exp (-Mrem * Tsc) + Ctail * Real.exp (-Mrem * Tsc) +
            Csub * (Kρ * Real.exp (-Mrem * Tsc)) := add_le_add (add_le_add le_rfl h1) h2
        _ = Cg * Real.exp (-Mrem * Tsc) := by rw [hCgdef]; ring)
    (fun y' δ V hV hxV hy' hδ hy'U hjy' hjδ p hp c₁ w' hw' => by
      let pc : ColorWord s K₀ := ⟨⟨p, Nat.lt_succ_of_le hp⟩, c₁⟩
      have hy'x : y' ((fam.test q).input z) =
          fun i => ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet [] z :=
        funext fun i => hjy' i []
      have hy'ball : y' ((fam.test q).input z) ∈ closedBall y₀ ρ := by
        rw [hy'x]
        exact closedBall_subset_closedBall (half_le_self hρ0.le) hyball
      have hy'jets : ∀ i (w'' : List (ComplexDerivativeSlot (n + k))), 1 ≤ w''.length →
          w''.length ≤ r →
            ‖complexIndependentJet w'' (fun x => y' x i) ((fam.test q).input z)‖ ≤ D₀ := by
        intro i w'' _ hw''
        rw [hjy' i w'']
        exact hbase q i z hzth w'' hw''
      exact (polynomial_jet_le hV
        (fun z' hz' => analyticCoordinateJet_on (List.ofFn c₁) H.analytic z' hz') (N - p)
        hy' hy'U hδ hxV (hKc0 pc) hB₁1
        (fun p' hp' col w'' hw'' => hKcbound pc y' V ((fam.test q).input z) hV hxV hy' hy'U
          hy'ball hy'jets p' (by omega) col w'' hw'')
        (fun i w'' hw'' => by
          rw [hjδ i w'']
          exact hfib0b i w'' hw'') w' hw').trans (hCpoly pc))
    (fun y' V hV hxV hy' hy'U hjy' p hp col w' hw' => by
      have hy'x : y' ((fam.test q).input z) =
          fun i => ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet [] z :=
        funext fun i => hjy' i []
      exact hKbound y' V ((fam.test q).input z) hV hxV hy' hy'U
        (by
          rw [hy'x]
          exact closedBall_subset_closedBall (half_le_self hρ0.le) hyball)
        (fun i w'' _ hw'' => by
          rw [hjy' i w'']
          exact hbase q i z hzth w'' hw'') p hp col w' hw')
    (fun i ν hν w' hw' => (hgrow q i ν hν z hzth w' hw').trans (le_add_of_nonneg_right hKρ))
    (fun i ν hν w' hw' => hfibν i ν hν w' hw')
    (fun i ν hν w' hw' => by
      rw [transitionRemainderJet_budget (Emem i q) sign j _ M Mb]
      exact hρν q i ν hν z hzth w' hw')
    (fun i l hl w' hw' => hwb q i l hl z hzth hcReady w' hw')
    word hwlen
  rw [← hℓdef, ← hℓ'def, ← hcarddef] at hmain
  /- The growth of the parent letters is absorbed by the extra budget. -/
  have hM'0 : 0 ≤ Mg * Real.exp (γg * Tsc) + Kρ := zero_le_one.trans hM1
  have hMK0 : 0 ≤ Mg + Kρ := add_nonneg (zero_le_one.trans hMg) hKρ
  have hsplit := splitConstant_le_scale s r K₀ hℓ0 hM'0 hMK0 hE1 hM'le
  have hsplit0 : 0 ≤ splitConstant s r K₀ ℓ (Mg + Kρ) := splitConstant_nonneg s r K₀ hℓ0 hMK0
  have hCC0 : 0 ≤ Cg + Cpoly * Kρ := add_nonneg hCg0 (mul_nonneg hCpoly0 hKρ)
  have hsmall : Cg * Real.exp (-Mrem * Tsc) + Cpoly * (Kρ * Real.exp (-Mb * Tsc)) ≤
      (Cg + Cpoly * Kρ) * Real.exp (-Mrem * Tsc) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpMbrem hKρ) hCpoly0
    calc _ ≤ Cg * Real.exp (-Mrem * Tsc) + Cpoly * (Kρ * Real.exp (-Mrem * Tsc)) :=
          add_le_add le_rfl this
      _ = _ := by ring
  have hcomb : Real.exp (γg * Tsc) ^ K₀ * Real.exp (-Mrem * Tsc) ≤ Real.exp (-M * Tsc) := by
    rw [hMrem]
    exact growth_combine hT0
  have hfin : splitConstant s r K₀ ℓ (Mg + Kρ) * Real.exp (γg * Tsc) ^ K₀ *
      ((Cg + Cpoly * Kρ) * Real.exp (-Mrem * Tsc)) ≤
        splitConstant s r K₀ ℓ (Mg + Kρ) * (Cg + Cpoly * Kρ) * Real.exp (-M * Tsc) := by
    have h := mul_le_mul_of_nonneg_left hcomb (mul_nonneg hsplit0 hCC0)
    calc _ = splitConstant s r K₀ ℓ (Mg + Kρ) * (Cg + Cpoly * Kρ) *
          (Real.exp (γg * Tsc) ^ K₀ * Real.exp (-Mrem * Tsc)) := by ring
      _ ≤ _ := h
  have h0 : 0 ≤ Cg * Real.exp (-Mrem * Tsc) + Cpoly * (Kρ * Real.exp (-Mb * Tsc)) :=
    add_nonneg (mul_nonneg hCg0 (Real.exp_nonneg _)) (mul_nonneg hCpoly0 hε0)
  have h1 : 0 ≤ splitConstant s r K₀ ℓ (Mg + Kρ) * Real.exp (γg * Tsc) ^ K₀ :=
    mul_nonneg hsplit0 (pow_nonneg (Real.exp_nonneg _) _)
  calc _ ≤ _ := hmain
    _ ≤ splitConstant s r K₀ ℓ (Mg + Kρ) * Real.exp (γg * Tsc) ^ K₀ *
          ((Cg + Cpoly * Kρ) * Real.exp (-Mrem * Tsc)) +
        hcard * (highConstant s N r K ℓ' Mc * Real.exp (-M * Tsc)) :=
        add_le_add (mul_le_mul hsplit hsmall h0 h1) le_rfl
    _ ≤ splitConstant s r K₀ ℓ (Mg + Kρ) * (Cg + Cpoly * Kρ) * Real.exp (-M * Tsc) +
        hcard * (highConstant s N r K ℓ' Mc * Real.exp (-M * Tsc)) :=
        add_le_add hfin le_rfl
    _ = Kout * Real.exp (-M * Tsc) := by
        rw [hKoutdef]
        ring

#print axioms scale_numerics
#print axioms nonowningLossRate_eq
#print axioms nonowning_uniformTransition

end Hilbert16.CleanRoom.PositiveAnalytic
