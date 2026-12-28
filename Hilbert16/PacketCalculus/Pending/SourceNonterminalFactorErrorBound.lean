import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.AmbientJetBounds
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceChildrenFringeGrowth
import Hilbert16.PacketCalculus.Pending.PolySourceExpansionGrowth
import Hilbert16.PacketCalculus.Pending.SourceFactorRemainderProducts
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceProductFiniteBounds
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceProductErrors
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Uniform nonterminal factor remainder estimates -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:280–309.
Join Cf/Cg's thresholds and the band's finite-expansion growth threshold.
For every actual fiber use polySourceProductFactors_mem, then Cf/Cg at the
literal deeper budgets and the expansion bound with exponents1-min0Lf/Lg.
Requested subwords follow wordSplits_sublist and R.derivatives_sublist.
Apply sourceFactorRemainderProducts_bound at the nonnegative owning phase.
The finite product envelope at B=D=0 supplies parent counts; bound all split
counts by one fixed finite sum over R.derivatives, plus1. Sum the resulting
norm bounds. A common constant is V*U*(Cf.constant*D+D*Cg.constant+
Cf.constant*Cg.constant), where D is the common expansion bound and U the
split-count envelope. All constants and thresholds precede test selection.
-/
/-- The sum of all three actual factor-remainder products has uniform product-budget decay.
Source: 04-calculus.tex:280–309. -/
theorem polySourceNonterminalFactorError_bound
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) (f g : PacketPolynomial s)
    (Cf : PolySourceRemainderControl A p hsrc A_base E_base B_base f)
    (Cg : PolySourceRemainderControl A p hsrc A_base E_base B_base g) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (α : Space t.band.val) (M : ℝ)
        (hmul : (.mul f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        ‖polySourceNonterminalFactorErrorJet A p hsrc (E_base i) t ht hj f g α M hmul word z‖ ≤
          D * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  obtain ⟨Hexp, Dexp, hDexp, hexpProv, hexp⟩ :=
    polySourceExpansion_growth A p hsrc A_base E_base B_base K hG hside
  obtain ⟨V, hV, hVbounds⟩ :=
    polySourceProduct_finite_bounds A.toPacketTuple p R 0 0
  let H : RateThreshold m :=
    ⟨Cf.threshold.comparisons ++ Cg.threshold.comparisons ++ Hexp.comparisons⟩
  let U : ℝ := R.derivatives.sum fun q => ((wordSplits q).length : ℝ) + 1
  let Cprod : ℝ := Cf.constant * Dexp + Dexp * Cg.constant +
    Cf.constant * Cg.constant
  let Dout : ℝ := V * U * Cprod
  have hU : 0 ≤ U := by
    dsimp [U]
    exact Finset.sum_nonneg fun q hq => by positivity
  have hCprod : 0 ≤ Cprod := by
    dsimp [Cprod]
    exact add_nonneg
      (add_nonneg (mul_nonneg Cf.constant_nonnegative hDexp)
        (mul_nonneg hDexp Cg.constant_nonnegative))
      (mul_nonneg Cf.constant_nonnegative Cg.constant_nonnegative)
  have hDout : 0 ≤ Dout := by
    dsimp [Dout]
    exact mul_nonneg (mul_nonneg (le_trans zero_le_one hV) hU) hCprod
  have hprov : ∀ e ∈ H.comparisons,
      ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1 := by
    intro e he
    change e ∈ Cf.threshold.comparisons ++ Cg.threshold.comparisons ++
      Hexp.comparisons at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact Cf.exponents e he
      · exact Cg.exponents e he
    · exact hexpProv e he
  have hReadyCf {i : ι} {x : ℝ}
      (hr : H.Ready (A_base.test i).path x) :
      Cf.threshold.Ready (A_base.test i).path x := by
    intro e he
    exact hr e (by
      change e ∈ Cf.threshold.comparisons ++ Cg.threshold.comparisons ++
        Hexp.comparisons
      simp [he])
  have hReadyCg {i : ι} {x : ℝ}
      (hr : H.Ready (A_base.test i).path x) :
      Cg.threshold.Ready (A_base.test i).path x := by
    intro e he
    exact hr e (by
      change e ∈ Cf.threshold.comparisons ++ Cg.threshold.comparisons ++
        Hexp.comparisons
      simp [he])
  have hReadyExp {i : ι} {x : ℝ}
      (hr : H.Ready (A_base.test i).path x) :
      Hexp.Ready (A_base.test i).path x := by
    intro e he
    exact hr e (by
      change e ∈ Cf.threshold.comparisons ++ Cg.threshold.comparisons ++
        Hexp.comparisons
      simp [he])
  refine ⟨H, Dout, hDout, hprov, ?_⟩
  intro t ht hj α M hmul i word hword z hz hbaseReady hReady
  let S : ℝ :=
    (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re
  have hS : 0 ≤ S := by
    dsimp [S]
    exact ((A_base.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hlen : ((wordSplits word).length : ℝ) ≤ U := by
    have hwFin : word ∈ R.derivatives := hword
    have hsingle : ((wordSplits word).length : ℝ) + 1 ≤ U := by
      dsimp [U]
      exact Finset.single_le_sum
        (f := fun q => ((wordSplits q).length : ℝ) + 1)
        (fun q hq => by positivity) hwFin
    linarith
  have hcount : (Fintype.card
      (RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α) : ℝ) ≤ V :=
    (hVbounds t ht f g α M hmul).1
  let splitSum := fun
      (u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α) =>
    ((wordSplits word).map fun uv =>
      let hfac := polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
        t.prefixValues α t.budget M hmul u
      let Lf := childLowerBound (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1
      let Lg := childLowerBound (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2
      let Mf := sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
        t.sign t.band u.val.2 M
      let Mg := sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
        t.sign t.band u.val.1 M
      let Rf := polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj f u.val.1 Mf
        hfac.1 uv.1 z
      let Rg := polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj g u.val.2 Mg
        hfac.2 uv.2 z
      let Tf := polySourceNonterminalExpansionJet A p hsrc (E_base i) t ht hj f u.val.1 Mf
        hfac.1 uv.1 z
      let Tg := polySourceNonterminalExpansionJet A p hsrc (E_base i) t ht hj g u.val.2 Mg
        hfac.2 uv.2 z
      Rf * Tg + Tf * Rg + Rf * Rg).sum
  have hterm : ∀ (u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α)
      (uv : List (ComplexDerivativeSlot (n + k)) ×
        List (ComplexDerivativeSlot (n + k))),
      uv ∈ wordSplits word →
      ‖let hfac := polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
          t.prefixValues α t.budget M hmul u
        let Lf := childLowerBound (polyRawFamily A.toPacketTuple f).tree
          t.sign t.band u.val.1
        let Lg := childLowerBound (polyRawFamily A.toPacketTuple g).tree
          t.sign t.band u.val.2
        let Mf := sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
          t.sign t.band u.val.2 M
        let Mg := sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
          t.sign t.band u.val.1 M
        let Rf := polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj f
          u.val.1 Mf hfac.1 uv.1 z
        let Rg := polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj g
          u.val.2 Mg hfac.2 uv.2 z
        let Tf := polySourceNonterminalExpansionJet A p hsrc (E_base i) t ht hj f
          u.val.1 Mf hfac.1 uv.1 z
        let Tg := polySourceNonterminalExpansionJet A p hsrc (E_base i) t ht hj g
          u.val.2 Mg hfac.2 uv.2 z
        Rf * Tg + Tf * Rg + Rf * Rg‖ ≤ Cprod * Real.exp (-M * S) := by
    intro u uv huv
    have hsub := wordSplits_sublist word uv huv
    have hwf : uv.1 ∈ R.derivatives := R.derivatives_sublist word hword uv.1 hsub.1
    have hwg : uv.2 ∈ R.derivatives := R.derivatives_sublist word hword uv.2 hsub.2
    let hfac := polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
      t.prefixValues α t.budget M hmul u
    let Lf := childLowerBound (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1
    let Lg := childLowerBound (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2
    let Mf := sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
      t.sign t.band u.val.2 M
    let Mg := sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
      t.sign t.band u.val.1 M
    let Rf := polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj f u.val.1 Mf
      hfac.1 uv.1 z
    let Rg := polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj g u.val.2 Mg
      hfac.2 uv.2 z
    let Tf := polySourceNonterminalExpansionJet A p hsrc (E_base i) t ht hj f u.val.1 Mf
      hfac.1 uv.1 z
    let Tg := polySourceNonterminalExpansionJet A p hsrc (E_base i) t ht hj g u.val.2 Mg
      hfac.2 uv.2 z
    have hRf : ‖Rf‖ ≤ Cf.constant * Real.exp (-(max 0 M - min 0 Lg + 1) * S) := by
      have h := Cf.nonterminal t ht hj u.val.1 Mf hfac.1 i uv.1 hwf z hz hbaseReady
        (hReadyCf hReady)
      simpa [Rf, Mf, Lg, sourceFactorBudget, S] using h
    have hRg : ‖Rg‖ ≤ Cg.constant * Real.exp (-(max 0 M - min 0 Lf + 1) * S) := by
      have h := Cg.nonterminal t ht hj u.val.2 Mg hfac.2 i uv.2 hwg z hz hbaseReady
        (hReadyCg hReady)
      simpa [Rg, Mg, Lf, sourceFactorBudget, S] using h
    have hTf : ‖Tf‖ ≤ Dexp * Real.exp ((1 - min 0 Lf) * S) := by
      have h := hexp t ht hj f u.val.1 Mf hfac.1 i uv.1 hwf z hz hbaseReady
        (hReadyExp hReady)
      simpa [Tf, Mf, Lf, sourceFactorBudget, polySourceNonterminalExpansionJet, S] using h
    have hTg : ‖Tg‖ ≤ Dexp * Real.exp ((1 - min 0 Lg) * S) := by
      have h := hexp t ht hj g u.val.2 Mg hfac.2 i uv.2 hwg z hz hbaseReady
        (hReadyExp hReady)
      simpa [Tg, Mg, Lg, sourceFactorBudget, polySourceNonterminalExpansionJet, S] using h
    have hproducts := sourceFactorRemainderProducts_bound M Lf Lg S
      Cf.constant Cg.constant Dexp Dexp hS Cf.constant_nonnegative Cg.constant_nonnegative
      hDexp hDexp Rf Rg Tf Tg hRf hRg hTf hTg
    simpa [Rf, Rg, Tf, Tg, Cprod, S] using hproducts
  have hsplit (u : RawProductIndex (polyRawFamily A.toPacketTuple f)
      (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α) :
      ‖splitSum u‖ ≤ U * Cprod * Real.exp (-M * S) := by
    dsimp [splitSum]
    calc
      _ ≤ ((wordSplits word).length : ℝ) *
          (Cprod * Real.exp (-M * S)) :=
        Hilbert16.PacketCalculus.norm_listSum_le (wordSplits word)
          (fun uv =>
            let hfac := polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
              t.prefixValues α t.budget M hmul u
            let Lf := childLowerBound (polyRawFamily A.toPacketTuple f).tree
              t.sign t.band u.val.1
            let Lg := childLowerBound (polyRawFamily A.toPacketTuple g).tree
              t.sign t.band u.val.2
            let Mf := sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
              t.sign t.band u.val.2 M
            let Mg := sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
              t.sign t.band u.val.1 M
            let Rf := polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj f
              u.val.1 Mf hfac.1 uv.1 z
            let Rg := polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj g
              u.val.2 Mg hfac.2 uv.2 z
            let Tf := polySourceNonterminalExpansionJet A p hsrc (E_base i) t ht hj f
              u.val.1 Mf hfac.1 uv.1 z
            let Tg := polySourceNonterminalExpansionJet A p hsrc (E_base i) t ht hj g
              u.val.2 Mg hfac.2 uv.2 z
            Rf * Tg + Tf * Rg + Rf * Rg)
          (Cprod * Real.exp (-M * S)) (fun uv huv => hterm u uv huv)
      _ ≤ U * (Cprod * Real.exp (-M * S)) :=
        mul_le_mul_of_nonneg_right hlen
          (mul_nonneg hCprod (Real.exp_nonneg _))
      _ = U * Cprod * Real.exp (-M * S) := by ring
  change ‖∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
      (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α, splitSum u‖ ≤
    Dout * Real.exp (-M * S)
  calc
    _ ≤ ∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α, ‖splitSum u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α,
          U * Cprod * Real.exp (-M * S) := by
      apply Finset.sum_le_sum
      intro u hu
      exact hsplit u
    _ = (Fintype.card (RawProductIndex (polyRawFamily A.toPacketTuple f)
          (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α) : ℝ) *
        (U * Cprod * Real.exp (-M * S)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ V * (U * Cprod * Real.exp (-M * S)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = Dout * Real.exp (-M * S) := by
      dsimp [Dout]
      ring

end Hilbert16.PacketCalculus.SourceAlgebra
