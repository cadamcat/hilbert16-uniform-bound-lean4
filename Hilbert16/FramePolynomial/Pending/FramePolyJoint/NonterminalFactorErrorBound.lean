import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FactorErrors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceExpansionGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceExpansions
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderControl
import Hilbert16.PacketCalculus.AmbientJetBounds
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.SourceFactorRemainderProducts
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceProductFiniteBounds
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Actual nonterminal factor-remainder estimates

Source: 04-calculus.tex:46–49,280–309.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

/-- The actual factor-remainder error sum decays at its original product budget. -/
theorem frameSourceNonterminalFactorError_bound
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (Cinput : Fin s → ℝ)
    (hG : ∀ e, PacketLabelGrowth
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e)
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) (Cinput e))
    (hside : 4 * (frameSourceChildGrowth A p R (∑ e : Fin s, |Cinput e|) + 1) /
      polySourceMargin A p R ≤ (X.frameOverlay O).minimumSideWeight)
    (f g : PacketPolynomial s)
    (Cf : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Bctx.threshold f)
    (Cg : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Bctx.threshold g) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (α : Space t.band.val) (M : ℝ)
        (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawBandDomain A X O hXO T source i t.sign t.band →
        z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        ‖frameSourceNonterminalFactorErrorJet A p R X O hsrc hXO T context source bands i t ht hj f g α M hmul word z‖ ≤
          D * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  obtain ⟨Hexp, Dexp, hDexp, hexpProv, hexp⟩ :=
    frameSourceExpansion_growth A p R X O hsrc hXO T context source bands Cinput hG Bctx hside
  obtain ⟨V, hV, hVbounds⟩ :=
    polySourceProduct_finite_bounds A p R 0 0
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
      ∃ u ∈ T.threshold.comparisons, e.1 = u.1 := by
    intro e he
    change e ∈ Cf.threshold.comparisons ++ Cg.threshold.comparisons ++
      Hexp.comparisons at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact Cf.expressions e he
      · exact Cg.expressions e he
    · exact hexpProv e he
  have hReadyCf {i : ι} {x : ℝ}
      (hr : H.Ready (T.test i).path x) :
      Cf.threshold.Ready (T.test i).path x := by
    intro e he
    exact hr e (by
      change e ∈ Cf.threshold.comparisons ++ Cg.threshold.comparisons ++
        Hexp.comparisons
      simp [he])
  have hReadyCg {i : ι} {x : ℝ}
      (hr : H.Ready (T.test i).path x) :
      Cg.threshold.Ready (T.test i).path x := by
    intro e he
    exact hr e (by
      change e ∈ Cf.threshold.comparisons ++ Cg.threshold.comparisons ++
        Hexp.comparisons
      simp [he])
  have hReadyExp {i : ι} {x : ℝ}
      (hr : H.Ready (T.test i).path x) :
      Hexp.Ready (T.test i).path x := by
    intro e he
    exact hr e (by
      change e ∈ Cf.threshold.comparisons ++ Cg.threshold.comparisons ++
        Hexp.comparisons
      simp [he])
  refine ⟨H, Dout, hDout, hprov, ?_⟩
  intro t ht hj α M hmul i word hword z hz parentD nextD hbaseReady hReady
  let S : ℝ :=
    (((T.test i).geometry.determination t.sign t.band).scale t.band z).re
  have hS : 0 ≤ S := by
    dsimp [S]
    exact ((T.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hlen : ((wordSplits word).length : ℝ) ≤ U := by
    have hwFin : word ∈ R.derivatives := hword
    have hsingle : ((wordSplits word).length : ℝ) + 1 ≤ U := by
      dsimp [U]
      exact Finset.single_le_sum
        (f := fun q => ((wordSplits q).length : ℝ) + 1)
        (fun q hq => by positivity) hwFin
    linarith
  have hcount : (Fintype.card
      (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α) : ℝ) ≤ V :=
    (hVbounds t ht f g α M hmul).1
  let splitSum := fun
      (u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α) =>
    ((wordSplits word).map fun uv =>
      let hfac := polySourceProductFactors_mem A t.sign t.band p f g
        t.prefixValues α t.budget M hmul u
      let Lf := childLowerBound (polyRawFamily A f).tree t.sign t.band u.val.1
      let Lg := childLowerBound (polyRawFamily A g).tree t.sign t.band u.val.2
      let Mf := sourceFactorBudget (polyRawFamily A g).tree
        t.sign t.band u.val.2 M
      let Mg := sourceFactorBudget (polyRawFamily A f).tree
        t.sign t.band u.val.1 M
      let Rf := frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj f u.val.1 Mf
        hfac.1 uv.1 z
      let Rg := frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj g u.val.2 Mg
        hfac.2 uv.2 z
      let Tf := frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i t ht hj f u.val.1 Mf
        hfac.1 uv.1 z
      let Tg := frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i t ht hj g u.val.2 Mg
        hfac.2 uv.2 z
      Rf * Tg + Tf * Rg + Rf * Rg).sum
  have hterm : ∀ (u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α)
      (uv : List (ComplexDerivativeSlot (n + k)) ×
        List (ComplexDerivativeSlot (n + k))),
      uv ∈ wordSplits word →
      ‖let hfac := polySourceProductFactors_mem A t.sign t.band p f g
          t.prefixValues α t.budget M hmul u
        let Lf := childLowerBound (polyRawFamily A f).tree
          t.sign t.band u.val.1
        let Lg := childLowerBound (polyRawFamily A g).tree
          t.sign t.band u.val.2
        let Mf := sourceFactorBudget (polyRawFamily A g).tree
          t.sign t.band u.val.2 M
        let Mg := sourceFactorBudget (polyRawFamily A f).tree
          t.sign t.band u.val.1 M
        let Rf := frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj f
          u.val.1 Mf hfac.1 uv.1 z
        let Rg := frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj g
          u.val.2 Mg hfac.2 uv.2 z
        let Tf := frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i t ht hj f
          u.val.1 Mf hfac.1 uv.1 z
        let Tg := frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i t ht hj g
          u.val.2 Mg hfac.2 uv.2 z
        Rf * Tg + Tf * Rg + Rf * Rg‖ ≤ Cprod * Real.exp (-M * S) := by
    intro u uv huv
    have hsub := wordSplits_sublist word uv huv
    have hwf : uv.1 ∈ R.derivatives := R.derivatives_sublist word hword uv.1 hsub.1
    have hwg : uv.2 ∈ R.derivatives := R.derivatives_sublist word hword uv.2 hsub.2
    let hfac := polySourceProductFactors_mem A t.sign t.band p f g
      t.prefixValues α t.budget M hmul u
    let Lf := childLowerBound (polyRawFamily A f).tree t.sign t.band u.val.1
    let Lg := childLowerBound (polyRawFamily A g).tree t.sign t.band u.val.2
    let Mf := sourceFactorBudget (polyRawFamily A g).tree
      t.sign t.band u.val.2 M
    let Mg := sourceFactorBudget (polyRawFamily A f).tree
      t.sign t.band u.val.1 M
    let Rf := frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj f u.val.1 Mf
      hfac.1 uv.1 z
    let Rg := frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj g u.val.2 Mg
      hfac.2 uv.2 z
    let Tf := frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i t ht hj f u.val.1 Mf
      hfac.1 uv.1 z
    let Tg := frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i t ht hj g u.val.2 Mg
      hfac.2 uv.2 z
    have hRf : ‖Rf‖ ≤ Cf.constant * Real.exp (-(max 0 M - min 0 Lg + 1) * S) := by
      have h := Cf.nonterminal t ht hj u.val.1 Mf hfac.1 i uv.1 hwf z hz parentD nextD hbaseReady
        (hReadyCf hReady)
      simpa [Rf, Mf, Lg, sourceFactorBudget, S] using h
    have hRg : ‖Rg‖ ≤ Cg.constant * Real.exp (-(max 0 M - min 0 Lf + 1) * S) := by
      have h := Cg.nonterminal t ht hj u.val.2 Mg hfac.2 i uv.2 hwg z hz parentD nextD hbaseReady
        (hReadyCg hReady)
      simpa [Rg, Mg, Lf, sourceFactorBudget, S] using h
    have hTf : ‖Tf‖ ≤ Dexp * Real.exp ((1 - min 0 Lf) * S) := by
      have h := hexp t ht hj f u.val.1 Mf hfac.1 i uv.1 hwf z hz nextD hbaseReady
        (hReadyExp hReady)
      simpa [Tf, Mf, Lf, sourceFactorBudget, frameSourceNonterminalExpansionJet, S] using h
    have hTg : ‖Tg‖ ≤ Dexp * Real.exp ((1 - min 0 Lg) * S) := by
      have h := hexp t ht hj g u.val.2 Mg hfac.2 i uv.2 hwg z hz nextD hbaseReady
        (hReadyExp hReady)
      simpa [Tg, Mg, Lg, sourceFactorBudget, frameSourceNonterminalExpansionJet, S] using h
    have hproducts := sourceFactorRemainderProducts_bound M Lf Lg S
      Cf.constant Cg.constant Dexp Dexp hS Cf.constant_nonnegative Cg.constant_nonnegative
      hDexp hDexp Rf Rg Tf Tg hRf hRg hTf hTg
    simpa [Rf, Rg, Tf, Tg, Cprod, S] using hproducts
  have hsplit (u : RawProductIndex (polyRawFamily A f)
      (polyRawFamily A g) t.sign t.band.castSucc α) :
      ‖splitSum u‖ ≤ U * Cprod * Real.exp (-M * S) := by
    dsimp [splitSum]
    calc
      _ ≤ ((wordSplits word).length : ℝ) *
          (Cprod * Real.exp (-M * S)) :=
        Hilbert16.PacketCalculus.norm_listSum_le (wordSplits word)
          (fun uv =>
            let hfac := polySourceProductFactors_mem A t.sign t.band p f g
              t.prefixValues α t.budget M hmul u
            let Lf := childLowerBound (polyRawFamily A f).tree
              t.sign t.band u.val.1
            let Lg := childLowerBound (polyRawFamily A g).tree
              t.sign t.band u.val.2
            let Mf := sourceFactorBudget (polyRawFamily A g).tree
              t.sign t.band u.val.2 M
            let Mg := sourceFactorBudget (polyRawFamily A f).tree
              t.sign t.band u.val.1 M
            let Rf := frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj f
              u.val.1 Mf hfac.1 uv.1 z
            let Rg := frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj g
              u.val.2 Mg hfac.2 uv.2 z
            let Tf := frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i t ht hj f
              u.val.1 Mf hfac.1 uv.1 z
            let Tg := frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i t ht hj g
              u.val.2 Mg hfac.2 uv.2 z
            Rf * Tg + Tf * Rg + Rf * Rg)
          (Cprod * Real.exp (-M * S)) (fun uv huv => hterm u uv huv)
      _ ≤ U * (Cprod * Real.exp (-M * S)) :=
        mul_le_mul_of_nonneg_right hlen
          (mul_nonneg hCprod (Real.exp_nonneg _))
      _ = U * Cprod * Real.exp (-M * S) := by ring
  change ‖∑ u : RawProductIndex (polyRawFamily A f)
      (polyRawFamily A g) t.sign t.band.castSucc α, splitSum u‖ ≤
    Dout * Real.exp (-M * S)
  calc
    _ ≤ ∑ u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α, ‖splitSum u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α,
          U * Cprod * Real.exp (-M * S) := by
      apply Finset.sum_le_sum
      intro u hu
      exact hsplit u
    _ = (Fintype.card (RawProductIndex (polyRawFamily A f)
          (polyRawFamily A g) t.sign t.band.castSucc α) : ℝ) *
        (U * Cprod * Real.exp (-M * S)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ V * (U * Cprod * Real.exp (-M * S)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = Dout * Real.exp (-M * S) := by
      dsimp [Dout]
      ring

end Hilbert16.FramePolynomial
