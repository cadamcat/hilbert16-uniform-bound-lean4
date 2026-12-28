import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FactorErrors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderControl
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalExpansionGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalThreshold
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.SourceFactorRemainderProducts
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceProductFiniteBounds
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Actual terminal factor-remainder estimates

Source: 04-calculus.tex:46–49,280–309.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.CleanRoom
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
theorem frameSourceTerminalFactorError_bound
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (f g : PacketPolynomial s)
    (Cf : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Bctx.threshold f)
    (Cg : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Bctx.threshold g) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      (∀ base : RateThreshold m,
        PaidByNumericalTail T base Cf.threshold → PaidByNumericalTail T base Cg.threshold →
        (∀ i u, base.Ready (T.test i).path u → Bctx.threshold.Ready (T.test i).path u) →
        PaidByNumericalTail T base H) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m) (α : Space t.band.val) (M : ℝ)
        (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawBandDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        ‖frameSourceTerminalFactorErrorJet A p R X O hsrc hXO T context source bands i t ht hlast f g α M hmul word z‖ ≤
          D * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  obtain ⟨Hexp, Dexp, hDexp, hexp, expNumerical, hexp_bound⟩ :=
    frameTerminalSourceExpansion_growth A p R X O hsrc hXO T context Bctx
  obtain ⟨V, hV, hfinite⟩ :=
    polySourceProduct_finite_bounds A p R 0 0
  let N : ℕ := ∑ w ∈ R.derivatives, w.length
  let U : ℝ := (2 : ℝ) ^ N
  let Cprod : ℝ :=
    Cf.constant * Dexp + Dexp * Cg.constant + Cf.constant * Cg.constant
  let H : RateThreshold m := ⟨Cf.threshold.comparisons ++
    (Cg.threshold.comparisons ++ Hexp.comparisons)⟩
  let D : ℝ := V * U * Cprod
  have hVnn : 0 ≤ V := by linarith
  have hUnn : 0 ≤ U := by
    dsimp [U]
    positivity
  have hCprod : 0 ≤ Cprod := by
    dsimp [Cprod]
    exact add_nonneg
      (add_nonneg (mul_nonneg Cf.constant_nonnegative hDexp)
        (mul_nonneg hDexp Cg.constant_nonnegative))
      (mul_nonneg Cf.constant_nonnegative Cg.constant_nonnegative)
  refine ⟨H, D, ?_, ?_, ?_, ?_⟩
  · dsimp [D]
    exact mul_nonneg (mul_nonneg hVnn hUnn) hCprod
  · intro e he
    simp only [H, List.mem_append] at he
    rcases he with he | he
    · exact Cf.expressions e he
    · rcases he with he | he
      · exact Cg.expressions e he
      · exact hexp e he
  · intro base payF payG baseline
    exact payF.append (payG.append (expNumerical.of_stronger_base baseline))
  · intro t ht hlast α M hmul i word hword z hz parentD hBready hHready
    have hCfready : Cf.threshold.Ready (T.test i).path z.re := by
      intro e he
      exact hHready e (List.mem_append_left _ he)
    have hCgready : Cg.threshold.Ready (T.test i).path z.re := by
      intro e he
      exact hHready e (List.mem_append_right _ (List.mem_append_left _ he))
    have hExpReady : Hexp.Ready (T.test i).path z.re := by
      intro e he
      exact hHready e (List.mem_append_right _ (List.mem_append_right _ he))
    let S := (((T.test i).geometry.determination t.sign t.band).scale t.band z).re
    have hS : 0 ≤ S := by
      dsimp [S]
      exact ((T.test i).geometry.scale_re_positive le_rfl hz.1).le
    have hcount :
        (Fintype.card (RawProductIndex (polyRawFamily A f)
          (polyRawFamily A g) t.sign t.band.castSucc α) : ℝ) ≤ V :=
      (hfinite t ht f g α M hmul).1
    have hN : word.length ≤ N := by
      dsimp [N]
      exact Finset.single_le_sum (fun w hw => Nat.zero_le _) hword
    have hpow : 2 ^ word.length ≤ 2 ^ N :=
      Nat.pow_le_pow_right (by decide : (2 : ℕ) > 0) hN
    have hsplit : ((wordSplits word).length : ℝ) ≤ U := by
      rw [wordSplits_card]
      dsimp [U]
      exact_mod_cast hpow
    let term : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α →
        List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)) → ℂ :=
      fun u uv =>
        let hfac := polySourceProductFactors_mem A t.sign t.band p f g
          t.prefixValues α t.budget M hmul u
        let Rf := frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast f u.val.1
          (sourceFactorBudget (polyRawFamily A g).tree
            t.sign t.band u.val.2 M) hfac.1 uv.1 z
        let Rg := frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast g u.val.2
          (sourceFactorBudget (polyRawFamily A f).tree
            t.sign t.band u.val.1 M) hfac.2 uv.2 z
        let Tf := polySourceTerminalExpansionJet A (context i) t.sign t.band
          hlast f u.val.1 (sourceFactorBudget (polyRawFamily A g).tree
            t.sign t.band u.val.2 M) uv.1 z
        let Tg := polySourceTerminalExpansionJet A (context i) t.sign t.band
          hlast g u.val.2 (sourceFactorBudget (polyRawFamily A f).tree
            t.sign t.band u.val.1 M) uv.2 z
        Rf * Tg + Tf * Rg + Rf * Rg
    have hterm : ∀ (u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α)
        (uv : List (ComplexDerivativeSlot (n + k)) ×
          List (ComplexDerivativeSlot (n + k))),
        uv ∈ wordSplits word → ‖term u uv‖ ≤
          Cprod * Real.exp (-M * S) := by
      intro u uv huv
      let Lf := childLowerBound (polyRawFamily A f).tree
        t.sign t.band u.val.1
      let Lg := childLowerBound (polyRawFamily A g).tree
        t.sign t.band u.val.2
      let Mf := sourceFactorBudget (polyRawFamily A g).tree
        t.sign t.band u.val.2 M
      let Mg := sourceFactorBudget (polyRawFamily A f).tree
        t.sign t.band u.val.1 M
      let hfac := polySourceProductFactors_mem A t.sign t.band p f g
        t.prefixValues α t.budget M hmul u
      let Rf := frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast f u.val.1
        Mf hfac.1 uv.1 z
      let Rg := frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast g u.val.2
        Mg hfac.2 uv.2 z
      let Tf := polySourceTerminalExpansionJet A (context i) t.sign t.band
        hlast f u.val.1 Mf uv.1 z
      let Tg := polySourceTerminalExpansionJet A (context i) t.sign t.band
        hlast g u.val.2 Mg uv.2 z
      have hsub := wordSplits_sublist word uv huv
      have hwf : uv.1 ∈ R.derivatives := R.derivatives_sublist word hword uv.1 hsub.1
      have hwg : uv.2 ∈ R.derivatives := R.derivatives_sublist word hword uv.2 hsub.2
      have hRf0 := Cf.terminal t ht hlast u.val.1 Mf hfac.1 i uv.1 hwf z hz
        parentD hBready hCfready
      have hRg0 := Cg.terminal t ht hlast u.val.2 Mg hfac.2 i uv.2 hwg z hz
        parentD hBready hCgready
      have hTf0 := hexp_bound t ht hlast f u.val.1 Mf hfac.1 i uv.1 hwf z hz
        hBready.2 hExpReady
      have hTg0 := hexp_bound t ht hlast g u.val.2 Mg hfac.2 i uv.2 hwg z hz
        hBready.2 hExpReady
      have hRf : ‖Rf‖ ≤ Cf.constant *
          Real.exp (-(max 0 M - min 0 Lg + 1) * S) := by
        simpa [Rf, Mf, Lg, sourceFactorBudget] using hRf0
      have hRg : ‖Rg‖ ≤ Cg.constant *
          Real.exp (-(max 0 M - min 0 Lf + 1) * S) := by
        simpa [Rg, Mg, Lf, sourceFactorBudget] using hRg0
      have hTf : ‖Tf‖ ≤ Dexp * Real.exp ((1 - min 0 Lf) * S) := by
        let Sf := (sourcePrefixTruncation (polyRawFamily A f).tree
          t.sign t.band u.val.1 Mf).terms
        let Gf : ℝ → ℂ := fun a =>
          ((wordSplits uv.1).map fun qp =>
            transitionWeightJet (context i) t.sign t.band a qp.1 z *
              complexIndependentJet qp.2
                (fun y => (polyTerminalCoefficient A f t.sign
                  (castLeaf (PacketLabel.child t.band u.val.1 a) hlast)).value
                    (ordinaryProjection y)) ((T.test i).input z)).sum
        have hTf1 : ‖polySourceTerminalExpansionJet A (context i)
            t.sign t.band hlast f u.val.1 Mf uv.1 z‖ ≤
            Dexp * Real.exp ((1 - min 0 Lf) * S) := by
          have hEq : polySourceTerminalExpansionJet A (context i)
              t.sign t.band hlast f u.val.1 Mf uv.1 z = ∑ a ∈ Sf, Gf a := by
            change (∑ a ∈ Sf.attach, Gf a) = ∑ a ∈ Sf, Gf a
            exact Finset.sum_attach Sf Gf
          rw [hEq]
          simpa [Sf, Gf, Mf, Lf, S, sourceFactorBudget, PacketLabel.child] using hTf0
        simpa [Tf] using hTf1
      have hTg : ‖Tg‖ ≤ Dexp * Real.exp ((1 - min 0 Lg) * S) := by
        let Sg := (sourcePrefixTruncation (polyRawFamily A g).tree
          t.sign t.band u.val.2 Mg).terms
        let Gg : ℝ → ℂ := fun a =>
          ((wordSplits uv.2).map fun qp =>
            transitionWeightJet (context i) t.sign t.band a qp.1 z *
              complexIndependentJet qp.2
                (fun y => (polyTerminalCoefficient A g t.sign
                  (castLeaf (PacketLabel.child t.band u.val.2 a) hlast)).value
                    (ordinaryProjection y)) ((T.test i).input z)).sum
        have hTg1 : ‖polySourceTerminalExpansionJet A (context i)
            t.sign t.band hlast g u.val.2 Mg uv.2 z‖ ≤
            Dexp * Real.exp ((1 - min 0 Lg) * S) := by
          have hEq : polySourceTerminalExpansionJet A (context i)
              t.sign t.band hlast g u.val.2 Mg uv.2 z = ∑ a ∈ Sg, Gg a := by
            change (∑ a ∈ Sg.attach, Gg a) = ∑ a ∈ Sg, Gg a
            exact Finset.sum_attach Sg Gg
          rw [hEq]
          simpa [Sg, Gg, Mg, Lg, S, sourceFactorBudget, PacketLabel.child] using hTg0
        simpa [Tg] using hTg1
      have hscalar := sourceFactorRemainderProducts_bound M Lf Lg S
        Cf.constant Cg.constant Dexp Dexp hS Cf.constant_nonnegative
        Cg.constant_nonnegative hDexp hDexp Rf Rg Tf Tg hRf hRg hTf hTg
      simpa [term, hfac, Rf, Rg, Tf, Tg, Mf, Mg, sourceFactorBudget, Cprod] using hscalar
    have hinner (u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α) :
        ‖((wordSplits word).map (term u)).sum‖ ≤
          ((wordSplits word).length : ℝ) * (Cprod * Real.exp (-M * S)) := by
      calc
        _ ≤ ((wordSplits word).map fun uv => ‖term u uv‖).sum :=
          norm_list_sum_le_map _ _
        _ ≤ _ := by
          have hlist := list_sum_le_length_mul
            ((wordSplits word).map fun uv => ‖term u uv‖)
            (Cprod * Real.exp (-M * S)) (by
              intro x hx
              obtain ⟨uv, huv, rfl⟩ := List.mem_map.mp hx
              exact hterm u uv huv)
          simpa only [List.length_map] using hlist
    have hsum : ‖∑ u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α,
          ((wordSplits word).map (term u)).sum‖ ≤ D * Real.exp (-M * S) := by
      have hExpnn : 0 ≤ Real.exp (-M * S) := Real.exp_nonneg _
      calc
        _ ≤ ∑ u : RawProductIndex (polyRawFamily A f)
            (polyRawFamily A g) t.sign t.band.castSucc α,
              ‖((wordSplits word).map (term u)).sum‖ := norm_sum_le _ _
        _ ≤ ∑ _u : RawProductIndex (polyRawFamily A f)
            (polyRawFamily A g) t.sign t.band.castSucc α,
              ((wordSplits word).length : ℝ) * (Cprod * Real.exp (-M * S)) :=
            Finset.sum_le_sum fun u _ => hinner u
        _ = (Fintype.card (RawProductIndex (polyRawFamily A f)
              (polyRawFamily A g) t.sign t.band.castSucc α) : ℝ) *
              (((wordSplits word).length : ℝ) * (Cprod * Real.exp (-M * S))) := by
            simp
        _ ≤ D * Real.exp (-M * S) := by
            calc
              _ ≤ (Fintype.card (RawProductIndex (polyRawFamily A f)
                    (polyRawFamily A g) t.sign t.band.castSucc α) : ℝ) *
                    (U * (Cprod * Real.exp (-M * S))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hsplit
                      (mul_nonneg hCprod hExpnn)) (by positivity)
              _ ≤ (V * U * Cprod) * Real.exp (-M * S) := by
                  calc
                    _ ≤ V * (U * (Cprod * Real.exp (-M * S))) :=
                      mul_le_mul_of_nonneg_right hcount
                        (mul_nonneg hUnn (mul_nonneg hCprod hExpnn))
                    _ = (V * U * Cprod) * Real.exp (-M * S) := by ring
              _ = D * Real.exp (-M * S) := by rfl
    change ‖∑ u : RawProductIndex (polyRawFamily A f)
      (polyRawFamily A g) t.sign t.band.castSucc α,
        ((wordSplits word).map (term u)).sum‖ ≤ D * Real.exp (-M * S)
    exact hsum

end Hilbert16.FramePolynomial
