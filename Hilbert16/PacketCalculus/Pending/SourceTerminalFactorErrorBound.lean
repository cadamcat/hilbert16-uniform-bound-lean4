import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.SourceFactorRemainderProducts
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceProductFiniteBounds
import Hilbert16.PacketCalculus.Pending.TerminalSourceExpansionGrowth
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductErrors
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Uniform terminal factor remainder estimates -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:46–49,280–309.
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
Source: 04-calculus.tex:46–49,280–309. -/
theorem polySourceTerminalFactorError_bound
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (f g : PacketPolynomial s)
    (Cf : PolySourceRemainderControl A p hsrc A_base E_base B_base f)
    (Cg : PolySourceRemainderControl A p hsrc A_base E_base B_base g) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m) (α : Space t.band.val) (M : ℝ)
        (hmul : (.mul f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        ‖polySourceTerminalFactorErrorJet A p hsrc (E_base i) t ht hlast f g α M hmul word z‖ ≤
          D * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  obtain ⟨Hexp, Dexp, hDexp, hexp, hexp_bound⟩ :=
    polyTerminalSourceExpansion_growth A p hsrc A_base E_base B_base
  obtain ⟨V, hV, hfinite⟩ :=
    polySourceProduct_finite_bounds A.toPacketTuple p R 0 0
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
  refine ⟨H, D, ?_, ?_, ?_⟩
  · dsimp [D]
    exact mul_nonneg (mul_nonneg hVnn hUnn) hCprod
  · intro e he
    simp only [H, List.mem_append] at he
    rcases he with he | he
    · exact Cf.exponents e he
    · rcases he with he | he
      · exact Cg.exponents e he
      · exact hexp e he
  · intro t ht hlast α M hmul i word hword z hz hBready hHready
    have hCfready : Cf.threshold.Ready (A_base.test i).path z.re := by
      intro e he
      exact hHready e (List.mem_append_left _ he)
    have hCgready : Cg.threshold.Ready (A_base.test i).path z.re := by
      intro e he
      exact hHready e (List.mem_append_right _ (List.mem_append_left _ he))
    have hExpReady : Hexp.Ready (A_base.test i).path z.re := by
      intro e he
      exact hHready e (List.mem_append_right _ (List.mem_append_right _ he))
    let S := (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re
    have hS : 0 ≤ S := by
      dsimp [S]
      exact ((A_base.test i).geometry.scale_re_positive le_rfl hz.1).le
    have hcount :
        (Fintype.card (RawProductIndex (polyRawFamily A.toPacketTuple f)
          (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α) : ℝ) ≤ V :=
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
    let term : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α →
        List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)) → ℂ :=
      fun u uv =>
        let hfac := polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
          t.prefixValues α t.budget M hmul u
        let Rf := polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast f u.val.1
          (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
            t.sign t.band u.val.2 M) hfac.1 uv.1 z
        let Rg := polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast g u.val.2
          (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
            t.sign t.band u.val.1 M) hfac.2 uv.2 z
        let Tf := polySourceTerminalExpansionJet A.toPacketTuple (E_base i) t.sign t.band
          hlast f u.val.1 (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
            t.sign t.band u.val.2 M) uv.1 z
        let Tg := polySourceTerminalExpansionJet A.toPacketTuple (E_base i) t.sign t.band
          hlast g u.val.2 (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
            t.sign t.band u.val.1 M) uv.2 z
        Rf * Tg + Tf * Rg + Rf * Rg
    have hterm : ∀ (u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α)
        (uv : List (ComplexDerivativeSlot (n + k)) ×
          List (ComplexDerivativeSlot (n + k))),
        uv ∈ wordSplits word → ‖term u uv‖ ≤
          Cprod * Real.exp (-M * S) := by
      intro u uv huv
      let Lf := childLowerBound (polyRawFamily A.toPacketTuple f).tree
        t.sign t.band u.val.1
      let Lg := childLowerBound (polyRawFamily A.toPacketTuple g).tree
        t.sign t.band u.val.2
      let Mf := sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
        t.sign t.band u.val.2 M
      let Mg := sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
        t.sign t.band u.val.1 M
      let hfac := polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
        t.prefixValues α t.budget M hmul u
      let Rf := polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast f u.val.1
        Mf hfac.1 uv.1 z
      let Rg := polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast g u.val.2
        Mg hfac.2 uv.2 z
      let Tf := polySourceTerminalExpansionJet A.toPacketTuple (E_base i) t.sign t.band
        hlast f u.val.1 Mf uv.1 z
      let Tg := polySourceTerminalExpansionJet A.toPacketTuple (E_base i) t.sign t.band
        hlast g u.val.2 Mg uv.2 z
      have hsub := wordSplits_sublist word uv huv
      have hwf : uv.1 ∈ R.derivatives := R.derivatives_sublist word hword uv.1 hsub.1
      have hwg : uv.2 ∈ R.derivatives := R.derivatives_sublist word hword uv.2 hsub.2
      have hRf0 := Cf.terminal t ht hlast u.val.1 Mf hfac.1 i uv.1 hwf z hz
        hBready hCfready
      have hRg0 := Cg.terminal t ht hlast u.val.2 Mg hfac.2 i uv.2 hwg z hz
        hBready hCgready
      have hTf0 := hexp_bound t ht hlast f u.val.1 Mf hfac.1 i uv.1 hwf z hz
        hBready.1.2 hExpReady
      have hTg0 := hexp_bound t ht hlast g u.val.2 Mg hfac.2 i uv.2 hwg z hz
        hBready.1.2 hExpReady
      have hRf : ‖Rf‖ ≤ Cf.constant *
          Real.exp (-(max 0 M - min 0 Lg + 1) * S) := by
        simpa [Rf, Mf, Lg, sourceFactorBudget] using hRf0
      have hRg : ‖Rg‖ ≤ Cg.constant *
          Real.exp (-(max 0 M - min 0 Lf + 1) * S) := by
        simpa [Rg, Mg, Lf, sourceFactorBudget] using hRg0
      have hTf : ‖Tf‖ ≤ Dexp * Real.exp ((1 - min 0 Lf) * S) := by
        let Sf := (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree
          t.sign t.band u.val.1 Mf).terms
        let Gf : ℝ → ℂ := fun a =>
          ((wordSplits uv.1).map fun qp =>
            transitionWeightJet (E_base i) t.sign t.band a qp.1 z *
              complexIndependentJet qp.2
                (fun y => (polyTerminalCoefficient A.toPacketTuple f t.sign
                  (castLeaf (PacketLabel.child t.band u.val.1 a) hlast)).value
                    (ordinaryProjection y)) ((A_base.test i).input z)).sum
        have hTf1 : ‖polySourceTerminalExpansionJet A.toPacketTuple (E_base i)
            t.sign t.band hlast f u.val.1 Mf uv.1 z‖ ≤
            Dexp * Real.exp ((1 - min 0 Lf) * S) := by
          have hEq : polySourceTerminalExpansionJet A.toPacketTuple (E_base i)
              t.sign t.band hlast f u.val.1 Mf uv.1 z = ∑ a ∈ Sf, Gf a := by
            change (∑ a ∈ Sf.attach, Gf a) = ∑ a ∈ Sf, Gf a
            exact Finset.sum_attach Sf Gf
          rw [hEq]
          simpa [Sf, Gf, Mf, Lf, S, sourceFactorBudget, PacketLabel.child] using hTf0
        simpa [Tf] using hTf1
      have hTg : ‖Tg‖ ≤ Dexp * Real.exp ((1 - min 0 Lg) * S) := by
        let Sg := (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree
          t.sign t.band u.val.2 Mg).terms
        let Gg : ℝ → ℂ := fun a =>
          ((wordSplits uv.2).map fun qp =>
            transitionWeightJet (E_base i) t.sign t.band a qp.1 z *
              complexIndependentJet qp.2
                (fun y => (polyTerminalCoefficient A.toPacketTuple g t.sign
                  (castLeaf (PacketLabel.child t.band u.val.2 a) hlast)).value
                    (ordinaryProjection y)) ((A_base.test i).input z)).sum
        have hTg1 : ‖polySourceTerminalExpansionJet A.toPacketTuple (E_base i)
            t.sign t.band hlast g u.val.2 Mg uv.2 z‖ ≤
            Dexp * Real.exp ((1 - min 0 Lg) * S) := by
          have hEq : polySourceTerminalExpansionJet A.toPacketTuple (E_base i)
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
    have hinner (u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α) :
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
    have hsum : ‖∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α,
          ((wordSplits word).map (term u)).sum‖ ≤ D * Real.exp (-M * S) := by
      have hExpnn : 0 ≤ Real.exp (-M * S) := Real.exp_nonneg _
      calc
        _ ≤ ∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
            (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α,
              ‖((wordSplits word).map (term u)).sum‖ := norm_sum_le _ _
        _ ≤ ∑ _u : RawProductIndex (polyRawFamily A.toPacketTuple f)
            (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α,
              ((wordSplits word).length : ℝ) * (Cprod * Real.exp (-M * S)) :=
            Finset.sum_le_sum fun u _ => hinner u
        _ = (Fintype.card (RawProductIndex (polyRawFamily A.toPacketTuple f)
              (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α) : ℝ) *
              (((wordSplits word).length : ℝ) * (Cprod * Real.exp (-M * S))) := by
            simp
        _ ≤ D * Real.exp (-M * S) := by
            calc
              _ ≤ (Fintype.card (RawProductIndex (polyRawFamily A.toPacketTuple f)
                    (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α) : ℝ) *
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
    change ‖∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
      (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α,
        ((wordSplits word).map (term u)).sum‖ ≤ D * Real.exp (-M * S)
    exact hsum

end Hilbert16.PacketCalculus.SourceAlgebra
