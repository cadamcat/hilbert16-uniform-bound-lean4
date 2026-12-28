import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # Finite derivative envelopes of fast recipe monomials -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

private theorem mixedMonomial_ext_manual (x y : MixedMonomial)
    (hr : x.rate = y.rate) (hc : x.clockPower = y.clockPower)
    (hi : x.inversePower = y.inversePower) (hs : x.slope = y.slope)
    (hd : x.detuningPower = y.detuningPower) (hdi : x.inverseDetuningPower = y.inverseDetuningPower) :
    x = y := by
  cases x
  cases y
  simp_all

private theorem fastShiftedRecipeMonomial_clockStep (t : MixedFastRecipeIndex)
    (lcut wcut : ℕ) (_hl : lcut < t.2.2.1 + t.2.2.2) :
    mixedMonomialShift (fastShiftedRecipeMonomial t lcut wcut) 2 = fastShiftedRecipeMonomial t (lcut + 1) wcut := by
  apply mixedMonomial_ext_manual
  · rfl
  · funext i
    fin_cases i <;>
      simp [fastShiftedRecipeMonomial, mixedMonomialShift, Function.update] <;> omega
  · rfl
  · rfl
  · rfl
  · rfl

private theorem fastShiftedRecipeMonomial_inverseStep (t : MixedFastRecipeIndex)
    (lcut wcut : ℕ) :
    mixedMonomialShift (fastShiftedRecipeMonomial t lcut wcut) 8 =
      fastShiftedRecipeMonomial t lcut (wcut + 1) := by
  apply mixedMonomial_ext_manual
  · rfl
  · rfl
  · funext i
    fin_cases i <;>
      simp [fastShiftedRecipeMonomial, mixedMonomialShift, Function.update] <;> omega
  · rfl
  · rfl
  · rfl

private theorem mixedFastRecipeNumbering_injective : Function.Injective mixedFastRecipeNumbering := by
  unfold mixedFastRecipeNumbering
  exact (Countable.exists_injective_nat MixedFastRecipeIndex).choose_spec

private theorem mixedFastRecipe_monomial_eq (t : MixedFastRecipeIndex) (p : ℕ)
    (hp : mixedFastRecipeNumbering t = p) (sign : Bool) :
    (mixedFastRecipe C).monomial sign p = mixedFastRecipeMonomial t := by
  classical
  change (if ht : ∃ t', mixedFastRecipeNumbering t' = p then
      mixedFastRecipeMonomial ht.choose
    else mixedFastRecipeMonomial (0, 0, 0, 0)) = _
  rw [dif_pos ⟨t, hp⟩]
  congr 1
  apply mixedFastRecipeNumbering_injective
  exact (Classical.choose_spec (show ∃ t', mixedFastRecipeNumbering t' = p from ⟨t, hp⟩)).trans hp.symm

private theorem mixedFastRecipe_base_support (delta : ℝ)
    (hs : ∀ sign p, (¬ ∃ t, mixedFastRecipeNumbering t = p ∧ fastRecipeIndexAllowed S delta t) →
      (mixedFastRecipe C).coefficient sign p = fun _ _ _ => 0) :
    ∀ sign p, (mixedFastRecipe C).coefficient sign p ≠ (fun _ _ _ => 0) →
      ∃ t, mixedFastRecipeNumbering t = p ∧ fastRecipeIndexAllowed S delta t ∧ (mixedFastRecipe C).monomial sign p = mixedFastRecipeMonomial t := by
  intro sign p hn
  have hgood : ∃ t, mixedFastRecipeNumbering t = p ∧ fastRecipeIndexAllowed S delta t := by
    by_contra hbad
    exact hn (hs sign p hbad)
  rcases hgood with ⟨t, hp, ha⟩
  exact ⟨t, hp, ha, mixedFastRecipe_monomial_eq (C := C) t p hp sign⟩

private theorem mixedRecipeDerivative_parent_nonzero
    (vb : Space a) (vL vW : ℝ) (R : MixedTerminalRecipe a) (sign : Bool) (p : ℕ)
    (hn : (mixedRecipeDerivative vb vL vW R).coefficient sign p ≠ (fun _ _ _ => 0)) :
    R.coefficient sign (p / 11) ≠ (fun _ _ _ => 0) := by
  intro hz
  apply hn
  funext xb oL oW
  simp [mixedRecipeDerivative, hz]

private theorem mixedRecipeDerivative_zero_of_factor_zero
    (vb : Space a) (vL vW : ℝ) (R : MixedTerminalRecipe a) (sign : Bool) (p : ℕ)
    (hmod : p % 11 ≠ 0)
    (hfactor : mixedMonomialFactor (R.monomial sign (p / 11)) vL vW (p % 11) = 0) :
    (mixedRecipeDerivative vb vL vW R).coefficient sign p = (fun _ _ _ => 0) := by
  funext xb oL oW
  simp [mixedRecipeDerivative, hmod, hfactor]

private theorem mixedRecipeJet_fast_support {e h q : ℕ}
    (delta : ℝ) (layout : Space a ≃L[ℝ] MixedArguments e h q) (word : List (Fin a))
    (R : MixedTerminalRecipe a)
    (hbase : ∀ sign p, R.coefficient sign p ≠ (fun _ _ _ => 0) →
      ∃ t, mixedFastRecipeNumbering t = p ∧ fastRecipeIndexAllowed S delta t ∧ R.monomial sign p = mixedFastRecipeMonomial t) :
    ∀ sign p, (mixedRecipeJet layout word R).coefficient sign p ≠ (fun _ _ _ => 0) →
      ∃ t lcut wcut, mixedFastRecipeNumbering t = p / 11 ^ word.length ∧ fastRecipeIndexAllowed S delta t ∧
        (mixedRecipeJet layout word R).monomial sign p = fastShiftedRecipeMonomial t lcut wcut ∧
        lcut ≤ word.length ∧ wcut ≤ word.length := by
  induction word with
  | nil =>
      intro sign p hn
      obtain ⟨t, hp, ha, hm⟩ := hbase sign p hn
      have hmono : (mixedRecipeJet layout [] R).monomial sign p =
          fastShiftedRecipeMonomial t 0 0 := by
        change R.monomial sign p = _
        simpa [fastShiftedRecipeMonomial, mixedFastRecipeMonomial] using hm
      exact ⟨t, 0, 0, by simpa using hp, ha, hmono, Nat.zero_le _, Nat.zero_le _⟩
  | cons j rest ih =>
      intro sign p hn
      let v := layout (Pi.single j 1)
      let R' := mixedRecipeJet layout rest R
      change (mixedRecipeDerivative (layout.symm (0, 0, v.2.2)) v.1 v.2.1 R').coefficient
        sign p ≠ (fun _ _ _ => 0) at hn
      have hp' : R'.coefficient sign (p / 11) ≠ (fun _ _ _ => 0) := by
        exact mixedRecipeDerivative_parent_nonzero
          (layout.symm (0, 0, v.2.2)) v.1 v.2.1 R' sign p hn
      obtain ⟨t, lcut, wcut, ht, ha, hm, hl, hw⟩ := ih sign (p / 11) hp'
      have hdiv : (p / 11) / 11 ^ rest.length = p / 11 ^ (rest.length + 1) := by
        rw [Nat.div_div_eq_div_mul]; simp [pow_succ, Nat.mul_comm]
      have hnum : mixedFastRecipeNumbering t = p / 11 ^ (j :: rest).length := by
        calc
          mixedFastRecipeNumbering t = (p / 11) / 11 ^ rest.length := ht
          _ = p / 11 ^ (rest.length + 1) := hdiv
          _ = p / 11 ^ (j :: rest).length := by simp
      have hlen : rest.length ≤ (j :: rest).length := by simp
      have hrange : p % 11 < 11 := Nat.mod_lt _ (by decide)
      interval_cases hr : p % 11
      · have hmono : (mixedRecipeJet layout (j :: rest) R).monomial sign p =
            fastShiftedRecipeMonomial t lcut wcut := by
          change mixedMonomialShift (R'.monomial sign (p / 11)) (p % 11) = _
          rw [hm, hr]
          rfl
        exact ⟨t, lcut, wcut, hnum, ha, hmono, hl.trans hlen, hw.trans hlen⟩
      · have hmono : (mixedRecipeJet layout (j :: rest) R).monomial sign p =
            fastShiftedRecipeMonomial t lcut wcut := by
          change mixedMonomialShift (R'.monomial sign (p / 11)) (p % 11) = _
          rw [hm, hr]
          rfl
        exact ⟨t, lcut, wcut, hnum, ha, hmono, hl.trans hlen, hw.trans hlen⟩
      · have hcut : lcut < t.2.2.1 + t.2.2.2 := by
          by_contra hlt
          have hfac : mixedMonomialFactor (R'.monomial sign (p / 11)) v.1 v.2.1 (p % 11) = 0 := by
            rw [hm, hr]
            simp [mixedMonomialFactor, fastShiftedRecipeMonomial,
              Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hlt)]
          have hz := mixedRecipeDerivative_zero_of_factor_zero
            (layout.symm (0, 0, v.2.2)) v.1 v.2.1 R' sign p (by omega) hfac
          exact hn hz
        have hmono : (mixedRecipeJet layout (j :: rest) R).monomial sign p =
            fastShiftedRecipeMonomial t (lcut + 1) wcut := by
          change mixedMonomialShift (R'.monomial sign (p / 11)) (p % 11) = _
          rw [hm, hr]
          exact fastShiftedRecipeMonomial_clockStep t lcut wcut hcut
        exact ⟨t, lcut + 1, wcut, hnum, ha, hmono, by simpa using Nat.succ_le_succ hl,
          hw.trans hlen⟩
      · have hfac : mixedMonomialFactor (R'.monomial sign (p / 11)) v.1 v.2.1 (p % 11) = 0 := by
          rw [hm, hr]
          simp [mixedMonomialFactor, fastShiftedRecipeMonomial]
        exact False.elim (hn (mixedRecipeDerivative_zero_of_factor_zero
          (layout.symm (0, 0, v.2.2)) v.1 v.2.1 R' sign p (by omega) hfac))
      · have hfac : mixedMonomialFactor (R'.monomial sign (p / 11)) v.1 v.2.1 (p % 11) = 0 := by
          rw [hm, hr]
          simp [mixedMonomialFactor, fastShiftedRecipeMonomial]
        exact False.elim (hn (mixedRecipeDerivative_zero_of_factor_zero
          (layout.symm (0, 0, v.2.2)) v.1 v.2.1 R' sign p (by omega) hfac))
      · have hfac : mixedMonomialFactor (R'.monomial sign (p / 11)) v.1 v.2.1 (p % 11) = 0 := by
          rw [hm, hr]
          simp [mixedMonomialFactor, fastShiftedRecipeMonomial]
        exact False.elim (hn (mixedRecipeDerivative_zero_of_factor_zero
          (layout.symm (0, 0, v.2.2)) v.1 v.2.1 R' sign p (by omega) hfac))
      · have hmono : (mixedRecipeJet layout (j :: rest) R).monomial sign p =
            fastShiftedRecipeMonomial t lcut wcut := by
          change mixedMonomialShift (R'.monomial sign (p / 11)) (p % 11) = _
          rw [hm, hr]
          rfl
        exact ⟨t, lcut, wcut, hnum, ha, hmono, hl.trans hlen, hw.trans hlen⟩
      · have hfac : mixedMonomialFactor (R'.monomial sign (p / 11)) v.1 v.2.1 (p % 11) = 0 := by
          rw [hm, hr]
          simp [mixedMonomialFactor, fastShiftedRecipeMonomial]
        exact False.elim (hn (mixedRecipeDerivative_zero_of_factor_zero
          (layout.symm (0, 0, v.2.2)) v.1 v.2.1 R' sign p (by omega) hfac))
      · have hmono : (mixedRecipeJet layout (j :: rest) R).monomial sign p =
            fastShiftedRecipeMonomial t lcut (wcut + 1) := by
          change mixedMonomialShift (R'.monomial sign (p / 11)) (p % 11) = _
          rw [hm, hr]
          exact fastShiftedRecipeMonomial_inverseStep t lcut wcut
        exact ⟨t, lcut, wcut + 1, hnum, ha, hmono, hl.trans hlen,
          by simpa using Nat.succ_le_succ hw⟩
      · have hfac : mixedMonomialFactor (R'.monomial sign (p / 11)) v.1 v.2.1 (p % 11) = 0 := by
          rw [hm, hr]
          simp [mixedMonomialFactor, fastShiftedRecipeMonomial]
        exact False.elim (hn (mixedRecipeDerivative_zero_of_factor_zero
          (layout.symm (0, 0, v.2.2)) v.1 v.2.1 R' sign p (by omega) hfac))
      · have hfac : mixedMonomialFactor (R'.monomial sign (p / 11)) v.1 v.2.1 (p % 11) = 0 := by
          rw [hm, hr]
          simp [mixedMonomialFactor, fastShiftedRecipeMonomial]
        exact False.elim (hn (mixedRecipeDerivative_zero_of_factor_zero
          (layout.symm (0, 0, v.2.2)) v.1 v.2.1 R' sign p (by omega) hfac))

private theorem ordinaryGermAt_zero_local :
    ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  rw [ordinaryGermAt, dif_pos analyticAt_const]
  have hz : (ComplexOrdinaryGerm.ofFun (fun _ : Space n => (0 : ℂ))
      (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (0 : ℂ)) b) :
      ComplexOrdinaryGerm b) = (0 : ComplexOrdinaryGerm b) := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl)
  exact hz

private theorem flagConstant_zero_local :
    flagConstant m (b := b) (fun _ => (0 : ℂ)) = 0 := by
  rw [flagConstant, ordinaryGermAt_zero_local, map_zero]

private theorem coeff_constantHom_mul_local (r : ComplexOrdinaryGerm b)
    (x : FlagArray m n b) (nu : Hilbert16.Retest.FlagExponent m) :
    (Hilbert16.Retest.CoefficientArray.constantHom m _ r * x).coeff nu = r * x.coeff nu := by
  rw [← Hilbert16.Retest.CoefficientArray.single_zero_exponent,
    Hilbert16.Retest.CoefficientArray.coeff_single_mul, sub_zero]

private theorem mixedTerm_coeff_nonzero_coeffFunction
    (R : MixedTerminalRecipe a) (A : PrimitiveFlagMap (.mixed S C) D) (sign : Bool)
    (p : ℕ) (nu : Hilbert16.Retest.FlagExponent m) (hn : (mixedTerm R A sign p).coeff nu ≠ 0) :
    R.coefficient sign p ≠ (fun _ _ _ => 0) := by
  intro hz
  have hfun : mixedTermFunction R A sign p = fun _ => 0 := by
    funext t
    simp [mixedTermFunction, hz]
  apply hn
  rw [mixedTerm, hfun, flagConstant_zero_local]
  simp

/-- A fixed ambient jet lies in finitely many shifted original monomial envelopes.
Source: `08-mixed.tex:1145–1152,1368–1379`. -/
theorem fastRecipeJet_envelope (C : MixedCertificate K S) (delta : ℝ)
    (hs : ∀ sign p, (¬ ∃ t, mixedFastRecipeNumbering t = p ∧ fastRecipeIndexAllowed S delta t) →
      (mixedFastRecipe C).coefficient sign p = fun _ _ _ => 0)
    (A : PrimitiveFlagMap (.mixed S C) D) (word : List (Fin a)) :
    ∀ sign p nu, (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign p).coeff nu ≠ 0 →
      ∃ lcut ≤ word.length, ∃ wcut ≤ word.length,
        (fastFormalFamily delta A lcut wcut (p / 11 ^ word.length)).coeff nu ≠ 0 := by
  intro sign p nu hn
  let R := mixedRecipeJet C.layout word (mixedFastRecipe C)
  have hcoeff : R.coefficient sign p ≠ (fun _ _ _ => 0) :=
    mixedTerm_coeff_nonzero_coeffFunction R A sign p nu hn
  have hbase := mixedFastRecipe_base_support (C := C) delta hs
  obtain ⟨t, lcut, wcut, ht, ha, hm, hl, hw⟩ :=
    mixedRecipeJet_fast_support delta C.layout word (mixedFastRecipe C) hbase sign p hcoeff
  have hfamily : fastFormalFamily delta A lcut wcut (p / 11 ^ word.length) =
      mixedMonomialArray A (fastShiftedRecipeMonomial t lcut wcut) := by
    classical
    unfold fastFormalFamily
    rw [dif_pos ⟨t, ht, ha⟩]
    congr 1
    congr 1
    apply mixedFastRecipeNumbering_injective
    exact (Classical.choose_spec
      (show ∃ t', mixedFastRecipeNumbering t' = p / 11 ^ word.length ∧
        fastRecipeIndexAllowed S delta t' from ⟨t, ht, ha⟩)).1.trans ht.symm
  have harray : (mixedMonomialArray A (fastShiftedRecipeMonomial t lcut wcut)).coeff nu ≠ 0 := by
    intro hzero
    apply hn
    change (flagConstant m (mixedTermFunction R A sign p) *
      mixedMonomialArray A (R.monomial sign p)).coeff nu = 0
    rw [flagConstant, coeff_constantHom_mul_local, hm, hzero]; simp
  exact ⟨lcut, hl, wcut, hw, by rw [hfamily]; exact harray⟩

end Hilbert16.MixedLayers
