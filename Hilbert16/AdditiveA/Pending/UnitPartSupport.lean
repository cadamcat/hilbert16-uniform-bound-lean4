import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# The support of the unit part of a primary clock
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem exponentOfCoordinates_add : ∀ (m : ℕ) (α β : Space m),
    exponentOfCoordinates m (α + β) = exponentOfCoordinates m α + exponentOfCoordinates m β
  | 0, _, _ => Subsingleton.elim (α := PUnit) _ _
  | m + 1, α, β => by
    change toLex ((α + β) 0, exponentOfCoordinates m (Fin.tail (α + β))) =
      toLex (α 0, exponentOfCoordinates m (Fin.tail α)) + toLex (β 0, exponentOfCoordinates m (Fin.tail β))
    have h : exponentOfCoordinates m (Fin.tail (α + β)) =
      exponentOfCoordinates m (Fin.tail α) + exponentOfCoordinates m (Fin.tail β) :=
      exponentOfCoordinates_add m (Fin.tail α) (Fin.tail β)
    rw [h]
    rfl

private theorem exponentOfCoordinates_neg : ∀ (m : ℕ) (α : Space m),
    exponentOfCoordinates m (-α) = -exponentOfCoordinates m α
  | 0, _ => Subsingleton.elim (α := PUnit) _ _
  | m + 1, α => by
    change toLex ((-α) 0, exponentOfCoordinates m (Fin.tail (-α))) =
      -toLex (α 0, exponentOfCoordinates m (Fin.tail α))
    have h : exponentOfCoordinates m (Fin.tail (-α)) = -exponentOfCoordinates m (Fin.tail α) :=
      exponentOfCoordinates_neg m (Fin.tail α)
    rw [h]
    rfl

private theorem exponentOfCoordinates_sub (m : ℕ) (α β : Space m) :
    exponentOfCoordinates m (α - β) = exponentOfCoordinates m α - exponentOfCoordinates m β := by
  rw [sub_eq_add_neg, exponentOfCoordinates_add, exponentOfCoordinates_neg, sub_eq_add_neg]

private theorem flagMonomial_mul (α β : Space m) :
    (flagMonomial m (b := b) α) * flagMonomial m β = flagMonomial m (α + β) := by
  dsimp [flagMonomial]
  rw [CoefficientArray.monomial_mul, ← exponentOfCoordinates_add]

private theorem flagMonomial_zero :
    (flagMonomial m (b := b) 0) = 1 := by
  dsimp [flagMonomial]
  rw [exponentOfCoordinates_zero, CoefficientArray.monomial_zero]

private theorem coeff_constantHom_mul (r : ComplexOrdinaryGerm b) (a : FlagArray m n b)
    (g : FlagExponent m) :
    (CoefficientArray.constantHom m _ r * a).coeff g = r * a.coeff g := by
  rw [← CoefficientArray.single_zero_exponent, CoefficientArray.coeff_single_mul, sub_zero]

private theorem coeff_constantHom_mul_monomial (c : ComplexOrdinaryGerm b) (E μ : FlagExponent m) :
    (CoefficientArray.constantHom m _ c * CoefficientArray.monomial E).coeff μ =
      if μ = E then c else 0 := by
  rw [coeff_constantHom_mul, CoefficientArray.monomial, CoefficientArray.coeff_single]
  split_ifs with h
  · rw [mul_one]
  · rw [mul_zero]

private theorem support_constantHom_mul_monomial_subset (c : ComplexOrdinaryGerm b) (E : FlagExponent m) :
    Function.support (CoefficientArray.constantHom m (ComplexOrdinaryGerm b) c *
      CoefficientArray.monomial E).coeff ⊆ {E} := by
  intro μ hμ
  simp only [Function.mem_support] at hμ
  by_contra hne
  have hne' : μ ≠ E := fun h => hne (Set.mem_singleton_iff.mpr h)
  have heq : (CoefficientArray.constantHom m _ c * CoefficientArray.monomial E).coeff μ = 0 := by
    rw [coeff_constantHom_mul_monomial]
    split_ifs with h
    · exact False.elim (hne' h)
    · rfl
  exact hμ heq

private theorem ordinaryGermAt_zero : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  dsimp [ordinaryGermAt]
  rw [dif_pos analyticAt_const]
  rfl

private theorem ordinaryGermAt_one : ordinaryGermAt b (fun _ => (1 : ℂ)) = 1 := by
  dsimp [ordinaryGermAt]
  rw [dif_pos analyticAt_const]
  apply Subtype.ext
  rfl

private theorem ofFun_const_mul_const (c₁ c₂ : ℂ) :
    (ComplexOrdinaryGerm.ofFun (x := b) (fun _ => c₁) analyticAt_const : ComplexOrdinaryGerm b) *
      ComplexOrdinaryGerm.ofFun (x := b) (fun _ => c₂) analyticAt_const =
    ComplexOrdinaryGerm.ofFun (x := b) (fun _ => c₁ * c₂) analyticAt_const := by
  apply Subtype.ext
  rfl

private theorem ofFun_one :
    (ComplexOrdinaryGerm.ofFun (x := b) (fun _ => (1 : ℂ)) analyticAt_const) = 1 := by
  apply Subtype.ext
  rfl

private theorem term_lead_eq_one (D : RealFlagCoordinates F n b) (P : PrimaryCombination D) :
    flagConstant m (fun _ => (P.coefficient (primaryLead P) : ℂ)) *
      formalScale D (primaryLead P) * primaryLeadInverse D P = 1 := by
  set i₀ := primaryLead P
  have hlead := Classical.choose_spec P.positive_leading
  have hpos : (P.coefficient i₀ : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hlead.1)
  have hc : flagConstant m (fun _ => (P.coefficient i₀ : ℂ)) *
      flagConstant m (fun _ => ((P.coefficient i₀)⁻¹ : ℂ)) = (1 : FlagArray m n b) := by
    dsimp [flagConstant, ordinaryGermAt]
    rw [dif_pos (analyticAt_const (x := b)),
        dif_pos (analyticAt_const (x := b)),
        ← map_mul, ofFun_const_mul_const, mul_inv_cancel₀ hpos, ofFun_one]
    exact map_one (CoefficientArray.constantHom m (ComplexOrdinaryGerm b))
  have hm : flagMonomial m (-(F.coefficient i₀)) * flagMonomial m (b := b) (F.coefficient i₀) = 1 := by
    rw [flagMonomial_mul, neg_add_cancel, flagMonomial_zero]
  have h1 : AnalyticAt ℝ (fun t => D.background t i₀) b :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i₀).analyticAt _).comp
      (D.background_analytic b D.ordinary_contains)
  have hg₁ : AnalyticAt ℝ (fun t => (Real.exp (D.background t i₀) : ℂ)) b :=
    (Complex.ofRealCLM.analyticAt _).comp h1.rexp'
  have hg₂ : AnalyticAt ℝ (fun t => (Real.exp (-D.background t i₀) : ℂ)) b :=
    (Complex.ofRealCLM.analyticAt _).comp h1.neg.rexp'
  have hb : flagConstant m (fun t => (Real.exp (D.background t i₀) : ℂ)) *
      flagConstant m (fun t => (Real.exp (-D.background t i₀) : ℂ)) = (1 : FlagArray m n b) := by
    dsimp [flagConstant, ordinaryGermAt]
    rw [dif_pos hg₁, dif_pos hg₂, ← map_mul]
    have hgerm : ComplexOrdinaryGerm.ofFun (fun t => (Real.exp (D.background t i₀) : ℂ)) hg₁ *
        ComplexOrdinaryGerm.ofFun (fun t => (Real.exp (-D.background t i₀) : ℂ)) hg₂ = 1 := by
      apply Subtype.ext
      change (((fun t => (Real.exp (D.background t i₀) : ℂ)) *
        (fun t => (Real.exp (-D.background t i₀) : ℂ)) : Space n → ℂ) : Germ (𝓝 b) ℂ) = 1
      have hprod : ((fun t => (Real.exp (D.background t i₀) : ℂ)) *
          (fun t => (Real.exp (-D.background t i₀) : ℂ)) : Space n → ℂ) = fun _ => 1 := by
        funext t
        dsimp
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      rw [hprod]
      rfl
    rw [hgerm]
    exact map_one (CoefficientArray.constantHom m (ComplexOrdinaryGerm b))
  unfold formalScale primaryLeadInverse
  have hring : ∀ (c₁ m₁ b₁ c₂ m₂ b₂ : FlagArray m n b),
      (c₁ * (m₁ * b₁)) * (c₂ * m₂ * b₂) = (m₁ * m₂) * (c₁ * c₂) * (b₁ * b₂) := by
    intro c₁ m₁ b₁ c₂ m₂ b₂
    ring
  rw [hring, hm, hc, hb, one_mul, mul_one]

private theorem term_ord_support (D : RealFlagCoordinates F n b) (P : PrimaryCombination D) :
    Function.support (flagConstant m (fun t => (P.ordinary.value t : ℂ)) * primaryLeadInverse D P).coeff ⊆
      {exponentOfCoordinates m (F.coefficient (primaryLead P))} := by
  set i₀ := primaryLead P
  unfold primaryLeadInverse
  have hring : ∀ (c₀ c₁ m₁ b₁ : FlagArray m n b),
      c₀ * (c₁ * m₁ * b₁) = (c₀ * c₁ * b₁) * m₁ := by
    intro c₀ c₁ m₁ b₁
    ring
  rw [hring]
  dsimp [flagConstant, flagMonomial]
  rw [← map_mul, ← map_mul]
  exact support_constantHom_mul_monomial_subset _ _

private theorem term_other_support (D : RealFlagCoordinates F n b) (P : PrimaryCombination D)
    (j : Fin m) (_hj : j ≠ primaryLead P) :
    Function.support (flagConstant m (fun _ => (P.coefficient j : ℂ)) * formalScale D j *
      primaryLeadInverse D P).coeff ⊆
      {ν | P.coefficient j ≠ 0 ∧ ν = exponentOfCoordinates m (F.coefficient (primaryLead P) - F.coefficient j)} := by
  intro ν hν
  simp only [Function.mem_support] at hν
  constructor
  · intro hc0
    have hz : flagConstant m (b := b) (fun _ => (P.coefficient j : ℂ)) = 0 := by
      dsimp [flagConstant]
      have h0 : (fun _ : Space n => (P.coefficient j : ℂ)) = fun _ => (0 : ℂ) := by
        funext x
        simp [hc0]
      rw [h0, ordinaryGermAt_zero, map_zero]
    have hterm : flagConstant m (fun _ => (P.coefficient j : ℂ)) * formalScale D j *
        primaryLeadInverse D P = 0 := by
      rw [hz, zero_mul, zero_mul]
    rw [hterm] at hν
    exact hν rfl
  · set i₀ := primaryLead P
    have hring : ∀ (c₁ m₁ b₁ c₂ m₂ b₂ : FlagArray m n b),
        (c₁ * (m₁ * b₁)) * (c₂ * m₂ * b₂) = (c₁ * b₁ * c₂ * b₂) * (m₁ * m₂) := by
      intro c₁ m₁ b₁ c₂ m₂ b₂
      ring
    have hm : flagMonomial m (-(F.coefficient j)) * flagMonomial m (b := b) (F.coefficient i₀) =
        flagMonomial m (F.coefficient i₀ - F.coefficient j) := by
      rw [flagMonomial_mul, add_comm, sub_eq_add_neg]
    have hterm : flagConstant m (fun _ => (P.coefficient j : ℂ)) * formalScale D j *
        primaryLeadInverse D P =
        (flagConstant m (fun _ => (P.coefficient j : ℂ)) *
          flagConstant m (fun t => (Real.exp (D.background t j) : ℂ)) *
          flagConstant m (fun _ => ((P.coefficient i₀)⁻¹ : ℂ)) *
          flagConstant m (fun t => (Real.exp (-D.background t i₀) : ℂ))) *
          flagMonomial m (F.coefficient i₀ - F.coefficient j) := by
      unfold formalScale primaryLeadInverse
      rw [hring, hm]
    have hsub : Function.support ((flagConstant m (fun _ => (P.coefficient j : ℂ)) *
        formalScale D j * primaryLeadInverse D P).coeff) ⊆
        {exponentOfCoordinates m (F.coefficient i₀ - F.coefficient j)} := by
      rw [hterm]
      dsimp [flagConstant, flagMonomial]
      rw [← map_mul, ← map_mul, ← map_mul]
      exact support_constantHom_mul_monomial_subset _ _
    exact hsub hν

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → FlagArray m n b) :
    (∑ i ∈ s, f i).coeff = ∑ i ∈ s, (f i).coeff := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CoefficientArray.coeff_add, ih]

/-- The unit part of a primary clock is supported on the exponents
`F_{i₀} - F_i` of its other participating nodes and on `F_{i₀}`. -/
theorem primaryUnitPart_support (D : RealFlagCoordinates F n b) (P : PrimaryCombination D) :
    Function.support (primaryUnitPart D P).coeff ⊆
      {ν | ∃ i, i ≠ primaryLead P ∧ P.coefficient i ≠ 0 ∧
        ν = exponentOfCoordinates m (F.coefficient (primaryLead P) - F.coefficient i)} ∪
      {exponentOfCoordinates m (F.coefficient (primaryLead P))} := by
  set i₀ := primaryLead P
  let T (j : Fin m) : FlagArray m n b :=
    flagConstant m (fun _ => (P.coefficient j : ℂ)) * formalScale D j * primaryLeadInverse D P
  let T_ord : FlagArray m n b :=
    flagConstant m (fun t => (P.ordinary.value t : ℂ)) * primaryLeadInverse D P
  have hunit : primaryUnitPart D P = (∑ j ∈ Finset.univ.erase i₀, T j) + T_ord := by
    unfold primaryUnitPart primaryFormal
    rw [add_mul, Finset.sum_mul]
    have hsplit : (∑ j : Fin m, T j) = T i₀ + ∑ j ∈ Finset.univ.erase i₀, T j :=
      (Finset.add_sum_erase Finset.univ T (Finset.mem_univ i₀)).symm
    have hT_lead : T i₀ = 1 := term_lead_eq_one D P
    change (∑ j : Fin m, T j) + T_ord - 1 = (∑ j ∈ Finset.univ.erase i₀, T j) + T_ord
    rw [hsplit, hT_lead]
    ring
  rw [hunit]
  intro ν hν
  simp only [Function.mem_support] at hν
  rw [CoefficientArray.coeff_add, Pi.add_apply] at hν
  by_cases hord : T_ord.coeff ν ≠ 0
  · right
    have hsub := term_ord_support D P
    exact hsub hord
  · left
    push_neg at hord
    rw [hord, add_zero] at hν
    have hsum_coeff : (∑ j ∈ Finset.univ.erase i₀, T j).coeff ν =
        ∑ j ∈ Finset.univ.erase i₀, (T j).coeff ν := by
      rw [coeff_finset_sum, Finset.sum_apply]
    rw [hsum_coeff] at hν
    have hnz : ∃ j ∈ Finset.univ.erase i₀, (T j).coeff ν ≠ 0 := by
      by_contra hzero
      push_neg at hzero
      have hz : ∑ j ∈ Finset.univ.erase i₀, (T j).coeff ν = 0 :=
        Finset.sum_eq_zero hzero
      exact hν hz
    rcases hnz with ⟨j, hj_mem, hj_ne⟩
    have hj_ne_lead : j ≠ i₀ := Finset.ne_of_mem_erase hj_mem
    have hsub := term_other_support D P j hj_ne_lead
    have h_mem : ν ∈ Function.support (T j).coeff := hj_ne
    have h_spec := hsub h_mem
    exact ⟨j, hj_ne_lead, h_spec.1, h_spec.2⟩

end Hilbert16.AdditiveA
