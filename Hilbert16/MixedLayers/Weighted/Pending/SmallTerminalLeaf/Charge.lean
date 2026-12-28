import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.MonomialClassArray
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorGerm
noncomputable section

namespace Hilbert16.MixedLayers.SmallTerminalLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {A : PrimitiveFlagMap (.mixed S C) D}

private theorem stc_exponent_add (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change toLex (x 0 + y 0, exponentOfCoordinates m (Fin.tail x + Fin.tail y)) =
      toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [ih]
    rfl

private theorem stc_flagConstant_zero : flagConstant (b := b) m (fun _ => (0 : ℂ)) = 0 := by
  unfold flagConstant ordinaryGermAt
  rw [dif_pos analyticAt_const]
  exact map_zero _

/-- The support exponents of an array have coordinate `r` at the node `i`. -/
private def stcGrade (i : Fin m) (r : ℝ) (A : FlagArray m n b) : Prop :=
  ∀ β ∈ Function.support A.coeff, exponentCoordinates m β i = r

private theorem stc_coord_add {p : ℕ} (i : Fin p) (β γ : Hilbert16.Retest.FlagExponent p) :
    exponentCoordinates p (β + γ) i = exponentCoordinates p β i + exponentCoordinates p γ i := by
  obtain ⟨v, rfl⟩ : ∃ v, β = exponentOfCoordinates p v :=
    ⟨exponentCoordinates p β, (exponentOfCoordinates_coordinates p β).symm⟩
  obtain ⟨w, rfl⟩ : ∃ w, γ = exponentOfCoordinates p w :=
    ⟨exponentCoordinates p γ, (exponentOfCoordinates_coordinates p γ).symm⟩
  rw [← stc_exponent_add, exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates,
    exponentCoordinates_ofCoordinates]
  rfl

private theorem stc_coord_zero {p : ℕ} (i : Fin p) : exponentCoordinates p 0 i = 0 := by
  rw [← exponentOfCoordinates_zero p, exponentCoordinates_ofCoordinates]
  rfl

private theorem stcGrade_zero_array (i : Fin m) (r : ℝ) : stcGrade i r (0 : FlagArray m n b) := by
  intro β hβ
  simp [Hilbert16.Retest.CoefficientArray.coeff_zero] at hβ

private theorem stcGrade_mul {i : Fin m} {r s : ℝ} {A B : FlagArray m n b}
    (hA : stcGrade i r A) (hB : stcGrade i s B) : stcGrade i (r + s) (A * B) := by
  intro g hg
  obtain ⟨x, hx, y, hy, rfl⟩ := Hilbert16.Retest.CoefficientArray.support_mul_subset A B hg
  rw [stc_coord_add, hA x hx, hB y hy]

private theorem stcGrade_add {i : Fin m} {r : ℝ} {A B : FlagArray m n b}
    (hA : stcGrade i r A) (hB : stcGrade i r B) : stcGrade i r (A + B) := by
  intro g hg
  rcases Function.support_add A.coeff B.coeff hg with h | h
  · exact hA g h
  · exact hB g h

private theorem stcGrade_sum {i : Fin m} {r : ℝ} {ι : Type*} (s : Finset ι) (f : ι → FlagArray m n b)
    (h : ∀ t ∈ s, stcGrade i r (f t)) : stcGrade i r (∑ t ∈ s, f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact stcGrade_zero_array i r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact stcGrade_add (h a (Finset.mem_insert_self a s))
      (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

private theorem stcGrade_const (i : Fin m) (g : Space n → ℂ) :
    stcGrade i 0 (flagConstant m (b := b) g) := by
  intro β hβ
  have h0 : β = 0 := Set.mem_singleton_iff.mp
    (Hilbert16.Retest.CoefficientArray.support_constantHom_subset (ordinaryGermAt b g) hβ)
  subst h0
  exact stc_coord_zero i

private theorem stcGrade_monomial (i : Fin m) (ν : Space m) :
    stcGrade i (ν i) (flagMonomial m (b := b) ν) := by
  intro β hβ
  have h := Set.mem_singleton_iff.mp
    (Hilbert16.Retest.CoefficientArray.support_single_subset (exponentOfCoordinates m ν)
      (1 : ComplexOrdinaryGerm b) hβ)
  subst h
  rw [exponentCoordinates_ofCoordinates]

private theorem stcGrade_one (i : Fin m) : stcGrade i 0 (1 : FlagArray m n b) := by
  intro β hβ
  have h0 : β = 0 := by
    by_contra h
    exact hβ (by simp [Hilbert16.Retest.CoefficientArray.coeff_one, h])
  subst h0
  exact stc_coord_zero i

private theorem stcGrade_pow {i : Fin m} {x : FlagArray m n b} (hx : stcGrade i 0 x) (q : ℕ) :
    stcGrade i 0 (x ^ q) := by
  induction q with
  | zero => rw [pow_zero]; exact stcGrade_one i
  | succ q ih =>
    rw [pow_succ]
    have := stcGrade_mul ih hx
    rwa [add_zero] at this

/-- The inverse of a grade-zero array is grade zero: a homogeneous unit has homogeneous inverse. -/
private theorem stcGrade_inverse {i : Fin m} {x : FlagArray m n b} (hx : stcGrade i 0 x) :
    stcGrade i 0 (Ring.inverse x) := by
  by_cases hu : IsUnit x
  · set y := Ring.inverse x with hy
    have h1 : x * y = 1 := Ring.mul_inverse_cancel x hu
    have h2 : y * x = 1 := Ring.inverse_mul_cancel x hu
    intro β hβ
    by_contra hne
    obtain ⟨z, hz⟩ : ∃ z : FlagArray m n b, ∀ g, z.coeff g =
        if exponentCoordinates m g i = exponentCoordinates m β i then y.coeff g else 0 :=
      ⟨⟨fun g => if exponentCoordinates m g i = exponentCoordinates m β i then y.coeff g else 0,
        y.prefixLeftFinite.mono (fun g hg => by
          by_contra h0
          apply hg
          simp only [Function.mem_support] at h0 ⊢
          split_ifs at h0 ⊢ <;> simp_all)⟩, fun g => rfl⟩
    have hsubz : Function.support z.coeff ⊆ Function.support y.coeff := fun g hg => by
      by_contra h0
      apply hg
      rw [hz g]
      split_ifs with hc
      · simpa using h0
      · rfl
    have hA : ∀ g, (x * z).coeff g =
        if exponentCoordinates m g i = exponentCoordinates m β i then (x * y).coeff g else 0 := by
      intro g
      rw [Hilbert16.Retest.CoefficientArray.coeff_mul_of_support_subset x z
        (A := Function.support x.coeff) (C := Function.support y.coeff) x.prefixLeftFinite
        y.prefixLeftFinite (subset_refl _) hsubz g,
        Hilbert16.Retest.CoefficientArray.coeff_mul_of_support_subset x y
        (A := Function.support x.coeff) (C := Function.support y.coeff) x.prefixLeftFinite
        y.prefixLeftFinite (subset_refl _) (subset_refl _) g]
      split_ifs with hg
      · apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨hpa, hpb, hsum⟩ := Finset.mem_antidiagonal.mp hp
        by_cases hx0 : x.coeff p.1 = 0
        · simp [hx0]
        · have hc1 : exponentCoordinates m p.1 i = 0 := hx p.1 (Function.mem_support.mpr hx0)
          have hc2 : exponentCoordinates m p.2 i = exponentCoordinates m β i := by
            have h3 : exponentCoordinates m (p.1 + p.2) i = exponentCoordinates m g i := by
              rw [hsum]
            rw [stc_coord_add, hc1, zero_add, hg] at h3
            exact h3
          rw [hz p.2, if_pos hc2]
      · apply Finset.sum_eq_zero
        intro p hp
        obtain ⟨hpa, hpb, hsum⟩ := Finset.mem_antidiagonal.mp hp
        by_cases hx0 : x.coeff p.1 = 0
        · simp [hx0]
        · have hc1 : exponentCoordinates m p.1 i = 0 := hx p.1 (Function.mem_support.mpr hx0)
          have hc2 : exponentCoordinates m p.2 i ≠ exponentCoordinates m β i := by
            intro hc
            apply hg
            have h3 : exponentCoordinates m (p.1 + p.2) i = exponentCoordinates m g i := by
              rw [hsum]
            rw [stc_coord_add, hc1, zero_add, hc] at h3
            exact h3.symm
          rw [hz p.2, if_neg hc2, mul_zero]
    have hAz : x * z = 0 := by
      apply Hilbert16.Retest.CoefficientArray.ext
      funext g
      rw [hA g, Hilbert16.Retest.CoefficientArray.coeff_zero]
      split_ifs with hg
      · have hg0 : g ≠ 0 := by
          rintro rfl
          exact hne (hg.symm.trans (stc_coord_zero i))
        rw [h1, Hilbert16.Retest.CoefficientArray.coeff_one, if_neg hg0]
        rfl
      · rfl
    have hz0 : z = 0 := by
      calc z = (y * x) * z := by rw [h2, one_mul]
        _ = y * (x * z) := by rw [mul_assoc]
        _ = 0 := by rw [hAz, mul_zero]
    have hzβ := hz β
    rw [hz0, if_pos rfl, Hilbert16.Retest.CoefficientArray.coeff_zero] at hzβ
    exact Function.mem_support.mp hβ (by simpa using hzβ.symm)
  · rw [Ring.inverse_non_unit x hu]
    exact stcGrade_zero_array i 0

/-- The formal shift of a node at or after `i` has grade zero at `i`. -/
private theorem stcGrade_formalScale {i j : Fin m} (hij : i ≤ j) :
    stcGrade i 0 (formalScale D j : FlagArray m n b) := by
  unfold formalScale
  have h := stcGrade_mul (stcGrade_monomial (b := b) i (-(F.coefficient j)))
    (stcGrade_const (b := b) i (fun t => ((Real.exp (D.background t j) : ℝ) : ℂ)))
  have h0 : (-(F.coefficient j)) i = 0 := by
    rw [Pi.neg_apply, F.triangular j i hij, neg_zero]
  rw [h0, add_zero] at h
  exact h

/-- A clock whose coefficients vanish below the node `i` has grade zero at `i`. -/
private theorem stcGrade_formalClock {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (i : Fin m)
    (hq : ∀ j : Fin m, j < i → clockCoefficients q j = 0) :
    stcGrade i 0 (formalClock D q : FlagArray m n b) := by
  cases q with
  | primary c =>
    unfold formalClock
    apply stcGrade_add
    · apply stcGrade_sum
      intro t _
      by_cases hti : t < i
      · have h0 : (primary c).coefficient t = 0 := hq t hti
        simp only [h0, Complex.ofReal_zero]
        rw [stc_flagConstant_zero, zero_mul]
        exact stcGrade_zero_array i 0
      · have := stcGrade_mul (stcGrade_const (b := b) i (fun _ => ((primary c).coefficient t : ℂ)))
          (stcGrade_formalScale (D := D) (not_lt.mp hti))
        rwa [add_zero] at this
    · exact stcGrade_const (b := b) i _
  | ordinary v => exact stcGrade_const (b := b) i _

/-- The formal decay of a clock at the real rate `ρ` has grade `ρ` times its coefficient at `i`. -/
private theorem stcGrade_formalDecayRate {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ : ℝ) (i : Fin m) :
    stcGrade i (ρ * clockCoefficients q i) (formalDecayRate D q ρ : FlagArray m n b) := by
  cases q with
  | primary c =>
    have h := stcGrade_mul (stcGrade_monomial (b := b) i (ρ • (primary c).coefficient))
      (stcGrade_const (b := b) i (fun t => ((Real.exp (-(ρ * (primary c).ordinary.value t)) : ℝ) : ℂ)))
    have key : (ρ • (primary c).coefficient) i + 0 = ρ * (primary c).coefficient i := by
      simp
    rw [key] at h
    simp only [clockCoefficients]
    exact h
  | ordinary v =>
    simp only [clockCoefficients, Pi.zero_apply, mul_zero]
    exact stcGrade_const (b := b) i _


private theorem stc_shift_rate (μ : MixedMonomial) (q : ℕ) :
    (mixedMonomialShift μ q).rate = μ.rate := by
  unfold mixedMonomialShift
  split <;> rfl

private theorem stc_shift_slope (μ : MixedMonomial) (q : ℕ) :
    (mixedMonomialShift μ q).slope = μ.slope := by
  unfold mixedMonomialShift
  split <;> rfl

private theorem stc_jet_rate (word : List (Fin a)) (R : MixedTerminalRecipe a) (sign : Bool) (q : ℕ) :
    ((mixedRecipeJet C.layout word R).monomial sign q).rate =
      (R.monomial sign (q / 11 ^ word.length)).rate := by
  induction word generalizing q with
  | nil => simp [mixedRecipeJet]
  | cons j w ih =>
    change (mixedMonomialShift ((mixedRecipeJet C.layout w R).monomial sign (q / 11)) (q % 11)).rate = _
    rw [stc_shift_rate, ih]
    simp only [List.length_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul]

private theorem stc_jet_slope (word : List (Fin a)) (R : MixedTerminalRecipe a) (sign : Bool) (q : ℕ) :
    ((mixedRecipeJet C.layout word R).monomial sign q).slope =
      (R.monomial sign (q / 11 ^ word.length)).slope := by
  induction word generalizing q with
  | nil => simp [mixedRecipeJet]
  | cons j w ih =>
    change (mixedMonomialShift ((mixedRecipeJet C.layout w R).monomial sign (q / 11)) (q % 11)).slope = _
    rw [stc_shift_slope, ih]
    simp only [List.length_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul]

private theorem stc_class_grade (g : MixedUnbalancedGeometry A 0) (ρ : ℝ × ℝ) (κ : ℤ × ℤ) :
    stcGrade (g.leadingNode 0) (ρ.1 * g.leadingCoeff 0) (clockClassArray A ρ κ) := by
  have hother : otherMixedClock (0 : Fin 2) = 1 := by decide
  have h01 : g.leadingNode 0 < g.leadingNode 1 := by simpa [hother] using g.dominant_earlier
  have hclock : ∀ c : Fin 2, stcGrade (g.leadingNode 0) 0 (formalClock D (A.clockExpression c)) := by
    intro c
    apply stcGrade_formalClock
    intro j hj
    rw [g.primary_eq c]
    change (A.primary (g.primaryIndex c)).coefficient j = 0
    apply g.leading_before
    fin_cases c
    · exact hj
    · exact hj.trans h01
  have hW : clockCoefficients (A.clockExpression 1) (g.leadingNode 0) = 0 := by
    rw [g.primary_eq 1]
    exact g.leading_before 1 _ h01
  have hL : clockCoefficients (A.clockExpression 0) (g.leadingNode 0) = g.leadingCoeff 0 := by
    rw [g.primary_eq 0]
    rfl
  have hd0 := stcGrade_formalDecayRate (D := D) (A.clockExpression 0) ρ.1 (g.leadingNode 0)
  have hd1 := stcGrade_formalDecayRate (D := D) (A.clockExpression 1) ρ.2 (g.leadingNode 0)
  rw [hL] at hd0
  rw [hW, mul_zero] at hd1
  have hp : ∀ c : Fin 2, ∀ z : ℤ,
      stcGrade (g.leadingNode 0) 0 (formalClockZPow (formalClock D (A.clockExpression c)) z) := by
    intro c z
    have h := stcGrade_mul (stcGrade_pow (hclock c) z.toNat)
      (stcGrade_pow (stcGrade_inverse (hclock c)) (-z).toNat)
    simpa [formalClockZPow] using h
  have h := stcGrade_mul (stcGrade_mul hd0 hd1) (stcGrade_mul (hp 0 κ.1) (hp 1 κ.2))
  simpa [clockClassArray] using h

/-- Every derivative piece keeps the original main charge at the leading node. -/
theorem term_charge (g : MixedUnbalancedGeometry A 0) (word : List (Fin a))
    (R : MixedTerminalRecipe a) (sign : Bool) (q : ℕ) (ν : ℝ)
    (hslope : (R.monomial sign (q / 11 ^ word.length)).slope = 0)
    (hrate : (R.monomial sign (q / 11 ^ word.length)).rate 0 = ν)
    (e : Space m)
    (hne : (mixedTerm (mixedRecipeJet C.layout word R) A sign q).coeff (exponentOfCoordinates m e) ≠ 0) :
    weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e = ν := by
  have hs : ((mixedRecipeJet C.layout word R).monomial sign q).slope = 0 :=
    (stc_jet_slope word R sign q).trans hslope
  have hr : ((mixedRecipeJet C.layout word R).monomial sign q).rate 0 = ν := by
    rw [stc_jet_rate, hrate]
  have hmon := mixedMonomialArray_eq_clockClassArray A
    ((mixedRecipeJet C.layout word R).monomial sign q) hs
    (primary_formalClock_unit A 0 (g.primary_eq 0)).1
    (primary_formalClock_unit A 1 (g.primary_eq 1)).1
  have hg := stcGrade_mul (stcGrade_const (b := b) (g.leadingNode 0)
    (mixedTermFunction (mixedRecipeJet C.layout word R) A sign q))
    (stc_class_grade g (((mixedRecipeJet C.layout word R).monomial sign q).rate 0,
      ((mixedRecipeJet C.layout word R).monomial sign q).rate 1)
      (mixedMonomialClass ((mixedRecipeJet C.layout word R).monomial sign q)))
  rw [← hmon, zero_add, hr] at hg
  have he := hg (exponentOfCoordinates m e) hne
  rw [exponentCoordinates_ofCoordinates] at he
  simp only [weightedCharge, dif_pos (g.leadingNode 0).isLt]
  exact (div_eq_iff (g.leading_pos 0).ne').mpr he

end Hilbert16.MixedLayers.SmallTerminalLeaf
