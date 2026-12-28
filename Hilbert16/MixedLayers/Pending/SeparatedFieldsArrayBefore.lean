import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedSeparatedChart

private theorem exponentCoordinates_add_local (e f : Hilbert16.Retest.FlagExponent m) :
    exponentCoordinates m (e + f) = exponentCoordinates m e + exponentCoordinates m f := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
      have h1 : ofLex (e + f) = ofLex e + ofLex f := ofLex_add _ _
      have hfst : (ofLex (e + f)).1 = (ofLex e).1 + (ofLex f).1 := by rw [h1]; rfl
      have hsnd : (ofLex (e + f)).2 = (ofLex e).2 + (ofLex f).2 := by rw [h1]; rfl
      simp only [exponentCoordinates, hfst, hsnd, ih]
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        simp [Pi.add_apply]

private def coordinateAddHom (l : Fin m) : Hilbert16.Retest.FlagExponent m →+ ℝ where
  toFun e := exponentCoordinates m e l
  map_zero' := by
    change exponentCoordinates m (0 : Hilbert16.Retest.FlagExponent m) l = 0
    rw [← exponentOfCoordinates_zero m, exponentCoordinates_ofCoordinates]
    rfl
  map_add' e f := congrArg (fun z : Space m => z l) (exponentCoordinates_add_local e f)

private def complexConstantGermHom : ℂ →+* ComplexOrdinaryGerm b where
  toFun z := ComplexOrdinaryGerm.ofFun (x := b) (fun _ => z) analyticAt_const
  map_one' := by apply Subtype.ext; rfl
  map_mul' _ _ := by apply Subtype.ext; rfl
  map_zero' := by apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; rfl

private def coordinateExpUnit (x : ℝ) : (ComplexOrdinaryGerm b)ˣ where
  val := complexConstantGermHom (Complex.exp (x : ℂ))
  inv := complexConstantGermHom (Complex.exp (-x : ℂ))
  val_inv := by
    rw [← map_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, map_one]
  inv_val := by
    rw [← map_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, map_one]

private theorem coordinateExpUnit_add (x y : ℝ) :
    coordinateExpUnit (b := b) (x + y) =
      coordinateExpUnit (b := b) x * coordinateExpUnit (b := b) y := by
  apply Units.ext
  simp only [Units.val_mul, coordinateExpUnit]
  change complexConstantGermHom (b := b) (Complex.exp ((x + y : ℝ) : ℂ)) =
    complexConstantGermHom (b := b) (Complex.exp (x : ℂ)) *
      complexConstantGermHom (b := b) (Complex.exp (y : ℂ))
  rw [Complex.ofReal_add, Complex.exp_add, map_mul]

private theorem coordinateExpUnit_zero : coordinateExpUnit (b := b) (0 : ℝ) = 1 := by
  apply Units.ext
  change complexConstantGermHom (b := b) (Complex.exp (0 : ℂ)) = 1
  rw [Complex.exp_zero, map_one]

private def coordinateCharacter (l : Fin m) :
    Multiplicative (Hilbert16.Retest.FlagExponent m) →* (ComplexOrdinaryGerm b)ˣ where
  toFun e := coordinateExpUnit (b := b) (coordinateAddHom l (Multiplicative.toAdd e))
  map_one' := by simp [coordinateExpUnit_zero]
  map_mul' e f := by
    change coordinateExpUnit
      (coordinateAddHom l (Multiplicative.toAdd e + Multiplicative.toAdd f)) = _
    rw [map_add, coordinateExpUnit_add]

private def exponentUnitWeight {R : Type*} [CommRing R] {m : ℕ}
    (U : Multiplicative (Hilbert16.Retest.FlagExponent m) →* Rˣ)
    (a : Hilbert16.Retest.CoefficientArray m R) : Hilbert16.Retest.CoefficientArray m R where
  coeff e := (U (Multiplicative.ofAdd e) : R) * a.coeff e
  prefixLeftFinite := a.prefixLeftFinite.mono (by
    intro e he hzero
    exact he (by simp [hzero]))

private theorem exponentUnitWeight_coeff {R : Type*} [CommRing R] {m : ℕ}
    (U : Multiplicative (Hilbert16.Retest.FlagExponent m) →* Rˣ)
    (a : Hilbert16.Retest.CoefficientArray m R) (e : Hilbert16.Retest.FlagExponent m) :
    (exponentUnitWeight U a).coeff e = (U (Multiplicative.ofAdd e) : R) * a.coeff e := rfl

private theorem exponentUnitWeight_support {R : Type*} [CommRing R] {m : ℕ}
    (U : Multiplicative (Hilbert16.Retest.FlagExponent m) →* Rˣ)
    (a : Hilbert16.Retest.CoefficientArray m R) :
    Function.support (exponentUnitWeight U a).coeff = Function.support a.coeff := by
  ext e
  change (U (Multiplicative.ofAdd e) : R) * a.coeff e ≠ 0 ↔ a.coeff e ≠ 0
  apply not_congr
  simpa only [mul_zero] using
    (Units.mul_right_inj (U (Multiplicative.ofAdd e)) (b := a.coeff e) (c := 0))

private theorem coeff_mul_of_support_subset_local {R : Type*} [Ring R] {m : ℕ}
    (a b : Hilbert16.Retest.CoefficientArray m R) {A C : Set (Hilbert16.Retest.FlagExponent m)}
    (hA : Hilbert16.Retest.PrefixLeftFinite A) (hC : Hilbert16.Retest.PrefixLeftFinite C)
    (ha : Function.support a.coeff ⊆ A) (hb : Function.support b.coeff ⊆ C)
    (e : Hilbert16.Retest.FlagExponent m) :
    (a * b).coeff e =
      ∑ p ∈ Finset.antidiagonal hA.isPWO hC.isPWO e, a.coeff p.1 * b.coeff p.2 := by
  classical
  rw [Hilbert16.Retest.CoefficientArray.coeff_mul]
  apply Finset.sum_subset
  · intro p hp
    rcases Finset.mem_antidiagonal.mp hp with ⟨hpa, hpb, hsum⟩
    exact Finset.mem_antidiagonal.mpr ⟨ha hpa, hb hpb, hsum⟩
  · intro p hp hnot
    by_cases hz : a.coeff p.1 = 0
    · rw [hz, zero_mul]
    · have hz' : b.coeff p.2 = 0 := by
        by_contra hne
        exact hnot (Finset.mem_antidiagonal.mpr
          ⟨hz, hne, (Finset.mem_antidiagonal.mp hp).2.2⟩)
      rw [hz', mul_zero]

private theorem exponentUnitWeight_add {R : Type*} [CommRing R] {m : ℕ}
    (U : Multiplicative (Hilbert16.Retest.FlagExponent m) →* Rˣ)
    (a b : Hilbert16.Retest.CoefficientArray m R) :
    exponentUnitWeight U (a + b) = exponentUnitWeight U a + exponentUnitWeight U b := by
  apply Hilbert16.Retest.CoefficientArray.ext
  funext e
  simp [exponentUnitWeight, mul_add]

private theorem exponentUnitWeight_one {R : Type*} [CommRing R] {m : ℕ}
    (U : Multiplicative (Hilbert16.Retest.FlagExponent m) →* Rˣ) :
    exponentUnitWeight U (1 : Hilbert16.Retest.CoefficientArray m R) = 1 := by
  apply Hilbert16.Retest.CoefficientArray.ext
  funext e
  by_cases he : e = 0 <;> simp [exponentUnitWeight, he]

private theorem exponentUnitWeight_mul {R : Type*} [CommRing R] {m : ℕ}
    (U : Multiplicative (Hilbert16.Retest.FlagExponent m) →* Rˣ)
    (a b : Hilbert16.Retest.CoefficientArray m R) :
    exponentUnitWeight U (a * b) = exponentUnitWeight U a * exponentUnitWeight U b := by
  classical
  have ha : Function.support (exponentUnitWeight U a).coeff ⊆ Function.support a.coeff := by
    rw [exponentUnitWeight_support]
  have hb : Function.support (exponentUnitWeight U b).coeff ⊆ Function.support b.coeff := by
    rw [exponentUnitWeight_support]
  apply Hilbert16.Retest.CoefficientArray.ext
  funext e
  rw [exponentUnitWeight_coeff,
    coeff_mul_of_support_subset_local a b a.prefixLeftFinite b.prefixLeftFinite
      Set.Subset.rfl Set.Subset.rfl e,
    coeff_mul_of_support_subset_local (exponentUnitWeight U a) (exponentUnitWeight U b)
      a.prefixLeftFinite b.prefixLeftFinite ha hb e,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hsum : p.1 + p.2 = e := (Finset.mem_antidiagonal.mp hp).2.2
  have hU : (U (Multiplicative.ofAdd e) : R) =
      (U (Multiplicative.ofAdd p.1) : R) * (U (Multiplicative.ofAdd p.2) : R) := by
    rw [← hsum]
    exact congrArg Units.val (U.map_mul (Multiplicative.ofAdd p.1) (Multiplicative.ofAdd p.2))
  simp only [exponentUnitWeight_coeff, hU]
  ac_rfl

private def exponentUnitWeightEquiv {R : Type*} [CommRing R] {m : ℕ}
    (U : Multiplicative (Hilbert16.Retest.FlagExponent m) →* Rˣ) :
    Hilbert16.Retest.CoefficientArray m R ≃+* Hilbert16.Retest.CoefficientArray m R where
  toFun := exponentUnitWeight U
  invFun := exponentUnitWeight U⁻¹
  left_inv a := by
    apply Hilbert16.Retest.CoefficientArray.ext
    funext e
    simp only [exponentUnitWeight_coeff, MonoidHom.inv_apply, Units.inv_mul_cancel_left]
  right_inv a := by
    apply Hilbert16.Retest.CoefficientArray.ext
    funext e
    simp only [exponentUnitWeight_coeff, MonoidHom.inv_apply, Units.mul_inv_cancel_left]
  map_mul' := exponentUnitWeight_mul U
  map_add' := exponentUnitWeight_add U

private theorem ringEquiv_map_inverse_local {R : Type*} [CommRing R] (e : R ≃+* R) (a : R) :
    e (Ring.inverse a) = Ring.inverse (e a) := by
  by_cases ha : IsUnit a
  · rcases ha with ⟨u, hu⟩
    let v : Rˣ := Units.map e.toRingHom u
    have hv : (v : R) = e (u : R) := by simp [v]
    calc
      e (Ring.inverse a) = e ((u⁻¹ : Rˣ) : R) := by rw [← hu, Ring.inverse_unit]
      _ = ((v⁻¹ : Rˣ) : R) := by
        change e ((u⁻¹ : Rˣ) : R) = (((Units.map e.toRingHom u)⁻¹ : Rˣ) : R)
        exact (Units.coe_map_inv e.toRingHom.toMonoidHom u).symm
      _ = Ring.inverse (e a) := by rw [← hu, ← hv, Ring.inverse_unit]
  · have he : ¬ IsUnit (e a) := by
      intro h
      apply ha
      simpa using h.map e.symm.toRingHom
    simp [Ring.inverse_non_unit, ha, he]

private def coordinateWeight (l : Fin m) :
    FlagArray m n b ≃+* FlagArray m n b :=
  exponentUnitWeightEquiv (coordinateCharacter (b := b) l)

private theorem coordinateCharacter_zero_of_coordinate (l : Fin m) (e : Hilbert16.Retest.FlagExponent m)
    (h : coordinateAddHom l e = 0) :
    coordinateCharacter (b := b) l (Multiplicative.ofAdd e) = 1 := by
  apply Units.ext
  change complexConstantGermHom (b := b)
    (Complex.exp ((coordinateAddHom l e : ℝ) : ℂ)) = 1
  rw [h]
  simp

private theorem coordinateWeight_fixed_of_support_zero (l : Fin m) (a : FlagArray m n b)
    (h : ∀ e, a.coeff e ≠ 0 → coordinateAddHom l e = 0) :
    coordinateWeight l a = a := by
  apply Hilbert16.Retest.CoefficientArray.ext
  funext e
  change (exponentUnitWeight (coordinateCharacter (b := b) l) a).coeff e = a.coeff e
  by_cases he : a.coeff e = 0
  · simp [exponentUnitWeight_coeff, he]
  · have hc := h e he
    rw [exponentUnitWeight_coeff,
      coordinateCharacter_zero_of_coordinate (b := b) l e hc]
    simp

private def complexConstantUnit (z : ℂ) (hz : z ≠ 0) : (ComplexOrdinaryGerm b)ˣ where
  val := complexConstantGermHom z
  inv := complexConstantGermHom z⁻¹
  val_inv := by rw [← map_mul, mul_inv_cancel₀ hz, map_one]
  inv_val := by rw [← map_mul, inv_mul_cancel₀ hz, map_one]

private theorem fixed_array_support_coordinate_zero (l : Fin m) (a : FlagArray m n b)
    (ha : coordinateWeight l a = a) (e : Hilbert16.Retest.FlagExponent m) (he : a.coeff e ≠ 0) :
    coordinateAddHom l e = 0 := by
  by_contra hcoord
  have hscalar : Complex.exp ((coordinateAddHom l e : ℝ) : ℂ) - 1 ≠ 0 := by
    intro hz
    have hreal : Real.exp (coordinateAddHom l e) = 1 := by
      have hz' : ((Real.exp (coordinateAddHom l e) : ℝ) : ℂ) - 1 = 0 := by
        simpa [Complex.ofReal_exp] using hz
      exact_mod_cast sub_eq_zero.mp hz'
    have hzero : coordinateAddHom l e = 0 := by
      apply Real.exp_injective
      simpa using hreal
    exact hcoord hzero
  have hunit : IsUnit (complexConstantGermHom (b := b)
      (Complex.exp ((coordinateAddHom l e : ℝ) : ℂ) - 1)) :=
    (complexConstantUnit (b := b) _ hscalar).isUnit
  have hcoeff :
      (coordinateCharacter (b := b) l (Multiplicative.ofAdd e) : ComplexOrdinaryGerm b) * a.coeff e =
        a.coeff e := by
    have h := congrArg (fun z : FlagArray m n b => z.coeff e) ha
    change (exponentUnitWeight (coordinateCharacter (b := b) l) a).coeff e = a.coeff e at h
    rw [exponentUnitWeight_coeff] at h
    exact h
  have hcoeff' : complexConstantGermHom (b := b)
      (Complex.exp ((coordinateAddHom l e : ℝ) : ℂ)) * a.coeff e = a.coeff e := by
    simpa [coordinateCharacter, coordinateExpUnit] using hcoeff
  have hzero : complexConstantGermHom
      (Complex.exp ((coordinateAddHom l e : ℝ) : ℂ) - 1) * a.coeff e = 0 := by
    rw [map_sub]
    calc
      (complexConstantGermHom (Complex.exp ((coordinateAddHom l e : ℝ) : ℂ)) - 1) * a.coeff e = 0 := by
        rw [sub_mul, one_mul, hcoeff', sub_self]
      _ = 0 := rfl
  have hmulzero :
      complexConstantGermHom (b := b)
          (Complex.exp ((coordinateAddHom l e : ℝ) : ℂ) - 1) * a.coeff e =
        complexConstantGermHom (b := b)
          (Complex.exp ((coordinateAddHom l e : ℝ) : ℂ) - 1) * 0 := by
    simpa using hzero
  have hcoeffzero := hunit.mul_right_inj.mp hmulzero
  exact he hcoeffzero

private theorem flagConstant_weight_fixed (l : Fin m) (f : Space n → ℂ) :
    coordinateWeight (m := m) (n := n) (b := b) l
      (flagConstant (m := m) (n := n) (b := b) f) =
      flagConstant (m := m) (n := n) (b := b) f := by
  apply coordinateWeight_fixed_of_support_zero
  intro e he
  have he0 : e = 0 := by
    apply Set.mem_singleton_iff.mp
    exact Hilbert16.Retest.CoefficientArray.support_constantHom_subset (ordinaryGermAt b f) he
  subst e
  exact map_zero (coordinateAddHom l)

private theorem flagMonomial_weight_fixed (l : Fin m) (v : Space m) (hv : v l = 0) :
    coordinateWeight (m := m) (n := n) (b := b) l
      (flagMonomial (m := m) (n := n) (b := b) v) =
      flagMonomial (m := m) (n := n) (b := b) v := by
  apply coordinateWeight_fixed_of_support_zero
  intro e he
  have he' : e = exponentOfCoordinates m v :=
    Set.mem_singleton_iff.mp (by
      change e ∈ Function.support (flagMonomial (m := m) (n := n) (b := b) v).coeff at he
      simpa [flagMonomial] using
        (Hilbert16.Retest.CoefficientArray.support_single_subset (exponentOfCoordinates m v)
          (1 : ComplexOrdinaryGerm b) he))
  subst e
  change exponentCoordinates m (exponentOfCoordinates m v) l = 0
  simpa using hv

private theorem flagConstant_zero :
    flagConstant (m := m) (n := n) (b := b) (fun _ : Space n => (0 : ℂ)) =
      (0 : FlagArray m n b) := by
  have hz : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
    dsimp [ordinaryGermAt]
    rw [dif_pos analyticAt_const]
    apply Subtype.ext
    rfl
  change Hilbert16.Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b)
    (ordinaryGermAt b (fun _ => (0 : ℂ))) = _
  rw [hz, map_zero]

private theorem formalScale_weight_fixed (l i : Fin m) (hl : l < mixedLeadNode A)
    (hrow : F.coefficient i l = 0) :
    coordinateWeight l (formalScale D i) = formalScale D i := by
  rw [formalScale, map_mul,
    flagMonomial_weight_fixed l (-F.coefficient i) (by simp [hrow]),
    flagConstant_weight_fixed]

private theorem formalDecayRate_weight_fixed (X : MixedSeparatedChart G c₀ word A)
    (j : Fin 2) (l : Fin m)
    (hl : l < mixedLeadNode A) (r : ℝ) :
    coordinateWeight l (formalDecayRate D (A.clockExpression j) r) =
      formalDecayRate D (A.clockExpression j) r := by
  cases hc : A.clockExpression j with
  | primary i =>
      have hcoeff : (A.primary i).coefficient l = 0 := by
        simpa [clockCoefficients, hc] using X.clock_lead j l hl
      simp only [formalDecayRate]
      rw [map_mul,
        flagMonomial_weight_fixed l (r • (A.primary i).coefficient) (by simpa [Pi.smul_apply, hcoeff]),
        flagConstant_weight_fixed]
  | ordinary v =>
      simp only [formalDecayRate]
      exact flagConstant_weight_fixed l _

private theorem mixedClock_primary_local (j : Fin 2) :
    ∃ r, A.clockExpression j = .primary r := by
  have h0 : (A.clockExpression 0).IsPrimary := A.large_clock_regime.1
  have h1 : (A.clockExpression 1).IsPrimary := A.large_clock_regime.2.1
  fin_cases j
  · cases hc : A.clockExpression 0 with
    | primary r => exact ⟨r, hc⟩
    | ordinary v => simp [hc, ClockExpression.IsPrimary] at h0
  · cases hc : A.clockExpression 1 with
    | primary r => exact ⟨r, hc⟩
    | ordinary v => simp [hc, ClockExpression.IsPrimary] at h1

private theorem formalClock_weight_fixed (X : MixedSeparatedChart G c₀ word A)
    (j : Fin 2) (l : Fin m)
    (hl : l < mixedLeadNode A) :
    coordinateWeight l (formalClock D (A.clockExpression j)) =
      formalClock D (A.clockExpression j) := by
  obtain ⟨r, hr⟩ := mixedClock_primary_local (A := A) j
  rw [hr]
  change coordinateWeight l
      ((∑ i, flagConstant m (fun _ => ((A.primary r).coefficient i : ℂ)) * formalScale D i) +
        flagConstant m (fun t => (((A.primary r).ordinary.value t : ℝ) : ℂ))) = _
  rw [map_add, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    by_cases hiLead : i < mixedLeadNode A
    · have hcoeff : (A.primary r).coefficient i = 0 := by
        simpa [clockCoefficients, hr] using X.clock_lead j i hiLead
      have hconst : flagConstant (m := m) (n := n) (b := b)
          (fun _ : Space n => (((A.primary r).coefficient i : ℝ) : ℂ)) =
          (0 : FlagArray m n b) := by
        rw [hcoeff]
        exact flagConstant_zero
      rw [hconst]
      simp
    · have hli : l ≤ i := le_of_lt (hl.trans_le (le_of_not_gt hiLead))
      have hrow : F.coefficient i l = 0 := F.triangular i l hli
      rw [map_mul, flagConstant_weight_fixed,
        formalScale_weight_fixed l i hl hrow]
  · exact flagConstant_weight_fixed l _

private theorem formalDetuning_weight_fixed (X : MixedSeparatedChart G c₀ word A)
    (l : Fin m) (hl : l < mixedLeadNode A) (c : ℝ) :
    coordinateWeight l (formalDetuning A c) = formalDetuning A c := by
  unfold formalDetuning
  rw [map_sub, map_mul,
    formalClock_weight_fixed X 1 l hl, flagConstant_weight_fixed,
    formalClock_weight_fixed X 0 l hl]

private theorem mixedMonomialArray_weight_fixed (X : MixedSeparatedChart G c₀ word A)
    (l : Fin m) (hl : l < mixedLeadNode A)
    (μ : MixedMonomial) :
    coordinateWeight l (mixedMonomialArray A μ) = mixedMonomialArray A μ := by
  unfold mixedMonomialArray
  simp only [map_mul, map_pow, ringEquiv_map_inverse_local]
  rw [formalDecayRate_weight_fixed X 0 l hl (μ.rate 0),
    formalDecayRate_weight_fixed X 1 l hl (μ.rate 1),
    formalClock_weight_fixed X 0 l hl, formalClock_weight_fixed X 1 l hl,
    formalDetuning_weight_fixed X l hl μ.slope]

private theorem flagSum_coeff_nonzero_local {R : Type*} [Ring R]
    (t : ℕ → Hilbert16.Retest.CoefficientArray m R)
    (e : Hilbert16.Retest.FlagExponent m) (h : (flagSum t).coeff e ≠ 0) :
    ∃ p, (t p).coeff e ≠ 0 := by
  classical
  let f : Hilbert16.Retest.FlagExponent m → R := fun μ => ∑ᶠ p, (t p).coeff μ
  by_cases hpf : Hilbert16.Retest.PrefixLeftFinite (Function.support f)
  · have hf : f e ≠ 0 := by simpa [flagSum, arrayOfCoeff, f, hpf] using h
    by_contra hall
    have hz : ∀ p, (t p).coeff e = 0 := by
      intro p
      by_contra hp
      exact hall ⟨p, hp⟩
    exact hf (by
      dsimp [f]
      exact finsum_eq_zero_of_forall_eq_zero hz)
  · exact False.elim (by simpa [flagSum, arrayOfCoeff, f, hpf] using h)

variable (X : MixedSeparatedChart G c₀ word A)

include X in
/- Proof sketch. As `MixedComparableChart.array_before`: the monomial arrays of the separated recipe are products of decay rates,
clock and detuning powers and their inverses (`formalDetuning` is a unit with leading node `i' > i`), all supported in exponents
vanishing below the leading node. -/
theorem array_before : ∀ sign (e : Space m),
    ((mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C) A) sign).coeff (exponentOfCoordinates m e) ≠ 0 →
    ∀ l : Fin m, l < mixedLeadNode A → e l = 0 := by
  classical
  intro sign e hcoeff l hl
  let R := (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C
  have hcoeff' : (flagSum (mixedTerm R A sign)).coeff (exponentOfCoordinates m e) ≠ 0 := by
    simpa [mixedTerminalArray, R] using hcoeff
  obtain ⟨p, hp⟩ := flagSum_coeff_nonzero_local
    (mixedTerm R A sign) (exponentOfCoordinates m e) hcoeff'
  have hfixed : coordinateWeight l (mixedTerm R A sign p) = mixedTerm R A sign p := by
    unfold mixedTerm
    rw [map_mul, flagConstant_weight_fixed,
      mixedMonomialArray_weight_fixed X l hl]
  have hzero := fixed_array_support_coordinate_zero l (mixedTerm R A sign p) hfixed
    (exponentOfCoordinates m e) hp
  change exponentCoordinates m (exponentOfCoordinates m e) l = 0 at hzero
  simpa using hzero

end MixedSeparatedChart

end Hilbert16.MixedLayers
