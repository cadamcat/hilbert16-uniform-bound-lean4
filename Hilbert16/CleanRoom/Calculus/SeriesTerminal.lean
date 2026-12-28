import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayLeading
import Hilbert16.CleanRoom.Calculus.ArrayPairs
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.FormalRules
import Hilbert16.CleanRoom.Calculus.RawAdmissible
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.CleanRoom.GraphPartials
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The leaves of a solved scalar have the coefficients of the formal graph array

The formal derivatives of the coefficient rules are the derivatives of ordinary germs in the unknowns, and the
Jacobian of the equations at the zero exponent is, at the base, the regular limiting Jacobian. So its reciprocal is an
ordinary germ, the formal inverse is made from it, and the rules over the raw functions at the last depth and over
the ordinary germs are related. A re-expanded raw function at a leaf represents the coefficient of the formal
recursion.
Source: `04-calculus.tex:210–220,356–402,968–977,1018–1049,1068–1076,1090–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.EliminationNumerics Hilbert16.ImplicitRoots
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite zeroBeforeArraySubring zeroBeforeExponents zeroBeforeArray_iff)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (sign : Bool)

/-- The formal derivative in an unknown is the derivative of the germ. Source: `04-calculus.tex:356–402`. -/
theorem formalRules_deriv (i : Fin q) (c : ComplexOrdinaryGerm (Fin.append b u)) : (formalRules symbols sign).deriv i c =
    ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd n i) 1) c := by
  have slot (im : Bool) : coefficientSlotDerivative (unknownDerivativeSlot n k i im) c =
      tailScalarGerm _ (if im then Complex.I else 1) *
        ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd n i) 1) c := by
    have lt : (unknownDerivativeSlot n k i im).1.val < n + q := by
      simp only [unknownDerivativeSlot, Fin.val_castAdd, Fin.val_natAdd]
      omega
    unfold coefficientSlotDerivative
    rw [dite_eq_left lt]
    rfl
  change tailScalarGerm _ (1 / 2) * (coefficientSlotDerivative _ c - tailScalarGerm _ Complex.I * coefficientSlotDerivative _ c) = _
  rw [slot, slot]
  have scalar : tailScalarGermHom (Fin.append b u) (1 / 2) * (tailScalarGermHom (Fin.append b u) 1 -
      tailScalarGermHom (Fin.append b u) Complex.I * tailScalarGermHom (Fin.append b u) Complex.I) = 1 := by
    rw [← _root_.map_mul, ← _root_.map_sub, ← _root_.map_mul, Complex.I_mul_I]
    norm_num
  change tailScalarGermHom (Fin.append b u) (1 / 2) * (tailScalarGermHom (Fin.append b u) 1 * _ -
    tailScalarGermHom (Fin.append b u) Complex.I * (tailScalarGermHom (Fin.append b u) Complex.I * _)) = _
  linear_combination (ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd n i) 1) c) * scalar

theorem formalRules_symbol (j : Fin m) (i : Fin q) : (formalRules symbols sign).symbol j i =
    CoefficientArray.constantHom m _ (tailScalarGerm _ (1 / 2)) *
      ((symbols j (unknownDerivativeSlot n k i false)).atlas.tree.array sign -
        CoefficientArray.constantHom m _ (tailScalarGerm _ Complex.I) *
          (symbols j (unknownDerivativeSlot n k i true)).atlas.tree.array sign) := rfl

theorem formalRules_first (j : Fin m) (i : Fin q) :
    (formalRules symbols sign).symbol j i ∈ supportSubring _ (firstExponents j) := by
  have raw (im : Bool) : (symbols j (unknownDerivativeSlot n k i im)).atlas.tree.array sign ∈
      supportSubring _ (firstExponents j) := fun ν hν => by
    obtain ⟨h1, h2⟩ := (symbols j (unknownDerivativeSlot n k i im)).support sign ν hν
    refine ⟨coordinates_ext fun l => ?_, h2⟩
    rw [cut_coordinates, coordinates_zero]
    split_ifs with hl
    · exact h1 l hl
    · rfl
  exact (supportSubring _ _).mul_mem (constantHom_mem_support _ _) ((supportSubring _ _).sub_mem (raw false)
    ((supportSubring _ _).mul_mem (constantHom_mem_support _ _) (raw true)))

theorem formalRules_positive (r : Fin q) :
    (formalRules symbols sign).equation r ∈ supportSubring _ (nonnegExponents m) := fun ν hν => by
  by_contra neg
  exact hν (P.positive r sign ν (not_le.mp neg))

/-- The formal Jacobian of the equations at the zero exponent. -/
def germJacobian : ComplexOrdinaryGerm (Fin.append b u) :=
  Matrix.det fun r l => (formalRules symbols sign).deriv l (((formalRules symbols sign).equation r).coeff 0)

/-! ### The limiting Jacobian -/

theorem limiting_det : Matrix.det (fun i l : Fin q =>
    (fderiv ℝ (fun x => P.limitingEquation (Fin.append b x)) u (Pi.single l 1) i : ℂ)) ≠ 0 := by
  let J := fderiv ℝ (fun x => P.limitingEquation (Fin.append b x)) u
  let M : Matrix (Fin q) (Fin q) ℝ := fun i l => J (Pi.single l 1) i
  have act (v : Space q) : M.mulVec v = J v := by
    funext i
    have expand : (∑ l : Fin q, v l • (Pi.single l 1 : Space q)) = v := by
      funext l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp
      · intro r _ ne
        simp [Pi.single_apply, Ne.symm ne]
      · simp
    conv_rhs => rw [← expand]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, M]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have inj : Function.Injective M.mulVec := fun v w eq =>
    P.limiting_regular.1 ((act v).symm.trans (eq.trans (act w)))
  have ne : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero
  change (Complex.ofRealHom.mapMatrix M).det ≠ 0
  rw [← Complex.ofRealHom.map_det]
  change (M.det : ℂ) ≠ 0
  exact_mod_cast ne

/-- The value of an ordinary germ at its base. -/
def germValue {d : ℕ} (a : Space d) : ComplexOrdinaryGerm a →+* ℂ := Germ.valueRingHom.comp (complexAnalyticGermSubring a).subtype

theorem germValue_coefficient {d : ℕ} {a : Space d} {c : ComplexOrdinaryGerm a} (C : OrdinaryCoefficient d a c) :
    germValue a c = C.value (realPoints d a) := (congrArg Germ.value C.coefficient_germ).symm

theorem germJacobian_entry (r l : Fin q) : germValue _ ((formalRules symbols sign).deriv l
    (((formalRules symbols sign).equation r).coeff 0)) =
      (fderiv ℝ (fun x => P.limitingEquation (Fin.append b x)) u (Pi.single l 1) r : ℂ) := by
  let f : Space (n + q) → ℂ := fun y => (P.limitingEquation y r : ℂ)
  let proj : Space q →L[ℝ] ℂ := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj r)
  have fA : AnalyticAt ℝ f (Fin.append b u) := (proj.analyticAt (P.limitingEquation (Fin.append b u))).comp P.limiting_analytic
  rw [formalRules_deriv]
  change germValue _ (ComplexOrdinaryGerm.directionalDerivative _ (((P.equation r).tree.array sign).coeff 0)) = _
  rw [← P.zero_coefficient]
  change Germ.value ((ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd n l) 1)
    (ComplexOrdinaryGerm.ofFun f fA)).val) = _
  rw [ComplexOrdinaryGerm.directionalDerivative_ofFun, Germ.value_ofFun]
  let append := fun x : Space q => Fin.append b x
  have appendA : AnalyticAt ℝ append u := by
    simpa only [append, Function.comp_def, appendL_apply] using
      ((appendL ℝ ℝ n q).analyticAt (b, u)).comp (analyticAt_const.prod analyticAt_id)
  have appendDeriv : fderiv ℝ append u (Pi.single l 1) = Pi.single (Fin.natAdd n l) 1 := by
    have hmap : HasFDerivAt append (unkIncl n q) u := by
      have eq : append = fun x => srcIncl n q b + unkIncl n q x := by
        funext x
        exact append_eq_add b x
      rw [eq]
      exact (unkIncl n q).hasFDerivAt.const_add _
    rw [hmap.fderiv, Hilbert16.CleanRoom.unknown_single]
  have h := (fA.differentiableAt.hasFDerivAt.comp u appendA.differentiableAt.hasFDerivAt).fderiv
  have h' := (proj.hasFDerivAt.comp u (P.limiting_analytic.comp appendA).differentiableAt.hasFDerivAt).fderiv
  have eq : f ∘ append = proj ∘ (P.limitingEquation ∘ append) := rfl
  rw [eq, h'] at h
  have atDir := congrArg (fun L : Space q →L[ℝ] ℂ => L (Pi.single l 1)) h
  simp only [ContinuousLinearMap.comp_apply, appendDeriv] at atDir
  exact atDir.symm

/-- The formal Jacobian does not vanish at the base. Source: `04-calculus.tex:968–977`. -/
theorem germJacobian_value : germValue _ (germJacobian symbols sign) ≠ 0 := by
  unfold germJacobian
  rw [show (Matrix.det fun r l => (formalRules symbols sign).deriv l (((formalRules symbols sign).equation r).coeff 0)) =
    (Matrix.of fun r l => (formalRules symbols sign).deriv l (((formalRules symbols sign).equation r).coeff 0)).det from rfl,
    RingHom.map_det]
  have e : (germValue (Fin.append b u)).mapMatrix (Matrix.of fun r l =>
      (formalRules symbols sign).deriv l (((formalRules symbols sign).equation r).coeff 0)) =
        fun r l => (fderiv ℝ (fun x => P.limitingEquation (Fin.append b x)) u (Pi.single l 1) r : ℂ) :=
    funext fun r => funext fun l => germJacobian_entry symbols sign r l
  rw [e]
  exact limiting_det

/-! ### The formal inverse -/

/-- The formal inverse is made from every reciprocal of the formal Jacobian. Source: `04-calculus.tex:1018–1049`. -/
theorem formalRules_solve {v : ComplexOrdinaryGerm (Fin.append b u)} (hv : v * germJacobian symbols sign = 1) :
    (formalRules symbols sign).solve v = formalRules symbols sign := by
  have first := formalRules_first symbols sign
  have positive := formalRules_positive symbols sign
  suffices inverse : ∀ j r l, matrixReciprocal v ((formalRules symbols sign).linearPart j) r l =
      (formalOwningInverseArray symbols sign j r l).val by
    change { formalRules symbols sign with inverse := fun j => matrixReciprocal v ((formalRules symbols sign).linearPart j) } = _
    rw [show (fun j => matrixReciprocal v ((formalRules symbols sign).linearPart j)) = (formalRules symbols sign).inverse from
      funext fun j => funext fun r => funext fun l => inverse j r l]
  intro j r l
  let L := (formalRules symbols sign).linearPart j
  let Z := zeroBeforeArraySubring m (j.val + 1) (ComplexOrdinaryGerm (Fin.append b u))
  have entry (r l : Fin q) : L r l = (formalOwningMatrixArray symbols sign j r l).val := by
    have := formalRules_atom symbols sign j (.tensor 0 1 (fun _ => l) r)
    rw [ArrayRules.atom_tensor _ j (by simp)] at this
    refine Eq.trans ?_ this
    rw [Nat.factorial_one, Nat.cast_one, one_div_one, ArrayRules.const, _root_.map_one, _root_.map_one, one_mul,
      List.ofFn_succ, List.ofFn_zero]
    rfl
  have nonneg : Nonneg L.det := det_mem _ (ArrayRules.linearPart_nonneg first positive j)
  have one : L.det * arrayReciprocal v L.det = 1 := mul_arrayReciprocal_one nonneg (by
    rw [ArrayRules.linearPart_leading first positive]
    exact hv)
  have mem (r l : Fin q) : matrixReciprocal v L r l ∈ Z := by
    have := matrixReciprocal_support (R := ComplexOrdinaryGerm (Fin.append b u)) (zeroBeforeExponents (m := m) (j.val + 1)) v
      (N := L) (fun r l ν hν => by
        rw [entry] at hν
        exact (zeroBeforeArray_iff _ _).mp (formalOwningMatrixArray symbols sign j r l).property ν hν) r l
    exact this
  let N : Matrix (Fin q) (Fin q) Z := fun r l => ⟨matrixReciprocal v L r l, mem r l⟩
  have product : formalOwningMatrixArray symbols sign j * N = 1 := by
    refine Matrix.ext fun r l => Subtype.ext ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    have key := mul_matrixReciprocal v L r l
    rw [one] at key
    refine Eq.trans ?_ (key.trans ?_)
    · change Z.subtype _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [entry]
      rfl
    · split_ifs <;> rfl
  have eq : Ring.inverse (formalOwningMatrixArray symbols sign j) = N := by
    have unit : IsUnit (formalOwningMatrixArray symbols sign j) := IsUnit.of_mul_eq_one N product
    calc Ring.inverse (formalOwningMatrixArray symbols sign j) =
          Ring.inverse (formalOwningMatrixArray symbols sign j) * (formalOwningMatrixArray symbols sign j * N) := by
            rw [product, mul_one]
      _ = N := by rw [← mul_assoc, Ring.inverse_mul_cancel _ unit, one_mul]
  exact (congrArg Subtype.val (congrFun (congrFun eq r) l)).symm

/-! ### The leaves -/

/-- The two Jacobians use one choice of their inverse at the zero prefix.
Source: `04-calculus.tex:968–977,1018–1049`. -/
theorem leafInverse (clean : Bool) :
    ∃ v, v * germJacobian symbols sign = 1 ∧
      ((fun ρ x => (zeroJacobian symbols A sign (Fin.last m) ρ x)⁻¹ : Readings (sourceAtlas symbols A) sign (Fin.last m)), v) ∈
        leafRing _ (regularPoints symbols A sign (Fin.last m)) (regular_open symbols A sign (Fin.last m) clean) := by
  classical
  -- the relation on all points and on the regular points
  have base₀ : ∃ K : Finset (Source m q × Space (Fin.last m).val), ↑K ⊆ oldLabels symbols A clean sign (Fin.last m) ∧
      ∀ ρ : Reading (sourceAtlas symbols A) sign (Fin.last m), IsOpen (rawDomain K ρ ∩ (fun _ => univ) ρ) :=
    ⟨∅, by simp, fun ρ => (rawDomain_open _ ρ).inter isOpen_univ⟩
  have base := regular_open symbols A sign (Fin.last m) clean
  have equation {Ω : Reading (sourceAtlas symbols A) sign (Fin.last m) → Set (ComplexSpace ((n + q) + k))}
      (base : ∃ K : Finset (Source m q × Space (Fin.last m).val), ↑K ⊆ oldLabels symbols A clean sign (Fin.last m) ∧
        ∀ ρ, IsOpen (rawDomain K ρ ∩ Ω ρ)) (r : Fin q) :
      ((openRules symbols A sign (Fin.last m)).equation r, (formalRules symbols sign).equation r) ∈
        pairArrays m (leafRing (b := Fin.append b u) _ Ω base) :=
    leaf_raw (At := sourceAtlas symbols A) (.equation r) _ (formalRules_positive symbols sign r)
      fun ν hν => mem_oldLabels symbols A (s := .equation r) trivial hν
  have deriv {Ω : Reading (sourceAtlas symbols A) sign (Fin.last m) → Set (ComplexSpace ((n + q) + k))}
      (base : ∃ K : Finset (Source m q × Space (Fin.last m).val), ↑K ⊆ oldLabels symbols A clean sign (Fin.last m) ∧
        ∀ ρ, IsOpen (rawDomain K ρ ∩ Ω ρ)) (i : Fin q)
      (f : Readings (sourceAtlas symbols A) sign (Fin.last m)) (g : ComplexOrdinaryGerm (Fin.append b u))
      (h : (f, g) ∈ leafRing _ Ω base) : ((openRules symbols A sign (Fin.last m)).deriv i f, (formalRules symbols sign).deriv i g) ∈
        leafRing _ Ω base := by
    rw [formalRules_deriv]
    exact leaf_deriv (Fin.natAdd n i) h
  -- the reciprocal of the Jacobian
  obtain ⟨K, c, old, hK⟩ : (zeroJacobian symbols A sign (Fin.last m), germJacobian symbols sign) ∈
      leafRing _ (fun _ => univ) base₀ := pair_det _ fun r l => deriv base₀ l _ _ (equation base₀ r 0)
  obtain ⟨v, c', inverse, sub, values⟩ := Coefficient.exists_inv c (by
    rw [← germValue_coefficient]
    exact germJacobian_value symbols sign)
  have hv : ((fun ρ x => (zeroJacobian symbols A sign (Fin.last m) ρ x)⁻¹ : Readings (sourceAtlas symbols A) sign (Fin.last m)), v) ∈
      leafRing _ (regularPoints symbols A sign (Fin.last m)) base := by
    obtain ⟨K₀, old₀, open₀⟩ := base
    refine ⟨K₀ ∪ K, c', (Finset.coe_union _ _).trans_subset (union_subset old₀ old), fun ρ => ?_, fun ρ x hx hd => ?_⟩
    · have : rawDomain (K₀ ∪ K) ρ ∩ regularPoints symbols A sign (Fin.last m) ρ =
          rawDomain (K₀ ∪ K) ρ ∩ (rawDomain K₀ ρ ∩ regularPoints symbols A sign (Fin.last m) ρ) := by
        rw [← inter_assoc, inter_eq_left.mpr (rawDomain_anti Finset.subset_union_left ρ)]
      rw [this]
      exact (rawDomain_open _ ρ).inter (open₀ ρ)
    · change (zeroJacobian symbols A sign (Fin.last m) ρ x)⁻¹ = _
      rw [values _ hd]
      exact congrArg _ (hK.value ρ x ⟨rawDomain_anti Finset.subset_union_right ρ hx.1, trivial⟩ (sub hd))
  exact ⟨v, inverse, hv⟩

#print axioms leafInverse

/-- At a leaf a re-expanded raw function represents the coefficient of the recursion over ordinary germs.
Source: `04-calculus.tex:1068–1076,1090–1105`. -/
theorem series_represents (clean : Bool) (hA : clean = true → A.tree.array.IsPositive) (ν : Space m) :
    ∃ (K : Finset (Source m q × Space (Fin.last m).val))
      (c : OrdinaryCoefficient (n + q) (Fin.append b u) (((formalRules symbols sign).run ν 0 m (A.tree.array sign)).coeff 0)),
      ↑K ⊆ oldLabels symbols A clean sign (Fin.last m) ∧ Represents (regularPoints symbols A sign (Fin.last m)) K
        (seriesValue symbols A clean sign (Fin.last m) ν) (((formalRules symbols sign).run ν 0 m (A.tree.array sign)).coeff 0) c := by
  classical
  have base := regular_open symbols A sign (Fin.last m) clean
  have equation {Ω : Reading (sourceAtlas symbols A) sign (Fin.last m) → Set (ComplexSpace ((n + q) + k))}
      (base : ∃ K : Finset (Source m q × Space (Fin.last m).val), ↑K ⊆ oldLabels symbols A clean sign (Fin.last m) ∧
        ∀ ρ, IsOpen (rawDomain K ρ ∩ Ω ρ)) (r : Fin q) :
      ((openRules symbols A sign (Fin.last m)).equation r, (formalRules symbols sign).equation r) ∈
        pairArrays m (leafRing (b := Fin.append b u) _ Ω base) :=
    leaf_raw (At := sourceAtlas symbols A) (.equation r) _ (formalRules_positive symbols sign r)
      fun ν hν => mem_oldLabels symbols A (s := .equation r) trivial hν
  have deriv {Ω : Reading (sourceAtlas symbols A) sign (Fin.last m) → Set (ComplexSpace ((n + q) + k))}
      (base : ∃ K : Finset (Source m q × Space (Fin.last m).val), ↑K ⊆ oldLabels symbols A clean sign (Fin.last m) ∧
        ∀ ρ, IsOpen (rawDomain K ρ ∩ Ω ρ)) (i : Fin q)
      (f : Readings (sourceAtlas symbols A) sign (Fin.last m)) (g : ComplexOrdinaryGerm (Fin.append b u))
      (h : (f, g) ∈ leafRing _ Ω base) : ((openRules symbols A sign (Fin.last m)).deriv i f, (formalRules symbols sign).deriv i g) ∈
        leafRing _ Ω base := by
    rw [formalRules_deriv]
    exact leaf_deriv (Fin.natAdd n i) h
  obtain ⟨v, inverse, hv⟩ := leafInverse symbols A sign clean
  have symbol (j : Fin m) (i : Fin q) : ((openRules symbols A sign (Fin.last m)).symbol j i, (formalRules symbols sign).symbol j i) ∈
      pairArrays m (leafRing (b := Fin.append b u) _ (regularPoints symbols A sign (Fin.last m)) base) := by
    rw [openRules_symbol symbols A sign (Fin.last m) (show j.val < (Fin.last m).val from j.isLt), formalRules_symbol]
    have raw (im : Bool) := leaf_raw (At := sourceAtlas symbols A) (sign := sign) (base := base) (.symbol j i im) (firstExponents j)
      (mem := fun ν hν => mem_oldLabels symbols A (s := .symbol j i im) (show j.val < (Fin.last m).val from j.isLt) hν)
      fun ν hν => by
        obtain ⟨h1, h2⟩ := (symbols j (unknownDerivativeSlot n k i im)).support sign ν hν
        refine ⟨coordinates_ext fun l => ?_, h2⟩
        rw [cut_coordinates, coordinates_zero]
        split_ifs with hl
        · exact h1 l hl
        · rfl
    have const (a : ℂ) := pair_constant (m := m) (leaf_const (At := sourceAtlas symbols A) (sign := sign) (base := base)
      (b := Fin.append b u) a)
    exact pair_mul _ (const (1 / 2)) (pair_sub _ (raw false) (pair_mul _ (const Complex.I) (raw true)))
  have kept := kept_coefficients (leafRing _ (regularPoints symbols A sign (Fin.last m)) base) (ρ := openRules symbols A sign (Fin.last m))
    (ρ' := formalRules symbols sign) rfl (fun c => leaf_const c) (deriv base) symbol (equation base)
    (openRules_first symbols A sign (Fin.last m)) (formalRules_first symbols sign) (openRules_positive symbols A sign (Fin.last m))
    (formalRules_positive symbols sign) hv m
  rw [formalRules_solve symbols sign inverse] at kept
  have main := kept.run ν 0 m (by simp) (leaf_raw (At := sourceAtlas symbols A) .main (mainLabels m clean)
      (mem := fun μ hμ => mem_oldLabels symbols A (s := .main) trivial hμ) fun μ hμ => by
    cases clean with
    | false => trivial
    | true =>
      change 0 ≤ μ
      by_contra neg
      exact hμ (hA rfl sign μ (not_le.mp neg))) 0
  have label : exponentCoordinates m (ofPrefix (Fin.last m) ν) = ν := by
    funext l
    rw [ofPrefix_coordinates, dite_eq_left (show l.val < (Fin.last m).val from l.isLt)]
    rfl
  unfold seriesValue seriesArray
  rw [label]
  exact main

#print axioms formalRules_solve
#print axioms series_represents

end Hilbert16.CleanRoom.Series
