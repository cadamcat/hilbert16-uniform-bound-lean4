import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ArrayPairs
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.RawAdmissible
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.GraphPartials
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The leaves of the re-expanded raw functions are ordinary coefficients

A function at the last depth and an ordinary germ are related when the function is, over finitely many old raw
functions, a holomorphic representative of the germ in the ordinary coordinates. The related pairs form a ring, and
the complex derivative in an ordinary coordinate goes with the formal one. The old leaves are related to the old
coefficients, and the limiting Jacobian does not vanish. So a re-expanded raw function at a leaf is a representative
of the coefficient of the recursion over ordinary germs.
Source: `04-calculus.tex:95–158,356–402,968–977,1068–1076,1090–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

/-! ### Ordinary coefficients -/

section Coefficients

variable {N : ℕ} {b : Space N}

/-- The real points of a complex space. -/
def realPoints (N : ℕ) : Space N →L[ℝ] ComplexSpace N :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem realPoints_single (i : Fin N) : realPoints N (Pi.single i 1) = Pi.single i 1 := by
  funext l
  change ((Pi.single i 1 : Space N) l : ℂ) = _
  by_cases h : l = i
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

namespace Coefficient

variable {c d : ComplexOrdinaryGerm b}

def const (a : ℂ) : OrdinaryCoefficient N b (tailScalarGerm b a) where
  domain := univ
  domain_open := isOpen_univ
  contains_germ := trivial
  value _ := a
  analytic _ _ := analyticAt_const
  coefficient_germ := rfl

def add (C : OrdinaryCoefficient N b c) (D : OrdinaryCoefficient N b d) : OrdinaryCoefficient N b (c + d) where
  domain := C.domain ∩ D.domain
  domain_open := C.domain_open.inter D.domain_open
  contains_germ := ⟨C.contains_germ, D.contains_germ⟩
  value t := C.value t + D.value t
  analytic t ht := (C.analytic t ht.1).add (D.analytic t ht.2)
  coefficient_germ := congrArg₂ (· + ·) C.coefficient_germ D.coefficient_germ

def mul (C : OrdinaryCoefficient N b c) (D : OrdinaryCoefficient N b d) : OrdinaryCoefficient N b (c * d) where
  domain := C.domain ∩ D.domain
  domain_open := C.domain_open.inter D.domain_open
  contains_germ := ⟨C.contains_germ, D.contains_germ⟩
  value t := C.value t * D.value t
  analytic t ht := (C.analytic t ht.1).mul (D.analytic t ht.2)
  coefficient_germ := congrArg₂ (· * ·) C.coefficient_germ D.coefficient_germ

def neg (C : OrdinaryCoefficient N b c) : OrdinaryCoefficient N b (-c) where
  domain := C.domain
  domain_open := C.domain_open
  contains_germ := C.contains_germ
  value t := -C.value t
  analytic t ht := (C.analytic t ht).neg
  coefficient_germ := congrArg Neg.neg C.coefficient_germ

theorem real_analytic (C : OrdinaryCoefficient N b c) : AnalyticAt ℝ (fun t : Space N => C.value (realPoints N t)) b := by
  have h : AnalyticAt ℝ C.value (realPoints N b) := (C.analytic _ C.contains_germ).restrictScalars
  exact h.comp ((realPoints N).analyticAt b)

theorem germ_eq (C : OrdinaryCoefficient N b c) :
    c = ComplexOrdinaryGerm.ofFun (fun t : Space N => C.value (realPoints N t)) (real_analytic C) :=
  Subtype.ext C.coefficient_germ.symm

/-- The complex derivative in one coordinate. -/
def deriv (i : Fin N) (C : OrdinaryCoefficient N b c) :
    OrdinaryCoefficient N b (ComplexOrdinaryGerm.directionalDerivative (Pi.single i 1) c) where
  domain := C.domain
  domain_open := C.domain_open
  contains_germ := C.contains_germ
  value t := fderiv ℂ C.value t (Pi.single i 1)
  analytic t ht := ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : ComplexSpace N)).analyticAt _).comp (C.analytic.fderiv t ht)
  coefficient_germ := by
    conv_rhs => rw [germ_eq C]
    change _ = (ComplexOrdinaryGerm.directionalDerivative _ (ComplexOrdinaryGerm.ofFun _ _)).val
    rw [ComplexOrdinaryGerm.directionalDerivative_ofFun]
    refine Germ.coe_eq.mpr ?_
    filter_upwards [(realPoints N).continuous.continuousAt.eventually (C.domain_open.mem_nhds C.contains_germ)] with t ht
    have h : HasFDerivAt (fun t : Space N => C.value (realPoints N t))
        (((fderiv ℂ C.value (realPoints N t)).restrictScalars ℝ).comp (realPoints N)) t :=
      ((C.analytic _ ht).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp t (realPoints N).hasFDerivAt
    rw [h.fderiv, ContinuousLinearMap.comp_apply, realPoints_single]
    rfl

/-- The reciprocal of a coefficient which does not vanish at the base. -/
theorem exists_inv (C : OrdinaryCoefficient N b c) (nz : C.value (realPoints N b) ≠ 0) :
    ∃ (c' : ComplexOrdinaryGerm b) (C' : OrdinaryCoefficient N b c'), c' * c = 1 ∧ C'.domain ⊆ C.domain ∧
      ∀ t ∈ C'.domain, C'.value t = (C.value t)⁻¹ := by
  have an : AnalyticAt ℝ (fun t : Space N => (C.value (realPoints N t))⁻¹) b := (real_analytic C).inv nz
  refine ⟨ComplexOrdinaryGerm.ofFun _ an,
    { domain := C.domain ∩ C.value ⁻¹' {0}ᶜ
      domain_open := C.analytic.continuousOn.isOpen_inter_preimage C.domain_open isOpen_compl_singleton
      contains_germ := ⟨C.contains_germ, nz⟩
      value := fun t => (C.value t)⁻¹
      analytic := fun t ht => (C.analytic t ht.1).inv ht.2
      coefficient_germ := rfl }, ?_, inter_subset_left, fun t _ => rfl⟩
  refine Subtype.ext ?_
  change (_ : Germ (𝓝 b) ℂ) * c.val = 1
  rw [← C.coefficient_germ]
  refine Germ.coe_eq.mpr ?_
  filter_upwards [(real_analytic C).continuousAt.eventually_ne nz] with t ht
  exact inv_mul_cancel₀ ht

end Coefficient

end Coefficients

variable {Tag : Type} {m k : ℕ} {F : FlagSignature m k}

/-! ### Leaves and ordinary germs -/

section General

variable {N : ℕ} {b : Space N} {σ : Type} {At : σ → PacketAtlas Tag F N b} {sign : Bool}

/-- The ordinary coordinates of a point of the chart. -/
def ordinaryPart (N k : ℕ) : ComplexSpace (N + k) →L[ℂ] ComplexSpace N :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd k i)

theorem ordinaryPart_single (i : Fin N) (a : ℂ) : ordinaryPart N k (Pi.single (Fin.castAdd k i) a) = Pi.single i a := by
  funext l
  change (Pi.single (Fin.castAdd k i) a : ComplexSpace (N + k)) (Fin.castAdd k l) = _
  by_cases h : l = i
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (Fin.castAdd_injective N k e)]

/-- A function at the last depth which represents an ordinary germ. Source: `04-calculus.tex:95–100,1090–1105`. -/
structure Represents (Ω : Reading At sign (Fin.last m) → Set (ComplexSpace (N + k)))
    (K : Finset (σ × Space (Fin.last m).val)) (f : Readings At sign (Fin.last m)) (g : ComplexOrdinaryGerm b)
    (c : OrdinaryCoefficient N b g) : Prop where
  isOpen : ∀ ρ, IsOpen (rawDomain K ρ ∩ Ω ρ)
  value : ∀ ρ, ∀ x ∈ rawDomain K ρ ∩ Ω ρ, ordinaryPart N k x ∈ c.domain → f ρ x = c.value (ordinaryPart N k x)

variable {Ω : Reading At sign (Fin.last m) → Set (ComplexSpace (N + k))}

theorem Represents.mono {K K' : Finset (σ × Space (Fin.last m).val)} {f : Readings At sign (Fin.last m)}
    {g : ComplexOrdinaryGerm b} {c : OrdinaryCoefficient N b g} (h : Represents Ω K f g c) (sub : K ⊆ K') :
    Represents Ω K' f g c := by
  refine ⟨fun ρ => ?_, fun ρ x hx => h.value ρ x ⟨rawDomain_anti sub ρ hx.1, hx.2⟩⟩
  have : rawDomain K' ρ ∩ Ω ρ = rawDomain K' ρ ∩ (rawDomain K ρ ∩ Ω ρ) := by
    rw [← inter_assoc, inter_eq_left.mpr (rawDomain_anti sub ρ)]
  rw [this]
  exact (rawDomain_open K' ρ).inter (h.isOpen ρ)

/-- The pairs of a function at the last depth, over raw functions of a given set, and the ordinary germ which it
represents form a ring. -/
def leafRing (T : Set (σ × Space (Fin.last m).val)) (Ω : Reading At sign (Fin.last m) → Set (ComplexSpace (N + k)))
    (base : ∃ K : Finset (σ × Space (Fin.last m).val), ↑K ⊆ T ∧ ∀ ρ, IsOpen (rawDomain K ρ ∩ Ω ρ)) :
    Subring (Readings At sign (Fin.last m) × ComplexOrdinaryGerm b) where
  carrier := {x | ∃ (K : Finset (σ × Space (Fin.last m).val)) (c : OrdinaryCoefficient N b x.2), ↑K ⊆ T ∧ Represents Ω K x.1 x.2 c}
  one_mem' := by
    obtain ⟨K, old, h⟩ := base
    exact ⟨K, Coefficient.const 1, old, h, fun _ _ _ _ => rfl⟩
  zero_mem' := by
    obtain ⟨K, old, h⟩ := base
    exact ⟨K, Coefficient.const 0, old, h, fun _ _ _ _ => rfl⟩
  add_mem' := by
    classical
    rintro x y ⟨K, c, old, hx⟩ ⟨L, d, old', hy⟩
    have h1 := hx.mono (Finset.subset_union_left (s₂ := L))
    have h2 := hy.mono (Finset.subset_union_right (s₁ := K))
    exact ⟨K ∪ L, Coefficient.add c d, (Finset.coe_union K L).trans_subset (union_subset old old'), h1.isOpen, fun ρ z hz hd => congrArg₂ (· + ·) (h1.value ρ z hz hd.1) (h2.value ρ z hz hd.2)⟩
  mul_mem' := by
    classical
    rintro x y ⟨K, c, old, hx⟩ ⟨L, d, old', hy⟩
    have h1 := hx.mono (Finset.subset_union_left (s₂ := L))
    have h2 := hy.mono (Finset.subset_union_right (s₁ := K))
    exact ⟨K ∪ L, Coefficient.mul c d, (Finset.coe_union K L).trans_subset (union_subset old old'), h1.isOpen, fun ρ z hz hd => congrArg₂ (· * ·) (h1.value ρ z hz hd.1) (h2.value ρ z hz hd.2)⟩
  neg_mem' := by
    rintro x ⟨K, c, old, hx⟩
    exact ⟨K, Coefficient.neg c, old, hx.isOpen, fun ρ z hz hd => congrArg Neg.neg (hx.value ρ z hz hd)⟩

variable {T : Set (σ × Space (Fin.last m).val)}
  {base : ∃ K : Finset (σ × Space (Fin.last m).val), ↑K ⊆ T ∧ ∀ ρ, IsOpen (rawDomain K ρ ∩ Ω ρ)}

theorem leaf_const (a : ℂ) : ((fun _ _ => a : Readings At sign (Fin.last m)), tailScalarGerm b a) ∈ leafRing T Ω base := by
  obtain ⟨K, old, h⟩ := base
  exact ⟨K, Coefficient.const a, old, h, fun _ _ _ _ => rfl⟩

/-- The complex derivative in an ordinary coordinate goes with the derivative of the germ. -/
theorem leaf_deriv (i : Fin N) {f : Readings At sign (Fin.last m)} {g : ComplexOrdinaryGerm b} (h : (f, g) ∈ leafRing T Ω base) :
    ((fun ρ => wirt (Fin.castAdd k i) (f ρ) : Readings At sign (Fin.last m)),
      ComplexOrdinaryGerm.directionalDerivative (Pi.single i 1) g) ∈ leafRing T Ω base := by
  obtain ⟨K, c, old, hK⟩ := h
  refine ⟨K, Coefficient.deriv i c, old, hK.isOpen, fun ρ x hx hd => ?_⟩
  have hd' : ordinaryPart N k x ∈ c.domain := hd
  have near : f ρ =ᶠ[𝓝 x] fun y => c.value (ordinaryPart N k y) := by
    filter_upwards [(hK.isOpen ρ).mem_nhds hx, (ordinaryPart N k).continuous.continuousAt.eventually
      (c.domain_open.mem_nhds hd')] with y h1 h2
    exact hK.value ρ y h1 h2
  change wirt (Fin.castAdd k i) (f ρ) x = fderiv ℂ c.value (ordinaryPart N k x) (Pi.single i 1)
  rw [(wirt_congr near _).eq_of_nhds]
  have der : HasFDerivAt (fun y => c.value (ordinaryPart N k y))
      (((fderiv ℂ c.value (ordinaryPart N k x)).comp (ordinaryPart N k)).restrictScalars ℝ) x :=
    ((c.analytic _ hd').differentiableAt.hasFDerivAt.comp x (ordinaryPart N k).hasFDerivAt).restrictScalars ℝ
  have slot (a : ℂ) : fderiv ℝ (fun y => c.value (ordinaryPart N k y)) x (Pi.single (Fin.castAdd k i) a) =
      a * fderiv ℂ c.value (ordinaryPart N k x) (Pi.single i 1) := by
    rw [der.fderiv]
    change fderiv ℂ c.value (ordinaryPart N k x) (ordinaryPart N k (Pi.single (Fin.castAdd k i) a)) = _
    rw [ordinaryPart_single, show (Pi.single i a : ComplexSpace N) = a • Pi.single i 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  simp only [wirt, slotD, slot, Bool.false_eq_true, ite_false, ite_true]
  linear_combination (-(1 / 2 : ℂ) * fderiv ℂ c.value (ordinaryPart N k x) (Pi.single i 1)) * Complex.I_mul_I

theorem cut_last (ν : FlagExponent m) : cut (Fin.last m).val ν = ν :=
  coordinates_ext fun l => by rw [cut_coordinates, ite_eq_left (show l.val < (Fin.last m).val from l.isLt)]

/-- The old leaves represent the old coefficients. Source: `04-calculus.tex:95–158`. -/
theorem leaf_raw_at [DecidableEq (σ × Space (Fin.last m).val)] (s : σ) (L : Set (FlagExponent m))
    (hL : ∀ ν, ((At s).tree.array sign).coeff ν ≠ 0 → ν ∈ L)
    (ν : FlagExponent m) (mem : ν ∈ reachable (At s).tree sign (Fin.last m).val ∩ L → (s, prefixOf (Fin.last m) ν) ∈ T) :
    ((rawArray At sign (Fin.last m) s L).coeff ν, ((At s).tree.array sign).coeff ν) ∈ leafRing T Ω base := by
  obtain ⟨K₀, old₀, open₀⟩ := base
  obtain ⟨μ, rfl⟩ : ∃ μ, exponentOfCoordinates m μ = ν := ⟨_, exponentOfCoordinates_coordinates m ν⟩
  by_cases h : exponentOfCoordinates m μ ∈ reachable (At s).tree sign (Fin.last m).val ∩ L
  · have label : prefixOf (Fin.last m) (exponentOfCoordinates m μ) = μ := by
      funext l
      rw [prefixOf, exponentCoordinates_ofCoordinates]
      rfl
    change ((rawArray At sign (Fin.last m) s L).coeff _, _) ∈ _
    have own := mem h
    rw [label] at own
    rw [rawArray_of_mem h, label]
    refine ⟨K₀ ∪ {(s, μ)}, (At s).coefficient sign μ, ?_, fun ρ => ?_, fun ρ x hx hd => ?_⟩
    · rw [Finset.coe_union, Finset.coe_singleton]
      exact union_subset old₀ (singleton_subset_iff.mpr own)
    · have : rawDomain (K₀ ∪ {(s, μ)}) ρ ∩ Ω ρ = rawDomain (K₀ ∪ {(s, μ)}) ρ ∩ (rawDomain K₀ ρ ∩ Ω ρ) := by
        rw [← inter_assoc, inter_eq_left.mpr (rawDomain_anti Finset.subset_union_left ρ)]
      rw [this]
      exact (rawDomain_open _ ρ).inter (open₀ ρ)
    · have dom : x ∈ Reading.domain s μ ρ := by
        have := rawDomain_anti (Finset.subset_union_right (s₁ := K₀)) ρ hx.1
        simpa [rawDomain] using this
      obtain ⟨r, hr, xr⟩ := dom
      change Reading.value s μ ρ x = _
      rw [Reading.value_eq hr xr]
      exact (At s).terminal_identity sign μ r x xr hd
  · have zero : ((At s).tree.array sign).coeff (exponentOfCoordinates m μ) = 0 := by
      by_contra nz
      refine h ⟨⟨cut_last _, fun l _ => ?_⟩, hL _ nz⟩
      rw [exponentCoordinates_ofCoordinates]
      by_contra out
      exact nz ((At s).tree.absent_leaf sign μ l fun h' => out (Or.inl h'))
    change ((rawArray At sign (Fin.last m) s L).coeff _, ((At s).tree.array sign).coeff _) ∈ _
    rw [rawArray_of_notMem h, zero]
    exact Subring.zero_mem _

/-- The old leaves represent the old coefficients. Source: `04-calculus.tex:95–158`. -/
theorem leaf_raw [DecidableEq (σ × Space (Fin.last m).val)] (s : σ) (L : Set (FlagExponent m))
    (hL : ∀ ν, ((At s).tree.array sign).coeff ν ≠ 0 → ν ∈ L)
    (mem : ∀ ν ∈ reachable (At s).tree sign (Fin.last m).val ∩ L, (s, prefixOf (Fin.last m) ν) ∈ T) :
    (rawArray At sign (Fin.last m) s L, (At s).tree.array sign) ∈ pairArrays m (leafRing T Ω base) :=
  fun ν => leaf_raw_at s L hL ν (mem ν)

#print axioms leaf_raw_at

end General

#print axioms leaf_deriv
#print axioms leaf_raw

end Hilbert16.CleanRoom.Series
