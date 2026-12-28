import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.Pending.DerivItemListsFacts
import Hilbert16.IndependentDerivatives.Pending.DerivItemListsOpen
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The core of an analytic function of the ordinary coordinates

An analytic function `G` of the ordinary coordinates on an open set `U` around the ordinary point, real on the reals
near it (`OrdinaryAnalytic.Datum`), is a packet on the frame of a core `K` as the ordinary coordinates are: it keeps
the representatives, lifts, backgrounds, logarithms, cutoffs and rooms of `K`, and replaces the raw values by `G` of
the ordinary part on the zero prefixes and zero elsewhere. Its tree is the constant tree of the germ of `G`: every
prefix has the single child `0`. The representatives are cut to the points whose ordinary part lies in `U`, so `K`
must have its real room there (`OrdinaryAnalytic.Datum.core`). Its item lists are those of `K` together with the
base lists of the uses which the source plan of its tree generates from each transition and each use, so the closure
of its demands under the children of their transitions reads only domains which the demands already list.
Source: `04-calculus.tex:95–158,185–209,210–285,623–652`; `11-counting.tex:838–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OrdinaryAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.IndependentDerivatives
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An analytic function of the ordinary coordinates on an open set around the ordinary point, with a real analytic
germ at it and a ball of radius twice `radius` inside its domain. -/
structure Datum (n : ℕ) (b : Space n) where
  value : ComplexSpace n → ℂ
  domain : Set (ComplexSpace n)
  domain_open : IsOpen domain
  analytic : AnalyticOnNhd ℂ value domain
  real : Space n → ℝ
  real_analytic : AnalyticAt ℝ real b
  germ : ∀ᶠ t in 𝓝 b, value (fun i => (t i : ℂ)) = (real t : ℂ)
  radius : ℝ
  radius_pos : 0 < radius
  ball : Metric.closedBall (fun i => (b i : ℂ)) (2 * radius) ⊆ domain

/-- The ordinary part of a point. -/
def ordinaryMap (n k : ℕ) : ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd k i)

theorem ordinaryMap_apply (x : ComplexSpace (n + k)) :
    ordinaryMap n k x = fun i => x (Fin.castAdd k i) := rfl

/-- The complexified ordinary part of a real point. -/
def realOrdinaryMap (n k : ℕ) : Space (n + k) →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.castAdd k i))

theorem realOrdinaryMap_apply (x : Space (n + k)) :
    realOrdinaryMap n k x = fun i => (x (Fin.castAdd k i) : ℂ) := rfl

/-- The exponent coordinates of a tuple vanish only at the zero tuple. -/
theorem exponentOfCoordinates_eq_zero_iff' (m : ℕ) (ν : Space m) :
    exponentOfCoordinates m ν = 0 ↔ ν = 0 := by
  constructor
  · intro h
    have h' : exponentOfCoordinates m ν = exponentOfCoordinates m (0 : Space m) := by
      rw [exponentOfCoordinates_zero]
      exact h
    exact (exponentCoordinateEquiv m).injective h'
  · rintro rfl
    exact exponentOfCoordinates_zero m

/-- An embedded ordinary constant has coefficient `c` at the zero exponent coordinates and zero at every other
exponent tuple. -/
theorem coeff_constantHom_exponent' (n m : ℕ) {b : Space n} (c : ComplexOrdinaryGerm b) (ν : Space m) :
    (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) c).coeff
      (exponentOfCoordinates m ν) = if ν = 0 then c else 0 := by
  rw [Retest.CoefficientArray.coeff_constantHom]
  by_cases hν : ν = 0
  · rw [ite_eq_left ((exponentOfCoordinates_eq_zero_iff' m ν).mpr hν), ite_eq_left hν]
  · rw [ite_eq_right (fun he => hν ((exponentOfCoordinates_eq_zero_iff' m ν).mp he)), ite_eq_right hν]

namespace Datum

variable (L : Datum n b)

/-- The points whose ordinary part lies in the domain. -/
def cut (k : ℕ) : Set (ComplexSpace (n + k)) := ordinaryMap n k ⁻¹' L.domain

theorem cut_open (k : ℕ) : IsOpen (L.cut k) :=
  L.domain_open.preimage (ordinaryMap n k).continuous

/-- The function of the ordinary part. -/
def ordinaryValue (k : ℕ) : ComplexSpace (n + k) → ℂ := fun x => L.value (ordinaryMap n k x)

theorem ordinaryValue_analytic (k : ℕ) : AnalyticOnNhd ℂ (L.ordinaryValue k) (L.cut k) :=
  L.analytic.comp ((ordinaryMap n k).analyticOnNhd _) (fun _ hx => hx)

theorem ordinaryValue_smooth (k : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (L.ordinaryValue k) (L.cut k) :=
  (L.ordinaryValue_analytic k).contDiffOn_of_completeSpace.restrict_scalars ℝ

/-- The raw value at a label: the function of the ordinary part on zero prefixes, zero elsewhere. -/
def leafValue (k : ℕ) (α : PacketLabel m) : ComplexSpace (n + k) → ℂ :=
  fun x => if α.2 = 0 then L.value (ordinaryMap n k x) else 0

theorem leafValue_smooth (k : ℕ) (α : PacketLabel m) : ContDiffOn ℝ (⊤ : ℕ∞) (L.leafValue k α) (L.cut k) := by
  by_cases hα : α.2 = 0
  · have same : L.leafValue k α = L.ordinaryValue k := by
      funext x
      simp only [leafValue, ordinaryValue, hα, ↓reduceIte]
    rw [same]
    exact L.ordinaryValue_smooth k
  · have same : L.leafValue k α = fun _ => 0 := by
      funext x
      simp only [leafValue, hα, ↓reduceIte]
    rw [same]
    exact contDiffOn_const

theorem leafValue_root (k : ℕ) (x : ComplexSpace (n + k)) :
    L.leafValue k (PacketLabel.root m) x = L.value (ordinaryMap n k x) := by
  change (if (Fin.elim0 : Space 0) = (0 : Space 0) then L.value (ordinaryMap n k x) else 0) = _
  have hroot : (Fin.elim0 : Space 0) = (0 : Space 0) := by
    funext i
    exact Fin.elim0 i
  simp only [hroot, ↓reduceIte]

theorem leafValue_child (k : ℕ) (i : Fin m) (α : Space i.val) (a : ℝ) (ha : a ∉ ({0} : Set ℝ))
    (x : ComplexSpace (n + k)) : L.leafValue k (PacketLabel.child i α a) x = 0 := by
  have ha' : a ≠ 0 := by simpa using ha
  have hsnoc : Fin.snoc α a ≠ (0 : Space (i.val + 1)) := by
    intro h
    have hlast := congrFun h (Fin.last i.val)
    exact ha' (by simpa using hlast)
  change (if Fin.snoc α a = (0 : Space (i.val + 1)) then L.value (ordinaryMap n k x) else 0) = 0
  simp only [hsnoc, ↓reduceIte]

theorem leafValue_independent (k : ℕ) (α : PacketLabel m) (x y : ComplexSpace (n + k))
    (h : ∀ i : Fin n, x (Fin.castAdd k i) = y (Fin.castAdd k i)) : L.leafValue k α x = L.leafValue k α y := by
  have same : ordinaryMap n k x = ordinaryMap n k y := funext h
  simp only [leafValue, same]

/-- The germ of the function at the ordinary point. -/
def ordinaryGerm : ComplexOrdinaryGerm b := realCoefficientGerm L.real L.real_analytic

/-- The constant coefficient array of the germ. -/
def array (m : ℕ) : PairedArray m n b :=
  fun _ => Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) L.ordinaryGerm

/-- The terminal coefficient at an exponent tuple: the function at the zero tuple and zero elsewhere. -/
def coefficientValue (ν : Space m) : ComplexSpace n → ℂ := fun w => if ν = 0 then L.value w else 0

theorem array_coeff (sign : Bool) (ν : Space m) :
    (L.array m sign).coeff (exponentOfCoordinates m ν) = if ν = 0 then L.ordinaryGerm else 0 :=
  coeff_constantHom_exponent' n m L.ordinaryGerm ν

/-- The constant tree of the germ: the single child `0` at every prefix. -/
def tree (m : ℕ) : PacketTree m n b where
  children := fun _ _ _ => {0}
  children_left_finite := fun _ _ _ _ => (Set.finite_singleton 0).subset Set.inter_subset_left
  array := L.array m
  absent_leaf := fun sign ν i hν => by
    have h0 : ν ≠ 0 := by
      intro h
      exact hν (by simp [h])
    rw [L.array_coeff sign ν]
    exact ite_eq_right h0

theorem coefficientValue_analytic (ν : Space m) : AnalyticOnNhd ℂ (L.coefficientValue ν) L.domain := by
  by_cases hν : ν = 0
  · have same : L.coefficientValue ν = L.value := by
      funext w
      simp only [coefficientValue, hν, ↓reduceIte]
    rw [same]
    exact L.analytic
  · have same : L.coefficientValue ν = fun _ => 0 := by
      funext w
      simp only [coefficientValue, hν, ↓reduceIte]
    rw [same]
    exact analyticOnNhd_const

theorem coefficientValue_germ (sign : Bool) (ν : Space m) :
    ((fun t : Space n => L.coefficientValue ν (fun i => (t i : ℂ))) : Germ (𝓝 b) ℂ) =
      (((L.array m sign).coeff (exponentOfCoordinates m ν) : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) := by
  rw [L.array_coeff sign ν]
  by_cases hν : ν = 0
  · rw [ite_eq_left hν]
    have same : (fun t : Space n => L.coefficientValue ν (fun i => (t i : ℂ))) =
        fun t => L.value (fun i => (t i : ℂ)) := by
      funext t
      simp only [coefficientValue, hν, ↓reduceIte]
    rw [same]
    exact Germ.coe_eq.mpr L.germ
  · rw [ite_eq_right hν]
    have same : (fun t : Space n => L.coefficientValue ν (fun i => (t i : ℂ))) = fun _ => 0 := by
      funext t
      simp only [coefficientValue, hν, ↓reduceIte]
    rw [same]
    rfl

/-- The terminal coefficients: the function at the zero exponent tuple and zero elsewhere, on the domain. -/
def coefficient (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b ((L.array m sign).coeff (exponentOfCoordinates m ν)) where
  domain := L.domain
  domain_open := L.domain_open
  contains_germ := L.ball (Metric.mem_closedBall_self (mul_pos two_pos L.radius_pos).le)
  value := L.coefficientValue ν
  analytic := L.coefficientValue_analytic ν
  coefficient_germ := L.coefficientValue_germ sign ν

variable (K : PacketCore Tag F n b)

/-- The raw function at a label, on the representatives of `K` cut to the points with ordinary part in the domain. -/
def raw (sign : Bool) (α : PacketLabel m) : LiftedFunction Tag (n + k) where
  Representative := (K.raw sign α).Representative
  tag := (K.raw sign α).tag
  domain := fun r => (K.raw sign α).domain r ∩ L.cut k
  domain_open := fun r => ((K.raw sign α).domain_open r).inter (L.cut_open k)
  value := fun _ => L.leafValue k α
  smooth := fun _ => (L.leafValue_smooth k α).mono inter_subset_right
  overlap := fun _ _ _ _ _ => rfl

/-- The central function, on the central representatives of `K` cut to the points with ordinary part in the
domain. -/
def central : LiftedFunction Tag (n + k) where
  Representative := K.central.Representative
  tag := K.central.tag
  domain := fun r => K.central.domain r ∩ L.cut k
  domain_open := fun r => (K.central.domain_open r).inter (L.cut_open k)
  value := fun _ => L.ordinaryValue k
  smooth := fun _ => (L.ordinaryValue_smooth k).mono inter_subset_right
  overlap := fun _ _ _ _ _ => rfl

/-- The raw atlas. -/
def atlas : PacketAtlas Tag F n b where
  tree := L.tree m
  raw := L.raw K
  raw_independent := fun _ α _ x y _ _ hord _ => L.leafValue_independent k α x y hord
  central := L.central K
  central_holomorphic := fun _ => (L.ordinaryValue_analytic k).mono inter_subset_right
  root_coverage := fun sign r x hx =>
    (K.root_coverage sign r x hx.1).map fun s => ⟨s.representative, ⟨s.contains, hx.2⟩, s.same_lift⟩
  root_identity := fun _ _ x _ _ => by
    change L.leafValue k (PacketLabel.root m) x = L.ordinaryValue k x
    exact L.leafValue_root k x
  coefficient := L.coefficient
  terminal_identity := fun _ _ _ _ _ _ => rfl
  absent_raw := fun _ i α a ha _ x _ => L.leafValue_child k i α a ha x

theorem real_analytic_value : AnalyticOnNhd ℝ (fun x : Space (n + k) => L.value (realOrdinaryMap n k x))
    {x | realOrdinaryMap n k x ∈ L.domain} := fun x hx =>
  ((L.analytic _ hx).restrictScalars (𝕜 := ℝ)).comp ((realOrdinaryMap n k).analyticAt x)

/-- The core of the function on the frame of `K`, when the real room of `K` has its ordinary part in the domain. -/
def core (inside : ∀ x ∈ K.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain) : PacketCore Tag F n b :=
  { K with
    toPacketAtlas := L.atlas K
    realCentral := fun x hx =>
      ⟨(K.realCentral x hx).representative, ⟨(K.realCentral x hx).contains, inside x hx⟩,
        (K.realCentral x hx).same_lift⟩
    realRawRoot := fun sign x hx =>
      (K.realRawRoot sign x hx).map fun r => ⟨r.representative, ⟨r.contains, inside x hx⟩, r.same_lift⟩
    realFunction := fun x => L.value (realOrdinaryMap n k x)
    realFunction_analytic := fun x hx => L.real_analytic_value x (inside x hx)
    realFunction_identity := fun _ _ => rfl
    transitionDomains := derivTransitionLists K ItemDomainLists.empty (L.tree m)
    labelDomains := derivLabelLists K ItemDomainLists.empty
    useDomains := derivUseLists K ItemDomainLists.empty
    transitionDomains_nhds := (derivItemLists_nhds K ItemDomainLists.empty (L.tree m)).1
    labelDomains_nhds := derivLabelLists_nhds K ItemDomainLists.empty
    useDomains_nhds := (derivItemLists_nhds K ItemDomainLists.empty (L.tree m)).2
    transitionDomains_open := (derivItemLists_open K ItemDomainLists.empty (L.tree m)).1
    labelDomains_open := derivLabelLists_open K ItemDomainLists.empty
    useDomains_open := (derivItemLists_open K ItemDomainLists.empty (L.tree m)).2
    transitionDomains_budget := derivTransitionLists_budget K ItemDomainLists.empty (L.tree m) }

end Datum

#print axioms Datum.tree
#print axioms Datum.atlas
#print axioms Datum.core

end Hilbert16.CleanRoom.OrdinaryAnalytic
