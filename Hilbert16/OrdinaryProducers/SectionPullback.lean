import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Composition
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Zero-section pullback of an ordinary packet atlas

Inserting a zero in the last ordinary coordinate pulls every raw function,
terminal coefficient, and formal ordinary germ back to the lower-dimensional
room. The free coordinates and the raw child sets stay unchanged.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-- Insert the ordinary zero while retaining every independent free input.
Source: `05-elimination.tex:724–735`. -/
def sectionInputPoint {n k : ℕ} (x : Space (n + k)) : Space ((n + 1) + k) :=
  Fin.append (Fin.snoc (sourceBlock (n := n) (p := k) x) 0)
    (unknownBlock (n := n) (p := k) x)

/-- The zero-section input map, before derivative-coordinate selection.
Source: `04-calculus.tex:1089–1105`; `05-elimination.tex:724–735`. -/
def sectionInputMap {n k : ℕ} : Space (n + k) →L[ℝ] Space ((n + 1) + k) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun i => Fin.lastCases 0 (fun j => ContinuousLinearMap.proj (Fin.castAdd k j)) i)
    (fun j => ContinuousLinearMap.proj (Fin.natAdd n j)))

theorem sectionInputMap_apply {n k : ℕ} (x : Space (n + k)) :
    sectionInputMap x = sectionInputPoint x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [sectionInputMap, sectionInputPoint]
    · simp [sectionInputMap, sectionInputPoint, sourceBlock]
  · simp [sectionInputMap, sectionInputPoint, unknownBlock]

/-- The ordinary inclusion that appends a zero coordinate. -/
def ordinaryZeroSection (n : ℕ) : Space n →L[ℝ] Space (n + 1) :=
  ContinuousLinearMap.pi fun i : Fin (n + 1) =>
    Fin.lastCases (0 : Space n →L[ℝ] ℝ) (fun j => ContinuousLinearMap.proj j) i

/-- The same inclusion on complex ordinary space. -/
def complexOrdinarySection (n : ℕ) : ComplexSpace n →L[ℂ] ComplexSpace (n + 1) :=
  ContinuousLinearMap.pi fun i : Fin (n + 1) =>
    Fin.lastCases (0 : ComplexSpace n →L[ℂ] ℂ) (fun j => ContinuousLinearMap.proj j) i

/-- Insert a zero last ordinary coordinate and retain every free coordinate. -/
def complexZeroSection (n k : ℕ) :
    ComplexSpace (n + k) →L[ℂ] ComplexSpace ((n + 1) + k) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun i => Fin.lastCases (0 : ComplexSpace (n + k) →L[ℂ] ℂ)
      (fun j => ContinuousLinearMap.proj (Fin.castAdd k j)) i)
    (fun j => ContinuousLinearMap.proj (Fin.natAdd n j)))

theorem ordinaryZeroSection_apply (n : ℕ) (x : Space n) :
    ordinaryZeroSection n x = Fin.snoc x 0 := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [ordinaryZeroSection, Fin.snoc]
  · simp [ordinaryZeroSection, Fin.snoc]

theorem complexOrdinarySection_apply (n : ℕ) (x : ComplexSpace n) :
    complexOrdinarySection n x = Fin.snoc x 0 := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [complexOrdinarySection, Fin.snoc]
  · simp [complexOrdinarySection, Fin.snoc]

theorem complexOrdinarySection_ofReal (n : ℕ) (t : Space n) :
    complexOrdinarySection n (fun j => (t j : ℂ)) =
      fun j => (ordinaryZeroSection n t j : ℂ) := by
  funext j
  rw [complexOrdinarySection_apply, ordinaryZeroSection_apply]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [Fin.snoc]
  · simp [Fin.snoc]

theorem ordinaryZeroSection_zero (n : ℕ) : ordinaryZeroSection n 0 = 0 := by
  rw [ordinaryZeroSection_apply]
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snoc]

theorem complexZeroSection_apply (n k : ℕ) (x : ComplexSpace (n + k)) :
    complexZeroSection n k x =
      Fin.append (Fin.snoc (fun j => x (Fin.castAdd k j)) 0)
        (fun j => x (Fin.natAdd n j)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [complexZeroSection, Fin.snoc]
    · simp [complexZeroSection, Fin.snoc]
  · simp [complexZeroSection]

theorem complexZeroSection_sectionInput (n k : ℕ) (x : Space (n + k)) :
    complexZeroSection n k (fun j => (x j : ℂ)) =
      fun j => ((sectionInputMap (n := n) (k := k) x) j : ℂ) := by
  funext i
  rw [complexZeroSection_apply, sectionInputMap_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [sectionInputPoint, Fin.snoc]
    · simp [sectionInputPoint, sourceBlock, Fin.snoc]
  · simp [sectionInputPoint, unknownBlock]

theorem complexZeroSection_ordinary (n k : ℕ) (x : ComplexSpace (n + k))
    (j : Fin (n + 1)) :
    complexZeroSection n k x (Fin.castAdd k j) =
      complexOrdinarySection n (fun i => x (Fin.castAdd k i)) j := by
  rw [complexZeroSection_apply, complexOrdinarySection_apply]
  simp [Fin.append, Fin.snoc]

/-- Pull a coefficient array back along the ordinary zero section.
Vanishing coefficients stay zero, so prefix support only shrinks. -/
def pullbackCoefficientArray {n : ℕ}
    (A : Retest.CoefficientArray m (ComplexOrdinaryGerm (0 : Space (n + 1)))) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm (0 : Space n)) where
  coeff ν := ComplexOrdinaryGerm.pullback (ordinaryZeroSection n)
    ((ordinaryZeroSection n).analyticAt 0) (ordinaryZeroSection_zero n) (A.coeff ν)
  prefixLeftFinite := by
    refine Retest.PrefixLeftFinite.mono A.prefixLeftFinite ?_
    intro ν hν
    simp only [Function.mem_support] at hν ⊢
    intro hz
    apply hν
    rw [hz]
    exact RingHom.map_zero _

theorem pullbackCoefficientArray_coeff {n : ℕ}
    (A : Retest.CoefficientArray m (ComplexOrdinaryGerm (0 : Space (n + 1))))
    (ν : Retest.FlagExponent m) :
    (pullbackCoefficientArray A).coeff ν =
      ComplexOrdinaryGerm.pullback (ordinaryZeroSection n)
        ((ordinaryZeroSection n).analyticAt 0) (ordinaryZeroSection_zero n)
        (A.coeff ν) := rfl

/-- The raw child sets are unchanged. Every formal coefficient is the
ordinary-section pullback of the old coefficient. -/
def pullbackTree {n : ℕ} (T : PacketTree m (n + 1) 0) : PacketTree m n 0 where
  children := T.children
  children_left_finite := T.children_left_finite
  array sign := pullbackCoefficientArray (T.array sign)
  absent_leaf := by
    intro sign ν j hmiss
    have hzero := T.absent_leaf sign ν j hmiss
    rw [pullbackCoefficientArray_coeff, hzero]
    exact RingHom.map_zero _

theorem pullbackTree_coeff {n : ℕ} (T : PacketTree m (n + 1) 0)
    (sign : Bool) (ν : Retest.FlagExponent m) :
    ((pullbackTree T).array sign).coeff ν =
      ComplexOrdinaryGerm.pullback (ordinaryZeroSection n)
        ((ordinaryZeroSection n).analyticAt 0) (ordinaryZeroSection_zero n)
        ((T.array sign).coeff ν) := rfl

theorem pullbackTree_positive {n : ℕ} {T : PacketTree m (n + 1) 0}
    (h : T.array.IsPositive) : (pullbackTree T).array.IsPositive := by
  intro sign ν hν
  rw [pullbackTree_coeff, h sign ν hν]
  exact RingHom.map_zero _

/-- The terminal coefficient, evaluated on the zero section. -/
def pullbackOrdinaryCoefficient {n : ℕ}
    {c : ComplexOrdinaryGerm (0 : Space (n + 1))}
    (C : OrdinaryCoefficient (n + 1) 0 c) :
    OrdinaryCoefficient n 0
      (ComplexOrdinaryGerm.pullback (ordinaryZeroSection n)
        ((ordinaryZeroSection n).analyticAt 0) (ordinaryZeroSection_zero n) c) where
  domain := complexOrdinarySection n ⁻¹' C.domain
  domain_open := C.domain_open.preimage (complexOrdinarySection n).continuous
  contains_germ := by
    show complexOrdinarySection n (fun j => ((0 : Space n) j : ℂ)) ∈ C.domain
    rw [complexOrdinarySection_ofReal, ordinaryZeroSection_zero]
    simpa using C.contains_germ
  value := fun z => C.value (complexOrdinarySection n z)
  analytic :=
    C.analytic.comp ((complexOrdinarySection n).analyticOnNhd _)
      (Set.mapsTo_preimage (complexOrdinarySection n) C.domain)
  coefficient_germ := by
    have ht : Tendsto (ordinaryZeroSection n) (𝓝 (0 : Space n))
        (𝓝 (0 : Space (n + 1))) :=
      (ordinaryZeroSection_zero n) ▸
        ((ordinaryZeroSection n).analyticAt 0).continuousAt
    have hval :
        (ComplexOrdinaryGerm.pullback (ordinaryZeroSection n)
          ((ordinaryZeroSection n).analyticAt 0) (ordinaryZeroSection_zero n) c).val =
        c.val.compTendsto (ordinaryZeroSection n) ht := rfl
    rw [hval]
    have hc : c.val =
        (fun s : Space (n + 1) => C.value (fun j => (s j : ℂ)) : Germ (𝓝 (0 : Space (n + 1))) ℂ) :=
      C.coefficient_germ.symm
    rw [hc, Germ.coe_compTendsto]
    apply Germ.coe_eq.mpr
    refine Filter.EventuallyEq.of_eq ?_
    funext t
    simp [Function.comp_apply, complexOrdinarySection_ofReal]

theorem linearPullback_independent
    (Lraw : LiftedFunction Tag ((n + 1) + k))
    (node : Fin k → ℕ) (depth : ℕ)
    (hind : Lraw.IndependentBefore node depth) :
    (Lraw.linearPullback (complexZeroSection n k)).IndependentBefore node depth := by
  intro r x y hx hy hord hfree
  have hx' : complexZeroSection n k x ∈ Lraw.domain r := hx
  have hy' : complexZeroSection n k y ∈ Lraw.domain r := hy
  have hvalue := hind r (complexZeroSection n k x) (complexZeroSection n k y) hx' hy'
    (by
      intro j
      rw [complexZeroSection_ordinary, complexZeroSection_ordinary]
      exact congrArg (fun z => complexOrdinarySection n z j) (funext hord))
    (by
      intro j hj
      rw [complexZeroSection_apply, complexZeroSection_apply]
      simp [Fin.append]
      exact hfree j hj)
  simpa [LiftedFunction.linearPullback] using hvalue

/-- Pull the whole raw atlas back along the zero section. -/
def pullbackAtlas (A : PacketAtlas Tag F (n + 1) 0) : PacketAtlas Tag F n 0 where
  tree := pullbackTree A.tree
  raw sign α := (A.raw sign α).linearPullback (complexZeroSection n k)
  raw_independent := by
    intro sign α
    exact linearPullback_independent (A.raw sign α) _ _ (A.raw_independent sign α)
  central := A.central.linearPullback (complexZeroSection n k)
  central_holomorphic := by
    intro r
    exact (A.central_holomorphic r).comp
      ((complexZeroSection n k).analyticOnNhd _)
      (Set.mapsTo_preimage (complexZeroSection n k) (A.central.domain r))
  root_coverage := by
    intro sign r x hx
    obtain ⟨s⟩ := A.root_coverage sign r (complexZeroSection n k x) hx
    exact ⟨{
      representative := s.representative
      contains := s.contains
      same_lift := s.same_lift
    }⟩
  root_identity := by
    intro sign lift x r s
    suffices (A.raw sign (PacketLabel.root m)).value r.representative
        (complexZeroSection n k x) =
        A.central.value s.representative (complexZeroSection n k x) by
      simpa [RepresentativeAt.value, LiftedFunction.linearPullback] using this
    exact A.root_identity sign lift (complexZeroSection n k x)
      { representative := r.representative
        contains := r.contains
        same_lift := r.same_lift }
      { representative := s.representative
        contains := s.contains
        same_lift := s.same_lift }
  coefficient sign ν := pullbackOrdinaryCoefficient (A.coefficient sign ν)
  terminal_identity := by
    intro sign ν r x hx hdom
    have hsec : (fun j => complexZeroSection n k x (Fin.castAdd k j)) ∈
        (A.coefficient sign ν).domain := by
      have hord := complexZeroSection_ordinary (n := n) (k := k) x
      have hdom' : complexOrdinarySection n (fun j => x (Fin.castAdd k j)) ∈
          (A.coefficient sign ν).domain := hdom
      rw [show (fun j => complexZeroSection n k x (Fin.castAdd k j)) =
          complexOrdinarySection n (fun i => x (Fin.castAdd k i)) from
        funext hord]
      exact hdom'
    have hfun : (fun j => complexZeroSection n k x (Fin.castAdd k j)) =
        complexOrdinarySection n (fun i => x (Fin.castAdd k i)) :=
      funext (complexZeroSection_ordinary (n := n) (k := k) x)
    have hterm := A.terminal_identity sign ν r (complexZeroSection n k x) hx hsec
    rw [hfun] at hterm
    simpa [LiftedFunction.linearPullback, pullbackOrdinaryCoefficient] using hterm
  absent_raw := by
    intro sign j α a ha r x hx
    have hzero := A.absent_raw sign j α a ha r (complexZeroSection n k x) hx
    simpa [LiftedFunction.linearPullback] using hzero

theorem pullbackAtlas_raw (A : PacketAtlas Tag F (n + 1) 0) (sign : Bool)
    (α : PacketLabel m) :
    (pullbackAtlas A).raw sign α =
      (A.raw sign α).linearPullback (complexZeroSection n k) := rfl

theorem pullbackAtlas_central (A : PacketAtlas Tag F (n + 1) 0) :
    (pullbackAtlas A).central = A.central.linearPullback (complexZeroSection n k) := rfl

#print axioms ordinaryZeroSection_apply
#print axioms complexZeroSection_sectionInput
#print axioms pullbackTree_coeff
#print axioms pullbackTree_positive
#print axioms pullbackOrdinaryCoefficient
#print axioms linearPullback_independent
#print axioms pullbackAtlas
#print axioms pullbackAtlas_raw

end Hilbert16.OrdinaryProducers
