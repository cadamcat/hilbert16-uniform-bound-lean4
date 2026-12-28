import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductTree
/-!
# Actual finite raw product coefficients

At a fixed output prefix the complete reachable collision fiber selects a
finite sum of products of original raw functions. These functions retain
their original determinations, local rooms and independent-coordinate jets.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {b : Space n}

def rawProductFiberFinset (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) : Finset (Space d.val × Space d.val) :=
  (finite_rawPrefixProductFiber A.tree B.tree sign (Nat.le_of_lt_succ d.isLt) μ).toFinset

abbrev RawProductIndex (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) := ↥(rawProductFiberFinset A B sign d μ)

/-- Every original raw factor is selected at one common determination.
Source: 04-calculus.tex:95–109,245–268,280–313. -/
structure RawProductRepresentative (A B : RawCoefficientFamily Tag m n k b)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) where
  lift : Tag
  left : ∀ p : RawProductIndex A B sign d μ, (A.raw sign ⟨d, p.val.1⟩).Representative
  right : ∀ p : RawProductIndex A B sign d μ, (B.raw sign ⟨d, p.val.2⟩).Representative
  left_lift : ∀ p, (A.raw sign ⟨d, p.val.1⟩).tag (left p) = lift
  right_lift : ∀ p, (B.raw sign ⟨d, p.val.2⟩).tag (right p) = lift

namespace RawProductRepresentative

variable {A B : RawCoefficientFamily Tag m n k b} {sign : Bool}
  {d : Fin (m + 1)} {μ : Space d.val} (R : RawProductRepresentative A B sign d μ)

def domain : Set (ComplexSpace (n + k)) :=
  ⋂ p : RawProductIndex A B sign d μ,
    (A.raw sign ⟨d, p.val.1⟩).domain (R.left p) ∩
      (B.raw sign ⟨d, p.val.2⟩).domain (R.right p)

theorem mem_domain (x : ComplexSpace (n + k)) :
    x ∈ R.domain ↔ ∀ p : RawProductIndex A B sign d μ,
      x ∈ (A.raw sign ⟨d, p.val.1⟩).domain (R.left p) ∧
        x ∈ (B.raw sign ⟨d, p.val.2⟩).domain (R.right p) := by
  simp only [domain, Set.mem_iInter, Set.mem_inter_iff]

theorem domain_open : IsOpen R.domain :=
  isOpen_iInter_of_finite fun p =>
    ((A.raw sign ⟨d, p.val.1⟩).domain_open (R.left p)).inter
      ((B.raw sign ⟨d, p.val.2⟩).domain_open (R.right p))

/-- A finite actual sum on all reachable raw prefix pairs. -/
def value (x : ComplexSpace (n + k)) : ℂ :=
  ∑ p : RawProductIndex A B sign d μ,
    (A.raw sign ⟨d, p.val.1⟩).value (R.left p) x *
      (B.raw sign ⟨d, p.val.2⟩).value (R.right p) x

theorem smooth : ContDiffOn ℝ (⊤ : ℕ∞) R.value R.domain := by
  classical
  apply ContDiffOn.sum
  intro p _
  exact (((A.raw sign ⟨d, p.val.1⟩).smooth (R.left p)).mono
    (fun x hx => ((R.mem_domain x).mp hx p).1)).mul
      (((B.raw sign ⟨d, p.val.2⟩).smooth (R.right p)).mono
        (fun x hx => ((R.mem_domain x).mp hx p).2))

theorem overlap (S : RawProductRepresentative A B sign d μ) (htag : R.lift = S.lift) :
    Set.EqOn R.value S.value (R.domain ∩ S.domain) := by
  classical
  intro x hx
  apply Finset.sum_congr rfl
  intro p _
  have hr := (R.mem_domain x).mp hx.1 p
  have hs := (S.mem_domain x).mp hx.2 p
  apply congrArg₂ (· * ·)
  · exact (A.raw sign ⟨d, p.val.1⟩).overlap (R.left p) (S.left p)
      ((R.left_lift p).trans (htag.trans (S.left_lift p).symm)) ⟨hr.1, hs.1⟩
  · exact (B.raw sign ⟨d, p.val.2⟩).overlap (R.right p) (S.right p)
      ((R.right_lift p).trans (htag.trans (S.right_lift p).symm)) ⟨hr.2, hs.2⟩

end RawProductRepresentative

/-- The fixed actual coefficient function, before any path is chosen. -/
def liftedRawProduct (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) : LiftedFunction Tag (n + k) where
  Representative := RawProductRepresentative A B sign d μ
  tag := RawProductRepresentative.lift
  domain := RawProductRepresentative.domain
  domain_open := RawProductRepresentative.domain_open
  value := RawProductRepresentative.value
  smooth := RawProductRepresentative.smooth
  overlap := fun R S h => R.overlap S h

/-- Original point samples supply actual local coverage of the output. -/
def rawProductRepresentativeAt (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (lift : Tag) (x : ComplexSpace (n + k))
    (left : ∀ p : RawProductIndex A B sign d μ,
      RepresentativeAt (A.raw sign ⟨d, p.val.1⟩) lift x)
    (right : ∀ p : RawProductIndex A B sign d μ,
      RepresentativeAt (B.raw sign ⟨d, p.val.2⟩) lift x) :
    RepresentativeAt (liftedRawProduct A B sign d μ) lift x := by
  let R : RawProductRepresentative A B sign d μ := {
    lift := lift
    left := fun p => (left p).representative
    right := fun p => (right p).representative
    left_lift := fun p => (left p).same_lift
    right_lift := fun p => (right p).same_lift }
  exact ⟨R, (R.mem_domain x).mpr (fun p => ⟨(left p).contains, (right p).contains⟩), rfl⟩

theorem rawProductRepresentativeAt_value (A B : RawCoefficientFamily Tag m n k b)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) (lift : Tag)
    (x : ComplexSpace (n + k))
    (left : ∀ p : RawProductIndex A B sign d μ,
      RepresentativeAt (A.raw sign ⟨d, p.val.1⟩) lift x)
    (right : ∀ p : RawProductIndex A B sign d μ,
      RepresentativeAt (B.raw sign ⟨d, p.val.2⟩) lift x) :
    (rawProductRepresentativeAt A B sign d μ lift x left right).value =
      ∑ p : RawProductIndex A B sign d μ, (left p).value * (right p).value := rfl

/-- Independence from discarded coordinates is preserved on the actual
finite intersection of original rooms. -/
theorem liftedRawProduct_independent (A B : RawCoefficientFamily Tag m n k b)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) (node : Fin k → ℕ)
    (hleft : ∀ p : RawProductIndex A B sign d μ,
      (A.raw sign ⟨d, p.val.1⟩).IndependentBefore node d.val)
    (hright : ∀ p : RawProductIndex A B sign d μ,
      (B.raw sign ⟨d, p.val.2⟩).IndependentBefore node d.val) :
    (liftedRawProduct A B sign d μ).IndependentBefore node d.val := by
  classical
  intro R x y hx hy hord hfree
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg₂ (· * ·)
    (hleft p (R.left p) x y ((R.mem_domain x).mp hx p).1
      ((R.mem_domain y).mp hy p).1 hord hfree)
    (hright p (R.right p) x y ((R.mem_domain x).mp hx p).2
      ((R.mem_domain y).mp hy p).2 hord hfree)

/-- Missing product children have an empty raw collision fiber, hence
the fixed raw function vanishes independently of any leaf cancellation. -/
theorem liftedRawProduct_absent (A B : RawCoefficientFamily Tag m n k b)
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (ha : a ∉ rawProductChildren A.tree B.tree sign j α)
    (R : (liftedRawProduct A B sign (PacketLabel.child j α a).1 (Fin.snoc α a)).Representative)
    (x : ComplexSpace (n + k)) :
    (liftedRawProduct A B sign (PacketLabel.child j α a).1 (Fin.snoc α a)).value R x = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro p _
  have hp : p.val ∈ rawPrefixProductFiber A.tree B.tree sign (by omega) (Fin.snoc α a) := by
    exact (finite_rawPrefixProductFiber A.tree B.tree sign
      (show j.val + 1 ≤ m by omega) (Fin.snoc α a)).mem_toFinset.mp p.property
  exact False.elim (ha (rawProductChild_of_prefixFiber A.tree B.tree sign j α a hp))

/-- Old evaluations on a common domain produce every ambient jet of
the fixed raw coefficient, before substituting the path.
Source: 04-calculus.tex:95–109,295–313. -/
def rawProductEvaluation (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (D : Set ℂ) (input : ℂ → ComplexSpace (n + k))
    (lift : Tag)
    (left : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (A.raw sign ⟨d, p.val.1⟩) D input)
    (right : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (B.raw sign ⟨d, p.val.2⟩) D input)
    (hleft : ∀ p, (left p).lift = lift) (hright : ∀ p, (right p).lift = lift) :
    LiftedEvaluation (liftedRawProduct A B sign d μ) D input := by
  classical
  apply evaluationOfLocalCoverage _ D input lift
  intro z hz
  choose WL rL hWL hzL htL hcL using fun p => (left p).locally_represented z hz
  choose WR rR hWR hzR htR hcR using fun p => (right p).locally_represented z hz
  let R : RawProductRepresentative A B sign d μ := {
    lift := lift
    left := rL
    right := rR
    left_lift := fun p => (htL p).trans (hleft p)
    right_lift := fun p => (htR p).trans (hright p) }
  refine ⟨(⋂ p, WL p) ∩ ⋂ p, WR p, R,
    (isOpen_iInter_of_finite hWL).inter (isOpen_iInter_of_finite hWR), ?_, rfl, ?_⟩
  · exact ⟨Set.mem_iInter.mpr hzL, Set.mem_iInter.mpr hzR⟩
  · intro w hw
    apply (R.mem_domain _).mpr
    intro p
    exact ⟨(hcL p w ⟨Set.mem_iInter.mp hw.1.1 p, hw.2⟩).1,
      (hcR p w ⟨Set.mem_iInter.mp hw.1.2 p, hw.2⟩).1⟩

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.RawProductRepresentative.smooth
#print axioms Hilbert16.PacketCalculus.RawProductRepresentative.overlap
#print axioms Hilbert16.PacketCalculus.liftedRawProduct
#print axioms Hilbert16.PacketCalculus.rawProductRepresentativeAt
#print axioms Hilbert16.PacketCalculus.liftedRawProduct_independent
#print axioms Hilbert16.PacketCalculus.liftedRawProduct_absent
#print axioms Hilbert16.PacketCalculus.rawProductEvaluation
