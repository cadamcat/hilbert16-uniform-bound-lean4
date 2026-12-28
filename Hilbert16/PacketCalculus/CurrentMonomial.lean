import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.TriangularAnalytic
/-!
# Lifted current monomials

Finite intersections of the original logarithm and background rooms give
actual independent-coordinate representatives of the current monomial.
Their retained tags identify the representatives on every overlap.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One common determination of all current logarithms and backgrounds.
The domains are inherited from the original packet, before any test.
Source: 04-calculus.tex:90–109,141–158,315–354. -/
structure CurrentRoom (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m) where
  lift : Tag
  logarithm : ∀ i, (C.logarithm sign band i).Representative
  background : ∀ i, (C.background sign band i).Representative
  logarithm_lift : ∀ i, (C.logarithm sign band i).tag (logarithm i) = lift
  background_lift : ∀ i, (C.background sign band i).tag (background i) = lift

namespace CurrentRoom

variable {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}

def domain (R : CurrentRoom C sign band) : Set (ComplexSpace (n + k)) :=
  (⋂ i, (C.logarithm sign band i).domain (R.logarithm i)) ∩
    ⋂ i, (C.background sign band i).domain (R.background i)

theorem domain_open (R : CurrentRoom C sign band) : IsOpen R.domain :=
  (isOpen_iInter_of_finite fun i => (C.logarithm sign band i).domain_open _).inter
    (isOpen_iInter_of_finite fun i => (C.background sign band i).domain_open _)

@[simp] theorem mem_domain (R : CurrentRoom C sign band) (x : ComplexSpace (n + k)) :
    x ∈ R.domain ↔
      (∀ i, x ∈ (C.logarithm sign band i).domain (R.logarithm i)) ∧
        ∀ i, x ∈ (C.background sign band i).domain (R.background i) := by
  simp only [domain, mem_inter_iff, mem_iInter]

def logarithmAt (R : CurrentRoom C sign band) (x : ComplexSpace (n + k))
    (hx : x ∈ R.domain) (i : Fin m) :
    RepresentativeAt (C.logarithm sign band i) R.lift x :=
  ⟨R.logarithm i, (R.mem_domain x).mp hx |>.1 i, R.logarithm_lift i⟩

def backgroundAt (R : CurrentRoom C sign band) (x : ComplexSpace (n + k))
    (hx : x ∈ R.domain) (i : Fin m) :
    RepresentativeAt (C.background sign band i) R.lift x :=
  ⟨R.background i, (R.mem_domain x).mp hx |>.2 i, R.background_lift i⟩

/-- The common room retains the original triangular identities pointwise. -/
theorem flag_equations (R : CurrentRoom C sign band) (x : ComplexSpace (n + k))
    (hx : x ∈ R.domain) :
    (∀ l, Complex.exp ((C.logarithm sign band (F.freeNode l)).value
      (R.logarithm (F.freeNode l)) x) = x (Fin.natAdd n l)) ∧
    ∀ i, i ∉ Set.range F.freeNode →
      (C.logarithm sign band i).value (R.logarithm i) x =
        (∑ l, (F.coefficient i l : ℂ) *
          Complex.exp ((C.logarithm sign band l).value (R.logarithm l) x)) +
            (C.background sign band i).value (R.background i) x :=
  C.flag_identity sign band R.lift x (R.logarithmAt x hx) (R.backgroundAt x hx)

/-- Actual first-band scales are holomorphic on the common original room.
Source: 04-calculus.tex:141–158,315–336. -/
theorem first_scales_analytic (R : CurrentRoom C sign C.firstBand) (i : Fin m) :
    AnalyticOnNhd ℂ (fun x =>
      Complex.exp ((C.logarithm sign C.firstBand i).value (R.logarithm i) x)) R.domain := by
  apply triangular_scales_analytic R.domain R.domain_open
    (fun i => (C.logarithm sign C.firstBand i).value (R.logarithm i))
    (fun i => (C.background sign C.firstBand i).value (R.background i))
  · intro l
    exact (first_background_analytic C sign l (R.background l)).mono
      (fun x hx => ((R.mem_domain x).mp hx).2 l)
  · intro l x hx
    exact (R.flag_equations x hx).1 l
  · intro l hl x hx
    exact (R.flag_equations x hx).2 l hl

/-- The actual current monomial uses all rates at this retained background. -/
def monomialValue (R : CurrentRoom C sign band) (γ : Space m)
    (x : ComplexSpace (n + k)) : ℂ :=
  Complex.exp (-∑ i, (γ i : ℂ) *
    Complex.exp ((C.logarithm sign band i).value (R.logarithm i) x))

theorem monomial_smooth (R : CurrentRoom C sign band) (γ : Space m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (R.monomialValue γ) R.domain := by
  apply ContDiffOn.cexp
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro i _
  exact contDiffOn_const.mul
    (((C.logarithm sign band i).smooth (R.logarithm i)).mono
      (fun x hx => ((R.mem_domain x).mp hx).1 i)).cexp

theorem first_monomial_analytic (R : CurrentRoom C sign C.firstBand) (γ : Space m) :
    AnalyticOnNhd ℂ (R.monomialValue γ) R.domain := by
  intro x hx
  apply AnalyticAt.cexp'
  apply AnalyticAt.neg
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul (R.first_scales_analytic i x hx)

/-- Matching retained tags give exact common-room monomial identities. -/
theorem monomial_overlap (R S : CurrentRoom C sign band) (h : R.lift = S.lift)
    (γ : Space m) : Set.EqOn (R.monomialValue γ) (S.monomialValue γ)
      (R.domain ∩ S.domain) := by
  intro x hx
  apply congrArg Complex.exp
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply congrArg Complex.exp
  exact (C.logarithm sign band i).overlap (R.logarithm i) (S.logarithm i)
    ((R.logarithm_lift i).trans (h.trans (S.logarithm_lift i).symm))
    ⟨((R.mem_domain x).mp hx.1).1 i, ((S.mem_domain x).mp hx.2).1 i⟩

end CurrentRoom

/-- A fixed actual lifted current monomial, with the original primitive tags
and no choice of a path or finite truncation. Source: 04-calculus.tex:315–354. -/
def currentMonomial (C : PacketCore Tag F n b) (γ : Space m) :
    LiftedFunction Tag (n + k) where
  Representative := CurrentRoom C true C.firstBand
  tag := CurrentRoom.lift
  domain := CurrentRoom.domain
  domain_open := CurrentRoom.domain_open
  value := fun R => R.monomialValue γ
  smooth := fun R => R.monomial_smooth γ
  overlap := fun R S h => R.monomial_overlap S h γ

theorem currentMonomial_holomorphic (C : PacketCore Tag F n b) (γ : Space m)
    (R : (currentMonomial C γ).Representative) :
    AnalyticOnNhd ℂ ((currentMonomial C γ).value R) ((currentMonomial C γ).domain R) :=
  R.first_monomial_analytic γ

/-- Every original real point supplies a genuine common room. -/
def realCurrentRoom (C : PacketCore Tag F n b) (x : Space (n + k))
    (hx : x ∈ C.realDomain) : CurrentRoom C true C.firstBand where
  lift := C.realLift x
  logarithm := fun i => (C.realLogarithm x hx i).representative
  background := fun i => (C.realBackground x hx i).representative
  logarithm_lift := fun i => (C.realLogarithm x hx i).same_lift
  background_lift := fun i => (C.realBackground x hx i).same_lift

theorem realCurrentRoom_contains (C : PacketCore Tag F n b) (x : Space (n + k))
    (hx : x ∈ C.realDomain) : (fun j => (x j : ℂ)) ∈ (realCurrentRoom C x hx).domain := by
  rw [CurrentRoom.mem_domain]
  exact ⟨fun i => (C.realLogarithm x hx i).contains,
    fun i => (C.realBackground x hx i).contains⟩

def realMonomialAt (C : PacketCore Tag F n b) (γ : Space m) (x : Space (n + k))
    (hx : x ∈ C.realDomain) :
    RepresentativeAt (currentMonomial C γ) (C.realLift x) (fun j => (x j : ℂ)) :=
  ⟨realCurrentRoom C x hx, realCurrentRoom_contains C x hx, rfl⟩

/-- The real representative is the literal exponential required by the
monomial packet contract. Source: 04-calculus.tex:337–354. -/
theorem realMonomialAt_value (C : PacketCore Tag F n b) (γ : Space m)
    (x : Space (n + k)) (hx : x ∈ C.realDomain) :
    (realMonomialAt C γ x hx).value =
      Complex.exp (-∑ i, (γ i : ℂ) * Complex.exp (C.realLogarithm x hx i).value) := rfl

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.CurrentRoom.flag_equations
#print axioms Hilbert16.PacketCalculus.CurrentRoom.first_scales_analytic
#print axioms Hilbert16.PacketCalculus.currentMonomial
#print axioms Hilbert16.PacketCalculus.currentMonomial_holomorphic
#print axioms Hilbert16.PacketCalculus.realCurrentRoom_contains
#print axioms Hilbert16.PacketCalculus.realMonomialAt_value
