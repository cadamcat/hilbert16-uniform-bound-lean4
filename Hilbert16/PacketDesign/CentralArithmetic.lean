import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketDesign.Bridge
import Hilbert16.Retest.PrefixSupport
/-!
# Representative bridges for finite packet operations

A sum, product, fixed real derivative, or exponential monomial is a new
lifted function whose every representative is a tuple of old representatives
at one common tag. The monomial factor is `exp(-∑ γ_i Z_i)`, with each
scale `Z_i` the exponential of the logarithm.

Source: `02-flags.tex:73–80`; `04-calculus.tex:184–196,344–346,351–403`.
-/

noncomputable section

namespace Hilbert16.PacketDesign

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set
open scoped BigOperators Topology

variable {Tag : Type} {n : ℕ}

/-- One representative of each summand, at the same tag. -/
structure SumRepresentative (g1 g2 : LiftedFunction Tag n) where
  left : g1.Representative
  right : g2.Representative
  tag_eq : g1.tag left = g2.tag right

/-- The sum of two lifted functions, on the intersection of their rooms. -/
def sumLifted (g1 g2 : LiftedFunction Tag n) : LiftedFunction Tag n where
  Representative := SumRepresentative g1 g2
  tag := fun r => g1.tag r.left
  domain := fun r => g1.domain r.left ∩ g2.domain r.right
  domain_open := fun r => (g1.domain_open r.left).inter (g2.domain_open r.right)
  value := fun r x => g1.value r.left x + g2.value r.right x
  smooth := fun r =>
    ((g1.smooth r.left).mono Set.inter_subset_left).add
      ((g2.smooth r.right).mono Set.inter_subset_right)
  overlap := by
    intro r s h x hx
    have hleft := g1.overlap r.left s.left h ⟨hx.1.1, hx.2.1⟩
    have hrighttag : g2.tag r.right = g2.tag s.right := by
      rw [← r.tag_eq, ← s.tag_eq, h]
    have hright := g2.overlap r.right s.right hrighttag ⟨hx.1.2, hx.2.2⟩
    change g1.value r.left x + g2.value r.right x =
      g1.value s.left x + g2.value s.right x
    rw [hleft, hright]

theorem sumLifted_bridge (g1 g2 : LiftedFunction Tag n) :
    SumBridge g1 g2 (sumLifted g1 g2) := by
  intro r
  refine ⟨r.left, r.right, rfl, r.tag_eq.symm, ?_⟩
  intro x hx
  exact ⟨hx.1, hx.2, rfl⟩

/-- A sum of raw functions that ignore discarded free coordinates still ignores them. -/
theorem sumLifted_independentBefore {k : ℕ} {g1 g2 : LiftedFunction Tag (n + k)}
    {node : Fin k → ℕ} {depth : ℕ}
    (h1 : g1.IndependentBefore node depth) (h2 : g2.IndependentBefore node depth) :
    (sumLifted g1 g2).IndependentBefore node depth := by
  intro r x y hx hy hordinary hfree
  have hleft := h1 r.left x y hx.1 hy.1 hordinary hfree
  have hright := h2 r.right x y hx.2 hy.2 hordinary hfree
  change g1.value r.left x + g2.value r.right x =
    g1.value r.left y + g2.value r.right y
  rw [hleft, hright]

/-- One representative of each factor, at the same tag. -/
structure ProductRepresentative (g1 g2 : LiftedFunction Tag n) where
  left : g1.Representative
  right : g2.Representative
  tag_eq : g1.tag left = g2.tag right

/-- The product of two lifted functions, on the intersection of their rooms. -/
def productLifted (g1 g2 : LiftedFunction Tag n) : LiftedFunction Tag n where
  Representative := ProductRepresentative g1 g2
  tag := fun r => g1.tag r.left
  domain := fun r => g1.domain r.left ∩ g2.domain r.right
  domain_open := fun r => (g1.domain_open r.left).inter (g2.domain_open r.right)
  value := fun r x => g1.value r.left x * g2.value r.right x
  smooth := fun r =>
    ((g1.smooth r.left).mono Set.inter_subset_left).mul
      ((g2.smooth r.right).mono Set.inter_subset_right)
  overlap := by
    intro r s h x hx
    have hleft := g1.overlap r.left s.left h ⟨hx.1.1, hx.2.1⟩
    have hrighttag : g2.tag r.right = g2.tag s.right := by
      rw [← r.tag_eq, ← s.tag_eq, h]
    have hright := g2.overlap r.right s.right hrighttag ⟨hx.1.2, hx.2.2⟩
    change g1.value r.left x * g2.value r.right x =
      g1.value s.left x * g2.value s.right x
    rw [hleft, hright]

theorem productLifted_bridge (g1 g2 : LiftedFunction Tag n) :
    ProductBridge g1 g2 (productLifted g1 g2) := by
  intro r
  refine ⟨r.left, r.right, rfl, r.tag_eq.symm, ?_⟩
  intro x hx
  exact ⟨hx.1, hx.2, rfl⟩

/-- A product of raw functions that ignore discarded free coordinates still ignores them. -/
theorem productLifted_independentBefore {k : ℕ} {g1 g2 : LiftedFunction Tag (n + k)}
    {node : Fin k → ℕ} {depth : ℕ}
    (h1 : g1.IndependentBefore node depth) (h2 : g2.IndependentBefore node depth) :
    (productLifted g1 g2).IndependentBefore node depth := by
  intro r x y hx hy hordinary hfree
  have hleft := h1 r.left x y hx.1 hy.1 hordinary hfree
  have hright := h2 r.right x y hx.2 hy.2 hordinary hfree
  change g1.value r.left x * g2.value r.right x =
    g1.value r.left y * g2.value r.right y
  rw [hleft, hright]

/-- A fixed real-directional derivative keeps the original representatives. -/
def derivativeLifted (word : List (Fin n)) (g : LiftedFunction Tag n) :
    LiftedFunction Tag n :=
  Hilbert16.PacketCalculus.liftedIndependentJet g (realDirectionSlots word)

theorem derivativeLifted_bridge (word : List (Fin n)) (g : LiftedFunction Tag n) :
    DerivativeBridge word g (derivativeLifted word g) := by
  intro rNew
  refine ⟨rNew, rfl, ?_⟩
  intro x hx
  exact ⟨hx, rfl⟩

variable {m : ℕ}

/-- The old function and every logarithm, read at one common tag. -/
structure MonomialRepresentative (logs : Fin m → LiftedFunction Tag n)
    (g : LiftedFunction Tag n) where
  old : g.Representative
  logarithm : ∀ i, (logs i).Representative
  logarithm_tag : ∀ i, (logs i).tag (logarithm i) = g.tag old

namespace MonomialRepresentative

variable {logs : Fin m → LiftedFunction Tag n} {g : LiftedFunction Tag n}

def domain (r : MonomialRepresentative logs g) : Set (ComplexSpace n) :=
  g.domain r.old ∩ ⋂ i, (logs i).domain (r.logarithm i)

theorem domain_open (r : MonomialRepresentative logs g) : IsOpen r.domain :=
  (g.domain_open r.old).inter
    (isOpen_iInter_of_finite fun i => (logs i).domain_open (r.logarithm i))

theorem mem_domain (r : MonomialRepresentative logs g) (x : ComplexSpace n) :
    x ∈ r.domain ↔
      x ∈ g.domain r.old ∧ ∀ i, x ∈ (logs i).domain (r.logarithm i) := by
  simp only [domain, mem_inter_iff, mem_iInter]

/-- `exp(-∑ γ_i Z_i)`, with `Z_i = exp` of the logarithm. -/
def factor (r : MonomialRepresentative logs g) (γ : Fin m → ℝ)
    (x : ComplexSpace n) : ℂ :=
  Complex.exp (-∑ i, (γ i : ℂ) * Complex.exp ((logs i).value (r.logarithm i) x))

theorem factor_smooth (r : MonomialRepresentative logs g) (γ : Fin m → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (r.factor γ) r.domain := by
  apply ContDiffOn.cexp
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro i _
  exact contDiffOn_const.mul
    (((logs i).smooth (r.logarithm i)).mono
      (fun x hx => ((r.mem_domain x).mp hx).2 i)).cexp

theorem factor_overlap (r s : MonomialRepresentative logs g)
    (h : g.tag r.old = g.tag s.old) (γ : Fin m → ℝ) :
    Set.EqOn (r.factor γ) (s.factor γ) (r.domain ∩ s.domain) := by
  intro x hx
  apply congrArg Complex.exp
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply congrArg Complex.exp
  exact (logs i).overlap (r.logarithm i) (s.logarithm i)
    ((r.logarithm_tag i).trans (h.trans (s.logarithm_tag i).symm))
    ⟨((r.mem_domain x).mp hx.1).2 i, ((s.mem_domain x).mp hx.2).2 i⟩

end MonomialRepresentative

/-- Multiplication by one fixed exponential monomial at a common tag. -/
def monomialLifted (logs : Fin m → LiftedFunction Tag n) (γ : Fin m → ℝ)
    (g : LiftedFunction Tag n) : LiftedFunction Tag n where
  Representative := MonomialRepresentative logs g
  tag := fun r => g.tag r.old
  domain := MonomialRepresentative.domain
  domain_open := MonomialRepresentative.domain_open
  value := fun r x => r.factor γ x * g.value r.old x
  smooth := fun r =>
    (r.factor_smooth γ).mul
      ((g.smooth r.old).mono fun x hx => ((r.mem_domain x).mp hx).1)
  overlap := by
    intro r s h x hx
    have hfactor := r.factor_overlap s h γ hx
    have hold := g.overlap r.old s.old h
      ⟨((r.mem_domain x).mp hx.1).1, ((s.mem_domain x).mp hx.2).1⟩
    change r.factor γ x * g.value r.old x = s.factor γ x * g.value s.old x
    rw [hfactor, hold]

theorem monomialLifted_bridge (logs : Fin m → LiftedFunction Tag n) (γ : Fin m → ℝ)
    (g : LiftedFunction Tag n) :
    MonomialBridge logs γ g (monomialLifted logs γ g) := by
  intro r
  refine ⟨r.old, r.logarithm, rfl, r.logarithm_tag, ?_⟩
  intro x hx
  refine ⟨((r.mem_domain x).mp hx).1, ((r.mem_domain x).mp hx).2, rfl⟩

/-- On a real point the monomial factor is the real exponential of the scales.
`Z_i = exp(f_i)` and `f_i` is real, so `exp(-∑ γ_i Z_i)` agrees with
`RealPacketField.monomial`. -/
theorem monomialFactor_eq_monomial {k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (ν : Retest.FlagExponent m)
    {x : Space (n + k)} (hx : x ∈ P.core.realDomain) :
    let logs := fun i => P.core.logarithm true P.core.firstBand i
    let rLog := fun i => (P.core.realLogarithm x hx i).representative
    Complex.exp (-∑ i, (exponentCoordinates m ν i : ℂ) *
        Complex.exp ((logs i).value (rLog i) (fun j => (x j : ℂ)))) =
      (P.monomial ν x : ℂ) := by
  intro logs rLog
  have hterm : ∀ i,
      Complex.exp ((logs i).value (rLog i) (fun j => (x j : ℂ))) =
        (P.scale x i : ℂ) := by
    intro i
    have hlog : (logs i).value (rLog i) (fun j => (x j : ℂ)) =
        (P.core.realLogarithm x hx i).value := rfl
    rw [hlog]
    simp only [RealPacketField.scale, dite_eq_left hx]
    rw [Complex.ofReal_exp]
    apply congrArg Complex.exp
    apply Complex.ext
    · rfl
    · exact P.core.real_logarithm_values x hx i
  simp only [RealPacketField.monomial]
  rw [Complex.ofReal_exp]
  apply congrArg Complex.exp
  rw [Complex.ofReal_neg]
  apply congrArg Neg.neg
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul, hterm i]

#print axioms sumLifted_bridge
#print axioms sumLifted_independentBefore
#print axioms productLifted_bridge
#print axioms productLifted_independentBefore
#print axioms derivativeLifted_bridge
#print axioms monomialLifted_bridge
#print axioms monomialFactor_eq_monomial

end Hilbert16.PacketDesign
