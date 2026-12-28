import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeTerms
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
/-! # Finite operands for the algebra of coefficient tails -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {D : PacketData C} {p : Fin m}
  {π ρ : Space p.val} {g : Bool → LiftedFunction T (n+k)}

namespace AtlasTerms

variable {U V : PacketAtlas T F n b}

theorem sum (hu : AtlasTerms C U) (hv : AtlasTerms C V) :
    AtlasTerms C (sumAtlas U V) := by
  intro sign j α
  rw [(sumAtlas_spec U V).2]
  exact (hu sign j α).add (hv sign j α)

/-- Normalization keeps each input on its prefix path. Away
from the path the zero function has a representative everywhere.
Source: `04-calculus.tex:245–268`. -/
theorem normal (A : PacketTailCore C D p π g) (ha : AtlasTerms C A.atlas) :
    AtlasTerms C (normalTailCoreOf A).atlas := by
  classical
  intro sign j α
  change HasTerms C sign j (if OnPrefixPath p π ⟨j,α⟩ then A.atlas.raw sign ⟨j,α⟩
    else liftedConstant T (n+k) 0)
  split
  · exact ha sign j α
  · exact HasTerms.constant 0

/-- At the root we multiply the two actual roots. At every
other label all collisions in the product fiber are retained.
Source: `04-calculus.tex:245–268,280–313`. -/
theorem product (hu : AtlasTerms C U) (hv : AtlasTerms C V)
    (lu : NormalAtlas p π U) (lv : NormalAtlas p ρ V) :
    AtlasTerms C (productAtlas lu lv) := by
  intro sign j α
  by_cases root : (⟨j,α⟩ : PacketLabel m) = ⟨p.castSucc,π + ρ⟩
  · cases root
    rw [(productAtlas_spec lu lv).2.1]
    exact (hu sign p.castSucc π).mul (hv sign p.castSucc ρ)
  · rw [(productAtlas_spec lu lv).2.2 sign j α root]
    exact HasTerms.product U.coefficientFamily V.coefficientFamily α (hu sign j) (hv sign j)

end AtlasTerms

def CoefficientTerms (u : CoefTail C D p π) : Prop :=
  AtlasTerms C u.tail.atlas

namespace CoefficientTerms

theorem zero (C : PacketCore T F n b) (D : PacketData C) (p : Fin m) (π : Space p.val) :
    CoefficientTerms (CoefTail.zero C D p π) :=
  fun _ _ _ => HasTerms.constant 0

theorem const (C : PacketCore T F n b) (D : PacketData C) (p : Fin m) (π : Space p.val)
    (z : ℂ) : CoefficientTerms (CoefTail.const C D p π z) := by
  intro sign j α
  refine ⟨[],fun x a c _ _ _ => ?_⟩
  exact ⟨⟨c,mem_univ _,rfl⟩,EventuallyEq.rfl⟩

theorem cast {u : CoefTail C D p π} (hu : CoefficientTerms u) (eq : π = ρ) :
    CoefficientTerms (u.cast eq) := by
  cases eq
  exact hu

theorem add {u v : CoefTail C D p π} (hu : CoefficientTerms u) (hv : CoefficientTerms v) :
    CoefficientTerms (u.add v) :=
  AtlasTerms.sum (U := u.tail.atlas) (V := v.tail.atlas) hu hv

/-- Use only the atlas part of the indicated coefficient product.
Source: 04-calculus.tex:245–268,407–429. -/
theorem mul {u : CoefTail C D p π} {v : CoefTail C D p ρ}
    (hu : CoefficientTerms u) (hv : CoefficientTerms v)
    (hπ : ∀ l, 0 ≤ π l) (hρ : ∀ l, 0 ≤ ρ l)
    (control : IndependentDerivatives.TailProductControl u.tail v.tail) :
    CoefficientTerms (u.mul v hπ hρ control) :=
  (AtlasTerms.normal u.tail hu).product (AtlasTerms.normal v.tail hv)
    (normalTailCoreOf_spec u.tail).2.1 (normalTailCoreOf_spec v.tail).2.1

theorem sum (xs : List (CoefTail C D p π)) (terms : ∀ u ∈ xs, CoefficientTerms u) :
    CoefficientTerms (CoefTail.sum xs) := by
  induction xs with
  | nil => exact zero C D p π
  | cons u xs ih =>
    exact (terms u (List.mem_cons_self ..)).add (ih fun v hv => terms v (List.mem_cons_of_mem u hv))

#print axioms const
#print axioms mul
#print axioms sum

end CoefficientTerms
end Hilbert16.CleanRoom.Calculation
