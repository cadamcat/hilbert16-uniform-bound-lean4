import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.SumTail
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.ArithmeticDemandUnderPrefix
import Hilbert16.OwningSymbols.Pending.BackgroundRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
/-! # The common prefixes of coefficient-tail preparations

Source: 04-calculus.tex:245–268,280–304,356–390.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i p : Fin m}
  {μ : Space i.val} {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

theorem coefTailZero_preservesRequestPrefix
    (root : UnderPrefix i μ (⟨p.castSucc, π⟩ : PacketLabel m)) :
    (CoefTail.zero C D p π).tail.PreservesRequestPrefix i μ := by
  intro R _ input
  exact tailRequested_underPrefix input root

theorem coefTailConst_preservesRequestPrefix (c : ℂ)
    (root : UnderPrefix i μ (⟨p.castSucc, π⟩ : PacketLabel m)) :
    (CoefTail.const C D p π c).tail.PreservesRequestPrefix i μ := by
  intro R _ input
  exact tailRequested_underPrefix input root

theorem sumTailCoreOf_preservesRequestPrefix (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (first : T₁.PreservesRequestPrefix i μ)
    (second : T₂.PreservesRequestPrefix i μ)
    (root : UnderPrefix i μ (⟨p.castSucc, π⟩ : PacketLabel m)) :
    (sumTailCoreOf T₁ T₂).PreservesRequestPrefix i μ :=
  fun _ hR input => sumLeafDemand_underPrefix T₁ T₂ first second root hR input

theorem coefTailSum_preservesRequestPrefix (xs : List (CoefTail C D p π))
    (each : ∀ x ∈ xs, x.tail.PreservesRequestPrefix i μ)
    (root : UnderPrefix i μ (⟨p.castSucc, π⟩ : PacketLabel m)) :
    (CoefTail.sum xs).tail.PreservesRequestPrefix i μ := by
  induction xs with
  | nil => exact coefTailZero_preservesRequestPrefix root
  | cons x xs ih =>
    exact sumTailCoreOf_preservesRequestPrefix _ _ (each x List.mem_cons_self)
      (ih fun y hy => each y (List.mem_cons_of_mem _ hy)) root

theorem coefTailCast_preservesRequestPrefix (x : CoefTail C D p π) (same : π = π')
    (kept : x.tail.PreservesRequestPrefix i μ) :
    (x.cast same).tail.PreservesRequestPrefix i μ := by
  subst π'
  exact kept

/-- At every earlier zero coordinate, both selected factors and their product
read below the same zero prefix. -/
theorem productTailCoreOf_preservesZeroRequestPrefix (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π' h) (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : TailProductControl T₁ T₂) (parent : i ≤ p)
    (leftZero : ∀ x : Fin i.val, π (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) = 0)
    (rightZero : ∀ x : Fin i.val, π' (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) = 0)
    (first : T₁.PreservesRequestPrefix i 0) (second : T₂.PreservesRequestPrefix i 0) :
    (productTailCoreOf T₁ T₂ hπ hπ' control).PreservesRequestPrefix i 0 := by
  intro R hR input
  have root : UnderPrefix i 0 (⟨p.castSucc, π + π'⟩ : PacketLabel m) := by
    refine ⟨Fin.le_iff_val_le_val.mp parent, fun x => ?_⟩
    change π (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) +
      π' (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) = 0
    rw [leftZero x, rightZero x, zero_add]
  exact productLeafDemand_underPrefix (normalTailCoreOf T₁) (normalTailCoreOf T₂)
    (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1 first second parent
    leftZero rightZero root hR input

#print axioms coefTailSum_preservesRequestPrefix
#print axioms productTailCoreOf_preservesZeroRequestPrefix

end Hilbert16.OwningSymbols
