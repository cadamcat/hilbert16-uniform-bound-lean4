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
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.BackgroundRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.CoefficientTailPrefixes
import Hilbert16.OwningSymbols.Pending.FactorRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
/-! # Common prepared prefixes in sums and products

Source: 04-calculus.tex:245–268,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i p : Fin m}
  {μ : Space i.val} {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

theorem sumLeafDemand_underPrefixAtOrBeyond (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (first : T₁.PreservesRequestPrefixAtOrBeyond i μ) (second : T₂.PreservesRequestPrefixAtOrBeyond i μ)
    (root : UnderPrefix i μ (⟨p.castSucc, π⟩ : PacketLabel m))
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (input : RequestUnderPrefix i μ R) :
    RequestUnderPrefixAtOrBeyond i μ (sumLeafDemand T₁ T₂ R hR) := by
  have mapped := summandRequest_underPrefix T₁.atlas T₂.atlas input
  have left : RequestUnderPrefixAtOrBeyond i μ (firstSummandDemand T₁ T₂ R hR) := first _ _ mapped
  have right : RequestUnderPrefixAtOrBeyond i μ (secondSummandDemand T₁ T₂ R hR) := second _ _ mapped
  have all := ((tailRequested_underPrefix input root).atOrBeyond.unionReq left).unionReq right
  exact ⟨all.labels, all.uses, all.transitions⟩

theorem productLeafDemand_underPrefixAtOrBeyond (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π' h) (hN₁ : NormalAtlas p π T₁.atlas)
    (hN₂ : NormalAtlas p π' T₂.atlas) (first : T₁.PreservesRequestPrefixAtOrBeyond i μ)
    (second : T₂.PreservesRequestPrefixAtOrBeyond i μ) (parent : i ≤ p)
    (leftPrefix : ∀ x : Fin i.val, π (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) = μ x)
    (rightPrefix : ∀ x : Fin i.val, π' (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) = μ x)
    (root : UnderPrefix i μ (⟨p.castSucc, π + π'⟩ : PacketLabel m))
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p (π + π') R)
    (input : RequestUnderPrefix i μ R) :
    RequestUnderPrefixAtOrBeyond i μ (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) := by
  have left := factorRequest_underPrefix hN₁ hN₂ true parent leftPrefix rightPrefix input
  have right := factorRequest_underPrefix hN₁ hN₂ false parent leftPrefix rightPrefix input
  have firstDemand : RequestUnderPrefixAtOrBeyond i μ (leftDemand T₁ T₂ hN₁ hN₂ R hR) := first _ _ left
  have secondDemand : RequestUnderPrefixAtOrBeyond i μ (rightDemand T₁ T₂ hN₁ hN₂ R hR) := second _ _ right
  have all := ((tailRequested_underPrefix input root).atOrBeyond.unionReq firstDemand).unionReq secondDemand
  exact ⟨all.labels, all.uses, all.transitions⟩

theorem sumTailCoreOf_preservesRequestPrefixAtOrBeyond (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (first : T₁.PreservesRequestPrefixAtOrBeyond i μ)
    (second : T₂.PreservesRequestPrefixAtOrBeyond i μ)
    (root : UnderPrefix i μ (⟨p.castSucc, π⟩ : PacketLabel m)) :
    (sumTailCoreOf T₁ T₂).PreservesRequestPrefixAtOrBeyond i μ :=
  fun _ hR input => sumLeafDemand_underPrefixAtOrBeyond T₁ T₂ first second root hR input

theorem coefTailSum_preservesRequestPrefixAtOrBeyond (xs : List (CoefTail C D p π))
    (each : ∀ x ∈ xs, x.tail.PreservesRequestPrefixAtOrBeyond i μ)
    (root : UnderPrefix i μ (⟨p.castSucc, π⟩ : PacketLabel m)) :
    (CoefTail.sum xs).tail.PreservesRequestPrefixAtOrBeyond i μ := by
  induction xs with
  | nil => exact (coefTailZero_preservesRequestPrefix root).atOrBeyond
  | cons x xs ih =>
    exact sumTailCoreOf_preservesRequestPrefixAtOrBeyond _ _ (each x List.mem_cons_self)
      (ih fun y hy => each y (List.mem_cons_of_mem _ hy)) root

theorem coefTailCast_preservesRequestPrefixAtOrBeyond (x : CoefTail C D p π) (same : π = π')
    (kept : x.tail.PreservesRequestPrefixAtOrBeyond i μ) :
    (x.cast same).tail.PreservesRequestPrefixAtOrBeyond i μ := by
  subst π'
  exact kept

/-- At every earlier zero coordinate, both selected factors and their product
read below the same zero prefix. -/
theorem productTailCoreOf_preservesZeroRequestPrefixAtOrBeyond (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π' h) (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : TailProductControl T₁ T₂) (parent : i ≤ p)
    (leftZero : ∀ x : Fin i.val, π (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) = 0)
    (rightZero : ∀ x : Fin i.val, π' (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) = 0)
    (first : T₁.PreservesRequestPrefixAtOrBeyond i 0) (second : T₂.PreservesRequestPrefixAtOrBeyond i 0) :
    (productTailCoreOf T₁ T₂ hπ hπ' control).PreservesRequestPrefixAtOrBeyond i 0 := by
  intro R hR input
  have root : UnderPrefix i 0 (⟨p.castSucc, π + π'⟩ : PacketLabel m) := by
    refine ⟨Fin.le_iff_val_le_val.mp parent, fun x => ?_⟩
    change π (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) +
      π' (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) = 0
    rw [leftZero x, rightZero x, zero_add]
  exact productLeafDemand_underPrefixAtOrBeyond (normalTailCoreOf T₁) (normalTailCoreOf T₂)
    (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1 first second parent
    leftZero rightZero root hR input

#print axioms coefTailSum_preservesRequestPrefixAtOrBeyond
#print axioms productTailCoreOf_preservesZeroRequestPrefixAtOrBeyond

end Hilbert16.OwningSymbols
