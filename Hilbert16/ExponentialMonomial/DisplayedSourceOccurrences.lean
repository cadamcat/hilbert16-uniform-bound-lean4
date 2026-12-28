import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedIndexedSources
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceCoefficients
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedSourcePoints
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceFormulaExact
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFormulaScope
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The original atom of an active Taylor term

Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:315–354,407–452.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private expansion_atoms from Hilbert16.ExponentialMonomial.Pending.DisplayedSourceFormulaExact

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {γ : Space m}
  {σ : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b}
  {ρ : ∀ sign j l, OrdinaryCoefficient n b (σ sign j l)}
  {R Q : PacketRequest m n k b}
  {T : PacketTest F n b Q}

/-- At a paid point every displayed source factor is itself an actual demand. -/
theorem displayed_expansion_demand
    (h : (displayedSourceRequest F C γ σ ρ R).Refines Q)
    {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ}
    (used : T.MainDemandAt (displayedMergeRequest F C γ σ ρ R Q)
      sign ⟨j.castSucc, α⟩ z)
    {word : List (ComplexDerivativeSlot (n + k))}
    (p : Fin (formulaSourceExpansion (sourceDisplayedFormula C γ sign j α) word).length) :
    T.SourceDemandAt
      (formulaSourceExpansion (sourceDisplayedFormula C γ sign j α) word)[p].atom z := by
  let f := sourceDisplayedFormula C γ sign j α
  have member := expansion_atoms f word _ (List.get_mem (formulaSourceExpansion f word) p)
  have read : ∀ a ∈ f.atoms, T.SourceDemandAt a z := by
    intro a needed
    rcases (sourceTaylorSeriesFormula_scope C sign j (displayedTerms C γ sign j α)).2 a needed
      with ⟨l, rfl⟩ | ⟨l, β, factor, rfl⟩
    · trivial
    · exact displayed_background_at_occurrence F C γ σ ρ h (fun _ _ _ => Set.Subset.rfl)
        used (f := (l, β)) (Or.inl factor)
  exact read _ member

/-- A nonzero source product lies in its original source's active region. -/
theorem displayed_product_active
    (h : (displayedSourceRequest F C γ σ ρ R).Refines Q)
    {ι : Type} {A : ControlledPacketTests F b Q ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {B : UniformPacketBounds A E}
    {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val}
    {word : List (ComplexDerivativeSlot (n + k))} {dir : DefectDirection (n + k)}
    (D : FormulaBaseSourceData B i sign j
      (formulaSourceExpansion (sourceDisplayedFormula C γ sign j α) word) dir)
    (points : ∀ z ∈ displayedSourcePaidRegion (C := C) (γ := γ) (σ := σ) (ρ := ρ)
        (R := R) (T := A.test i) B.threshold sign j α,
      DisplayedSourcePointData (E i) γ sign j α z)
    (q : D.Index) {z : ℂ}
    (active : D.value (displayedSourceCoefficient (E i) γ sign j α points word) q z ≠ 0) :
    z ∈ (D.baseIndex q).active := by
  classical
  unfold FormulaBaseSourceData.value at active
  have product := mul_ne_zero_iff.mp active
  have used : z ∈ displayedSourcePaidRegion (C := C) (γ := γ) (σ := σ) (ρ := ρ)
      (R := R) (T := A.test i) B.threshold sign j α := by
    by_contra outside
    exact product.1 (by simp only [displayedSourceCoefficient, dite_eq_right outside])
  exact ⟨⟨used.1, displayed_expansion_demand h used.2 (word := word) q.1⟩, product.2⟩

#print axioms displayed_expansion_demand
#print axioms displayed_product_active

end Hilbert16.ExponentialMonomial
