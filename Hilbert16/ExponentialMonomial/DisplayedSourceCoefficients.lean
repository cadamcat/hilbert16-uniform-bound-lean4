import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedSourcePoints
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Global coefficient functions from common actual point data -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketRequest m n k b}
  {T : PacketTest F n b Q}

section PaidRegion

variable {γ : Space m}
  {σ : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b}
  {ρ : ∀ sign j i, OrdinaryCoefficient n b (σ sign j i)}
  {R : PacketRequest m n k b}

/-- A displayed coefficient is evaluated at admitted points where the
output atom actually has a main demand. -/
def displayedSourcePaidRegion (H : RateThreshold m) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Set ℂ :=
  T.mainRegion (displayedMergeRequest F C γ σ ρ R Q) H sign j α

/-- The output's restricted test gives a paid point on its base test once
the base threshold is ready. -/
theorem displayedSourcePaidRegion_of_source {h : (displayedSourceRequest F C γ σ ρ R).Refines Q}
    {H G : RateThreshold m} {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ}
    (used : z ∈ (T.weaken (displayedMergeRequest_refines_right F C γ σ ρ R Q h)).sourceRegion
      H sign j (PacketAtom.raw sign ⟨j.castSucc, α⟩ :
        PacketAtom (displayedCore F C γ σ ρ)))
    (ready : G.Ready T.path z.re) :
    z ∈ displayedSourcePaidRegion (C := C) (γ := γ) (σ := σ) (ρ := ρ) (R := R) (T := T)
      G sign j α := by
  let refines := displayedMergeRequest_refines_right F C γ σ ρ R Q h
  exact ⟨⟨T.ownerRegion_weaken_subset refines sign j .band used.1.1, used.1.2.1, ready⟩,
    PacketTest.mainDemandAt_mono (T.ownerRegion_weaken_subset refines) used.2⟩

#print axioms displayedSourcePaidRegion_of_source

end PaidRegion

/-- The finite source coefficient is extended by zero off the points
where the requested atom is paid. -/
def displayedSourceCoefficient (E : PacketEvaluation C T) (γ : Space m)
    (sign : Bool) (j : Fin m) (α : Space j.val) {paid : Set ℂ}
    (points : ∀ z ∈ paid, DisplayedSourcePointData E γ sign j α z)
    (word : List (ComplexDerivativeSlot (n + k)))
    (p : Fin (formulaSourceExpansion (sourceDisplayedFormula C γ sign j α) word).length)
    (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ paid then
    (formulaSourceExpansion (sourceDisplayedFormula C γ sign j α) word)[p].factor.eval
      (points z hz).realization.valuation (T.input z)
  else 0

end Hilbert16.ExponentialMonomial
