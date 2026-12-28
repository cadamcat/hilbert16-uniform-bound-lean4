import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.PacketCalculus.FormalRateTranslation
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The merge already lists the zero and transition parents of the fixed
request, so it leaves the displayed output labels unchanged. -/
theorem displayedOutputLabels_merge
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R Q : PacketRequest m n k b) :
    displayedOutputLabels F C γ scaleCoeff
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) =
      displayedOutputLabels F C γ scaleCoeff R := by
  classical
  let zeros := ((zeroPrefixUses m).map fun u => (u.sign, u.label)).toFinset
  let parents := (R.transitions.map fun t =>
    (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m))).toFinset
  let output := displayedOutputLabels F C γ scaleCoeff R
  change output ∪ zeros ∪ parents = output
  have zeroListed : zeros ⊆ output := Finset.subset_union_right.trans Finset.subset_union_left
  rw [Finset.union_eq_left.mpr zeroListed]
  exact Finset.union_eq_left.mpr (show parents ⊆ output from Finset.subset_union_right)

/-- The native factor labels depend only on the unchanged output labels.
Source: 04-calculus.tex:299–306,315–354. -/
theorem displayedSourceLabels_merge_subset
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R Q : PacketRequest m n k b) :
    displayedSourceLabels F C γ scaleCoeff
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ⊆
      displayedSourceLabels F C γ scaleCoeff R := by
  unfold displayedSourceLabels
  rw [displayedOutputLabels_merge]

#print axioms displayedOutputLabels_merge
#print axioms displayedSourceLabels_merge_subset

end Hilbert16.ExponentialMonomial
