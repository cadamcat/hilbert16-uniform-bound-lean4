import Hilbert16.Blueprint.FlagCalculus.IsolationData
/-!
# A common side weight for the finite leading pairs

The side weight is chosen from the signature before the later state and
meets every positive leading-buffer inequality.
Source: 03-separation.tex:91–112; 02-flags.tex:636–697.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m k : ℕ}

/-- A dependent node and the first index at which its coefficient is positive. -/
def leadingPair (F : FlagSignature m k) (r child : Fin m) : Prop :=
  r ∉ Set.range F.freeNode ∧ r < child ∧ 0 < F.coefficient r child ∧
    ∀ l, l < child → F.coefficient r l = 0

noncomputable instance leadingPair.decidable (F : FlagSignature m k) (r child : Fin m) :
    Decidable (leadingPair F r child) :=
  Classical.propDecidable _

/-- The side weight that makes the leading-buffer inequality an equality. -/
noncomputable def leadingBufferRatio (F : FlagSignature m k) (r child : Fin m) : ℝ :=
  2 * (1 + ∑ l, |F.coefficient r l|) / F.coefficient r child

/-- One side weight large enough for every leading pair of this signature.
The empty maximum is two, which is the side weight already required of a
geometry. -/
noncomputable def leadingSideWeight (F : FlagSignature m k) : ℝ :=
  max 2 <|
    ((Finset.univ : Finset (Fin m × Fin m)).image fun p =>
      if leadingPair F p.1 p.2 then leadingBufferRatio F p.1 p.2 else 0).sum
      (fun x => x)

end Hilbert16.PackageProofs.FiniteChildIsolation
