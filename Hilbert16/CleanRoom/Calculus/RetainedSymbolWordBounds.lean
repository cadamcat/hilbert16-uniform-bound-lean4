import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.RetainedTailHeld
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedOwningWordBounds
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Derivative word bounds on the retained packet -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m)
  (slot : ComplexDerivativeSlot (n + k))

/-- The selected root derivative needs the explicit slot image and the
prepared words of its retained owning symbols. The two sets are monotone in
the input words regardless of the labels, uses, transitions and controls. -/
theorem retainedKeptPrepare_words_mono (hsource : SymbolSources C (retainedSymbols C D) slot)
    {R Q : PacketRequest m n k b} (sub : R.derivatives ⊆ Q.derivatives) :
    ((derivativeKept C D hm (retainedSymbols C D) slot hsource
        (retainedSymbols_derivativeTailHeld C D slot)).evaluationMap.prepare R).derivatives ⊆
      ((derivativeKept C D hm (retainedSymbols C D) slot hsource
        (retainedSymbols_derivativeTailHeld C D slot)).evaluationMap.prepare Q).derivatives := by
  let T := packetTailCoreOfBase C D hm
  let σ := keptSymbols C hm (retainedSymbols C D) slot
  let d := derivativeTail C D hm (retainedSymbols C D) slot hsource
  let read (X : PacketRequest m n k b) := fringeTailSourceRequest d.atlas (IndependentDerivatives.guardedPart X)
  have tail : slotWords slot (read R).derivatives ⊆ slotWords slot (read Q).derivatives :=
    Finset.union_subset_union sub (Finset.image_subset_image sub)
  have allSymbols (l : List {q : Fin m // q ∈ bandsFrom ⟨0, hm⟩}) :
      (l.foldr (fun q acc => unionReq (symbolDemandAt T slot σ (read R) q) acc)
        (tailRequested ⟨0, hm⟩ 0 (read R))).derivatives ⊆
      (l.foldr (fun q acc => unionReq (symbolDemandAt T slot σ (read Q) q) acc)
        (tailRequested ⟨0, hm⟩ 0 (read Q))).derivatives := by
    induction l with
    | nil => exact sub
    | cons q qs ih =>
      have symbolWords : (symbolDemandAt T slot σ (read R) q).derivatives ⊆
          (symbolDemandAt T slot σ (read Q) q).derivatives :=
        retainedSymbols_words_mono C D q.val slot _ _ sub
      exact Finset.union_subset_union symbolWords ih
  exact Finset.union_subset_union sub
    (Finset.union_subset_union (Finset.union_subset_union sub tail) (allSymbols _))

#print axioms retainedKeptPrepare_words_mono

end Hilbert16.CleanRoom.JointGrowth
