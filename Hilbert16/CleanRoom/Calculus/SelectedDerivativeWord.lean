import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.PreparedWordReads
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.CleanRoom.Calculus.WordSymbolBounds
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.RetainedTailHeld
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Evaluation along a selected derivative word -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One sequence of retained derivative constructions. At each slot the
construction uses the datum chosen for the preceding word and keeps the
selected datum of its output core. Source: `04-calculus.tex:245–313,356–402`. -/
inductive SelectedDerivativeWord (hm : 0 < m) (D : PacketData C) :
    List (ComplexDerivativeSlot (n + k)) → (Q : PacketCore Tag F n b) → PacketData Q → Type 1
  | nil : SelectedDerivativeWord hm D [] C D
  | cons {w Q A} (previous : SelectedDerivativeWord hm D w Q A) (slot : ComplexDerivativeSlot (n + k))
      (next : PacketData (retainedKept hm Q A slot).core) :
      SelectedDerivativeWord hm D (slot :: w) (retainedKept hm Q A slot).core next

namespace SelectedDerivativeWord

variable {hm : 0 < m} {D : PacketData C} {w : List (ComplexDerivativeSlot (n + k))}
  {Q : PacketCore Tag F n b} {A : PacketData Q}

/-- The evaluations of the selected steps compose to a preparation at
the original packet. -/
def evaluationMap : {w : List (ComplexDerivativeSlot (n + k))} → {Q : PacketCore Tag F n b} →
    {A : PacketData Q} → SelectedDerivativeWord hm D w Q A → LooseEvaluationMap C Q
  | _, _, _, .nil => LooseEvaluationMap.identity C
  | _, _, _, .cons previous slot _ =>
    (evaluationMap previous).comp (retainedKept hm _ _ slot).evaluationMap
      (retainedKept_readsWords hm _ _ slot)

theorem logarithm (word : SelectedDerivativeWord hm D w Q A) : Q.logarithm = C.logarithm := by
  induction word with
  | nil => rfl
  | @cons _ P J _ slot _ ih => exact ((retainedKept hm P J slot).restriction.logarithm).trans ih

theorem positive (word : SelectedDerivativeWord hm D w Q A) (h : C.tree.array.IsPositive) :
    Q.tree.array.IsPositive := by
  induction word with
  | nil => exact h
  | @cons _ P J _ slot _ ih => exact (retainedKept hm P J slot).positive ih

/-- The selected preparation keeps the request before the ceiling. -/
theorem prepare_sameBeforeCeiling (word : SelectedDerivativeWord hm D w Q A)
    {R R' : PacketRequest m n k b} (same : R.SameBeforeCeiling R') :
    (word.evaluationMap.prepare R).SameBeforeCeiling (word.evaluationMap.prepare R') := by
  induction word generalizing R R' with
  | nil => exact same
  | @cons _ P J previous slot _ ih =>
    let N := (retainedKept hm P J slot).evaluationMap
    have read : (N.prepare R).SameBeforeCeiling (N.prepare R') :=
      (exists_derivativeConstruction_items P J hm (retainedSymbols P J) slot
        (retainedSymbolSources P J slot) (IndependentDerivatives.retainedSymbols_derivativeTailHeld P J slot)
        (fun j => retainedSymbols_itemsRead P J j slot)
        (fun j => retainedSymbols_ceilingRead P J j slot)).2 R R' same
    exact ih read

/-- The side needed to transport bounds to the selected word reads the
request before the ceiling. -/
theorem sideBeforeCeiling (word : SelectedDerivativeWord hm D w Q A) :
    NeedBeforeCeiling word.evaluationMap.sideNeed := by
  induction word with
  | nil =>
    intro R R' same K
    rfl
  | @cons _ P J previous slot _ ih =>
    intro R R' same K
    let M := previous.evaluationMap
    let N := (retainedKept hm P J slot).evaluationMap
    have prepar : (N.prepare R).SameBeforeCeiling (N.prepare R') :=
      (exists_derivativeConstruction_items P J hm (retainedSymbols P J) slot
        (retainedSymbolSources P J slot) (IndependentDerivatives.retainedSymbols_derivativeTailHeld P J slot)
        (fun j => retainedSymbols_itemsRead P J j slot)
        (fun j => retainedSymbols_ceilingRead P J j slot)).2 R R' same
    have growth := (M.growthControlInvariant _ _ prepar.sameGrowthShape).1 K
    have sideM := ih _ _ prepar K
    have sideN := retainedKept_sideBeforeCeiling hm P J slot R R' same (M.growthTransport (N.prepare R') K)
    change max (M.sideNeed (N.prepare R) K) (N.sideNeed R (M.growthTransport (N.prepare R) K)) =
      max (M.sideNeed (N.prepare R') K) (N.sideNeed R' (M.growthTransport (N.prepare R') K))
    rw [sideM, growth, sideN]

#print axioms evaluationMap
#print axioms logarithm
#print axioms positive
#print axioms prepare_sameBeforeCeiling
#print axioms sideBeforeCeiling

end SelectedDerivativeWord

end Hilbert16.CleanRoom.JointGrowth
