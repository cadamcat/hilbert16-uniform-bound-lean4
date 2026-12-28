import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeGerms
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolGerms
import Hilbert16.CleanRoom.Calculus.RetainedSymbolMarks
import Hilbert16.CleanRoom.Calculus.SelectedDerivativeChain
import Hilbert16.CleanRoom.Calculus.SelectedDerivativeWord
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Marks and germs along the selected retained derivatives -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {X C Q : PacketCore Tag F n b} {V : ServedChart X} {hm : 0 < m} {D : PacketData C} {A : PacketData Q}
  {w : List (ComplexDerivativeSlot (n + k))}

/-- The retained derivative depends on the germs of its scalar in that band.
Source: `04-calculus.tex:90–109,223–241,356–402`. -/
theorem retainedKept_sameGerms_of_member (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    {sign : Bool} {j : Fin m} {t t' : Tag} {y : ComplexSpace (n + k)}
    (member : SameGerms C sign j t t' y) :
    SameGerms (retainedKept hm C D slot).core sign j t t' y where
  raw α depth := by
    rw [retainedKept_raw hm C D slot sign α]
    exact derivRaw_sameGermAt _ _ _ _ slot sign member.raw
      (fun q β _ same => retainedSymbols_germs C D q slot sign j t t' y member β same) depth
  backgroundRaw l α depth := by
    rw [(retainedKept hm C D slot).restriction.backgroundAtlas]
    exact member.backgroundRaw l α depth
  background l := by
    rw [(retainedKept hm C D slot).restriction.background]
    exact member.background l
  logarithm l := by
    rw [(retainedKept hm C D slot).restriction.logarithm]
    exact member.logarithm l

/-- The selected word is read at the same marks as the original scalar. -/
theorem SelectedDerivativeWord.readsAtMarks (word : SelectedDerivativeWord hm D w Q A)
    (root : ReadsAtMarks V.carrier V.mark C) : ReadsAtMarks V.carrier V.mark Q := by
  induction word with
  | nil => exact root
  | @cons _ K J _ slot _ ih =>
    exact ReadsAtMarks.of_members (L := fun _ : Fin 1 => K) (fun _ => ih)
      fun _ _ _ _ _ _ old => retainedKept_sameGerms_of_member J slot (old 0)

/-- At each derivative step the actual symbol atlases preserve the terminal
marks of the scalar. Source: `04-calculus.tex:90–109,141–158,356–402`. -/
theorem SelectedDerivativeWord.terminalMarksFree (word : SelectedDerivativeWord hm D w Q A)
    (root : TerminalMarksFree C.toPacketAtlas) (background : ∀ l, TerminalMarksFree (C.backgroundAtlas l)) :
    TerminalMarksFree Q.toPacketAtlas := by
  have cumulative : TerminalMarksFree Q.toPacketAtlas ∧ ∀ l, TerminalMarksFree (Q.backgroundAtlas l) := by
    induction word with
    | nil => exact ⟨root, background⟩
    | @cons _ K J _ slot _ ih =>
      have bg : ∀ l, TerminalMarksFree ((retainedKept hm K J slot).core.backgroundAtlas l) := by
        intro l
        rw [(retainedKept hm K J slot).restriction.backgroundAtlas]
        exact ih.2 l
      refine ⟨?_, bg⟩
      intro sign ν
      change MarksFree ((retainedKept hm K J slot).core.raw sign (PacketLabel.leaf m ν))
      rw [retainedKept_raw hm K J slot sign]
      exact derivRaw_marksFree _ _ _ _ slot sign (fun μ => ih.1 sign μ)
        (fun q μ => retainedSymbols_marks K J (freeDomains K J) q slot ih.2
          (restrictedDomains K) sign μ) ν
  exact cumulative.1

set_option maxHeartbeats 1000000 in
/-- The selected word is coherent for every plan at the same jet order.
Each new derivative has an injective primitive lift.
Source: `03-separation.tex:101–103`; `04-calculus.tex:223–232,356–402`. -/
theorem SelectedDerivativeWord.coherent (word : SelectedDerivativeWord hm D w Q A) (order : ℕ)
    (root : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R, PacketCoherence C order plan)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Q R) : PacketCoherence Q order plan := by
  cases word with
  | nil => exact root plan
  | @cons _ K J _ slot _ =>
    exact coherence_of_injective_lift _ (retainedKept hm K J slot).primitiveLift_injective plan

#print axioms SelectedDerivativeWord.readsAtMarks
#print axioms SelectedDerivativeWord.terminalMarksFree
#print axioms SelectedDerivativeWord.coherent

end Hilbert16.CleanRoom.JointGrowth
