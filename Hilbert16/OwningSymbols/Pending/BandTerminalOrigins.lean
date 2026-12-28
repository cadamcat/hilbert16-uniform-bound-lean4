import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.ArithmeticDemandHeld
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
/-! # Terminal origins in prepared tail demands

The terminal coefficients read by a composite demand come from its
terminal inputs. Its fixed roots have nonterminal depth.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private demandParts childDemand joinReqs_mem_labels tailRequested_isPrefix
  from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p i : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

/-- A prepared demand with a listed terminal label has a listed
terminal label in the input that it prepares. -/
def TerminalLabelsFrom (R P : PacketRequest m n k b) : Prop :=
  (∃ l ∈ P.labels, l.2.1.val = m) → ∃ l ∈ R.labels, l.2.1.val = m

/-- Adding the two nonterminal roots preserves terminal origins. -/
theorem tailRequested_terminalLabelsFrom (p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) : TerminalLabelsFrom R (tailRequested p π R) := by
  intro ⟨l, mem, terminal⟩
  rcases Finset.mem_union.mp mem with listed | root
  · exact ⟨l, listed, terminal⟩
  · have level : l.2.1.val = p.val := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at root
      exact root.elim (congrArg (fun x : Bool × PacketLabel m => x.2.1.val))
        (congrArg (fun x : Bool × PacketLabel m => x.2.1.val))
    exact (p.isLt.ne (level.symm.trans terminal)).elim

/-- Mapping a listed product label to either factor preserves its depth. -/
theorem factorRequest_terminalLabelsFrom (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    (R : PacketRequest m n k b) : TerminalLabelsFrom R (factorRequest V₁ V₂ left R) := by
  classical
  intro ⟨l, mem, terminal⟩
  simp only [factorRequest, factorListedLabels, Finset.mem_biUnion, Finset.mem_image] at mem
  obtain ⟨input, selected, _, _, rfl⟩ := mem
  exact ⟨input, selected, terminal⟩

/-- The selected background room keeps the root-prepared terminal labels. -/
theorem backgroundRoomDemand_terminalLabelsFrom (V : PacketAtlas Tag F n b)
    (node p : Fin m) (π : Space p.val) (R : PacketRequest m n k b) :
    TerminalLabelsFrom R (backgroundRoomDemand V node p π R) :=
  tailRequested_terminalLabelsFrom p π R

/-- The terminal reads of a sum come from the request or one of its
two selected summand demands. -/
theorem sumLeafDemand_terminalLabelsFrom
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (first : TerminalLabelsFrom (summandRequest T₁.atlas T₂.atlas R) (firstSummandDemand T₁ T₂ R hR))
    (second : TerminalLabelsFrom (summandRequest T₁.atlas T₂.atlas R) (secondSummandDemand T₁ T₂ R hR)) :
    TerminalLabelsFrom R (sumLeafDemand T₁ T₂ R hR) := by
  intro ⟨l, mem, terminal⟩
  rcases Finset.mem_union.mp mem with inner | right
  · rcases Finset.mem_union.mp inner with root | left
    · exact tailRequested_terminalLabelsFrom p π R ⟨l, root, terminal⟩
    · exact first ⟨l, left, terminal⟩
  · exact second ⟨l, right, terminal⟩

/-- Terminal reads of a product come from a listed terminal output. -/
theorem productLeafDemand_terminalLabelsFrom
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R)
    (left : TerminalLabelsFrom (factorRequest T₁.atlas T₂.atlas true R)
      (leftDemand T₁ T₂ hN₁ hN₂ R hR))
    (right : TerminalLabelsFrom (factorRequest T₁.atlas T₂.atlas false R)
      (rightDemand T₁ T₂ hN₁ hN₂ R hR)) :
    TerminalLabelsFrom R (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) := by
  intro ⟨l, mem, terminal⟩
  rcases Finset.mem_union.mp mem with inner | rightMem
  · rcases Finset.mem_union.mp inner with root | leftMem
    · exact tailRequested_terminalLabelsFrom p (π + π') R ⟨l, root, terminal⟩
    · exact factorRequest_terminalLabelsFrom _ _ _ _ (left ⟨l, leftMem, terminal⟩)
  · exact factorRequest_terminalLabelsFrom _ _ _ _ (right ⟨l, rightMem, terminal⟩)

variable {hi : i.val + 1 < m} {ρ : Space i.val} {BD : BandData C D i hi ρ g}

/-- A band root reads no terminal label, and the known terminal originates
either in its request or in a child's selected input. -/
theorem bandDemand_terminalLabelsFrom (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i ρ R)
    (children : ∀ a ∈ bandChildKeys i R, TerminalLabelsFrom (childReq i ρ a R) (childDemand BD a R)) :
    TerminalLabelsFrom R (bandDemand BA RE R hR) := by
  classical
  intro ⟨l, mem, terminal⟩
  rcases (joinReqs_mem_labels _ _ _).mp mem with root | ⟨P, part, inP⟩
  · exact tailRequested_terminalLabelsFrom i ρ R ⟨l, root, terminal⟩
  simp only [demandParts, List.mem_cons, List.mem_map] at part
  rcases part with rfl | ⟨a, active, rfl⟩
  · have level := (RE.demand_only R hR).1 l.1 l.2 inP
    exact (i.isLt.ne (level.symm.trans terminal)).elim
  · obtain ⟨input, selected, leaf⟩ := children a active ⟨l, inP, terminal⟩
    exact ⟨input, (Finset.mem_filter.mp selected).1, leaf⟩

/-- The selected tail has no requested label before its first band. -/
def LabelsAtOrAfter (p : Fin m) (R : PacketRequest m n k b) : Prop :=
  ∀ l ∈ R.labels, p.val ≤ l.2.1.val

theorem tailRequested_labelsAtOrAfter {R : PacketRequest m n k b}
    (hR : PrefixTailRequest p π R) : LabelsAtOrAfter p (tailRequested p π R) :=
  fun l h => (tailRequested_isPrefix hR).1 l.1 l.2 h

theorem backgroundRoomDemand_labelsAtOrAfter (V : PacketAtlas Tag F n b)
    (node : Fin m) {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) :
    LabelsAtOrAfter p (backgroundRoomDemand V node p π R) :=
  tailRequested_labelsAtOrAfter hR

theorem sumLeafDemand_labelsAtOrAfter
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (first : LabelsAtOrAfter p (firstSummandDemand T₁ T₂ R hR))
    (second : LabelsAtOrAfter p (secondSummandDemand T₁ T₂ R hR)) :
    LabelsAtOrAfter p (sumLeafDemand T₁ T₂ R hR) := by
  intro l mem
  rcases Finset.mem_union.mp mem with inner | right
  · rcases Finset.mem_union.mp inner with root | left
    · exact tailRequested_labelsAtOrAfter hR l root
    · exact first l left
  · exact second l right

theorem productLeafDemand_labelsAtOrAfter
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p (π + π') R)
    (left : LabelsAtOrAfter p (leftDemand T₁ T₂ hN₁ hN₂ R hR))
    (right : LabelsAtOrAfter p (rightDemand T₁ T₂ hN₁ hN₂ R hR)) :
    LabelsAtOrAfter p (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) := by
  intro l mem
  rcases Finset.mem_union.mp mem with inner | rightMem
  · rcases Finset.mem_union.mp inner with root | leftMem
    · exact tailRequested_labelsAtOrAfter hR l root
    · exact left l leftMem
  · exact right l rightMem

/-- All labels of the band demand belong either to the band and its
requested part or to a later child demand. -/
theorem bandDemand_labelsAtOrAfter (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest i ρ R)
    (children : ∀ a ∈ bandChildKeys i R, LabelsAtOrAfter ⟨i.val + 1, hi⟩ (childDemand BD a R)) :
    LabelsAtOrAfter i (bandDemand BA RE R hR) := by
  intro l mem
  rcases (joinReqs_mem_labels _ _ _).mp mem with root | ⟨P, part, inP⟩
  · exact tailRequested_labelsAtOrAfter hR l root
  simp only [demandParts, List.mem_cons, List.mem_map] at part
  rcases part with rfl | ⟨a, active, rfl⟩
  · exact ((RE.demand_only R hR).1 l.1 l.2 inP).ge
  · exact Nat.le_of_lt (children a active l inP)

#print axioms tailRequested_terminalLabelsFrom
#print axioms factorRequest_terminalLabelsFrom
#print axioms backgroundRoomDemand_terminalLabelsFrom
#print axioms sumLeafDemand_terminalLabelsFrom
#print axioms productLeafDemand_terminalLabelsFrom
#print axioms bandDemand_terminalLabelsFrom
#print axioms bandDemand_labelsAtOrAfter

end Hilbert16.OwningSymbols
