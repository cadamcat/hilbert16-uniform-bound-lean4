import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
/-! # Finite unions of requests with their geometric controls -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {m n k : ℕ} {b : Space n}

private def unionWithBuffers (L U : PacketRequest m n k b) : PacketRequest m n k b :=
  { unionReq L U with angularBufferPowers := L.angularBufferPowers ++ U.angularBufferPowers }

private theorem paid_by_union_left (L U : PacketRequest m n k b) : PaysFiniteRequest L (unionWithBuffers L U) :=
  ⟨unionReq_refines_left L U, fun _ h => List.mem_append_left _ h, min_le_left _ _, le_max_left _ _⟩

private theorem paid_by_union_right (L U : PacketRequest m n k b) : PaysFiniteRequest U (unionWithBuffers L U) :=
  ⟨unionReq_refines_right L U, fun _ h => List.mem_append_right _ h, min_le_right _ _, le_max_right _ _⟩

/-- The finite list of selected plans is united before the source is
chosen. The request keeps all finite demands and numerical controls.
Source: 03-separation.tex:91–112,132–172,187–205; 04-calculus.tex:291–313,315–354. -/
def appendFiniteDemand (R : PacketRequest m n k b) :
    List (PacketRequest m n k b) → PacketRequest m n k b :=
  List.foldr unionWithBuffers R

theorem appendFiniteDemand_pays (R : PacketRequest m n k b) (L : List (PacketRequest m n k b)) :
    PaysFiniteRequest R (appendFiniteDemand R L) ∧ ∀ W ∈ L, PaysFiniteRequest W (appendFiniteDemand R L) := by
  induction L with
  | nil => exact ⟨⟨R.refines_refl, fun _ h => h, le_rfl, le_rfl⟩, fun _ h => (List.not_mem_nil h).elim⟩
  | cons h t ih =>
    have tail : PaysFiniteRequest (appendFiniteDemand R t) (appendFiniteDemand R (h :: t)) :=
      paid_by_union_right h (appendFiniteDemand R t)
    refine ⟨ih.1.trans tail, ?_⟩
    intro W mem
    rcases List.mem_cons.mp mem with equal | inTail
    · subst W
      exact paid_by_union_left h (appendFiniteDemand R t)
    · exact (ih.2 W inTail).trans tail

open Classical in
/-- The union of requests which agree before the ceiling agree before the ceiling. -/
theorem sameBeforeCeiling_unionReq {X X' Y Y' : PacketRequest m n k b} (hX : X.SameBeforeCeiling X')
    (hY : Y.SameBeforeCeiling Y') : (unionReq X Y).SameBeforeCeiling (unionReq X' Y') :=
  ⟨congrArg₂ (· ∪ ·) hX.labels hY.labels, congrArg₂ (· ∪ ·) hX.retainedJoins hY.retainedJoins,
    congrArg₂ (· ++ ·) hX.domainUses hY.domainUses, congrArg₂ (· ∪ ·) hX.derivatives hY.derivatives,
    congrArg₂ (· ++ ·) hX.transitions hY.transitions, congrArg₂ (· ∪ ·) hX.normalizations hY.normalizations,
    congrArg₂ max hX.jetOrder hY.jetOrder, congrArg₂ max hX.taylorOrder hY.taylorOrder, hX.angularBufferPowers,
    congrArg₂ min hX.safeIntervalLength hY.safeIntervalLength,
    congrArg₂ max hX.collarWindowConstant hY.collarWindowConstant, congrArg₂ roomInter hX.ordinary hY.ordinary,
    congrArg₂ (· ++ ·) hX.ordinaryDomainRequirements hY.ordinaryDomainRequirements⟩

private theorem sameBeforeCeiling_unionWithBuffers {X X' Y Y' : PacketRequest m n k b} (hX : X.SameBeforeCeiling X')
    (hY : Y.SameBeforeCeiling Y') : (unionWithBuffers X Y).SameBeforeCeiling (unionWithBuffers X' Y') :=
  let h := sameBeforeCeiling_unionReq hX hY
  ⟨h.labels, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations, h.jetOrder,
    h.taylorOrder, congrArg₂ (· ++ ·) hX.angularBufferPowers hY.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩

/-- The united finite demands of requests which agree before the ceiling agree before the ceiling. -/
theorem appendFiniteDemand_sameBeforeCeiling {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R')
    {L L' : List (PacketRequest m n k b)} (hL : List.Forall₂ PacketRequest.SameBeforeCeiling L L') :
    (appendFiniteDemand R L).SameBeforeCeiling (appendFiniteDemand R' L') := by
  induction hL with
  | nil => exact h
  | cons head _ tail => exact sameBeforeCeiling_unionWithBuffers head tail

#print axioms appendFiniteDemand_pays
#print axioms appendFiniteDemand_sameBeforeCeiling

end Hilbert16.CleanRoom.JointGrowth
