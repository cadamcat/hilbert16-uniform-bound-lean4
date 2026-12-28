import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.Tails
/-! # Band tails whose demands read only items

The demand of a band tail joins the request of its root, the demand of its root estimates and the demands of its child tails at
the child requests. The child keys and the child requests read only the labels, the uses and the transitions of the request, so
the band tail reads only items, or only the data before the ceiling, when its root estimates and its child tails do.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,141–158,315–354`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

open private joinReqs demandParts childDemand from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Band

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val}
  {root : Bool → LiftedFunction Tag (n + k)} {BD : BandData C D i hi π root}

/-- The demand of band root estimates reads only the items of its request. -/
def BandRootEstimates.ReadsItems {BA : BandAtlas BD} (RE : BandRootEstimates BA) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (hR' : PrefixTailRequest i π R'), R.AgreeOnItems R' →
    (RE.demand R hR).AgreeOnItems (RE.demand R' hR')

/-- The demand of band root estimates reads only the data of its request fixed before the ceiling. -/
def BandRootEstimates.ReadsBeforeCeiling {BA : BandAtlas BD} (RE : BandRootEstimates BA) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (hR' : PrefixTailRequest i π R'), R.SameBeforeCeiling R' →
    (RE.demand R hR).SameBeforeCeiling (RE.demand R' hR')

theorem bandChildKeys_congr (i : Fin m) {R R' : PacketRequest m n k b} (h1 : R'.labels = R.labels)
    (h2 : R'.transitions = R.transitions) (h3 : R'.domainUses = R.domainUses) : bandChildKeys i R' = bandChildKeys i R := by
  unfold bandChildKeys
  rw [h1, h2, h3]

theorem agreeOnItems_childReq (i : Fin m) (π : Space i.val) (a : ℝ) {R R' : PacketRequest m n k b} (h : R.AgreeOnItems R') :
    (childReq i π a R).AgreeOnItems (childReq i π a R') :=
  ⟨by dsimp only [childReq]; rw [h.labels], h.retainedJoins,
    by dsimp only [childReq]; rw [h.domainUses],
    by dsimp only [childReq]; rw [h.transitions], h.normalizations, h.ordinary,
    h.ordinaryDomainRequirements⟩

theorem sameBeforeCeiling_childReq (i : Fin m) (π : Space i.val) (a : ℝ) {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') : (childReq i π a R).SameBeforeCeiling (childReq i π a R') :=
  ⟨by dsimp only [childReq]; rw [h.labels], h.retainedJoins,
    by dsimp only [childReq]; rw [h.domainUses], h.derivatives,
    by dsimp only [childReq]; rw [h.transitions], h.normalizations, h.jetOrder, h.taylorOrder,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩

/-- A band tail reads only items when its root estimates and its child tails do.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,315–354`. -/
theorem bandTailCoreOf_readsItems (BA : BandAtlas BD) (RE : BandRootEstimates BA) (hRE : RE.ReadsItems)
    (hchild : ∀ a, (BD.tail a).ReadsItems) : (bandTailCoreOf BA RE).ReadsItems := by
  intro R R' hR hR' h
  change (joinReqs (tailRequested i π R) (demandParts BA RE R hR)).AgreeOnItems
    (joinReqs (tailRequested i π R') (demandParts BA RE R' hR'))
  unfold joinReqs demandParts
  rw [bandChildKeys_congr i h.labels h.transitions h.domainUses]
  simp only [List.foldl_cons]
  exact agreeOnItems_foldl_unionReq _ (fun a => hchild a _ _ _ _ (agreeOnItems_childReq i π a h))
    (agreeOnItems_unionReq (agreeOnItems_tailRequested i π h) (hRE R R' hR hR' h))

/-- A band tail reads only the data before the ceiling when its root estimates and its child tails do.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,315–354,417–429`. -/
theorem bandTailCoreOf_readsBeforeCeiling (BA : BandAtlas BD) (RE : BandRootEstimates BA) (hRE : RE.ReadsBeforeCeiling)
    (hchild : ∀ a, (BD.tail a).ReadsBeforeCeiling) : (bandTailCoreOf BA RE).ReadsBeforeCeiling := by
  intro R R' hR hR' h
  change (joinReqs (tailRequested i π R) (demandParts BA RE R hR)).SameBeforeCeiling
    (joinReqs (tailRequested i π R') (demandParts BA RE R' hR'))
  unfold joinReqs demandParts
  rw [bandChildKeys_congr i h.labels h.transitions h.domainUses]
  simp only [List.foldl_cons]
  exact sameBeforeCeiling_foldl_unionReq _ (fun a => hchild a _ _ _ _ (sameBeforeCeiling_childReq i π a h))
    (sameBeforeCeiling_unionReq (sameBeforeCeiling_tailRequested i π h) (hRE R R' hR hR' h))

/-- The demand of band root estimates names only the ordinary domains named by its request. -/
def BandRootEstimates.KeepsNamed {BA : BandAtlas BD} (RE : BandRootEstimates BA) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R), (RE.demand R hR).NamedWithin R

theorem childReq_namedWithin (i : Fin m) (π : Space i.val) (a : ℝ) (R : PacketRequest m n k b) :
    (childReq i π a R).NamedWithin R := fun _ h => h

/-- A band tail names only the domains of its request when its root estimates and its child tails do.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,315–354`. -/
theorem bandTailCoreOf_keepsNamed (BA : BandAtlas BD) (RE : BandRootEstimates BA) (hRE : RE.KeepsNamed)
    (hchild : ∀ a, (BD.tail a).KeepsNamed) : (bandTailCoreOf BA RE).KeepsNamed := by
  intro R hR
  change (joinReqs (tailRequested i π R) (demandParts BA RE R hR)).NamedWithin R
  unfold joinReqs demandParts
  simp only [List.foldl_cons]
  exact namedWithin_foldl_unionReq _ (fun a => (hchild a _ _).trans (childReq_namedWithin i π a R))
    (namedWithin_unionReq (namedWithin_tailRequested i π) (hRE R hR))

end Band

/-- The demand of the root of a symbol band names only the domains of its request. -/
theorem symbolDemand_namedWithin (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m) (R : PacketRequest m n k b) :
    (symbolDemand C i hi R).NamedWithin R := fun _ h => h

/-- The demand of the root of a symbol band reads only the items of its request.
Source: `04-calculus.tex:141–158,291–313`. -/
theorem symbolDemand_agreeOnItems (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m) {R R' : PacketRequest m n k b}
    (h : R.AgreeOnItems R') : (symbolDemand C i hi R).AgreeOnItems (symbolDemand C i hi R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

/-- The demand of the root of a symbol band reads only the data of its request fixed before the ceiling.
Source: `04-calculus.tex:141–158,291–313`. -/
theorem symbolDemand_sameBeforeCeiling (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m) {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') : (symbolDemand C i hi R).SameBeforeCeiling (symbolDemand C i hi R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

#print axioms bandTailCoreOf_readsItems
#print axioms bandTailCoreOf_readsBeforeCeiling
#print axioms bandTailCoreOf_keepsNamed

end Hilbert16.OwningSymbols
