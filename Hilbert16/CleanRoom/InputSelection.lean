import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorTree
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-! # Exact input lists for Taylor words above zero prefixes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Set Hilbert16.Blueprint Hilbert16.AnalyticOperations

variable {Tag : Type} {M N K s : ℕ} {G : FlagSignature M K} {c : Space N}
  {C : PacketCore Tag G N c} (Z : PacketTuple C s)

open Classical in
/-- Each nonterminal label needs its actual zero prefix and
each original input letter in the completed finite alphabet.
Terminal coefficients are ordinary functions.
Source: `04-calculus.tex:95–109,128–134,245–285,623–652`. -/
def completedRawInputLabels (sign : Bool) (x : PacketLabel M) : Finset (PacketLabel M) :=
  if x.1.val = M then ∅ else
    insert ⟨x.1,0⟩ (Finset.univ.biUnion fun w : CompletedPrefixTaylorIndex Z sign x.1 x.2 =>
      Finset.univ.image fun l : Fin w.1.val.length =>
        (⟨x.1,exponentCoordinates x.1.val (w.1.val.get l)⟩ : PacketLabel M))

def completedRawSourceDomainUses (uses : List (PacketDomainUse M)) : List (PacketDomainUse M) :=
  uses.flatMap fun u => match u.backgroundNode with
    | none => (completedRawInputLabels Z u.sign u.label).toList.map fun x => {u with label := x}
    | some _ => []

open Classical in
/-- Add just the label and region dependencies. The owning
bands, collars, fringes and numerical controls are unchanged.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–109,623–652`. -/
def completedRawSourcePlan (R : PacketRequest M N K c) : PacketPlan R where
  working := { R with
    labels := R.labels ∪ R.labels.biUnion fun x =>
      (completedRawInputLabels Z x.1 x.2).image fun a => (x.1,a)
    domainUses := R.domainUses ++ completedRawSourceDomainUses Z R.domainUses }
  refines := ⟨Finset.subset_union_left,Subset.rfl,Subset.rfl,fun _ h => List.mem_append_left _ h,
    le_rfl,fun _ => le_rfl,fun _ h => h,Subset.rfl,le_rfl,le_rfl,
    le_rfl,Subset.rfl,Subset.rfl,fun _ h => h⟩

#print axioms completedRawInputLabels
#print axioms completedRawSourcePlan

end Hilbert16.CleanRoom.RawStack
