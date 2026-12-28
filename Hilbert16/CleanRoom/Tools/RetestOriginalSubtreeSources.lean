import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestFrameTailContext
import Hilbert16.CleanRoom.Tools.RetestOriginalSubtreeCore
import Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
/-! # Exact original sources of literal raw subtrees -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Filter Classical Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open private preparedTailDomain preparedTailDomain_prefix preparedTailDomain_outside
  preparedTailRaw_jet_prefix preparedTailRaw_jet_outside preparedSubtreeEval liftedDefect_of_jet_zero
  liftedDefect_eq_of_jet_eq from Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {hp : 0 < p.val} {π : Space p.val}
  {R W : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
  (hW : (tailRequested p π R).Refines W) {ι : Type} (A : ControlledPacketTests F b W ι)
  (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
  (H : RateThreshold m)

/-- The selected subtree's ready occurrence is a paid occurrence in the
original base response. -/
theorem originalSubtree_mainRegion (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (pay : ∀ v ∈ B.threshold.comparisons, v ∈ H.comparisons) :
    ((A.test i).onTail (tailRequested p π R)
      ((originalSubtreeCore C D p hp π).evaluate R hR W hW (A.test i) (E i)).room).mainRegion
      (tailRequested p π R) H sign j α ⊆ (A.test i).sourceRegion B.threshold sign j (PacketAtom.raw (C := C) sign ⟨j.castSucc,α⟩) := by
  let L := (originalSubtreeCore C D p hp π).evaluate R hR W hW (A.test i) (E i)
  have orig := (A.test i).ownerRegion_onTail_subset L.room
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  intro z hz
  exact ⟨⟨orig sign j .band hz.1.1,(sub_le_sub_left back _).trans hz.1.2.1,
    fun v hv => hz.1.2.2 v (pay v hv)⟩,
    tail_demand_inclusion (T := A.test i) hW.1 hW.2.2.2.1
      (PacketTest.mainDemandAt_mono orig hz.2)⟩

variable (pay : ∀ v ∈ B.threshold.comparisons, v ∈ H.comparisons)
  (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
  (ha : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc,α⟩)
  (word : List (ComplexDerivativeSlot (n+k))) (hw : word ∈ (tailRequested p π R).derivatives)
  (direction : DefectDirection (n+k))

/-- Under the retained prefix use the actual original raw source terms,
with no change of their support, costs or precision. -/
def originalSubtreeSourcesUnder (under : UnderPrefix p π ⟨j.castSucc,α⟩) :
    TailSourcesOn ((originalSubtreeCore C D p hp π).evaluate R hR W hW (A.test i) (E i))
      sign j α word direction H := by
  let M := PreparedPacketEvaluationMap.identity C
  let dec := B.sources i sign j (.raw sign ⟨j.castSucc,α⟩)
    (Or.inl ⟨α,rfl,tail_requested_inclusion hW.1 hW.2.2.2.1 ha⟩) word (hW.2.2.1 hw) direction
  let L := (originalSubtreeCore C D p hp π).evaluate R hR W hW (A.test i) (E i)
  have region := originalSubtree_mainRegion (D := D) (hp := hp) hR hW A E B H i sign j α pay
  have jets : (L.raw sign ⟨j.castSucc,α⟩).jet = ((E i).raw sign ⟨j.castSucc,α⟩).jet :=
    preparedTailRaw_jet_prefix M p π hW (E i) sign ⟨j.castSucc,α⟩ under
  have domains : L.domain sign ⟨j.castSucc,α⟩ = (E i).domain sign ⟨j.castSucc,α⟩ :=
    preparedTailDomain_prefix (M.evaluateOverlay hW (E i)) p π sign ⟨j.castSucc,α⟩ under
  refine {
    count := dec.count
    cutoff := fun _ c => ⟨(E i).cutoffDomain c,(E i).cutoff c⟩
    source := fun q => (dec.source q).raiseThreshold (fun v h v' hv' => h v' (pay v' hv'))
    domain := fun z hz => ?_
    exact_sum := fun z hz => ?_
    root_count := dec.root_count }
  · change z ∈ L.domain sign ⟨j.castSucc,α⟩
    rw [domains]
    exact dec.atom_domain (region hz)
  · change liftedDefect (L.raw sign ⟨j.castSucc,α⟩) word direction z = ∑ q, (dec.source q).value z
    rw [liftedDefect_eq_of_jet_eq _ _ jets]
    exact dec.exact_sum z (region hz)

/-- Outside its retained prefix the literal original subtree has the
zero raw, and its supported defect decomposition is empty. -/
def originalSubtreeSourcesOutside (outside : ¬ UnderPrefix p π ⟨j.castSucc,α⟩) :
    TailSourcesOn ((originalSubtreeCore C D p hp π).evaluate R hR W hW (A.test i) (E i))
      sign j α word direction H where
  count := 0
  cutoff := Fin.elim0
  source := fun q => Fin.elim0 q
  domain := by
    intro z _
    change z ∈ preparedTailDomain ((PreparedPacketEvaluationMap.identity C).evaluateOverlay hW (E i))
      p π sign ⟨j.castSucc,α⟩
    rw [preparedTailDomain_outside _ _ _ _ _ outside]
    trivial
  exact_sum := by
    intro z _
    let L := (originalSubtreeCore C D p hp π).evaluate R hR W hW (A.test i) (E i)
    have jets : (L.raw sign ⟨j.castSucc,α⟩).jet = fun _ _ => 0 :=
      preparedTailRaw_jet_outside (PreparedPacketEvaluationMap.identity C) p π hW (E i) sign ⟨j.castSucc,α⟩ outside
    have zero := liftedDefect_of_jet_zero (L.raw sign ⟨j.castSucc,α⟩) jets (word := word)
      (direction := direction) (z := z)
    simpa using zero
  root_count := fun _ => rfl

#print axioms originalSubtreeSourcesUnder
#print axioms originalSubtreeSourcesOutside

end Hilbert16.OwningSymbols
