import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.PlanningRooms
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePlanningTube
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.WorkingSourceClosure
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePushLargerCompact
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWorkingRoomFacts
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set Filter
open scoped Topology

/-- Insertion of the fixed passive value is continuous. -/
private theorem passiveInsertC_continuous {n q : ℕ} (r : Space q) :
    Continuous (passiveInsertC r : ComplexSpace n → ComplexSpace (n + q)) := by
  apply continuous_pi
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa [passiveInsertC] using
      (continuous_apply j : Continuous fun t : ComplexSpace n => t j)
  · intro j
    simpa [passiveInsertC] using
      (continuous_const : Continuous fun _ : ComplexSpace n => (r j : ℂ))

/-- Ordinary projection forgets the inserted passive value. -/
private theorem passiveOrdinaryProjection_passiveInsertC {n q : ℕ}
    (r : Space q) (t : ComplexSpace n) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q (passiveInsertC r t) = t := by
  ext j
  simp [passiveOrdinaryProjection, passiveInsertC, coordinateSelector_apply, Fin.append_left]

private theorem passivePushRequest_larger {m n q k : ℕ} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) :
    (passivePushRequest r R).ordinary.larger = passivePlanningLarger r R.ordinary := rfl

private theorem passiveWorkingRequest_larger {m n q k : ℕ} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b) :
    (passiveWorkingRequest r R W).ordinary.larger =
      passiveWorkingLarger r R.ordinary W.ordinary := rfl

private theorem passiveJoinRequest_labels {m n q k : ℕ} {b : Space n} (r : Space q)
    (W : PacketRequest m n k b) (R' : PacketRequest m (n + q) k (Fin.append b r))
    (ε : ℝ) (hε : 0 < ε) :
    (passiveJoinRequest r W R' ε hε).labels = R'.labels := rfl

private theorem passiveJoinRequest_domainUses {m n q k : ℕ} {b : Space n} (r : Space q)
    (W : PacketRequest m n k b) (R' : PacketRequest m (n + q) k (Fin.append b r))
    (ε : ℝ) (hε : 0 < ε) :
    (passiveJoinRequest r W R' ε hε).domainUses = R'.domainUses := rfl

private theorem passiveJoinRequest_transitions {m n q k : ℕ} {b : Space n} (r : Space q)
    (W : PacketRequest m n k b) (R' : PacketRequest m (n + q) k (Fin.append b r))
    (ε : ℝ) (hε : 0 < ε) :
    (passiveJoinRequest r W R' ε hε).transitions = R'.transitions := rfl

private theorem passiveWorkingRequest_labels {m n q k : ℕ} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b) :
    (passiveWorkingRequest r R W).labels = W.labels := rfl

private theorem passiveWorkingRequest_domainUses {m n q k : ℕ} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b) :
    (passiveWorkingRequest r R W).domainUses = W.domainUses := rfl

private theorem passiveWorkingRequest_transitions {m n q k : ℕ} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b) :
    (passiveWorkingRequest r R W).transitions = W.transitions := rfl

/-- Refinement of the push puts the old larger set in the original passive tube. -/
private theorem passivePush_larger_in_tube {m n q k : ℕ} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (refines : (passivePushRequest r R).Refines W) :
    W.ordinary.larger ⊆ passivePushLarger r R.ordinary := by
  rcases refines with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarger, _⟩
  have hplan : W.ordinary.larger ⊆ passivePlanningLarger r R.ordinary := by
    rwa [passivePushRequest_larger] at hlarger
  exact hplan.trans (passivePlanningLarger_subset_tube r R.ordinary)

/-- Inserting the passive value sends the closed old larger set into the closed
working larger set. The push refinement lands in the planning slice, hence in
the passive tube, and the working-room facts put the inserted point in the
working larger set. Continuity passes the inclusion to closures. -/
private theorem passiveWorking_insert_closure {m n q k : ℕ} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (refines : (passivePushRequest r R).Refines W) :
    MapsTo (passiveInsertC r) (closure W.ordinary.larger)
      (closure (passiveWorkingRequest r R W).ordinary.larger) := by
  have htube : W.ordinary.larger ⊆ passivePushLarger r R.ordinary :=
    passivePush_larger_in_tube r R W refines
  have hmap : MapsTo (passiveInsertC r) W.ordinary.larger
      (passiveWorkingRequest r R W).ordinary.larger := by
    intro t ht
    have hdist : dist (fun j : Fin q => (r j : ℂ)) (fun j => (r j : ℂ)) <
        R.ordinary.slack / 2 := by
      rw [dist_self]
      exact half_pos R.ordinary.slack_positive
    have hmem := (passiveWorkingRoomFacts r R.ordinary).2 W.ordinary htube t ht
      (fun j => (r j : ℂ)) hdist
    rwa [passiveWorkingRequest_larger, passiveInsertC]
  exact hmap.closure (passiveInsertC_continuous r)

/-- A closed old set whose passive insertion lands in a closed set contained in
a literal ordinary preimage is itself contained in the projected set. -/
private theorem closure_subset_of_insert {n q : ℕ} (r : Space q)
    {S : Set (ComplexSpace n)} {T : Set (ComplexSpace (n + q))}
    {U : Set (ComplexSpace n)}
    (hmap : MapsTo (passiveInsertC r) (closure S) (closure T))
    (hT : closure T ⊆ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U) :
    closure S ⊆ U := by
  intro x hx
  have hxU : passiveOrdinaryProjection (𝕜 := ℂ) n q (passiveInsertC r x) ∈ U := hT (hmap hx)
  rw [passiveOrdinaryProjection_passiveInsertC] at hxU
  exact hxU

private theorem passiveCore_tree_children {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (q : ℕ) (r : Space q) (sign : Bool) (j : Fin m) (α : Space j.val) :
    (passiveCore P q r).tree.children sign j α = P.core.tree.children sign j α := rfl

private theorem passiveCore_background_children {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (q : ℕ) (r : Space q) (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) :
    ((passiveCore P q r).backgroundAtlas l).tree.children sign j α =
      (P.core.backgroundAtlas l).tree.children sign j α := rfl

private theorem passiveCore_transitionDomains {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (q : ℕ) (r : Space q) (t : TransitionRequest m) :
    (passiveCore P q r).transitionDomains t =
      (P.core.transitionDomains t).map
        (fun U => passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U) := rfl

private theorem passiveCore_labelDomains {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (q : ℕ) (r : Space q) (x : Bool × PacketLabel m) :
    (passiveCore P q r).labelDomains x =
      (P.core.labelDomains x).map
        (fun U => passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U) := rfl

private theorem passiveCore_useDomains {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (q : ℕ) (r : Space q) (u : PacketDomainUse m) :
    (passiveCore P q r).useDomains u =
      (P.core.useDomains u).map
        (fun U => passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U) := rfl

private theorem passiveCore_coefficient_domain {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (q : ℕ) (r : Space q) (sign : Bool) (ν : Space m) :
    ((passiveCore P q r).coefficient sign ν).domain =
      passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹'
        ((P.core.coefficient sign ν).domain) := rfl

/-- New labels of the old request over the join are the new labels of the
working request over the later extension: the lists agree, and the passive
trees have the same children. -/
private theorem passive_newLabel_transfer {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (r : Space q) (R : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b) (R' : PacketRequest m (n + q) k (Fin.append b r))
    (ε : ℝ) (hε : 0 < ε) (sign : Bool) (α : PacketLabel m)
    (hNew : PacketRequest.NewLabel P.core W (passiveJoinRequest r W R' ε hε) sign α) :
    PacketRequest.NewLabel (passiveCore P q r) (passiveWorkingRequest r R W) R' sign α := by
  rcases hNew with ⟨hmem, hnot⟩ | ⟨u, hu, hunot, hsign, hlab⟩ |
      ⟨t, ht, hnot, a, ha, hchild⟩
  · exact Or.inl ⟨by rwa [passiveJoinRequest_labels] at hmem,
      by rwa [← passiveWorkingRequest_labels] at hnot⟩
  · exact Or.inr <| Or.inl ⟨u, by rwa [passiveJoinRequest_domainUses] at hu,
      by rwa [← passiveWorkingRequest_domainUses] at hunot, hsign, hlab⟩
  · refine Or.inr <| Or.inr ⟨t, ?_, ?_, a, ha, ?_⟩
    · rwa [passiveJoinRequest_transitions] at ht
    · rwa [← passiveWorkingRequest_transitions] at hnot
    · rcases hchild with ⟨hsign, hmem, rfl⟩ | ⟨j, l, hmem, rfl⟩
      · refine Or.inl ⟨hsign, ?_, rfl⟩
        rwa [← passiveCore_tree_children P q r sign t.band t.prefixValues] at hmem
      · refine Or.inr ⟨j, l, ?_, rfl⟩
        rwa [← passiveCore_background_children P q r l sign j 0] at hmem

/-- A domain listed for a new transition, label or use of the join is the
ordinary projection of a domain listed for that same new item by the passive core. -/
private theorem passive_newItem_preimage {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (r : Space q) (R : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b) (R' : PacketRequest m (n + q) k (Fin.append b r))
    (ε : ℝ) (hε : 0 < ε) {U : Set (ComplexSpace n)}
    (hU : PacketRequest.NewItemDomain P.core W (passiveJoinRequest r W R' ε hε) U) :
    PacketRequest.NewItemDomain (passiveCore P q r) (passiveWorkingRequest r R W) R'
      (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U) := by
  rcases hU with ⟨t, ht, hnot, hUt⟩ | ⟨x, hx, hnot, hUx⟩ | ⟨u, hu, hnot, hUu⟩
  · refine Or.inl ⟨t, ?_, ?_, ?_⟩
    · rwa [passiveJoinRequest_transitions] at ht
    · rwa [← passiveWorkingRequest_transitions] at hnot
    · rw [passiveCore_transitionDomains]
      exact List.mem_map.mpr ⟨U, hUt, rfl⟩
  · refine Or.inr <| Or.inl ⟨x, ?_, ?_, ?_⟩
    · rwa [passiveJoinRequest_labels] at hx
    · rwa [← passiveWorkingRequest_labels] at hnot
    · rw [passiveCore_labelDomains]
      exact List.mem_map.mpr ⟨U, hUx, rfl⟩
  · refine Or.inr <| Or.inr ⟨u, ?_, ?_, ?_⟩
    · rwa [passiveJoinRequest_domainUses] at hu
    · rwa [← passiveWorkingRequest_domainUses] at hnot
    · rw [passiveCore_useDomains]
      exact List.mem_map.mpr ⟨U, hUu, rfl⟩

/-- Room fit of a passive working request transfers to its actual source
request and the join request, including the source's item domain lists.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,1089–1144. -/
/- Insert the passive germ using passiveWorkingRequest_sourceClosure.
New labels of W to the join are precisely the full working request's new
labels: trees, labels, uses and transitions agree under the pullback.
Coefficient domains and each mapped item domain are inverse images under
ordinary projection. New joined requirements are images of new full
requirements, so insertion supplies their closure witnesses. -/
theorem passiveWorkingRequest_sourceRoomFits
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (refines : (passivePushRequest r R).Refines W)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (fit : OrdinaryRoomFits (passiveCore P q r) (passiveWorkingRequest r R W) R')
    (epsilon : ℝ) (positive : 0 < epsilon) :
    OrdinaryRoomFits P.core W (passiveJoinRequest r W R' epsilon positive) := by
  rcases fit with ⟨hLabel, hRequirements, hItem⟩
  have hclosure : MapsTo (passiveInsertC r) (closure W.ordinary.larger)
      (closure (passiveWorkingRequest r R W).ordinary.larger) :=
    passiveWorking_insert_closure r R W refines
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hNew
    have hNew' : PacketRequest.NewLabel (passiveCore P q r)
        (passiveWorkingRequest r R W) R' sign α :=
      passive_newLabel_transfer P r R W R' epsilon positive sign α hNew
    have hsub := hLabel sign α hα hNew'
    rw [passiveCore_coefficient_domain] at hsub
    exact closure_subset_of_insert r hclosure hsub
  · intro U hU hnot
    obtain ⟨V, hV, hNew, rfl⟩ :=
      passiveJoinRequest_new_requirement r R W R' epsilon positive refines hU hnot
    intro x hx
    exact ⟨passiveInsertC r x, hRequirements V hV hNew (hclosure hx),
      passiveOrdinaryProjection_passiveInsertC r x⟩
  · intro U hU
    have hpre : PacketRequest.NewItemDomain (passiveCore P q r)
        (passiveWorkingRequest r R W) R'
        (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U) :=
      passive_newItem_preimage P r R W R' epsilon positive hU
    exact closure_subset_of_insert r hclosure (hItem _ hpre)

end Hilbert16.OrdinaryPacketPackages
