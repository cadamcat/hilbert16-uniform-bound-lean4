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
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set Filter
open scoped Topology

/-- The closure of a passive working room lies over the closure of the old room: the working
larger set sits in the preimage of the old larger set, and the ordinary projection is continuous. -/
private theorem passiveWorking_closure_preimage
    {m n q k : ℕ} {b : Space n} (r : Space q)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b) {V : Set (ComplexSpace n)}
    (hV : closure W.ordinary.larger ⊆ V) :
    closure (passiveWorkingRequest r R₀ W).ordinary.larger ⊆
      (passiveOrdinaryProjection (𝕜 := ℂ) n q) ⁻¹' V := by
  have hsub : (passiveWorkingRequest r R₀ W).ordinary.larger ⊆
      (passiveOrdinaryProjection (𝕜 := ℂ) n q) ⁻¹' W.ordinary.larger := by
    intro x hx
    have hlarger : (passiveWorkingRequest r R₀ W).ordinary.larger =
        passiveWorkingLarger r R₀.ordinary W.ordinary := rfl
    rw [hlarger] at hx
    obtain ⟨_, hxW, _⟩ := hx
    exact hxW
  exact ((closure_mono hsub).trans
      ((passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous.closure_preimage_subset _)).trans
    (preimage_mono hV)

private theorem passiveCore_coefficient_domain
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q) (sign : Bool) (ν : Space m) :
    ((passiveCore P q r).coefficient sign ν).domain =
      (passiveOrdinaryProjection (𝕜 := ℂ) n q) ⁻¹'
        ((P.core.coefficient sign ν).domain) := rfl

private theorem passiveCore_transitionDomains
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q) (t : TransitionRequest m) :
    (passiveCore P q r).transitionDomains t =
      (P.core.transitionDomains t).map
        (fun U => (passiveOrdinaryProjection (𝕜 := ℂ) n q) ⁻¹' U) := rfl

private theorem passiveCore_labelDomains
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q) (x : Bool × PacketLabel m) :
    (passiveCore P q r).labelDomains x =
      (P.core.labelDomains x).map
        (fun U => (passiveOrdinaryProjection (𝕜 := ℂ) n q) ⁻¹' U) := rfl

private theorem passiveCore_useDomains
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q) (u : PacketDomainUse m) :
    (passiveCore P q r).useDomains u =
      (P.core.useDomains u).map
        (fun U => (passiveOrdinaryProjection (𝕜 := ℂ) n q) ⁻¹' U) := rfl

private theorem passiveWorking_transitions
    {m n q k : ℕ} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b) :
    (passiveWorkingRequest r R W).transitions = W.transitions := rfl

private theorem passiveWorking_labels
    {m n q k : ℕ} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b) :
    (passiveWorkingRequest r R W).labels = W.labels := rfl

private theorem passiveWorking_domainUses
    {m n q k : ℕ} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b) :
    (passiveWorkingRequest r R W).domainUses = W.domainUses := rfl

/-- New labels of the restored working request are the new labels of the old request: the
passive tree keeps the same children, and the working requests carry the old labels, uses and
transitions. -/
private theorem passiveRestored_newLabel
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W W' : PacketRequest m n k b)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (sign : Bool) (α : PacketLabel m) :
    PacketRequest.NewLabel (passiveCore P q r) (passiveWorkingRequest r R₀ W)
        (passiveWorkingRequest r (R'.withRoom R₀.ordinary) W') sign α ↔
      PacketRequest.NewLabel P.core W W' sign α := Iff.rfl

/-- Source room fit transfers to a reached passive request that restores
the original outer room and keeps the full later domain requirements.
Source: 03-separation.tex:91–112;04-calculus.tex:34–77,95–127,1089–1144. -/
/- Projection maps the closure of the current working larger set into
closure W.larger by continuity. Use sourceFit for new labels and the actual
mapped transition, label and use domain lists. The full request fits
its new domains, and source room fit gives the new cylindrical domains. -/
theorem passiveRestoredWorkingRequest_roomFits
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (W' : PacketRequest m n k b)
    (fullFit : OrdinaryRoomFits (passiveCore P q r) (passiveWorkingRequest r R₀ W) R')
    (sourceFit : OrdinaryRoomFits P.core W W') :
    OrdinaryRoomFits (passiveCore P q r) (passiveWorkingRequest r R₀ W)
      (passiveWorkingRequest r (R'.withRoom R₀.ordinary) W') := by
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    rw [passiveCore_coefficient_domain P r sign (α.terminalExponent hα)]
    exact passiveWorking_closure_preimage r R₀ W
      (sourceFit.1 sign α hα ((passiveRestored_newLabel P r R₀ W W' R' sign α).mp hnew))
  · intro U hU hnot
    rcases List.mem_append.mp hU with hU | hU
    · exact fullFit.2.1 U hU hnot
    · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
      have hNew : V ∉ W.ordinaryDomainRequirements := fun hVold =>
        hnot (List.mem_append_right _ (List.mem_map_of_mem hVold))
      exact passiveWorking_closure_preimage r R₀ W (sourceFit.2.1 V hV hNew)
  · intro U hU
    rcases hU with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩
    · rw [passiveCore_transitionDomains P r t] at hU
      obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
      have htW : t ∈ W'.transitions := by
        rwa [passiveWorking_transitions r (R'.withRoom R₀.ordinary) W'] at ht
      have hnotW : t ∉ W.transitions := by
        rwa [passiveWorking_transitions r R₀ W] at hnot
      exact passiveWorking_closure_preimage r R₀ W
        (sourceFit.2.2 V (Or.inl ⟨t, htW, hnotW, hV⟩))
    · rw [passiveCore_labelDomains P r x] at hU
      obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
      have hxW : x ∈ W'.labels := by
        rwa [passiveWorking_labels r (R'.withRoom R₀.ordinary) W'] at hx
      have hnotW : x ∉ W.labels := by
        rwa [passiveWorking_labels r R₀ W] at hnot
      exact passiveWorking_closure_preimage r R₀ W
        (sourceFit.2.2 V (Or.inr (Or.inl ⟨x, hxW, hnotW, hV⟩)))
    · rw [passiveCore_useDomains P r u] at hU
      obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
      have huW : u ∈ W'.domainUses := by
        rwa [passiveWorking_domainUses r (R'.withRoom R₀.ordinary) W'] at hu
      have hnotW : u ∉ W.domainUses := by
        rwa [passiveWorking_domainUses r R₀ W] at hnot
      exact passiveWorking_closure_preimage r R₀ W
        (sourceFit.2.2 V (Or.inr (Or.inr ⟨u, huW, hnotW, hV⟩)))

end Hilbert16.OrdinaryPacketPackages
