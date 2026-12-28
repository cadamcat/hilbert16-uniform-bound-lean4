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
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ProjectedSourceRequest
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem passiveCore_coefficient_domain {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (q : ℕ) (r : Space q) (sign : Bool) (ν : Space m) :
    ((passiveCore P q r).coefficient sign ν).domain =
      passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹'
        ((P.core.coefficient sign ν).domain) := rfl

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

private theorem newLabel_rebase {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (r : Space q) (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (W' : PacketRequest m n k b)
    (O : OrdinaryRoom (n + q) (Fin.append b r))
    (sign : Bool) (α : PacketLabel m)
    (hNew : PacketRequest.NewLabel (passiveCore P q r)
      ((passiveWorkingRequest r R₀ W).withRoom R'.ordinary)
      ((passiveWorkingRequest r (R'.withRoom R₀.ordinary) W').withRoom O) sign α) :
    PacketRequest.NewLabel P.core
      (W.withRoom (passiveProjectedRoom r R'.ordinary)) W' sign α := by
  rcases hNew with ⟨hmem, hnot⟩ | ⟨u, hu, hunot, hsign, hlab⟩ |
      ⟨t, ht, hnot, a, ha, hchild⟩
  · exact Or.inl ⟨hmem, hnot⟩
  · exact Or.inr <| Or.inl ⟨u, hu, hunot, hsign, hlab⟩
  · exact Or.inr <| Or.inr ⟨t, ht, hnot, a, ha, hchild⟩

private theorem newItemDomain_rebase {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (r : Space q) (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (W' : PacketRequest m n k b)
    (O : OrdinaryRoom (n + q) (Fin.append b r))
    {U : Set (ComplexSpace (n + q))}
    (hU : PacketRequest.NewItemDomain (passiveCore P q r)
      ((passiveWorkingRequest r R₀ W).withRoom R'.ordinary)
      ((passiveWorkingRequest r (R'.withRoom R₀.ordinary) W').withRoom O) U) :
    ∃ U₀, PacketRequest.NewItemDomain P.core
      (W.withRoom (passiveProjectedRoom r R'.ordinary)) W' U₀ ∧
      U = passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U₀ := by
  rcases hU with ⟨t, ht, hnot, hUt⟩ | ⟨x, hx, hnot, hUx⟩ | ⟨u, hu, hnot, hUu⟩
  · rw [passiveCore_transitionDomains] at hUt
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hUt
    exact ⟨U₀, Or.inl ⟨t, ht, hnot, hU₀⟩, rfl⟩
  · rw [passiveCore_labelDomains] at hUx
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hUx
    exact ⟨U₀, Or.inr (Or.inl ⟨x, hx, hnot, hU₀⟩), rfl⟩
  · rw [passiveCore_useDomains] at hUu
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hUu
    exact ⟨U₀, Or.inr (Or.inr ⟨u, hu, hnot, hU₀⟩), rfl⟩

/-- Source fit on the projected actual room gives fit for the reached
passive request, while retaining the full later ordinary requirements.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,1089–1144. -/
/- Continuity sends the closure of the actual larger room into the closure
of its projected larger set. Transfer new labels and mapped item domains
to the source fit. The full fit handles the new full requirements.
The source fit handles the new cylindrical requirements. -/
theorem passiveActualRoom_rebaseRoomFits
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (W' : PacketRequest m n k b)
    (O : OrdinaryRoom (n + q) (Fin.append b r))
    (fullFit : OrdinaryRoomFits (passiveCore P q r)
      ((passiveWorkingRequest r R₀ W).withRoom R'.ordinary) R')
    (sourceFit : OrdinaryRoomFits P.core
      (W.withRoom (passiveProjectedRoom r R'.ordinary)) W') :
    OrdinaryRoomFits (passiveCore P q r)
      ((passiveWorkingRequest r R₀ W).withRoom R'.ordinary)
      ((passiveWorkingRequest r (R'.withRoom R₀.ordinary) W').withRoom O) := by
  rcases sourceFit with ⟨hSourceLabel, hSourceReq, hSourceItem⟩
  rcases fullFit with ⟨_, hFullReq, _⟩
  have hmap : Set.MapsTo (passiveOrdinaryProjection (𝕜 := ℂ) n q)
      R'.ordinary.larger (passiveProjectedRoom r R'.ordinary).larger :=
    Set.mapsTo_image (passiveOrdinaryProjection (𝕜 := ℂ) n q) R'.ordinary.larger
  have hclosure : Set.MapsTo (passiveOrdinaryProjection (𝕜 := ℂ) n q)
      (closure R'.ordinary.larger)
      (closure (passiveProjectedRoom r R'.ordinary).larger) :=
    hmap.closure (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hNew
    have hNew' := newLabel_rebase P r R₀ W R' W' O sign α hNew
    have hsub := hSourceLabel sign α hα hNew'
    rw [passiveCore_coefficient_domain]
    intro x hx
    exact hsub (hclosure hx)
  · intro U hU hnot
    rcases List.mem_append.mp hU with hU | hU
    · exact hFullReq U hU hnot
    · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
      have hNew : V ∉ W.ordinaryDomainRequirements := fun hVold =>
        hnot (List.mem_append_right _ (List.mem_map_of_mem hVold))
      exact fun x hx => hSourceReq V hV hNew (hclosure hx)
  · intro U hU
    obtain ⟨U₀, hU₀, rfl⟩ := newItemDomain_rebase P r R₀ W R' W' O hU
    have hsub := hSourceItem U₀ hU₀
    intro x hx
    exact hsub (hclosure hx)

end Hilbert16.OrdinaryPacketPackages

