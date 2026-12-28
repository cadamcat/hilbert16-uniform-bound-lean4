import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ProjectedRoomClosure
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.WorkingSourceRoomFits
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveRequestFacts
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set
open scoped Topology

private theorem passiveCore_coefficient_domain {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (q : ℕ) (r : Space q) (sign : Bool) (ν : Space m) :
    ((passiveCore P q r).coefficient sign ν).domain =
      passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹'
        ((P.core.coefficient sign ν).domain) := rfl

private theorem passiveProjectedRoom_smaller_subset {m n q k : ℕ} {b : Space n}
    (r : Space q) (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b) (R' : PacketRequest m (n + q) k (Fin.append b r))
    (hRef : (passiveWorkingRequest r R₀ W).Refines R') :
    (passiveProjectedRoom r R'.ordinary).smaller ⊆ W.ordinary.smaller := by
  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  rcases hRef with ⟨_, _, _, _, _, _, _, _, _, _, _, hsmaller, _⟩
  have hy_work : y ∈ (passiveWorkingRequest r R₀ W).ordinary.smaller := hsmaller hy
  exact hy_work.2.1

private theorem passiveProjectedRoom_larger_subset {m n q k : ℕ} {b : Space n}
    (r : Space q) (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b) (R' : PacketRequest m (n + q) k (Fin.append b r))
    (hRef : (passiveWorkingRequest r R₀ W).Refines R') :
    (passiveProjectedRoom r R'.ordinary).larger ⊆ W.ordinary.larger := by
  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  rcases hRef with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarger, _⟩
  have hy_work : y ∈ (passiveWorkingRequest r R₀ W).ordinary.larger := hlarger hy
  exact hy_work.2.1

private theorem passive_newLabel_transfer_withRoom {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (r : Space q) (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b) (R' : PacketRequest m (n + q) k (Fin.append b r))
    (ε : ℝ) (hε : 0 < ε) (O : OrdinaryRoom n b) (sign : Bool) (α : PacketLabel m)
    (hNew : PacketRequest.NewLabel P.core (W.withRoom O)
      ((passiveJoinRequest r W R' ε hε).withRoom O) sign α) :
    PacketRequest.NewLabel (passiveCore P q r)
      ((passiveWorkingRequest r R₀ W).withRoom R'.ordinary) R' sign α := by
  rcases hNew with ⟨hmem, hnot⟩ | ⟨u, hu, hunot, hsign, hlab⟩ |
      ⟨t, ht, hnot, a, ha, hchild⟩
  · exact Or.inl ⟨hmem, hnot⟩
  · exact Or.inr <| Or.inl ⟨u, hu, hunot, hsign, hlab⟩
  · exact Or.inr <| Or.inr ⟨t, ht, hnot, a, ha, hchild⟩

private theorem passive_newItem_preimage_withRoom {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (r : Space q) (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b) (R' : PacketRequest m (n + q) k (Fin.append b r))
    (ε : ℝ) (hε : 0 < ε) (O : OrdinaryRoom n b) {U : Set (ComplexSpace n)}
    (hU : PacketRequest.NewItemDomain P.core (W.withRoom O)
      ((passiveJoinRequest r W R' ε hε).withRoom O) U) :
    PacketRequest.NewItemDomain (passiveCore P q r)
      ((passiveWorkingRequest r R₀ W).withRoom R'.ordinary) R'
      (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U) := by
  rcases hU with ⟨t, ht, hnot, hUt⟩ | ⟨x, hx, hnot, hUx⟩ | ⟨u, hu, hnot, hUu⟩
  · exact Or.inl ⟨t, ht, hnot, List.mem_map.mpr ⟨U, hUt, rfl⟩⟩
  · exact Or.inr <| Or.inl ⟨x, hx, hnot, List.mem_map.mpr ⟨U, hUx, rfl⟩⟩
  · exact Or.inr <| Or.inr ⟨u, hu, hnot, List.mem_map.mpr ⟨U, hUu, rfl⟩⟩

/-- A later passive request gives a source rebase request in the projected
actual room, with precisely the new labels and item domains fitted there.
Source: 03-separation.tex:91–112;04-calculus.tex:46–77,93–127,1089–1144. -/
/- Later refinement puts both actual room sets inside the old working sets,
so their projections lie in W's corresponding sets. Copy the join's other
later-request fields. For room fit use bounded-fiber closure projection;
new-label and new-item transfer are the existing WorkingSourceRoomFits
identities. New joined requirements are images of new full requirements;
closed projected points retain their representatives in those requirements. -/
theorem passiveProjectedSourceRequest_facts
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (refines : (passivePushRequest r R₀).Refines W)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (later : LaterRequestExtension (passiveWorkingRequest r R₀ W) R')
    (fit : OrdinaryRoomFits (passiveCore P q r)
      ((passiveWorkingRequest r R₀ W).withRoom R'.ordinary) R')
    (epsilon : ℝ) (positive : 0 < epsilon) :
    let O := passiveProjectedRoom r R'.ordinary
    let J := (passiveJoinRequest r W R' epsilon positive).withRoom O
    LaterRequestExtension W J ∧ OrdinaryRoomFits P.core (W.withRoom O) J := by
  intro O J
  have hLater₀ := (passiveRequestFacts r).2.2.2 R₀ W R' epsilon positive refines later
  rcases hLater₀.1 with ⟨hRef₀, hJoins, hPowers, hLength, hCollar, hNorm⟩
  rcases hRef₀ with ⟨wLabels, wJoins, wDerivs, wUses, wWeight, wEpsilon, wTrans, wNorm,
    wJet, wTaylor, wBack, _, _, wReq⟩
  have hRefJ : W.Refines J := by
    refine ⟨wLabels, wJoins, wDerivs, wUses, wWeight, wEpsilon, wTrans, wNorm,
      wJet, wTaylor, wBack, ?_, ?_, wReq⟩
    · exact passiveProjectedRoom_smaller_subset r R₀ W R' later.1
    · exact passiveProjectedRoom_larger_subset r R₀ W R' later.1
  have hLaterJ : LaterRequestExtension W J :=
    ⟨hRefJ, hJoins, hPowers, hLength, hCollar, hNorm⟩
  refine ⟨hLaterJ, ?_⟩
  rcases fit with ⟨hLabelFit, hRequirements, hItemFit⟩
  rcases later.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarger, _⟩
  have hinside : R'.ordinary.larger ⊆ passiveWorkingLarger r R₀.ordinary W.ordinary := hlarger
  have hclosure_proj := passiveProjectedRoom_larger_closure r R'.ordinary R₀.ordinary W.ordinary hinside
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hNew
    have hNew' := passive_newLabel_transfer_withRoom P r R₀ W R' epsilon positive O sign α hNew
    have hsub := hLabelFit sign α hα hNew'
    rw [passiveCore_coefficient_domain] at hsub
    intro x hx
    rcases hclosure_proj hx with ⟨y, hy, rfl⟩
    exact hsub hy
  · intro U hU hnot
    obtain ⟨V, hV, hNew, rfl⟩ :=
      passiveJoinRequest_new_requirement r R₀ W R' epsilon positive refines hU hnot
    intro x hx
    rcases hclosure_proj hx with ⟨y, hy, rfl⟩
    exact ⟨y, hRequirements V hV hNew hy, rfl⟩
  · intro U hU
    have hpre := passive_newItem_preimage_withRoom P r R₀ W R' epsilon positive O hU
    have hsub := hItemFit _ hpre
    intro x hx
    rcases hclosure_proj hx with ⟨y, hy, rfl⟩
    exact hsub hy

end Hilbert16.OrdinaryPacketPackages
