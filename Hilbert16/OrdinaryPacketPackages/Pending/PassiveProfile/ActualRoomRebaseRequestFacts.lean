import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ProjectedSourceRequest
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

private theorem requestRefines_trans {m n k : ℕ} {b : Space n}
    {A B C : PacketRequest m n k b} (hAB : A.Refines B) (hBC : B.Refines C) :
    A.Refines C := by
  rcases hAB with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg, hreq⟩
  rcases hBC with ⟨hl', hj', hd', hu', hw', he', ht', hn', hjet', hTaylor', hb', hs', hg', hreq'⟩
  exact ⟨hl.trans hl', hj.trans hj', hd.trans hd', fun u h => hu' u (hu u h), hw.trans hw',
    fun j => (he' j).trans (he j), fun t h => ht' t (ht t h), hn.trans hn',
    hjet.trans hjet', hTaylor.trans hTaylor', hb.trans hb', hs'.trans hs, hg'.trans hg,
    fun U h => hreq' U (hreq U h)⟩

/-- A source rebase in the projected actual room gives the finite request
data for a passive rebase after choosing a common smaller ordinary room.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,1089–1144. -/
/- Copy the join's finite controls and pushed derivative words. The source
extension gives the old controls and its room inclusions. The supplied
smaller room lies in the later actual room; compose with the given later
extension for the original room inclusions.
All joins, backsteps and collar windows are unchanged working fields. -/
theorem passiveActualRoom_rebaseRequest_facts
    {m n q k : ℕ} {b : Space n} (r : Space q)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (refines : (passivePushRequest r R₀).Refines W)
    (O : OrdinaryRoom (n + q) (Fin.append b r))
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (later : LaterRequestExtension ((passiveWorkingRequest r R₀ W).withRoom O) R')
    (epsilon : ℝ) (positive : 0 < epsilon)
    (W' : PacketRequest m n k b)
    (sourceLater : LaterRequestExtension W W')
    (sourceRefines :
      ((passiveJoinRequest r W R' epsilon positive).withRoom
        (passiveProjectedRoom r R'.ordinary)).Refines W')
    (O' : OrdinaryRoom (n + q) (Fin.append b r))
    (smaller : O'.smaller ⊆ R'.ordinary.smaller)
    (larger : O'.larger ⊆ R'.ordinary.larger) :
    let outer := R'.withRoom R₀.ordinary
    let reached := (passiveWorkingRequest r outer W').withRoom O'
    (passivePushRequest r outer).Refines W' ∧
      R'.Refines reached ∧
      LaterRequestExtension ((passiveWorkingRequest r R₀ W).withRoom O) reached ∧
      reached.retainedJoins = W'.retainedJoins ∧
      reached.backstep = W'.backstep ∧
      reached.collarWindowConstant = W'.collarWindowConstant := by
  intro outer reached
  rcases sourceRefines with
    ⟨sLabels, sJoins, sDerivs, sUses, sWeight, sEps, sTrans, sNorm,
      sJet, sTaylor, sBack, _, _, hReq⟩
  rcases refines with
    ⟨_, _, _, _, _, _, _, _, _, _, _, refSmaller, refLarger, _⟩
  rcases sourceLater with ⟨hWRef, hWEps, hWPowers, hWInterval, hWCollar, hWNorm⟩
  rcases hWRef with
    ⟨_, _, _, _, _, _, _, _, _, _, _, srcSmaller, srcLarger, _⟩
  have hPushRefines : (passivePushRequest r outer).Refines W' := by
    refine ⟨sLabels, sJoins, ?_, sUses, sWeight, sEps, sTrans, sNorm,
      sJet, sTaylor, sBack, ?_, ?_, fun U h => hReq U (List.mem_append_right _ h)⟩
    · intro w hw
      exact sDerivs (Finset.mem_union_right _ hw)
    · intro x hx
      exact refSmaller (srcSmaller hx)
    · intro x hx
      exact refLarger (srcLarger hx)
  have hRefReached : R'.Refines reached := by
    refine ⟨sLabels, sJoins, ?_, sUses, sWeight, sEps, sTrans, sNorm,
      sJet, sTaylor, sBack, smaller, larger, fun _ h => List.mem_append_left _ h⟩
    · intro w hw
      exact Finset.mem_union_right _ hw
  have hInitRefines : ((passiveWorkingRequest r R₀ W).withRoom O).Refines reached :=
    requestRefines_trans later.1 hRefReached
  have hLaterReached :
      LaterRequestExtension ((passiveWorkingRequest r R₀ W).withRoom O) reached := by
    refine ⟨hInitRefines, hWEps, hWPowers, hWInterval, hWCollar, hWNorm⟩
  exact ⟨hPushRefines, hRefReached, hLaterReached, rfl, rfl, rfl⟩

end Hilbert16.OrdinaryPacketPackages
