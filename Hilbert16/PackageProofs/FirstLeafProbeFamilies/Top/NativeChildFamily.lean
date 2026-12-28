import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequestRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RequestBackground
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RequestHeld
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedMembers
/-!
# Certified native successors for finite child requests

Every selected or earlier child demand fits the same ordinary room. The
original forward clause therefore supplies its exact successor families,
on the same paths and lifts, for every sufficiently large common anchor
shift. Their label-growth constant is fixed independently of the new
collar ceiling.
Source: 03-separation.tex:91–112,1065–1116,1211–1224,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Changing only the new collar ceiling keeps the original growth constant. -/
theorem probeChildRequest_growth_constant (C : PacketCore Tag F n b) (D : PacketData C)
    (ell : Space m) (R : PacketRequest m n k b)
    (p : Fin m) (a ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    D.uniform_forward_anchors.growthBound (probeChildRequest C ell R p a ε hε) =
      D.uniform_forward_anchors.growthBound (probeChildRequest C ell R p a δ hδ) := by
  apply D.uniform_forward_anchors.growthBound_sameShape
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The original certified successor clause reaches every finite child
request with one shift, without a separate ordinary-room hypothesis. -/
theorem probe_native_child_successors (C : PacketCore Tag F n b) (D : PacketData C)
    (ell : Space m)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (p : Fin m) (a : ℝ)
    (ha : a = ell p ∨
      a ∈ earlierChildSet C p ell (ell p))
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : ∀ U ∈ firstLeafItemDomains C ell,
      closure R.ordinary.larger ⊆ U)
    (announced : probeAnnouncedLabels C ell ⊆ R.labels)
    (M : ℝ) (offset : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (R' : PacketRequest m n k b) (minShift : ℝ),
      0 ≤ minShift ∧ R'.backstep ≤ R.backstep + minShift ∧
      (probeChildRequest C ell R p a ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ OrdinaryRoomFits C R R' ∧
      R'.retainedJoins = insert p R.retainedJoins ∧ 2 ≤ R'.collarWindowConstant ∧
      (∀ U ∈ firstLeafItemDomains C ell,
        closure R'.ordinary.larger ⊆ U) ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧
        ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
        S'.GrowthAt (probeChildRequest C ell R p a ε hε)
          D.uniform_forward_anchors.growthBound ∧
        (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (M + shift)) ∧
        PacketLabelGrowth S'.family S'.evaluation (probeChildRequest C ell R p a ε hε)
          (D.uniform_forward_anchors.growthBound (probeChildRequest C ell R p a 1 zero_lt_one)) ∧
        ∀ q, PacketLabelGrowth (D.availability.state (S'.history q)).family
          (D.availability.state (S'.history q)).evaluation (probeChildRequest C ell R p a ε hε)
          (D.uniform_forward_anchors.growthBound (probeChildRequest C ell R p a 1 zero_lt_one)) := by
  classical
  let demand := probeChildRequest C ell R p a ε hε
  obtain ⟨R', href, hext, hfits, hjoins, hwindow, ρ, hρ, hback, family⟩ :=
    D.uniform_forward_anchors.forward_families.successors R S certified demand
      (probeChildRequest_extension C ell R p a ε hε joins)
      (probeChildRequest_held_of_announced C ell R p a ε hε joins
        ((probeChildLabels_subset_announced C ell p a ha).trans announced)
        (fun sign q _ => announced (probeParent_mem_announced C ell q sign))) rfl
      (probeChildRequest_room_fits C ell R p a ε hε ha items)
      (probeChildRequest_backgroundFits C ell R p a ε hε ha items)
  refine ⟨R', ρ, hρ, hback, href, hext, hfits, hjoins,
    (le_max_right _ _).trans hwindow, ?_, ?_⟩
  · intro U hU
    exact (closure_mono hext.1.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (items U hU)
  · intro shift hshift
    obtain ⟨S', hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth⟩ := family shift hshift
    have hself : demand.GrowthExtension demand :=
      ⟨demand.refines_refl, rfl, subset_rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hlabel := hgrowth demand hself
    have hconstant := probeChildRequest_growth_constant C D ell R p a ε 1 hε zero_lt_one
    change D.uniform_forward_anchors.growthBound demand = _ at hconstant
    rw [hconstant] at hlabel
    refine ⟨S', hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, ?_, hlabel⟩
    intro q
    have hpath := (hrel q).1.2.2.2.2.1
    rw [(hrel q).2.1]
    linarith [offset q]

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
