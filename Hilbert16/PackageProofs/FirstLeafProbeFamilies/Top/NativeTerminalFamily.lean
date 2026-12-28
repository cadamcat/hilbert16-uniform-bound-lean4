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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RequestBackground
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RequestHeld
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedMembers
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalRequest
/-!
# Certified common successors for the terminal calculation

The finite terminal demand is reached on the same paths with one common
anchor shift, retaining precisely the preceding joins.
Source: 03-separation.tex:91–112,1118–1166,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Hilbert16.Blueprint Set
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original certified successor clause supplies the terminal demand
before any member is read, including its common growth and geometry controls.
The terminal level is new. Source: `03-separation.tex:132–147,1107–1115,1226–1238`. -/
theorem probe_native_terminal_successors (C : PacketCore Tag F n b) (D : PacketData C)
    (ell : Space m) {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S) (p : Fin m) (a : ℝ)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    (items : ∀ U ∈ firstLeafItemDomains C ell, closure R.ordinary.larger ⊆ U)
    (announced : probeAnnouncedLabels C ell ⊆ R.labels)
    (offset : ℝ) (anchor : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset) :
    ∃ (R' : PacketRequest m n k b) (minShift : ℝ),
      0 ≤ minShift ∧ R'.backstep ≤ R.backstep + minShift ∧
      (probeTerminalRequest C ell R p a).Refines R' ∧
      LaterRequestExtension R R' ∧ OrdinaryRoomFits C R R' ∧
      R'.retainedJoins = R.retainedJoins ∧ 2 ≤ R'.collarWindowConstant ∧
      (∀ U ∈ firstLeafItemDomains C ell, closure R'.ordinary.larger ⊆ U) ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
        S'.GrowthAt (probeTerminalRequest C ell R p a) D.uniform_forward_anchors.growthBound ∧
        (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (offset + shift)) ∧
        PacketLabelGrowth S'.family S'.evaluation (probeTerminalRequest C ell R p a)
          (D.uniform_forward_anchors.growthBound (probeTerminalRequest C ell R p a)) ∧
        ∀ q, PacketLabelGrowth (D.availability.state (S'.history q)).family
          (D.availability.state (S'.history q)).evaluation (probeTerminalRequest C ell R p a)
          (D.uniform_forward_anchors.growthBound (probeTerminalRequest C ell R p a)) := by
  let demand := probeTerminalRequest C ell R p a
  obtain ⟨R', href, hext, hfits, hjoins, hwindow, shift₀, hshift₀, hback, family⟩ :=
    D.uniform_forward_anchors.forward_families.successors R S certified demand
      (probeTerminalRequest_extension C ell R p a (fun h => lt_irrefl _ (joins p h)))
      (probeTerminalRequest_held_of_announced C ell R p a joins
        ((probeChildLabels_subset_announced C ell p a ha).trans announced)
        (fun sign q _ => announced (probeParent_mem_announced C ell q sign))) rfl
      (probeTerminalRequest_room_fits C ell R p a ha items)
      (probeTerminalRequest_backgroundFits C ell R p a ha items)
  refine ⟨R', shift₀, hshift₀, hback, href, hext, hfits, hjoins,
    (le_max_right _ _).trans hwindow, ?_, ?_⟩
  · intro U hU
    rcases hext.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarge, _⟩
    exact (closure_mono hlarge).trans (items U hU)
  · intro shift hshift
    obtain ⟨S', hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth⟩ := family shift hshift
    have hself : demand.GrowthExtension demand :=
      ⟨demand.refines_refl, rfl, subset_rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨S', hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth,
      ?_, hgrowth demand hself⟩
    intro q
    have hpath := (hrel q).1.2.2.2.2.1
    rw [(hrel q).2.1]
    linarith [anchor q]

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
