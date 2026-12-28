import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RequestBackground
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RequestHeld
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CoefficientRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalRequestRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
/-!
# Certified families for the finite terminal demand

The fixed coefficient and item room fits one terminal request for the
whole family. The original successor clause supplies exact histories,
certificates and full-domain controls on the same paths, with one shift.
Source: 03-separation.tex:91–112,1094–1166,1226–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.Blueprint Set Filter
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The terminal demand has an actual certified successor family. Its
ordinary room stays in the original compact room, with the same terminal
coefficient representatives and earlier zero values for every member.
The terminal level is new. Source: `03-separation.tex:132–147,1107–1115,1226–1238`. -/
theorem first_leaf_native_terminal_successor (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Retest.FlagExponent m) (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (joins : ∀ j ∈ R.retainedJoins, j < packetLastBand C)
    (M : ℝ) (offset : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (K : Set (ComplexSpace n)) (compact : IsCompact K) (room : R.ordinary.larger ⊆ K)
    (coefficients : ∀ sign c,
      (c = exponentCoordinates m ν (packetLastBand C) ∨
        c ∈ C.tree.children sign (packetLastBand C)
          (prefixCoefficients (exponentCoordinates m ν) (packetLastBand C))) →
      c ≤ max 0 (childBudget (exponentCoordinates m ν (packetLastBand C))) + 1 →
      K ⊆ (C.coefficient sign
        (Function.update (exponentCoordinates m ν) (packetLastBand C) c)).domain)
    (zeros : ∀ c ∈ earlierChildSet C (packetLastBand C) (exponentCoordinates m ν)
        (exponentCoordinates m ν (packetLastBand C)), ∀ sign t, t ∈ K →
      (C.coefficient sign (Function.update (exponentCoordinates m ν) (packetLastBand C) c)).value t = 0)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R) :
    let p := packetLastBand C
    let ell := exponentCoordinates m ν
    let a := ell p
    let demand := leafTerminalRequest C R p ell a R.ordinary
    ∃ (R' : PacketRequest m n k b) (ρ : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R'),
      0 ≤ ρ ∧ demand.Refines R' ∧ LaterRequestExtension R R' ∧ OrdinaryRoomFits C R R' ∧
      R'.retainedJoins = R.retainedJoins ∧ 2 ≤ R'.collarWindowConstant ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor ρ S' ∧
      ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt demand D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (M + ρ)) ∧
      R'.ordinary.larger ⊆ K ∧
      SelectedLeafItems C ell R' ∧
      (∀ sign, R'.ordinary.larger ⊆ (C.coefficient sign ell).domain) ∧
      (∀ c ∈ earlierChildSet C p ell a, ∀ sign t, t ∈ R'.ordinary.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      (∀ sign, leafChildUse ell sign p a ∈ R'.domainUses) ∧
      (∀ sign, ∃ budget, a < budget ∧
        (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈ R'.transitions ∧
        ∃ L : Set (ComplexSpace n), IsCompact L ∧ R'.ordinary.larger ⊆ L ∧
          ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
            c < max 0 budget + 1 → L ⊆ (C.coefficient sign (Function.update ell p c)).domain) := by
  classical
  dsimp only
  let p := packetLastBand C
  let ell := exponentCoordinates m ν
  let a := ell p
  let demand := leafTerminalRequest C R p ell a R.ordinary
  have hdemand : FirstLeafProbeFamilies.probeTerminalRequest C ell R p a = demand := by
    simp only [FirstLeafProbeFamilies.probeTerminalRequest,
      FirstLeafProbeFamilies.probeChildRequest, demand, leafTerminalRequest, a,
      Function.update_eq_self] <;> rfl
  obtain ⟨R', href, hext, hfits, hjoins, hwindow, ρ, hρ, _, family⟩ :=
    D.uniform_forward_anchors.forward_families.successors R S certified demand
      (leafTerminalRequest_extension C R p ell a R.ordinary subset_rfl subset_rfl
        (fun h => lt_irrefl p (joins p h)))
      (hdemand ▸ FirstLeafProbeFamilies.probeTerminalRequest_held_of_announced C ell R p a joins
        ((FirstLeafProbeFamilies.probeChildLabels_subset_announced C ell p a (Or.inl rfl)).trans items.2)
        (fun sign q _ => items.2 (FirstLeafProbeFamilies.probeParent_mem_announced C ell q sign))) rfl
      (leafTerminalRequest_room_fits C ell R p a R.ordinary (Or.inl rfl) items.1)
      (hdemand ▸ FirstLeafProbeFamilies.probeTerminalRequest_backgroundFits C ell R p a
        (Or.inl rfl) items.1)
  obtain ⟨S', hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth⟩ := family ρ le_rfl
  have hoffset : ∀ q, (S'.family.test q).workingAnchor ≤
      (S'.family.test q).path.anchor + (M + ρ) := by
    intro q
    have hpath := (hrel q).1.2.2.2.2.1
    linarith [(hrel q).2.1, offset q]
  have habound : a ≤ max 0 (childBudget a) + 1 := by
    unfold childBudget
    linarith [le_max_left a (0 : ℝ), le_max_right 0 (max a 0 + 1)]
  have hdata := leafTerminalRequest_refines_properties R p ell a R.ordinary
    (fun sign => room.trans (coefficients sign a (Or.inl rfl) habound))
    (fun c hc sign t ht => zeros c hc sign t (room ht))
    (fun sign => ⟨K, compact, room, fun c hc hb => coefficients sign c hc hb.le⟩) R' href
  obtain ⟨hdom, hzero, huses, htrans⟩ := hdata
  have hlarger : R'.ordinary.larger ⊆ R.ordinary.larger := href.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨R', ρ, S', hρ, href, hext, hfits, hjoins,
    (le_max_right _ _).trans hwindow, hexact, hfloor, hrel, hexpr, hclock,
    hphase, hcert, hgrowth, hoffset, hlarger.trans room,
    items.of_refines hext.1, ?_, hzero, huses, htrans⟩
  intro sign
  have h : R'.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p (ell p))).domain := hdom sign
  rw [Function.update_eq_self] at h
  exact h

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
