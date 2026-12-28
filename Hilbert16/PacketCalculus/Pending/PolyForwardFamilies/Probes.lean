import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Family
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Properties
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.RoomGrowth
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
/-! # Prescribed-request polynomial probes -/

noncomputable section

namespace Hilbert16.PacketCalculus.PolyForwardFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

theorem probes (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause (polyOrdinaryAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant (growth (A := A) (evalMap := evalMap) (p := p) (D := D))
      (certified (A := A) (evalMap := evalMap) (p := p) (D := D) reads) K := by
  intro W pd Mc prescribed joinless
  -- The probes prepare the prescribed request with the fixed zero items.
  let R₀ := withZeros C prescribed
  have hR₀ : R₀.retainedJoins = ∅ := joinless
  have zeros : ListsFixedZeros C R₀ := listsFixedZeros_withZeros C prescribed
  have padded : prescribed.GrowthExtension R₀ := ⟨withZeros_refines C prescribed,
    rfl, Subset.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let M := map (A := A) (evalMap := evalMap) (p := p)
  let P := (polyOrdinaryCentralOperation A p).restriction
  let prep := M.prepare (polyDemand A evalMap p D R₀)
  have hprep_joins : prep.retainedJoins = ∅ := by
    rw [(M.controlsLoose _).retainedJoins]
    exact hR₀
  let W_base := packetRestriction_source_regime P W
  obtain ⟨room, hro, hbr, hroom⟩ :=
    D.uniform_forward_anchors.forward_families.probes K hK hKb W_base pd Mc prep hprep_joins
  refine ⟨room ∩ (polyOrdinaryTerminalCore A p).ordinaryDomain,
    hro.inter (polyOrdinaryTerminalCore A p).ordinaryDomain_open,
    ⟨hbr, (polyOrdinaryTerminalCore A p).ordinary_contains⟩, ?_⟩
  intro t ht hMc
  obtain ⟨Z, Y, S, targets, lead, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    c13, c14, c15, c16, index, hindex, hpt⟩ := hroom t ht.1 hMc
  have htarg : ∀ q, targets.point q ∈ (polyOrdinaryTerminalCore A p).realDomain := by
    intro q
    rw [(polyOrdinaryTerminalCore A p).real_domain_product]
    refine ⟨?_, ?_⟩
    · have hord : (fun j => targets.point q (Fin.castAdd k j)) = t := funext (c9 q)
      rw [hord]
      exact ht.2
    · have hW : (fun j => W.point (index q) (Fin.natAdd n j)) ∈
          (polyOrdinaryTerminalCore A p).freeDomain := by
        have hadm := W.admissible (index q)
        rw [(polyOrdinaryTerminalCore A p).real_domain_product] at hadm
        exact hadm.2
      rw [hpt q]
      exact hW
  let targets_out := (packetTargets_of_restriction_targets P targets htarg).withOverlayLeft
    (polyDemand A evalMap p D R₀)
  have hPZ : prep.Refines Z := c1.refines
  have hPY : prep.Refines Y := hPZ.trans c2
  have hjoins : Y.retainedJoins = R₀.retainedJoins := by rw [c3, hR₀]
  let S_out := family reads zeros hPY hPZ hjoins S c15
  let R₁ := R₀.withRoom Z.ordinary
  have hR₀Y : R₀.Refines Y := (polyDemand_refines R₀).trans ((M.refines _).trans hPY)
  have hR₀Z : R₀.Refines Z := (polyDemand_refines R₀).trans ((M.refines _).trans hPZ)
  have hR₀R₁ : R₀.GrowthExtension R₁ := by
    refine ⟨⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl,
      hR₀Z.2.2.2.2.2.2.2.2.2.2.2.1, hR₀Z.2.2.2.2.2.2.2.2.2.2.2.2.1, fun _ h => h⟩,
      rfl, Subset.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have href : R₁.Refines ((polyDemand A evalMap p D R₀).overlay Y) := by
    rcases hR₀Y with ⟨_, hj, _, _, hw, he, _, hn, hjet, htay, hb, _, _, hreq⟩
    exact ⟨Subset.rfl, hj, Subset.rfl, fun _ h => h, hw, he, fun _ h => h, hn,
      hjet, htay, hb, c2.2.2.2.2.2.2.2.2.2.2.2.1, c2.2.2.2.2.2.2.2.2.2.2.2.2.1, hreq⟩
  refine ⟨R₁, _, S_out, targets_out, lead, padded.trans hR₀R₁, href, c3, c4, c5, c6, c7, c8, c9,
    c10, ?_, c12, c13, certificate reads zeros hPY hPZ hjoins S c15 c14, ?_,
    valueOffsetProfile reads zeros hPY hPZ hjoins S c15 _ _ c16, index, hindex, hpt⟩
  · intro q
    change (M.evaluateOverlay hPY (S.evaluation q)).lift true _ = _
    rw [M.evaluateOverlay_lift]
    have hband : (polyOrdinaryTerminalCore A p).firstBand = C.firstBand :=
      Fin.ext ((polyOrdinaryTerminalCore A p).firstBand_zero.trans C.firstBand_zero.symm)
    rw [hband]
    exact c11 q
  · exact growthAt_withRoom reads S_out
      (growthAt reads zeros hPY hPZ hjoins S c15 (polyDemand_growthExtension R₀)) Z.ordinary

end Hilbert16.PacketCalculus.PolyForwardFamilies
