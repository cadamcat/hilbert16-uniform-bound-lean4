import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Normalization
/-!
# Common ordinary probes for a finite first-leaf calculation

The probe constructor chooses a compatible family of finite histories. Its
common constants concern the fixed finite calculation, while later returns
to smaller ordinary rooms remain individual. The actual independent inputs
and real determinations are retained at every target anchor.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Controlled terminal probes arising from actual finite first-leaf chains.
The terminal estimates are shared across the receding anchors of each probe;
the exact exponential ordinary formula and all finite-window control are
inherited from TerminalProbeSupply. The free targets lie in the actual real
regime and have the same current independent input and real lift.
Source: 03-separation.tex:1128–1166,1198–1209,1288–1299,1335–1427. -/
structure FirstLeafProbeSupply (V : PacketPathSupply C D) (ν : Retest.FlagExponent m)
    extends TerminalProbeSupply V (packetLastBand C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C) where
  seed : ∀ t ∈ room, ℕ → V.History
  seed_no_joins : ∀ t ht q, (V.state (seed t ht q)).request.retainedJoins = ∅
  chain : ∀ t ht q, FirstLeafIsolation V ν (seed t ht q)
  selected_chain : ∀ t ht q,
    (family t ht).selected q = (chain t ht q).node (packetLastBand C)
  isolated_chain : ∀ t ht q, HEq ((family t ht).isolated q) (chain t ht q).terminal
  target_request : ∀ t ∈ room, PacketRequest m n k b
  targets : ∀ t ht, PacketTargets C (target_request t ht)
  target_ordinary : ∀ t ht q j, (targets t ht).point q (Fin.castAdd k j) = t j
  anchor_input : ∀ t ht q,
    ((family t ht).isolated q).next.test.input ((family t ht).anchor q) =
      fun j => ((targets t ht).point q j : ℂ)
  anchor_lift : ∀ t ht q,
    (((family t ht).isolated q).next.evaluation ()).lift true C.firstBand =
      (targets t ht).lift q
  inner_anchor : ∀ t ht q,
    (((family t ht).anchor q : ℝ) : ℂ) ∈
      coupledInterior ((family t ht).isolated q).next.test.geometry true
        C.firstBand (packetLastBand C)
  terminal_anchor : ∀ t ht q,
    (((family t ht).anchor q : ℝ) : ℂ) ∈
      terminalCoupledDomain ((family t ht).isolated q).narrowing.geometry true (packetLastBand C)

end Hilbert16.Blueprint
