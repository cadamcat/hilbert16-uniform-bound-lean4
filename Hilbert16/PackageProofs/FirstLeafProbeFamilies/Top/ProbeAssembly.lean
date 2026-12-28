import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProbeGeometry
import Hilbert16.Retest.PrefixSupport
/-!
# Assembling ordinary probes from controlled finite chains

The packet's ordinary probe clause supplies the actual independent targets.
A common finite-chain construction on those families then gives the terminal
probe supply, retaining the same inputs and real lifts after taking a tail.
Source: 03-separation.tex:1128–1166,1198–1209,1288–1299,1335–1427.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Assemble the probes using a joint controlled-chain construction. The
ordinary probe clause is supplied by the original packet data; the additional
input is exactly the uniform finite induction on its certified families.
Source: 03-separation.tex:1128–1166,1198–1209,1288–1299,1335–1427. -/
theorem first_leaf_probe_supply_of_controlled_chains
    (D : PacketData C) (ν : Retest.FlagExponent m)
    (K : Set (ComplexSpace n)) (hK : IsCompact K)
    (hKnhds : K ∈ 𝓝 (fun j => (b j : ℂ)))
    (families : ∀ (R : PacketRequest m n k b)
      (S : SelectedHistoryFamily D.pathSupply D.uniform_forward_anchors.rateConstant R),
      D.uniform_forward_anchors.certified R S → R.retainedJoins = ∅ →
      (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) →
      ∀ lead : ℕ → ℝ, Tendsto lead atTop atTop → R.ordinary.larger ⊆ K →
      ∃ (N : ℕ) (chain : ∀ q, FirstLeafIsolation D.pathSupply ν (S.history (q + N)))
        (T : ControlledTerminalFamily D.pathSupply (packetLastBand C)
          (exponentCoordinates m ν) (exponentCoordinates m ν (packetLastBand C))
          (packetLastBand_last C)),
        (∀ q, T.selected q = (chain q).node (packetLastBand C)) ∧
        (∀ q, HEq (T.isolated q) (chain q).terminal) ∧
        (∀ q, T.anchor q = (S.family.test (q + N)).workingAnchor + lead (q + N)) ∧
        T.ordinaryCompact = K ∧
        (∀ q, SamePacketPath (S.family.test (q + N)) (T.isolated q).next.test) ∧
        (∀ q, ((T.isolated q).next.evaluation ()).lift = (S.evaluation (q + N)).lift) ∧
        (∀ q, ((T.anchor q : ℝ) : ℂ) ∈ coupledInterior (T.isolated q).next.test.geometry
          true C.firstBand (packetLastBand C)) ∧
        (∀ q, ((T.anchor q : ℝ) : ℂ) ∈
          terminalCoupledDomain (T.isolated q).narrowing.geometry true (packetLastBand C))) :
    ∃ V : PacketPathSupply C D, Nonempty (FirstLeafProbeSupply V ν) := by
  classical
  let R₀ : PacketRequest m n k b :=
    { Classical.choice (Hilbert16.ExactZeroCharts.packet_request_nonempty m n k b) with
      retainedJoins := ∅ }
  have probes : CertifiedProbeClause D.pathSupply D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.certified K :=
    (D.uniform_forward_anchors.forward_families.probes K hK hKnhds).toCertifiedProbeClause R₀ rfl
  obtain ⟨room, hopen, hb, hprobe₀⟩ := probes D.regime 0 Fin.elim0
  have hprobe := fun t (ht : t ∈ room) => hprobe₀ t ht (fun e => e.elim0)
  choose R S targets lead hjoins hlarge hsmall _hlead hlead_top hpath_anchor
    htarget_point hinput hlift hwindow _hconstraint hcert _hfree using hprobe
  have hterm (t : Space n) (ht : t ∈ room) :=
    families (R t ht) (S t ht) (hcert t ht) (hjoins t ht) (hpath_anchor t ht)
      (lead t ht) (hlead_top t ht) (hlarge t ht)
  choose N chain T hselected hisolated hanchor hcompact hsame hlifts hinner hterminal using hterm
  have hshift (t : Space n) (ht : t ∈ room) := shifted_targets (targets t ht) (N t ht)
  choose targets' hpoints' hlifts' using hshift
  refine ⟨D.pathSupply, ⟨{
    room := room
    room_open := hopen
    contains_germ := hb
    family := T
    windows := fun t ht => by
      have hroom : (fun j => (t j : ℂ)) ∈ (T t ht).ordinaryCompact := by
        rw [hcompact t ht]
        exact hlarge t ht ((R t ht).ordinary.closure_inside (subset_closure (hsmall t ht)))
      refine ⟨hroom, fun r ε hr hε => ?_⟩
      have hr' : 0 < max r (T t ht).stripHeight := lt_of_lt_of_le hr (le_max_left _ _)
      have hw := (tendsto_add_atTop_nat (N t ht)).eventually
        (hwindow t ht (max r (T t ht).stripHeight) ε hr' hε)
      filter_upwards [hw] with q hq z hz hre
      rcases hsame t ht q with ⟨_, _, _, _, _, hord⟩
      rw [← hord]
      rw [hanchor t ht q] at hre
      exact hq z (hre.trans (le_max_left _ _))
        ((terminal_domain_closure_im_le (T t ht) q hz).trans (le_max_right _ _))
    seed := fun t ht q => (S t ht).history (q + N t ht)
    seed_no_joins := fun t ht q => by
      rw [(S t ht).request (q + N t ht)]
      exact hjoins t ht
    chain := chain
    selected_chain := hselected
    isolated_chain := hisolated
    target_request := R
    targets := targets'
    target_ordinary := fun t ht q j => by
      rw [hpoints' t ht q]
      exact htarget_point t ht (q + N t ht) j
    anchor_input := fun t ht q => by
      have hinp := same_path_input _ _ (hsame t ht q)
      rw [← hinp, hanchor t ht q, hinput t ht (q + N t ht), hpoints' t ht q]
    anchor_lift := fun t ht q => by
      rw [hlifts t ht q, hlift t ht (q + N t ht), ← hlifts' t ht q]
    inner_anchor := hinner
    terminal_anchor := hterminal
  }⟩⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
