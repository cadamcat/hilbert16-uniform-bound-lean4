import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.FirstLeafItemRoom
import Hilbert16.Separation.Pending.FirstLeafRooms
import Hilbert16.Separation.Pending.FirstLeafTerminalFamily
import Hilbert16.Separation.Pending.FirstLeafTerminalRoom
import Hilbert16.Separation.Pending.ShiftedTargets
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
/-!
# The first-leaf probe supply from the common core

For every probed ordinary value near the germ, the exponential probes give a controlled family
of selected histories through actual targets; the common core turns it into one controlled
terminal family whose late members carry first-leaf chains. The exponential profile tends to
the probed value on every fixed window about the receding anchors.
Source: 03-separation.tex:1128–1166,1198–1209,1288–1299,1335–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem samePacketPath_input_eq {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R')
    (h : SamePacketPath T U) : T.input = U.input := by
  rcases h with ⟨hfree, _, _, _, _, hordinary⟩
  funext z
  funext x
  refine Fin.addCases ?_ ?_ x
  · intro i
    simp only [PacketTest.input, Fin.append_left]
    exact congrFun (congrFun hordinary z) i
  · intro i
    simp only [PacketTest.input, Fin.append_right]
    exact congrArg Complex.exp (congrFun (congrFun hfree z) i)

/-- Points of the closed terminal domains lie within the strip height (as the private
`domain_closure_im_le` of ProbeSlowWindow.lean). -/
private lemma probeDomain_closure_im_le {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {ell : Space m} {a : ℝ} {last : p.val + 1 = m} (T : ControlledTerminalFamily V p ell a last)
    (q : ℕ) {z : ℂ} (hz : z ∈ closure (T.domain q)) :
    |z.im| ≤ T.stripHeight := by
  have him_closed : IsClosed {w : ℂ | |w.im| ≤ T.stripHeight} :=
    isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
  have hsub : T.domain q ⊆ {w : ℂ | |w.im| ≤ T.stripHeight} := by
    intro w hw
    obtain ⟨⟨sign, hsign⟩, hleft⟩ := hw
    exact T.strip q sign w hsign hleft
  exact closure_minimal hsub him_closed hz

/-- The first-leaf probe supply exists given the two packet clauses.
Source: 03-separation.tex:1128–1166,1198–1209,1288–1299,1335–1427. -/
theorem firstLeafProbeSupply_of_clauses (D : PacketData C) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent C ν) (successors : PacketSuccessorFamilies D)
    (probes : ∀ K : Set (ComplexSpace n), IsCompact K → K ∈ 𝓝 (fun j => (b j : ℂ)) →
      PacketExponentialProbes D K) :
    ∃ V : PacketPathSupply C D, Nonempty (FirstLeafProbeSupply V ν) := by
  let x₀ : ComplexSpace n := fun j => (b j : ℂ)
  obtain ⟨r, hrpos, hroom, hitemRoom⟩ := exists_first_leaf_rooms C ν first
  have hKcompact : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
  have hKnhds : Metric.closedBall x₀ r ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ hrpos
  obtain ⟨room, hroom_open, hb_room, hprobes_t₀⟩ :=
    probes (Metric.closedBall x₀ r) hKcompact hKnhds D.regime 0 Fin.elim0
  have hprobes_t := fun t (ht : t ∈ room) => hprobes_t₀ t ht (fun e => e.elim0)
  choose R_fn S_fn targets_fn lead_fn hR_joins hR_larger ht_smaller _hlead_nonneg hlead_top
    hpath_anchor htargets_pt hanchor_input hanchor_lift hwindow_fn _hsub_fn hcert_fn _hfree_fn
    using hprobes_t
  have hterm (t : Space n) (ht : t ∈ room) :
      ∃ (N : ℕ) (chain : ∀ q, FirstLeafIsolation D.pathSupply ν ((S_fn t ht).history (q + N)))
        (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) (exponentCoordinates m ν)
          (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)),
        (∀ q, T.selected q = (chain q).node (packetLastBand C)) ∧
        (∀ q, HEq (T.isolated q) (chain q).terminal) ∧
        (∀ q, T.anchor q =
          ((S_fn t ht).family.test (q + N)).workingAnchor + lead_fn t ht (q + N)) ∧
        T.ordinaryCompact = Metric.closedBall x₀ r ∧
        (∀ q, SamePacketPath ((S_fn t ht).family.test (q + N)) (T.isolated q).next.test) ∧
        (∀ q, ((T.isolated q).next.evaluation ()).lift = ((S_fn t ht).evaluation (q + N)).lift) ∧
        (∀ q, ((T.anchor q : ℝ) : ℂ) ∈ coupledInterior (T.isolated q).next.test.geometry true
          C.firstBand (packetLastBand C)) ∧
        (∀ q, ((T.anchor q : ℝ) : ℂ) ∈
          terminalCoupledDomain (T.isolated q).narrowing.geometry true (packetLastBand C)) :=
    (first_leaf_controlled_terminal_family D ν first successors (R_fn t ht) (S_fn t ht) (hcert_fn t ht)
      (hR_joins t ht) (hpath_anchor t ht) (Metric.closedBall x₀ r) hKcompact (hR_larger t ht) hroom
      hitemRoom).elim fun Λ hΛ => hΛ (lead_fn t ht) ((hlead_top t ht).eventually_ge_atTop Λ)
  choose N_fn chain_fn T_fn hT_selected hT_isolated hT_anchor hT_compact hT_same hT_lift
    hT_inner hT_terminal using hterm
  have htargets_shifted (t : Space n) (ht : t ∈ room) :
      ∃ T' : PacketTargets C (R_fn t ht),
        (∀ q, T'.point q = (targets_fn t ht).point (q + N_fn t ht)) ∧
        (∀ q, T'.lift q = (targets_fn t ht).lift (q + N_fn t ht)) :=
    exists_shifted_targets (targets_fn t ht) (N_fn t ht)
  choose targets'_fn htargets'_pt htargets'_lift using htargets_shifted
  refine ⟨D.pathSupply, ⟨{
    room := room
    room_open := hroom_open
    contains_germ := hb_room
    family := fun t ht => T_fn t ht
    windows := fun t ht => by
      have hroomCompact : (fun j => (t j : ℂ)) ∈ (T_fn t ht).ordinaryCompact := by
        rw [hT_compact t ht]
        exact hR_larger t ht ((R_fn t ht).ordinary.closure_inside (subset_closure (ht_smaller t ht)))
      refine ⟨hroomCompact, fun r ε hr hε => ?_⟩
      have hr' : 0 < max r (T_fn t ht).stripHeight := lt_of_lt_of_le hr (le_max_left _ _)
      have hw := (tendsto_add_atTop_nat (N_fn t ht)).eventually
        (hwindow_fn t ht (max r (T_fn t ht).stripHeight) ε hr' hε)
      filter_upwards [hw] with q hq z hz hre
      rcases hT_same t ht q with ⟨-, -, -, -, -, hord⟩
      rw [← hord]
      rw [hT_anchor t ht q] at hre
      exact hq z (hre.trans (le_max_left _ _))
        ((probeDomain_closure_im_le (T_fn t ht) q hz).trans (le_max_right _ _))
    seed := fun t ht q => (S_fn t ht).history (q + N_fn t ht)
    seed_no_joins := fun t ht q => by
      rw [(S_fn t ht).request (q + N_fn t ht)]
      exact hR_joins t ht
    chain := fun t ht q => chain_fn t ht q
    selected_chain := fun t ht q => hT_selected t ht q
    isolated_chain := fun t ht q => hT_isolated t ht q
    target_request := fun t ht => R_fn t ht
    targets := fun t ht => targets'_fn t ht
    target_ordinary := fun t ht q j => by
      rw [htargets'_pt t ht q]
      exact htargets_pt t ht (q + N_fn t ht) j
    anchor_input := fun t ht q => by
      have hsame := hT_same t ht q
      have hinp := samePacketPath_input_eq _ _ hsame
      rw [← hinp]
      rw [hT_anchor t ht q]
      rw [hanchor_input t ht (q + N_fn t ht)]
      rw [htargets'_pt t ht q]
    anchor_lift := fun t ht q => by
      rw [hT_lift t ht q]
      rw [hanchor_lift t ht (q + N_fn t ht)]
      rw [← htargets'_lift t ht q]
    inner_anchor := fun t ht q => hT_inner t ht q
    terminal_anchor := fun t ht q => hT_terminal t ht q
  }⟩⟩

end Hilbert16.Separation
