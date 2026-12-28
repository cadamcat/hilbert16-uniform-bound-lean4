import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FirstLeafBackgroundDomains
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafItemRoom
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.Pending.ChildRequestRoomFits
import Hilbert16.Separation.Pending.UniformChainMember
import Hilbert16.Separation.Pending.UniformFirstLeafChain
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-!
# The common core of the first-leaf probe and target families

Along one controlled family of selected histories with no retained joins and an ordinary
room inside a compact part of the coefficient domains, the first-leaf chains of all late
members share the constants of one controlled terminal family. This is the uniform version
of the finite first-leaf induction (03-separation.tex:1336–1427): common vertical collars and
residual join precisions are chosen first, then the chain is carried out along successor
families, with ordinary rooms inside the family's room throughout.
Source: 03-separation.tex:1128–1147,1211–1299,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem samePacketPath_trans {R₁ R₂ R₃ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    {T₃ : PacketTest F n b R₃}
    (h₁₂ : SamePacketPath T₁ T₂) (h₂₃ : SamePacketPath T₂ T₃) :
    SamePacketPath T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1,
   h₁₂.2.2.1.trans h₂₃.2.2.1, h₁₂.2.2.2.1.trans h₂₃.2.2.2.1,
   h₁₂.2.2.2.2.1.trans h₂₃.2.2.2.2.1,
   h₁₂.2.2.2.2.2.trans h₂₃.2.2.2.2.2⟩

private theorem first_leaf_earlier_terminal_zero {D : PacketData C}
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    {V : PacketPathSupply C D}
    (G : SelectedCoupledPrefix V (packetLastBand C) (exponentCoordinates m ν)) :
    EarlierTerminalZero G (exponentCoordinates m ν (packetLastBand C)) := by
  intro c hc sign
  have hca : c < exponentCoordinates m ν (packetLastBand C) := Set.mem_Iio.mp hc.2
  have hbefore : ∀ i : Fin m, i < packetLastBand C →
      (Function.update (exponentCoordinates m ν) (packetLastBand C) c) i =
        exponentCoordinates m ν i := by
    intro i hi
    have hne : i ≠ packetLastBand C := ne_of_lt hi
    simp [Function.update_of_ne hne]
  have hstrict : (Function.update (exponentCoordinates m ν) (packetLastBand C) c)
      (packetLastBand C) < exponentCoordinates m ν (packetLastBand C) := by
    simp [hca]
  have hlt := exponentOfCoordinates_lt_of_first_difference
    (Function.update (exponentCoordinates m ν) (packetLastBand C) c)
    (exponentCoordinates m ν) (packetLastBand C) hbefore hstrict
  have hltν : exponentOfCoordinates m
      (Function.update (exponentCoordinates m ν) (packetLastBand C) c) < ν := by
    simpa only [exponentOfCoordinates_coordinates] using hlt
  exact first.2 sign (exponentOfCoordinates m
    (Function.update (exponentCoordinates m ν) (packetLastBand C) c)) hltν

private theorem terminal_isolation_samePacketPath {D : PacketData C}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G₁ G₂ : SelectedCoupledPrefix D.pathSupply p ell}
    (hG : G₁ = G₂)
    {e₁ : EarlierTerminalZero G₁ a} {e₂ : EarlierTerminalZero G₂ a}
    {I₁ : TerminalIsolation G₁ a last e₁}
    {I₂ : TerminalIsolation G₂ a last e₂}
    (hI : HEq I₁ I₂)
    {R₀ : PacketRequest m n k b} {T₀ : PacketTest F n b R₀}
    (h : SamePacketPath T₀ I₂.next.test) :
    SamePacketPath T₀ I₁.next.test := by
  cases hG
  have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
  cases he
  have h_eq : I₁ = I₂ := eq_of_heq hI
  rw [h_eq]
  exact h

private theorem terminal_isolation_lift {D : PacketData C}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G₁ G₂ : SelectedCoupledPrefix D.pathSupply p ell}
    (hG : G₁ = G₂)
    {e₁ : EarlierTerminalZero G₁ a} {e₂ : EarlierTerminalZero G₂ a}
    {I₁ : TerminalIsolation G₁ a last e₁}
    {I₂ : TerminalIsolation G₂ a last e₂}
    (hI : HEq I₁ I₂) :
    ((I₁.next.evaluation ()).lift = (I₂.next.evaluation ()).lift) := by
  cases hG
  have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
  cases he
  have h_eq : I₁ = I₂ := eq_of_heq hI
  rw [h_eq]

private theorem terminal_isolation_coupledInterior_mem {D : PacketData C}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G₁ G₂ : SelectedCoupledPrefix D.pathSupply p ell}
    (hG : G₁ = G₂)
    {e₁ : EarlierTerminalZero G₁ a} {e₂ : EarlierTerminalZero G₂ a}
    {I₁ : TerminalIsolation G₁ a last e₁}
    {I₂ : TerminalIsolation G₂ a last e₂}
    (hI : HEq I₁ I₂) (z : ℂ) (first : Fin m)
    (hz : z ∈ coupledInterior I₂.next.test.geometry true first p) :
    z ∈ coupledInterior I₁.next.test.geometry true first p := by
  cases hG
  have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
  cases he
  have h_eq : I₁ = I₂ := eq_of_heq hI
  rw [h_eq]
  exact hz

private theorem terminal_isolation_terminalCoupledDomain_mem {D : PacketData C}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G₁ G₂ : SelectedCoupledPrefix D.pathSupply p ell}
    (hG : G₁ = G₂)
    {e₁ : EarlierTerminalZero G₁ a} {e₂ : EarlierTerminalZero G₂ a}
    {I₁ : TerminalIsolation G₁ a last e₁}
    {I₂ : TerminalIsolation G₂ a last e₂}
    (hI : HEq I₁ I₂) (z : ℂ)
    (hz : z ∈ terminalCoupledDomain I₂.narrowing.geometry true p) :
    z ∈ terminalCoupledDomain I₁.narrowing.geometry true p := by
  cases hG
  have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
  cases he
  have h_eq : I₁ = I₂ := eq_of_heq hI
  rw [h_eq]
  exact hz

/-- Along one controlled family of selected histories with no retained joins and its ordinary
room in a compact terminal room `K` (terminal coefficients defined, earlier terminal coefficients
vanishing), whose paths are anchored at its working anchors, the late members' first-leaf chains share
one controlled terminal family, anchored one lead after their working anchors, for every lead which
is eventually at least one exported margin.
Source: 03-separation.tex:1128–1147,1211–1299,1336–1427. -/
theorem first_leaf_controlled_terminal_family (D : PacketData C) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent C ν) (successors : PacketSuccessorFamilies D)
    (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R) (hS : D.uniform_forward_anchors.certified R S)
    (no_joins : R.retainedJoins = ∅)
    (anchored : ∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor)
    (K : Set (ComplexSpace n)) (hK : IsCompact K)
    (room : R.ordinary.larger ⊆ K)
    (terminalRoom : TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) K)
    (itemRoom : FirstLeafItemRoom C ν K) :
    ∃ Λ : ℝ, ∀ lead : ℕ → ℝ, (∀ᶠ q in atTop, Λ ≤ lead q) →
    ∃ (N : ℕ) (chain : ∀ q, FirstLeafIsolation D.pathSupply ν (S.history (q + N)))
      (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) (exponentCoordinates m ν)
        (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)),
      (∀ q, T.selected q = (chain q).node (packetLastBand C)) ∧
      (∀ q, HEq (T.isolated q) (chain q).terminal) ∧
      (∀ q, T.anchor q = (S.family.test (q + N)).workingAnchor + lead (q + N)) ∧
      T.ordinaryCompact = K ∧
      (∀ q, SamePacketPath (S.family.test (q + N)) (T.isolated q).next.test) ∧
      (∀ q, ((T.isolated q).next.evaluation ()).lift = (S.evaluation (q + N)).lift) ∧
      (∀ q, ((T.anchor q : ℝ) : ℂ) ∈ coupledInterior (T.isolated q).next.test.geometry true
        C.firstBand (packetLastBand C)) ∧
      (∀ q, ((T.anchor q : ℝ) : ℂ) ∈
        terminalCoupledDomain (T.isolated q).narrowing.geometry true (packetLastBand C)) := by
  obtain ⟨chain₀⟩ := exists_uniform_first_leaf_chain D ν first successors R S hS no_joins anchored
    (fun U hU => (closure_minimal room hK.isClosed).trans (itemRoom.1 R U hU))
    (fun p hp R' hR' c hc ε hε => by
      have within := (closure_mono hR').trans (closure_minimal room hK.isClosed)
      exact ⟨childRequestAt_roomFits R' hp _ c ε hε within
        (by rcases hc with rfl | hc; exacts [le_rfl, (Set.mem_Iio.mp hc.2).le])
        (terminalRoom.2.2 p) (fun U hU => itemRoom.2.1 p hp c hc R' ε hε U hU),
        itemRoom.2.2.2.childFits R'.refines_refl within hε (Set.mem_insert_iff.2 hc)⟩)
  let last := packetLastBand C
  let ell := exponentCoordinates m ν
  let P := chain₀.node last
  have hroom : P.request.ordinary.larger ⊆ K :=
    Set.Subset.trans (chain₀.ordinary last) room
  have zero : ∀ q, EarlierTerminalZero (P.member q) (ell last) :=
    fun q => first_leaf_earlier_terminal_zero ν first (P.member q)
  obtain ⟨ρ, _, hρ⟩ := chain₀.anchor last
  obtain ⟨Λ, hfamily⟩ := exists_uniform_terminal_family D successors P zero K hK hroom terminalRoom
    itemRoom.2.2.2 (fun R room U hU => itemRoom.2.2.1 R room U hU)
  refine ⟨Λ + ρ, fun lead hlead => ?_⟩
  have hanchor : ∀ᶠ q in atTop, (P.source.family.test q).workingAnchor + Λ ≤
      (S.family.test q).workingAnchor + lead q := by
    filter_upwards [hlead] with q hq
    have h := hρ q
    linarith
  obtain ⟨N, isolated, T, hT_sel, hT_iso, hT_anc, hT_ord, hT_path, hT_lift, hT_int, hT_dom, hT_win⟩ :=
    hfamily (fun q => (S.family.test q).workingAnchor + lead q) hanchor
  let chain : ∀ q, FirstLeafIsolation D.pathSupply ν (S.history (q + N)) :=
    fun q => uniformChainMember chain₀ (q + N) (zero (q + N)) (isolated q) (hT_win q)
  refine ⟨N, chain, T, ?_, ?_, ?_, hT_ord, ?_, ?_, ?_, ?_⟩
  · intro q
    exact hT_sel q
  · intro q
    exact hT_iso q
  · intro q
    exact hT_anc q
  · intro q
    exact terminal_isolation_samePacketPath (hT_sel q) (hT_iso q)
      (samePacketPath_trans (chain₀.same_path last (q + N)) (hT_path q))
  · intro q
    rw [terminal_isolation_lift (hT_sel q) (hT_iso q), hT_lift q]
    exact chain₀.lifts last (q + N)
  · intro q
    exact terminal_isolation_coupledInterior_mem (hT_sel q) (hT_iso q)
      ((T.anchor q : ℝ) : ℂ) C.firstBand (hT_int q)
  · intro q
    exact terminal_isolation_terminalCoupledDomain_mem (hT_sel q) (hT_iso q)
      ((T.anchor q : ℝ) : ℂ) (hT_dom q)

end Hilbert16.Separation

