import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.CleanRoom.Calculus.PositiveZeroLeafChain
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafItemRoom
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.Pending.ChildRequestRoomFits
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-! # One controlled terminal family along a certified family, at a leaf with zero earlier children

Along one certified controlled family of selected histories with no retained joins, anchored at its working anchors,
with its ordinary room inside a compact terminal room, the chain to any leaf whose earlier children have zero subtrees
ends in one controlled terminal family, anchored at any given anchors which recede from the working anchors. Its
selected tests run on the paths of the family with the same lifts, and the terminal coupled domains lie in the windows
of their bounds. This is the composition used for the inside supplies, at the zero leaf and at a dummy leaf.
Source: `03-separation.tex:1128–1147,1211–1299,1336–1427`; `04-calculus.tex:561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A zero subtree at a child of the last prefix gives a zero coefficient at the leaf with that last exponent. -/
theorem coeff_update_eq_zero_of_zeroSubtree {p : Fin m} {ell : Space m} {c : ℝ}
    (hz : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) (sign : Bool) :
    (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0 := by
  refine hz sign _ (fun i => ?_)
  rw [exponentCoordinates_ofCoordinates]
  have key : ∀ i : Fin (p.val + 1), Function.update ell p c ⟨i.val, by omega⟩ =
      Fin.snoc (α := fun _ => ℝ) (prefixCoefficients ell p) c i := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      have hne : (⟨(Fin.castSucc i').val, by omega⟩ : Fin m) ≠ p := by
        intro h
        have h1 := congrArg Fin.val h
        simp only [Fin.val_castSucc] at h1
        have := i'.isLt
        omega
      rw [Function.update_of_ne hne]
      rfl
    · simp only [Fin.snoc_last]
      have heq : (⟨(Fin.last p.val).val, by omega⟩ : Fin m) = p := Fin.ext (by simp)
      rw [heq]
      simp
  exact key i

#print axioms coeff_update_eq_zero_of_zeroSubtree

private theorem samePacketPath_trans' {R₁ R₂ R₃ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (h₁₂ : SamePacketPath T₁ T₂) (h₂₃ : SamePacketPath T₂ T₃) : SamePacketPath T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1, h₁₂.2.2.2.1.trans h₂₃.2.2.2.1,
    h₁₂.2.2.2.2.1.trans h₂₃.2.2.2.2.1, h₁₂.2.2.2.2.2.trans h₂₃.2.2.2.2.2⟩

private theorem isolation_samePacketPath {D : PacketData C} {p : Fin m} {ell : Space m} {a : ℝ}
    {last : p.val + 1 = m} {G₁ G₂ : SelectedCoupledPrefix D.pathSupply p ell} (hG : G₁ = G₂)
    {e₁ : EarlierTerminalZero G₁ a} {e₂ : EarlierTerminalZero G₂ a} {I₁ : TerminalIsolation G₁ a last e₁}
    {I₂ : TerminalIsolation G₂ a last e₂} (hI : HEq I₁ I₂) {R₀ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} (h : SamePacketPath T₀ I₂.next.test) : SamePacketPath T₀ I₁.next.test := by
  cases hG
  have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
  cases he
  have h_eq : I₁ = I₂ := eq_of_heq hI
  rw [h_eq]
  exact h

private theorem isolation_lift {D : PacketData C} {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G₁ G₂ : SelectedCoupledPrefix D.pathSupply p ell} (hG : G₁ = G₂)
    {e₁ : EarlierTerminalZero G₁ a} {e₂ : EarlierTerminalZero G₂ a} {I₁ : TerminalIsolation G₁ a last e₁}
    {I₂ : TerminalIsolation G₂ a last e₂} (hI : HEq I₁ I₂) :
    (I₁.next.evaluation ()).lift = (I₂.next.evaluation ()).lift := by
  cases hG
  have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
  cases he
  have h_eq : I₁ = I₂ := eq_of_heq hI
  rw [h_eq]

private theorem isolation_window {D : PacketData C} {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G₁ G₂ : SelectedCoupledPrefix D.pathSupply p ell} (hG : G₁ = G₂)
    {e₁ : EarlierTerminalZero G₁ a} {e₂ : EarlierTerminalZero G₂ a} {I₁ : TerminalIsolation G₁ a last e₁}
    {I₂ : TerminalIsolation G₂ a last e₂} (hI : HEq I₁ I₂)
    (h : ∀ sign z, z ∈ terminalCoupledDomain I₂.narrowing.geometry sign p →
      I₂.next.test.InWindow I₂.next.coupled.bounds.threshold z.re) :
    ∀ sign z, z ∈ terminalCoupledDomain I₁.narrowing.geometry sign p →
      I₁.next.test.InWindow I₁.next.coupled.bounds.threshold z.re := by
  cases hG
  have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
  cases he
  have h_eq : I₁ = I₂ := eq_of_heq hI
  rw [h_eq]
  exact h

/-- Along one certified controlled family of selected histories with no retained joins, anchored at its working
anchors, with its ordinary room inside a compact terminal room `K`, the chain to a leaf `ν` whose earlier children have
zero subtrees ends in one controlled terminal family, anchored at given anchors receding from the working anchors; its
selected tests run on the paths of the family with its lifts, and its terminal coupled domains lie in the windows of
their bounds. Source: `03-separation.tex:1128–1147,1211–1299,1336–1427`. -/
theorem zero_earlier_controlled_terminal_family (D : PacketData C) (ν : Retest.FlagExponent m)
    (earlierZero : ∀ (p : Fin m) (a : ℝ), a < exponentCoordinates m ν p →
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a))
    (successors : PacketSuccessorFamilies D)
    (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R) (hS : D.uniform_forward_anchors.certified R S)
    (no_joins : R.retainedJoins = ∅)
    (anchored : ∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor)
    (anchor : ℕ → ℝ) (hanchor : Tendsto (fun q => anchor q - (S.family.test q).workingAnchor) atTop atTop)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (room : R.ordinary.larger ⊆ K)
    (terminalRoom : TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) K)
    (itemRoom : FirstLeafItemRoom C ν K) :
    ∃ (N : ℕ) (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) (exponentCoordinates m ν)
        (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)),
      (∀ q, T.anchor q = anchor (q + N)) ∧ T.ordinaryCompact = K ∧
      (∀ q, SamePacketPath (S.family.test (q + N)) (T.isolated q).next.test) ∧
      (∀ q, ((T.isolated q).next.evaluation ()).lift = (S.evaluation (q + N)).lift) ∧
      (∀ q sign z, z ∈ terminalCoupledDomain (T.isolated q).narrowing.geometry sign (packetLastBand C) →
        (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold z.re) := by
  obtain ⟨chain₀⟩ := exists_uniform_leaf_chain_of_zero_earlier D ν earlierZero successors R S hS no_joins anchored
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
  have hroom : P.request.ordinary.larger ⊆ K := Set.Subset.trans (chain₀.ordinary last) room
  have zero : ∀ q, EarlierTerminalZero (P.member q) (ell last) := fun q c hc sign =>
    coeff_update_eq_zero_of_zeroSubtree (earlierZero last c (Set.mem_Iio.mp hc.2)) sign
  obtain ⟨ρ, _, hρ⟩ := chain₀.anchor last
  have hanchorP : Tendsto (fun q => anchor q - (P.source.family.test q).workingAnchor) atTop atTop := by
    have h : (fun q => anchor q - (P.source.family.test q).workingAnchor) =
        fun q => (anchor q - (S.family.test q).workingAnchor) + -ρ := by
      funext q
      rw [hρ q]
      ring
    rw [h]
    exact tendsto_atTop_add_const_right _ (-ρ) hanchor
  have family := exists_uniform_terminal_family D successors P zero K hK hroom terminalRoom
    itemRoom.2.2.2 (fun R room U hU => itemRoom.2.2.1 R room U hU)
  obtain ⟨N, isolated, T, hT_sel, hT_iso, hT_anc, hT_ord, hT_path, hT_lift, _, _, hT_win⟩ :=
    family.choose_spec anchor ((hanchorP.eventually_ge_atTop family.choose).mono fun q h => by linarith)
  refine ⟨N, T, hT_anc, hT_ord, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · exact isolation_samePacketPath (hT_sel q) (hT_iso q)
      (samePacketPath_trans' (chain₀.same_path last (q + N)) (hT_path q))
  · rw [isolation_lift (hT_sel q) (hT_iso q), hT_lift q]
    exact chain₀.lifts last (q + N)
  · exact isolation_window (hT_sel q) (hT_iso q) (hT_win q)

#print axioms zero_earlier_controlled_terminal_family

/-- A uniform prefix family at the last band has terminal families at the distance `Lterm` (named premise): at all
anchors at least `Lterm` past the working anchors of its source, the late members' terminal isolations form one
controlled terminal family anchored at a tail of these anchors, on the paths of the source with its lifts, with its
terminal coupled domains in the windows of their bounds. Its payer bounds by numbers fixed before the family the left
edges of the terminal sources, the clock comparisons of the far thresholds and the growth and reference backsteps.
Source: `03-separation.tex:106–112,435–500,1118–1147,1226–1238,1335–1394`. -/
def TerminalFamilyAtDistance (D : PacketData C) {ell : Space m} (P : UniformPrefixFamily D (packetLastBand C) ell)
    (K : Set (ComplexSpace n)) (Lterm : ℝ) : Prop :=
  ∀ anchor : ℕ → ℝ, (∀ q, (P.source.family.test q).workingAnchor + Lterm ≤ anchor q) →
    ∃ (N : ℕ) (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) ell (ell (packetLastBand C))
        (packetLastBand_last C)),
      (∀ q, T.anchor q = anchor (q + N)) ∧ T.ordinaryCompact = K ∧
      (∀ q, SamePacketPath (P.source.family.test (q + N)) (T.isolated q).next.test) ∧
      (∀ q, ((T.isolated q).next.evaluation ()).lift = (P.source.evaluation (q + N)).lift) ∧
      (∀ q sign z, z ∈ terminalCoupledDomain (T.isolated q).narrowing.geometry sign (packetLastBand C) →
        (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold z.re)

/-- Along one controlled family of selected histories, a uniform leaf chain whose family at the last band is anchored at
most `Lchain` past the working anchors of the family, with terminal families at the distance `Lterm` at that band, ends
in one controlled terminal family anchored at any given anchors at least `Lchain + Lterm` past the working anchors of
the family: a fixed distance, not a receding one. Its selected tests run on the paths of the family with its lifts, and
its terminal coupled domains lie in the windows of their bounds. Source: `03-separation.tex:1128–1147,1211–1299,
1336–1394`. -/
theorem controlled_terminal_family_at_distance (D : PacketData C) (ν : Retest.FlagExponent m)
    {R : PacketRequest m n k b} {S : ControlledHistoryFamily D R} (chain : UniformFirstLeafChain D ν S)
    {Lchain Lterm : ℝ}
    (shift : ∃ ρ : ℝ, ρ ≤ Lchain ∧ ∀ q, ((chain.node (packetLastBand C)).source.family.test q).workingAnchor =
      (S.family.test q).workingAnchor + ρ)
    (K : Set (ComplexSpace n)) (terminal : TerminalFamilyAtDistance D (chain.node (packetLastBand C)) K Lterm)
    (anchor : ℕ → ℝ) (far : ∀ q, (S.family.test q).workingAnchor + (Lchain + Lterm) ≤ anchor q) :
    ∃ (N : ℕ) (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) (exponentCoordinates m ν)
        (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)),
      (∀ q, T.anchor q = anchor (q + N)) ∧ T.ordinaryCompact = K ∧
      (∀ q, SamePacketPath (S.family.test (q + N)) (T.isolated q).next.test) ∧
      (∀ q, ((T.isolated q).next.evaluation ()).lift = (S.evaluation (q + N)).lift) ∧
      (∀ q sign z, z ∈ terminalCoupledDomain (T.isolated q).narrowing.geometry sign (packetLastBand C) →
        (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold z.re) := by
  obtain ⟨ρ, hρ, hanchor⟩ := shift
  obtain ⟨N, T, hT_anc, hT_ord, hT_path, hT_lift, hT_win⟩ := terminal anchor fun q => by
    rw [hanchor q]
    linarith [far q]
  refine ⟨N, T, hT_anc, hT_ord, fun q => ?_, fun q => ?_, hT_win⟩
  · exact samePacketPath_trans' (chain.same_path (packetLastBand C) (q + N)) (hT_path q)
  · rw [hT_lift q]
    exact chain.lifts (packetLastBand C) (q + N)

#print axioms TerminalFamilyAtDistance
#print axioms controlled_terminal_family_at_distance

end Hilbert16.CleanRoom
