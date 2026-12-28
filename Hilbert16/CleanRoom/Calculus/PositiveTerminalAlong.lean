import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FirstLeafBackgroundDomains
import Hilbert16.CleanRoom.Calculus.PositiveCappedLeafChain
import Hilbert16.CleanRoom.Calculus.PositiveCappedTerminalFamily
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedReach
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveRebaseRooms
import Hilbert16.CleanRoom.Calculus.PositiveTerminalChain
import Hilbert16.CleanRoom.Calculus.PositiveTerminalShift
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStarts
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.TerminalSourceAt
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
/-! # Terminal families along certified families below angle caps

Along one certified controlled family with no retained joins, anchored at its working anchors, with its ordinary room
inside a compact terminal room `K` of a leaf whose earlier children have zero subtrees and inside the item domains of
its chain, the chain to the leaf with the child steps and the terminal step below given angle caps ends in one
controlled terminal family, anchored at given anchors receding from the working anchors, whose next tests are reached
from the family by certified successors with their rooms inside those of their sources, and ask the prefix labels of
every band. Its form at anchors at least a fixed distance `Lc` past the working anchors, with the terminal family of
backstep at most `Lc` (`CappedTerminalAtDistance`, named premise), gives the terminal families along certified families
(`TerminalAlongCertifiedAt`) at such a leaf: caps at half the asked angles, a tail where the narrowing errors are small,
the starts at the anchors, and the raw domains from the coverage of the next bounds. The premise is paid at the
distance `m · shiftMax + Lterm` by certified successors whose least shifts are at most `shiftMax` and the capped
terminal families at a fixed margin `Lterm` at the last band (`CappedTerminalAtMargin`, named premise).
Source: `03-separation.tex:91–112,1065–1166,1211–1299,1335–1427`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {Lf Lc : ℝ}

private theorem samePacketPath_trans'' {R₁ R₂ R₃ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (h₁₂ : SamePacketPath T₁ T₂) (h₂₃ : SamePacketPath T₂ T₃) : SamePacketPath T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1, h₁₂.2.2.2.1.trans h₂₃.2.2.2.1,
    h₁₂.2.2.2.2.1.trans h₂₃.2.2.2.2.1, h₁₂.2.2.2.2.2.trans h₂₃.2.2.2.2.2⟩

private theorem isolation_samePacketPath' {D : PacketData C} {p : Fin m} {ell : Space m} {a : ℝ}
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

private theorem isolation_lift' {D : PacketData C} {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G₁ G₂ : SelectedCoupledPrefix D.pathSupply p ell} (hG : G₁ = G₂)
    {e₁ : EarlierTerminalZero G₁ a} {e₂ : EarlierTerminalZero G₂ a} {I₁ : TerminalIsolation G₁ a last e₁}
    {I₂ : TerminalIsolation G₂ a last e₂} (hI : HEq I₁ I₂) :
    (I₁.next.evaluation ()).lift = (I₂.next.evaluation ()).lift := by
  cases hG
  have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
  cases he
  have h_eq : I₁ = I₂ := eq_of_heq hI
  rw [h_eq]

private theorem isolation_window' {D : PacketData C} {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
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

private theorem room_domain_of_heq {R R' : PacketRequest m n k b} (hR : R = R') {T : PacketTest F n b R}
    {T' : PacketTest F n b R'} (hT : HEq T T') (sign : Bool) (l : Fin m) :
    (T.geometry.room sign l).domain = (T'.geometry.room sign l).domain := by
  subst hR
  cases hT
  rfl

/-- Along one certified controlled family with no retained joins, anchored at its working anchors, with its ordinary
room inside a compact terminal room `K`, the chain to a leaf `ν` whose earlier children have zero subtrees, with every
step below the given positive angle caps, ends in one controlled terminal family anchored at given anchors receding
from the working anchors (`zero_earlier_controlled_terminal_family`), with angles at most the caps; its next tests are
reached from the family by certified successors with their rooms inside those of their sources, and their requests ask
the prefix labels of every band.
Source: `03-separation.tex:91–112,1128–1147,1211–1299,1336–1427`. -/
theorem zero_earlier_controlled_terminal_family_capped (D : PacketData C) (ν : Retest.FlagExponent m)
    (earlierZero : ∀ (p : Fin m) (a : ℝ), a < exponentCoordinates m ν p →
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a))
    (successors : PacketSuccessorRooms D)
    (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R) (hS : D.uniform_forward_anchors.certified R S)
    (no_joins : R.retainedJoins = ∅)
    (anchored : ∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor)
    (anchor : ℕ → ℝ) (hanchor : Tendsto (fun q => anchor q - (S.family.test q).workingAnchor) atTop atTop)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (room : R.ordinary.larger ⊆ K)
    (terminalRoom : TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) K)
    (itemRoom : FirstLeafItemRoom C ν K) (cap : Fin m → ℝ) (hcap : ∀ l, 0 < cap l) :
    ∃ (N : ℕ) (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) (exponentCoordinates m ν)
        (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)),
      (∀ q, T.anchor q = anchor (q + N)) ∧
      (∀ q, SamePacketPath (S.family.test (q + N)) (T.isolated q).next.test) ∧
      (∀ q, ((T.isolated q).next.evaluation ()).lift = (S.evaluation (q + N)).lift) ∧
      (∀ q sign z, z ∈ terminalCoupledDomain (T.isolated q).narrowing.geometry sign (packetLastBand C) →
        (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold z.re) ∧
      (∀ l, T.epsilon l ≤ cap l) ∧
      (∃ (R' : PacketRequest m n k b) (S' : ControlledHistoryFamily D R'), CertifiedReach D S S' ∧
        ∀ q, (T.isolated q).next.request = R' ∧ HEq (T.isolated q).next.test (S'.family.test (q + N))) ∧
      ∀ q sign (j : Fin m), j ≤ packetLastBand C →
        (sign, (⟨j.castSucc, prefixCoefficients (exponentCoordinates m ν) j⟩ : PacketLabel m)) ∈
          (T.isolated q).next.request.labels := by
  obtain ⟨chain₀, capN, reachN⟩ := exists_uniform_leaf_chain_capped D ν earlierZero successors R S hS no_joins
    anchored (fun U hU => (closure_minimal room hK.isClosed).trans (itemRoom.1 R U hU))
    (fun p hp R' hR' c hc ε hε => by
      have within := (closure_mono hR').trans (closure_minimal room hK.isClosed)
      exact ⟨childRequestAt_roomFits R' hp _ c ε hε within
        (by rcases hc with rfl | hc; exacts [le_rfl, (Set.mem_Iio.mp hc.2).le])
        (terminalRoom.2.2 p) (fun U hU => itemRoom.2.1 p hp c hc R' ε hε U hU),
        itemRoom.2.2.2.childFits R'.refines_refl within hε (Set.mem_insert_iff.2 hc)⟩) cap hcap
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
  have family := exists_uniform_terminal_family_capped D successors P zero K hK hroom terminalRoom
    (fun R room U hU => itemRoom.2.2.1 R room U hU) (cap last) (hcap last)
  obtain ⟨N, isolated, T, hT_sel, hT_iso, hT_anc, -, hT_path, hT_lift, -, -, hT_win, hT_eps, hT_last,
      ⟨R', S', ρ', hρ', hcertS', hsucc, hroomsS', hnext⟩, hlabels⟩ :=
    family.choose_spec anchor ((hanchorP.eventually_ge_atTop family.choose).mono fun q h => by linarith)
  refine ⟨N, T, hT_anc, fun q => ?_, fun q => ?_, fun q => ?_, fun l => ?_,
    ⟨R', S', CertifiedReach.step ρ' (reachN last) P.certified hcertS' hρ' hsucc hroomsS', hnext⟩, hlabels⟩
  · exact isolation_samePacketPath' (hT_sel q) (hT_iso q)
      (samePacketPath_trans'' (chain₀.same_path last (q + N)) (hT_path q))
  · rw [isolation_lift' (hT_sel q) (hT_iso q), hT_lift q]
    exact chain₀.lifts last (q + N)
  · exact isolation_window' (hT_sel q) (hT_iso q) (hT_win q)
  · by_cases hl : l = last
    · rw [hl]
      exact hT_last
    · have hne : l.val ≠ m - 1 := fun h => hl (Fin.ext h)
      have hlt : l.val < last.val := by
        have := l.isLt
        show l.val < m - 1
        omega
      exact (hT_eps l).trans (capN last l hlt)

/-- Capped terminal families at a fixed distance (named premise): at a leaf `ν` whose earlier children have zero
subtrees, along one certified controlled family with no retained
joins, anchored at its working anchors, with its ordinary room inside a compact terminal room `K` of the leaf `ν` inside
the item domains of its chain, at anchors at least `Lc` past its working anchors, and for positive angle caps, one
controlled terminal family with backstep at most `Lc`, anchored at a tail of the anchors, with angles at most the caps,
whose next tests are reached from the family by certified successors with their rooms inside those of their sources,
and whose requests ask the prefix labels of every band. It is the fixed-distance form of
`zero_earlier_controlled_terminal_family_capped`; it is paid at `m · shiftMax + Lterm` by certified successors with
nested rooms whose least shifts are at most `shiftMax` at requests which keep their backsteps and the capped terminal families at the margin `Lterm` at the
last band (`cappedTerminalAtDistance_of_margin`).
Source: `03-separation.tex:91–112,1128–1147,1211–1299,1336–1427`. -/
def CappedTerminalAtDistance (D : PacketData C) (ν : Retest.FlagExponent m) (Lc : ℝ) : Prop :=
  (∀ (p : Fin m) (a : ℝ), a < exponentCoordinates m ν p →
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a)) →
  ∀ (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R), D.uniform_forward_anchors.certified R S →
    R.retainedJoins = ∅ → (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) →
    ∀ anchor : ℕ → ℝ, (∀ q, (S.family.test q).workingAnchor + Lc ≤ anchor q) →
    ∀ K : Set (ComplexSpace n), IsCompact K → R.ordinary.larger ⊆ K →
    TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν) (exponentCoordinates m ν (packetLastBand C)) K →
    FirstLeafItemRoom C ν K → ∀ cap : Fin m → ℝ, (∀ l, 0 < cap l) →
    ∃ (N : ℕ) (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) (exponentCoordinates m ν)
        (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)),
      (∀ q, T.anchor q = anchor (q + N)) ∧
      (∀ q, SamePacketPath (S.family.test (q + N)) (T.isolated q).next.test) ∧
      (∀ q, ((T.isolated q).next.evaluation ()).lift = (S.evaluation (q + N)).lift) ∧
      (∀ q sign z, z ∈ terminalCoupledDomain (T.isolated q).narrowing.geometry sign (packetLastBand C) →
        (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold z.re) ∧
      (∀ l, T.epsilon l ≤ cap l) ∧ T.backstep ≤ Lc ∧
      (∃ (R' : PacketRequest m n k b) (S' : ControlledHistoryFamily D R'), CertifiedReach D S S' ∧
        ∀ q, (T.isolated q).next.request = R' ∧ HEq (T.isolated q).next.test (S'.family.test (q + N))) ∧
      ∀ q sign (j : Fin m), j ≤ packetLastBand C →
        (sign, (⟨j.castSucc, prefixCoefficients (exponentCoordinates m ν) j⟩ : PacketLabel m)) ∈
          (T.isolated q).next.request.labels

def CappedTerminalAtDistanceUsing (mode : TerminalStripMode) (D : PacketData C) (ν : Retest.FlagExponent m) (Lc : ℝ) : Prop :=
  (∀ (p : Fin m) (a : ℝ), a < exponentCoordinates m ν p →
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a)) →
  ∀ (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R), D.uniform_forward_anchors.certified R S →
    R.retainedJoins = ∅ → mode.anchors S.family →
    ∀ anchor : ℕ → ℝ, (∀ q, mode.stripStart (S.family.test q) + Lc ≤ anchor q) →
    ∀ K : Set (ComplexSpace n), IsCompact K → R.ordinary.larger ⊆ K →
    TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν) (exponentCoordinates m ν (packetLastBand C)) K →
    FirstLeafItemRoom C ν K → ∀ cap : Fin m → ℝ, (∀ l, 0 < cap l) →
    ∃ (N : ℕ) (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) (exponentCoordinates m ν)
        (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)),
      (∀ q, T.anchor q = anchor (q + N)) ∧
      (∀ q, SamePacketPath (S.family.test (q + N)) (T.isolated q).next.test) ∧
      (∀ q, ((T.isolated q).next.evaluation ()).lift = (S.evaluation (q + N)).lift) ∧
      (∀ q sign z, z ∈ terminalCoupledDomain (T.isolated q).narrowing.geometry sign (packetLastBand C) →
        (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold z.re) ∧
      (∀ l, T.epsilon l ≤ cap l) ∧ T.backstep ≤ Lc ∧
      (∃ (R' : PacketRequest m n k b) (S' : ControlledHistoryFamily D R'), CertifiedReach D S S' ∧
        ∀ q, (T.isolated q).next.request = R' ∧ HEq (T.isolated q).next.test (S'.family.test (q + N))) ∧
      ∀ q sign (j : Fin m), j ≤ packetLastBand C →
        (sign, (⟨j.castSucc, prefixCoefficients (exponentCoordinates m ν) j⟩ : PacketLabel m)) ∈
          (T.isolated q).next.request.labels

/-- A longer distance serves the same capped terminal family. -/
theorem CappedTerminalAtDistance.mono {D : PacketData C} {ν : Retest.FlagExponent m} {L L' : ℝ}
    (terminal : CappedTerminalAtDistance D ν L) (le : L ≤ L') :
    CappedTerminalAtDistance D ν L' := by
  intro earlier R S certified joinless anchored anchor past K compact room terminalRoom itemRoom cap capPos
  have past' q : (S.family.test q).workingAnchor + L ≤ anchor q := by
    linarith [past q]
  obtain ⟨N, T, anchors, paths, lifts, window, angles, backstep, reach, labels⟩ :=
    terminal earlier R S certified joinless anchored anchor past' K compact room terminalRoom itemRoom cap capPos
  exact ⟨N, T, anchors, paths, lifts, window, angles, backstep.trans le, reach, labels⟩

theorem CappedTerminalAtDistanceUsing.mono {mode : TerminalStripMode} {D : PacketData C} {ν : Retest.FlagExponent m} {L L' : ℝ}
    (terminal : CappedTerminalAtDistanceUsing mode D ν L) (le : L ≤ L') :
    CappedTerminalAtDistanceUsing mode D ν L' := by
  intro earlier R S certified joinless anchored anchor past K compact room terminalRoom itemRoom cap capPos
  have past' q : mode.stripStart (S.family.test q) + L ≤ anchor q := by
    linarith [past q]
  obtain ⟨N, T, anchors, paths, lifts, window, angles, backstep, reach, labels⟩ :=
    terminal earlier R S certified joinless anchored anchor past' K compact room terminalRoom itemRoom cap capPos
  exact ⟨N, T, anchors, paths, lifts, window, angles, backstep.trans le, reach, labels⟩

/-- Capped terminal families at a fixed margin `Lterm` at the last band (named premise): for every uniform prefix
family at the last band of the leaf `ν`, whose members have zero earlier terminal coefficients and whose ordinary room lies in a
compact terminal room `K` inside the item domains of the terminal requests, and for every positive cap, the late
members' terminal isolations at the capped terminal request form one controlled terminal family of backstep at most
`Lterm`, anchored along any sequence which lies, eventually, `Lterm` past the working anchors of the family; its angles
are at most those of the family's request and at most the cap at the last band, its next tests are the members of a
certified successor of the family's source with its rooms inside those of the source, and their requests ask the prefix
labels of every band. It is the form of `exists_uniform_terminal_family_capped` with its margin `Λ`, chosen there after
the family, bounded by one number for all families: its payers bound by numbers fixed before the family the readiness
shift of the far threshold after the anchors, the margin of the terminal sources and the least shift of the terminal
successor. Source: `03-separation.tex:106–112,435–500,1118–1147,1226–1238,1335–1394,1410–1427`. -/
def CappedTerminalAtMargin (D : PacketData C) (ν : Retest.FlagExponent m) (Lterm : ℝ) : Prop :=
  ∀ (P : UniformPrefixFamily D (packetLastBand C) (exponentCoordinates m ν))
    (zero : ∀ q, EarlierTerminalZero (P.member q) (exponentCoordinates m ν (packetLastBand C)))
    (K : Set (ComplexSpace n)), IsCompact K → P.request.ordinary.larger ⊆ K →
    TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν) (exponentCoordinates m ν (packetLastBand C)) K →
    (∀ (R : PacketRequest m n k b) (room : OrdinaryRoom n b) (U : Set (ComplexSpace n)),
      PacketRequest.NewItemDomain C R (terminalRequestAt C R (packetLastBand C) (exponentCoordinates m ν)
        (exponentCoordinates m ν (packetLastBand C)) room) U → K ⊆ U) →
    ∀ cap : ℝ, 0 < cap → ∀ anchor : ℕ → ℝ,
    (∀ᶠ q in atTop, (P.source.family.test q).workingAnchor + Lterm ≤ anchor q) →
    ∃ (N : ℕ) (isolated : ∀ q, TerminalIsolation (P.member (q + N)) (exponentCoordinates m ν (packetLastBand C))
        (packetLastBand_last C) (zero (q + N)))
      (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) (exponentCoordinates m ν)
        (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)),
      (∀ q, T.selected q = P.member (q + N)) ∧ (∀ q, HEq (T.isolated q) (isolated q)) ∧
      (∀ q, T.anchor q = anchor (q + N)) ∧
      (∀ q, SamePacketPath (P.source.family.test (q + N)) (isolated q).next.test) ∧
      (∀ q, ((isolated q).next.evaluation ()).lift = (P.source.evaluation (q + N)).lift) ∧
      (∀ q sign z, z ∈ terminalCoupledDomain (isolated q).narrowing.geometry sign (packetLastBand C) →
        (isolated q).next.test.InWindow (isolated q).next.coupled.bounds.threshold z.re) ∧
      (∀ l, T.epsilon l ≤ P.request.maximumJoinEpsilon l) ∧ T.epsilon (packetLastBand C) ≤ cap ∧
      T.backstep ≤ Lterm ∧
      (∃ (R' : PacketRequest m n k b) (S' : ControlledHistoryFamily D R') (ρ : ℝ), 0 ≤ ρ ∧
        D.uniform_forward_anchors.certified R' S' ∧ P.source.Successor ρ S' ∧
        (∀ (q : ℕ) (sign : Bool) (j : Fin m), ((S'.family.test q).geometry.room sign j).domain ⊆
          ((P.source.family.test q).geometry.room sign j).domain) ∧
        ∀ q, (T.isolated q).next.request = R' ∧ HEq (T.isolated q).next.test (S'.family.test (q + N))) ∧
      ∀ q sign (j : Fin m), j ≤ packetLastBand C →
        (sign, (⟨j.castSucc, prefixCoefficients (exponentCoordinates m ν) j⟩ : PacketLabel m)) ∈
          (T.isolated q).next.request.labels

/-- A bound for the actual terminal recoupling and its source margin pays the capped terminal comparison.
The old clock readiness is used on the tail of the same selected family.
Source: `03-separation.tex:91–112,1118–1147,1380–1394,1410–1427`. -/
theorem cappedTerminalAtMargin_of_selected_sources (D : PacketData C) (ν : Retest.FlagExponent m)
    {L : ℝ}
    (provide : ∀ (P : UniformPrefixFamily D (packetLastBand C) (exponentCoordinates m ν))
      (zero : ∀ q, EarlierTerminalZero (P.member q) (exponentCoordinates m ν (packetLastBand C)))
      (K : Set (ComplexSpace n)), IsCompact K → P.request.ordinary.larger ⊆ K →
      TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν) (exponentCoordinates m ν (packetLastBand C)) K →
      (∀ (R : PacketRequest m n k b) (room : OrdinaryRoom n b) (U : Set (ComplexSpace n)),
        PacketRequest.NewItemDomain C R (terminalRequestAt C R (packetLastBand C) (exponentCoordinates m ν)
          (exponentCoordinates m ν (packetLastBand C)) room) U → K ⊆ U) →
      ∀ cap : ℝ, 0 < cap →
      ∃ (step : CappedTerminalRecoupling P cap) (sourceMargin vOld : ℝ),
        ClockValuesAtMost P.coupling.control.far.threshold vOld ∧
        TerminalSourcesAtMargin step.next (exponentCoordinates m ν (packetLastBand C))
          (fun q => zero q) sourceMargin ∧
        max (sourceMargin + step.shift) (1 + max 0 vOld + 4) ≤ L) :
    CappedTerminalAtMargin D ν L := by
  intro P zero K compact room terminalRoom terminalItems cap hcap anchor past
  obtain ⟨step, sourceMargin, vOld, clock, terminalSource, hL⟩ :=
    provide P zero K compact room terminalRoom terminalItems cap hcap
  let a := exponentCoordinates m ν (packetLastBand C)
  have ha : a ≤ max 0 (childBudget a) + 1 := by
    have budget : a < childBudget a := by
      unfold childBudget
      linarith [le_max_left a 0]
    linarith [le_max_right 0 (childBudget a)]
  have past' : ∀ᶠ q in atTop, (P.source.family.test q).workingAnchor +
      max (sourceMargin + step.shift) (1 + max 0 vOld + 4) ≤ anchor q := by
    filter_upwards [past] with q enough
    linarith
  obtain ⟨N, isolation, T, selected, matched, anchors, _, paths, lifts, _, _, window, angles,
      capAngle, successor, labels, backstep⟩ :=
    cappedTerminalFamilyOn_of_sources P zero K compact room
      (fun sign => terminalRoom.1 sign a (Or.inl rfl) ha) step clock terminalSource anchor past'
  have back : T.backstep ≤ L := by
    rw [backstep]
    have lower := (le_max_right (sourceMargin + step.shift) (1 + max 0 vOld + 4)).trans hL
    linarith [le_max_left 0 vOld]
  exact ⟨N, isolation, T, selected, matched, anchors, paths, lifts, window, angles, capAngle, back, successor, labels⟩

/-- The capped terminal families at the distance `m · shiftMax + Lterm`, from certified successors with nested rooms
whose least shifts are at most `shiftMax` at requests which keep their backsteps and the capped terminal families at the
margin `Lterm` at the last band: the
capped leaf chain moves the working anchors by at most `shiftMax` at each of its `m` steps, so anchors that far past the
working anchors of the family lie `Lterm` past those of its last node.
Source: `03-separation.tex:91–112,1128–1147,1211–1299,1336–1427`. -/
theorem cappedTerminalAtDistance_of_margin (D : PacketData C) (ν : Retest.FlagExponent m) {shiftMax Lterm : ℝ}
    (hshift : 0 ≤ shiftMax) (successors : PacketSuccessorRoomsAtSameBackstep D (fun s => s ≤ shiftMax))
    (margin : CappedTerminalAtMargin D ν Lterm) :
    CappedTerminalAtDistance D ν ((m : ℝ) * shiftMax + Lterm) := by
  intro earlierZero R S hS no_joins anchored anchor far K hK room terminalRoom itemRoom cap hcap
  obtain ⟨chain₀, capN, reachN, shiftN⟩ := exists_uniform_leaf_chain_capped_with D ν earlierZero successors R S hS
    no_joins anchored (fun U hU => (closure_minimal room hK.isClosed).trans (itemRoom.1 R U hU))
    (fun p hp R' hR' c hc ε hε => by
      have within := (closure_mono hR').trans (closure_minimal room hK.isClosed)
      exact ⟨childRequestAt_roomFits R' hp _ c ε hε within
        (by rcases hc with rfl | hc; exacts [le_rfl, (Set.mem_Iio.mp hc.2).le])
        (terminalRoom.2.2 p) (fun U hU => itemRoom.2.1 p hp c hc R' ε hε U hU),
        itemRoom.2.2.2.childFits R'.refines_refl within hε (Set.mem_insert_iff.2 hc)⟩) cap hcap
  let last := packetLastBand C
  let ell := exponentCoordinates m ν
  let P := chain₀.node last
  have hroom : P.request.ordinary.larger ⊆ K := Set.Subset.trans (chain₀.ordinary last) room
  have zero : ∀ q, EarlierTerminalZero (P.member q) (ell last) := fun q c hc sign =>
    coeff_update_eq_zero_of_zeroSubtree (earlierZero last c (Set.mem_Iio.mp hc.2)) sign
  obtain ⟨ρ, -, hρle, hρ⟩ := shiftN last
  have hlast : ((last.val : ℝ) + 1) = m := by exact_mod_cast packetLastBand_last C
  have hρm : ρ ≤ (m : ℝ) * shiftMax := by
    have h := hρle shiftMax (fun x hx => hx)
    rwa [hlast] at h
  have hmargin : ∀ᶠ q in atTop, (P.source.family.test q).workingAnchor + Lterm ≤ anchor q :=
    Filter.Eventually.of_forall fun q => by
      have hq := far q
      rw [hρ q]
      linarith
  obtain ⟨N, isolated, T, hT_sel, hT_iso, hT_anc, hT_path, hT_lift, hT_win, hT_eps, hT_last, hT_back,
      ⟨R', S', ρ', hρ', hcertS', hsucc, hroomsS', hnext⟩, hlabels⟩ :=
    margin P zero K hK hroom terminalRoom (fun R room U hU => itemRoom.2.2.1 R room U hU) (cap last) (hcap last)
      anchor hmargin
  have hmshift : 0 ≤ (m : ℝ) * shiftMax := mul_nonneg (Nat.cast_nonneg m) hshift
  refine ⟨N, T, hT_anc, fun q => ?_, fun q => ?_, fun q => ?_, fun l => ?_, by linarith,
    ⟨R', S', CertifiedReach.step ρ' (reachN last) P.certified hcertS' hρ' hsucc hroomsS', hnext⟩, hlabels⟩
  · exact isolation_samePacketPath' (hT_sel q) (hT_iso q)
      (samePacketPath_trans'' (chain₀.same_path last (q + N)) (hT_path q))
  · rw [isolation_lift' (hT_sel q) (hT_iso q), hT_lift q]
    exact chain₀.lifts last (q + N)
  · exact isolation_window' (hT_sel q) (hT_iso q) (hT_win q)
  · by_cases hl : l = last
    · rw [hl]
      exact hT_last
    · have hne : l.val ≠ m - 1 := fun h => hl (Fin.ext h)
      have hlt : l.val < last.val := by
        have := l.isLt
        show l.val < m - 1
        omega
      exact (hT_eps l).trans (capN last l hlt)

/-- Terminal families along certified families at a leaf whose earlier children have zero subtrees, for a joinless
request whose ordinary room lies in a compact terminal room of the leaf inside the item domains of its chain, from the
capped terminal families at the distance `Lc`: the caps at half the asked angles, a tail where the narrowing errors are
at most `1 / 10`, the starts at the anchors, and the raw domains from the coverage of the next bounds. -/
theorem terminalAlongCertifiedAt_of_chainUsing {mode : TerminalStripMode} (D : PacketData C) (ν : Retest.FlagExponent m)
    (earlierZero : (∀ (p : Fin m) (a : ℝ), a < exponentCoordinates m ν p →
        ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a)))
    (capped : CappedTerminalAtDistanceUsing mode D ν Lc)
    (R₀ : PacketRequest m n k b) (no_joins : R₀.retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (room : R₀.ordinary.larger ⊆ K)
    (terminalRoom : TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) K)
    (itemRoom : FirstLeafItemRoom C ν K) :
    TerminalAlongCertifiedAtUsing mode D R₀ (packetLastBand C) (packetLastBand_last C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) Lc := by
  intro S hS anchored sign j z low hlow far zroom
  obtain ⟨N₀, T₀, hanc, hpath, hlift, hwin, heps, hback, ⟨R', S', reach, hnext⟩, hlabels⟩ :=
    capped earlierZero R₀ S hS no_joins anchored (fun q => (z q).re) far K hK room terminalRoom itemRoom
      (fun l => low l / 2) (fun l => half_pos (hlow l))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ControlledTerminalFamily.eventually_error T₀)
  refine ⟨N₁ + N₀, ControlledTerminalFamily.shift T₀ N₁, fun l _ => ?_, hback, fun q => ?_⟩
  · have h := heps l
    show 2 * T₀.epsilon l ≤ low l
    linarith
  have e : q + (N₁ + N₀) = q + N₁ + N₀ := (add_assoc q N₁ N₀).symm
  rw [e]
  show T₀.anchor (q + N₁) = (z (q + N₁ + N₀)).re ∧
    LeafAt (T₀.isolated (q + N₁)) (S.family.test (q + N₁ + N₀)) (S.evaluation (q + N₁ + N₀)).lift sign j
      (z (q + N₁ + N₀))
  have herr := hN₁ (q + N₁) (Nat.le_add_left _ _)
  have hA : T₀.anchor (q + N₁) = (z (q + N₁ + N₀)).re := hanc (q + N₁)
  have hstarts := ControlledTerminalFamily.starts_at_anchor T₀ (q + N₁)
  have hleft : (T₀.isolated (q + N₁)).left < T₀.anchor (q + N₁) := by
    linarith [T₀.left_after (q + N₁), T₀.window_room (q + N₁)]
  obtain ⟨hreqR, hheq⟩ := hnext (q + N₁)
  refine ⟨hA, hpath (q + N₁), hlift (q + N₁), hwin (q + N₁) sign, ⟨fun l _ h hx => ?_, ?_, ?_⟩, ?_,
    fun l _ below => ?_⟩
  · rw [room_domain_of_heq hreqR hheq sign l] at hx
    exact reach.rooms (q + N₁ + N₀) sign l hx
  · rw [← hA]
    exact hstarts.2
  · rw [← hA]
    exact hstarts.1
  · rw [← hA]
    exact herr
  · have hwinz : (T₀.isolated (q + N₁)).next.test.InWindow (T₀.isolated (q + N₁)).next.coupled.bounds.threshold
        (z (q + N₁ + N₀)).re := by
      have h := hwin (q + N₁) true _ ((T₀.isolated (q + N₁)).ray_covered true (T₀.anchor (q + N₁)) hleft)
      rw [Complex.ofReal_re, hA] at h
      exact h
    exact terminal_raw_of_cover (T₀.isolated (q + N₁)) hwinz
      (hlabels (q + N₁) sign l (Fin.le_def.mpr (by have := l.isLt; show l.val ≤ m - 1; omega))) below

theorem terminalAlongCertifiedAt_of_chain (D : PacketData C) (ν : Retest.FlagExponent m)
    (earlierZero : (∀ (p : Fin m) (a : ℝ), a < exponentCoordinates m ν p →
        ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a)))
    (capped : CappedTerminalAtDistance D ν Lc)
    (R₀ : PacketRequest m n k b) (no_joins : R₀.retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (room : R₀.ordinary.larger ⊆ K)
    (terminalRoom : TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) K)
    (itemRoom : FirstLeafItemRoom C ν K) :
    TerminalAlongCertifiedAt D R₀ (packetLastBand C) (packetLastBand_last C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) Lc :=
  terminalAlongCertifiedAt_of_chainUsing (mode := .slow) D ν earlierZero capped R₀ no_joins K hK room terminalRoom itemRoom

#print axioms zero_earlier_controlled_terminal_family_capped
#print axioms CappedTerminalAtMargin
#print axioms cappedTerminalAtMargin_of_selected_sources
#print axioms cappedTerminalAtDistance_of_margin
#print axioms CappedTerminalAtDistance
#print axioms CappedTerminalAtDistance.mono
#print axioms terminalAlongCertifiedAt_of_chainUsing
#print axioms terminalAlongCertifiedAt_of_chain

end Hilbert16.CleanRoom
