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
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FirstLeafBackgroundDomains
import Hilbert16.Retest.FormalArray
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.Pending.CoupledRealValue
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.Pending.TerminalRequestExtension
import Hilbert16.Separation.Pending.TerminalRequestRoomFits
import Hilbert16.Separation.Pending.UniformCouplingOfExact
import Hilbert16.Separation.Pending.UniformShiftWindow
import Hilbert16.Separation.Pending.UniformTerminalCoupling
import Hilbert16.Separation.Pending.UniformTerminalFacts
import Hilbert16.Separation.Pending.UniformTerminalSource
import Hilbert16.Separation.StrongerFarControl
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalIsolationSuccessor
import Hilbert16.Separation.TerminalRequest
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.TerminalIsolation
/-!
# The uniform terminal isolation: one controlled terminal family

Along a uniform prefix family at the last band whose ordinary room lies in a compact set on which
the terminal coefficients are defined and the earlier terminal coefficients vanish, the successor
family at the terminal request (same room) is recoupled at family level; the late members'
terminal isolations share the constants of one controlled terminal family anchored at their
working anchors.
Source: 03-separation.tex:106–112,435–500,1118–1147,1226–1238,1335–1374,1410–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

open private uniform_threshold_ready_after_anchor from Hilbert16.Separation.Pending.UniformShiftWindow

private theorem terminalWindow_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'} {H : RateThreshold m} {u : ℝ}
    (hR : R = R') (ht : HEq T T') (h : T'.InWindow H u) : T.InWindow H u := by
  subst hR
  rwa [eq_of_heq ht]

private theorem samePacketPath_of_heq_ends {R₀ R₁ R₂ R₃ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (e₀ : R₀ = R₁) (h₀ : HEq T₀ T₁) (h : SamePacketPath T₁ T₂)
    (e₁ : R₃ = R₂) (h₁ : HEq T₃ T₂) : SamePacketPath T₀ T₃ := by
  cases e₀
  cases e₁
  rw [eq_of_heq h₀, eq_of_heq h₁]
  exact h

private theorem samePacketPath_family_of_heq {R₀ R₁ R₂ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂}
    (h : SamePacketPath T₀ T₁) (e : R₁ = R₂) (h₂ : HEq T₁ T₂) :
    SamePacketPath T₀ T₂ := by
  cases e
  obtain rfl := eq_of_heq h₂
  exact h

private theorem samePacketPath_of_heq_family {R₀ R₁ R₂ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂}
    (h : SamePacketPath T₀ T₂) (e : R₁ = R₂) (h₁ : HEq T₁ T₂) :
    SamePacketPath T₀ T₁ := by
  cases e
  obtain rfl := eq_of_heq h₁
  exact h

private theorem samePacketPath_trans {R₁ R₂ R₃ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    {T₃ : PacketTest F n b R₃}
    (h₁₂ : SamePacketPath T₁ T₂) (h₂₃ : SamePacketPath T₂ T₃) :
    SamePacketPath T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1,
   h₁₂.2.2.1.trans h₂₃.2.2.1, h₁₂.2.2.2.1.trans h₂₃.2.2.2.1,
   h₁₂.2.2.2.2.1.trans h₂₃.2.2.2.2.1,
   h₁₂.2.2.2.2.2.trans h₂₃.2.2.2.2.2⟩

private theorem samePacketPath_refl {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    SamePacketPath T T :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem anchor_le_of_heq_ends {R₀ R₁ R₂ R₃ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (e₀ : R₀ = R₁) (h₀ : HEq T₀ T₁) (h : T₁.workingAnchor ≤ T₂.workingAnchor)
    (e₁ : R₃ = R₂) (h₁ : HEq T₃ T₂) : T₀.workingAnchor ≤ T₃.workingAnchor := by
  cases e₀
  cases e₁
  rw [eq_of_heq h₀, eq_of_heq h₁]
  exact h

private theorem successor_join_of_heq_ends {R₀ R₁ R₂ R₃ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (sign : Bool) (j : Fin m) (e₀ : R₀ = R₁) (h₀ : HEq T₀ T₁)
    (h : T₂.geometry.epsilon j = T₁.geometry.epsilon j ∧
      (∀ u, (T₂.geometry.room sign j).start < u → (T₁.geometry.room sign j).start < u →
        (T₂.geometry.room sign j).good u = (T₁.geometry.room sign j).good u))
    (e₁ : R₃ = R₂) (h₁ : HEq T₃ T₂) :
    T₃.geometry.epsilon j = T₀.geometry.epsilon j ∧
      (∀ u, (T₃.geometry.room sign j).start < u → (T₀.geometry.room sign j).start < u →
        (T₃.geometry.room sign j).good u = (T₀.geometry.room sign j).good u) := by
  cases e₀
  cases e₁
  rw [eq_of_heq h₀, eq_of_heq h₁]
  constructor
  · exact h.1
  · intro u hnext hprevious
    exact h.2 u hnext hprevious

/-- A fixed ordinary room for the terminal step at `(p, ell, a)`: the selected terminal
coefficient and the later children up to the transition bound are defined on `K`, every
earlier terminal coefficient, having zero germ, vanishes on `K` (the conclusions of
`exists_terminal_room`, fixed in the seed instead of a member-dependent shrinking), and the
coefficients of the background trees' zero-prefix children at the band, up to the transition
bound of every band's exponent, are defined on `K` (the terminal labels that the child and
terminal transitions of the chain add, `OrdinaryRoomFits`).
Source: 03-separation.tex:93–94,1094–1099,1118–1150,1160–1166. -/
def TerminalRoomAt (C : PacketCore Tag F n b) (p : Fin m) (ell : Space m) (a : ℝ)
    (K : Set (ComplexSpace n)) : Prop :=
  (∀ sign c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
    c ≤ max 0 (childBudget a) + 1 → K ⊆ (C.coefficient sign (Function.update ell p c)).domain) ∧
  (∀ c ∈ earlierChildSet C p ell a, ∀ sign t, t ∈ K →
    (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
  (∀ (q l : Fin m) sign c, c ∈ (C.backgroundAtlas l).tree.children sign p 0 →
    c ≤ max 0 (childBudget (ell q)) + 1 →
    K ⊆ (C.coefficient sign (Function.update (0 : Space m) p c)).domain)

/-- Along a uniform prefix family at the last band with its ordinary room in a compact terminal
room, the late members' terminal isolations form one controlled terminal family anchored along any
sequence which lies, eventually, one exported margin past their working anchors.
Source: 03-separation.tex:106–112,435–500,1118–1147,1226–1238,1335–1374,1410–1427. -/
theorem exists_uniform_terminal_family (D : PacketData C)
    (successors : PacketSuccessorFamilies D) {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell)
    (zero : ∀ q, EarlierTerminalZero (P.member q) (ell (packetLastBand C)))
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (room : P.request.ordinary.larger ⊆ K)
    (terminalRoom : TerminalRoomAt C (packetLastBand C) ell (ell (packetLastBand C)) K)
    (backgroundRoom : Hilbert16.CleanRoom.PacketLeafBackgroundRoom C ell K)
    (terminalItems : ∀ (R : PacketRequest m n k b) (room : OrdinaryRoom n b) (U : Set (ComplexSpace n)),
      PacketRequest.NewItemDomain C R
        (terminalRequestAt C R (packetLastBand C) ell (ell (packetLastBand C)) room) U → K ⊆ U)
    :
    ∃ Λ : ℝ, ∀ anchor : ℕ → ℝ,
      (∀ᶠ q in atTop, (P.source.family.test q).workingAnchor + Λ ≤ anchor q) →
    ∃ (N : ℕ) (isolated : ∀ q, TerminalIsolation (P.member (q + N)) (ell (packetLastBand C))
        (packetLastBand_last C) (zero (q + N)))
      (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) ell (ell (packetLastBand C))
        (packetLastBand_last C)),
      (∀ q, T.selected q = P.member (q + N)) ∧ (∀ q, HEq (T.isolated q) (isolated q)) ∧
      (∀ q, T.anchor q = anchor (q + N)) ∧
      T.ordinaryCompact = K ∧
      (∀ q, SamePacketPath (P.source.family.test (q + N)) (isolated q).next.test) ∧
      (∀ q, ((isolated q).next.evaluation ()).lift = (P.source.evaluation (q + N)).lift) ∧
      (∀ q, ((T.anchor q : ℝ) : ℂ) ∈ coupledInterior (isolated q).next.test.geometry true
        C.firstBand (packetLastBand C)) ∧
      (∀ q, ((T.anchor q : ℝ) : ℂ) ∈
        terminalCoupledDomain (isolated q).narrowing.geometry true (packetLastBand C)) ∧
      (∀ q sign z, z ∈ terminalCoupledDomain (isolated q).narrowing.geometry sign (packetLastBand C) →
        (isolated q).next.test.InWindow (isolated q).next.coupled.bounds.threshold z.re) := by
  let last := packetLastBand C
  let a := ell last
  let terminalReq := terminalRequestAt C P.request last ell a P.request.ordinary
  have hmemberRequest : (P.member 0).request = P.request := P.coupling.selection.request 0
  have hterminalExt : LaterRequestExtension P.request terminalReq := by
    have hsmall : P.request.ordinary.smaller ⊆ (P.member 0).request.ordinary.smaller := by
      rw [hmemberRequest]
    have hlarge : P.request.ordinary.larger ⊆ (P.member 0).request.ordinary.larger := by
      rw [hmemberRequest]
    have h := terminalRequest_extension (P.member 0) a P.request.ordinary hsmall hlarge
    rw [terminalRequest_eq_terminalRequestAt (P.member 0) a P.request.ordinary] at h
    rw [hmemberRequest] at h
    exact h
  have held : HeldDemandsKept P.request terminalReq := by
    have h := terminalRequest_heldDemandsKept (P.member 0) a P.request.ordinary
    rw [terminalRequest_eq_terminalRequestAt, hmemberRequest] at h
    exact h
  obtain ⟨R'', hrefines, hext, -, hjoinsRaw, hwindowRaw, hsuccessor⟩ :=
    successors P.request P.source P.certified terminalReq hterminalExt held rfl
      (terminalRequestAt_roomFits P.request ell P.request.ordinary
        (closure_minimal room hK.isClosed) terminalRoom.1 (terminalRoom.2.2 last)
        (terminalItems P.request P.request.ordinary))
      (backgroundRoom.terminalFits P.request.refines_refl (closure_minimal room hK.isClosed) last
        P.request.ordinary)
  obtain ⟨ρ, hρ0, -, hsuccessor⟩ := hsuccessor
  obtain ⟨S, hexact, floor, hrel, hexpr, hclock, hphase, hcert⟩ := hsuccessor ρ le_rfl
  have hjoins : R''.retainedJoins = P.request.retainedJoins := by
    simpa [terminalReq, terminalRequestAt] using hjoinsRaw
  have hrequestState : (D.pathSupply.state (P.member 0).history).request = P.request := by
    rw [P.coupling.history 0, P.source.request 0]
  have hbelow : ∀ j ∈ R''.retainedJoins, j < last := by
    intro j hj
    rw [hjoins] at hj
    have hj' : j ∈ (D.pathSupply.state (P.member 0).history).request.retainedJoins := by
      rw [hrequestState]
      exact hj
    exact (P.member 0).no_later_joins j hj'
  obtain ⟨G, hG⟩ := exists_uniform_terminal_coupling D P a S hrefines hext hjoins
    hexact floor hρ0 hrel hexpr hphase
  have hoffset : ∃ M : ℝ, ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M := by
    obtain ⟨M, hM⟩ := P.anchor_offset
    refine ⟨M + ρ, ?_⟩
    intro q
    rcases hrel q with ⟨hpath, hanchor, _, _⟩
    rcases hpath with ⟨_, _, _, _, hpathAnchor, _⟩
    rw [hanchor, ← hpathAnchor]
    linarith [hM q]
  let Q₀ : CoupledQuantitativeControl G := Classical.choice hG
  obtain ⟨far, hstronger, hlate⟩ := exists_late_far_threshold S floor hclock hoffset Q₀.far
  let Q : CoupledQuantitativeControl G := CoupledQuantitativeControl.withFar Q₀ far hstronger
  obtain ⟨memberCoupling, -, hcontrol⟩ :=
    exists_uniform_coupling_of_exact_far S hexact G Q hbelow
  have hrequestFacts := uniform_terminal_request_facts P a S hrefines hext hjoins
  rcases hrequestFacts with ⟨_, _, _, _, _, _, hwindow, _, _, _⟩
  let PT : UniformPrefixFamily D last ell :=
    { request := R''
      source := S
      coupling := memberCoupling
      window := hwindow
      clock := hclock
      anchor_offset := hoffset
      certified := hcert }
  have hfarPT : LateFarDominance PT.source.family PT.coupling.control.far.threshold := by
    rw [show PT.coupling.control.far.threshold = Q.far.threshold from hcontrol]
    exact hlate
  have ha : a < max 0 (childBudget a) + 1 := by
    calc
      a < childBudget a := by
        unfold childBudget
        linarith [le_max_left a 0]
      _ ≤ max 0 (childBudget a) + 1 := by
        linarith [le_max_right 0 (childBudget a)]
  have hproperties := terminalRequestAt_refines_properties P.request a P.request.ordinary
    (fun sign => room.trans (terminalRoom.1 sign a (Or.inl rfl) ha.le))
    (fun c hc sign t ht => terminalRoom.2.1 c hc sign t (room ht))
    (fun sign => ⟨K, hK, room, fun c hc hb => terminalRoom.1 sign c hc hb.le⟩) R'' hrefines
  -- Choose the old family's common shift and the source's margin before the anchors.
  obtain ⟨s, hs, hshift⟩ := uniform_threshold_ready_after_anchor P.source.family
    P.source.forward P.source.clock_split P.coupling.control.far.threshold
    P.coupling.control.far.expressions
  obtain ⟨Λsrc, hsource⟩ := exists_uniform_terminal_source D PT a (fun q => zero q) hproperties.1
    hproperties.2.1 hproperties.2.2.1 hproperties.2.2.2 floor hfarPT
  refine ⟨max (Λsrc + ρ) (s + 4), fun anchor hanchor => ?_⟩
  have hanchorPT : ∀ᶠ q in atTop, (PT.source.family.test q).workingAnchor + Λsrc ≤ anchor q := by
    filter_upwards [hanchor] with q hq
    rcases hrel q with ⟨_, hanc, _, _⟩
    change (S.family.test q).workingAnchor + Λsrc ≤ anchor q
    linarith [le_max_left (Λsrc + ρ) (s + 4)]
  obtain ⟨Nmin, hmin⟩ := Filter.eventually_atTop.mp hanchor
  obtain ⟨N, src, constant, precision, costExponent, height, bound, polylog, buffer, error,
      hN, hconstantPos, hprecisionPos, hcostPos, hheightPos, hboundPos, hconstantBound,
      hprecisionBound, hleft, hcost, hstrip, hgeometry, hepsilon, herror, hordinaryRange,
      hinterior, hwin⟩ := hsource anchor hanchorPT Nmin
  let L (q : ℕ) := max (src q).left ((P.source.family.test (q + N)).workingAnchor + s)
  have hL (q : ℕ) : L q < anchor (q + N) - 3 := by
    refine max_lt (hleft q) ?_
    have h := hmin (q + N) (hN.trans (Nat.le_add_left _ _))
    linarith only [h, le_max_right (Λsrc + ρ) (s + 4)]
  have holdWindow (q : ℕ) (u : ℝ) (hu : L q < u) :
      (P.member (q + N)).test.InWindow (P.member (q + N)).coupled.bounds.threshold u := by
    have hsu : (P.source.family.test (q + N)).workingAnchor + s ≤ u :=
      (le_max_right _ _).trans hu.le
    rw [show (P.member (q + N)).coupled.bounds.threshold =
      P.coupling.coupled.bounds.threshold from P.coupling.threshold (q + N)]
    apply terminalWindow_of_heq (P.coupling.selection.request (q + N))
      (P.coupling.selection.tests (q + N))
    exact ⟨by linarith [P.request.backstep_nonnegative],
      P.coupling.control.far.packet_ready _ _ (hshift _ _ hsu)⟩
  have hanchorTail : Tendsto (fun q => anchor (q + N)) atTop atTop := by
    have hwork := P.source.anchors_far.comp (tendsto_add_atTop_nat N)
    rw [tendsto_atTop]
    intro x
    filter_upwards [hwork.eventually_ge_atTop (x - max (Λsrc + ρ) (s + 4))] with q hw
    have h := hmin (q + N) (hN.trans (Nat.le_add_left _ _))
    dsimp at hw ⊢
    linarith
  let isolated : ∀ q, TerminalIsolation (P.member (q + N)) a
      (packetLastBand_last C) (zero (q + N)) := by
    intro q
    let i := q + N
    let old := P.member i
    let next := PT.member i
    have hreqOld : old.request = P.request := P.coupling.selection.request i
    have hreqNext : next.request = R'' := PT.coupling.selection.request i
    have htestOld : HEq old.test (P.source.family.test i) := P.coupling.selection.tests i
    have htestNext : HEq next.test (PT.source.family.test i) := PT.coupling.selection.tests i
    have hpath : SamePacketPath old.test next.test :=
      samePacketPath_of_heq_ends hreqOld htestOld (hrel i).1 hreqNext htestNext
    have hanchor : old.test.workingAnchor ≤ next.test.workingAnchor := by
      apply anchor_le_of_heq_ends hreqOld htestOld _ hreqNext htestNext
      rw [(hrel i).2.1]
      linarith
    have hlifts : (next.evaluation ()).lift = (old.evaluation ()).lift := by
      calc
        (next.evaluation ()).lift = (PT.source.evaluation i).lift := PT.coupling.selection.lifts i
        _ = (S.evaluation i).lift := rfl
        _ = (P.source.evaluation i).lift := (hrel i).2.2.1
        _ = (old.evaluation ()).lift := (P.coupling.selection.lifts i).symm
    have hmemberJoins : ∀ sign j, j < last →
        next.test.geometry.epsilon j = old.test.geometry.epsilon j ∧
        (∀ u, (next.test.geometry.room sign j).start < u →
          (old.test.geometry.room sign j).start < u →
            (next.test.geometry.room sign j).good u =
              (old.test.geometry.room sign j).good u) := by
      intro sign j hj
      have hjmem : j ∈ P.request.retainedJoins := by
        have hjPT : j ∈ PT.request.retainedJoins := PT.coupling.control.retained_joins j hj
        change j ∈ R''.retainedJoins at hjPT
        rw [hjoins] at hjPT
        exact hjPT
      have hgeometry := (hrel i).2.2.2 sign j hjmem
      exact successor_join_of_heq_ends sign j hreqOld htestOld
        (by simpa [PT] using ⟨hgeometry.1, hgeometry.2.1⟩) hreqNext htestNext
    have hreal := coupled_real_value_eq old next hpath hlifts
    have hextMember : LaterRequestExtension old.request next.request := by
      rw [hreqOld, hreqNext]
      exact hext
    exact terminalIsolationOfSuccessor old a (packetLastBand_last C) (zero i) next
      hextMember hpath hanchor hlifts hmemberJoins (src q) (L q) (le_max_left _ _)
      (holdWindow q) (hwin q) hreal
  let T : ControlledTerminalFamily D.pathSupply last ell a (packetLastBand_last C) :=
    { selected := fun q => P.member (q + N)
      earlier := fun q => zero (q + N)
      isolated := isolated
      anchor := fun q => anchor (q + N)
      anchors_far := hanchorTail
      left := fun q => anchor (q + N) - 3
      left_after := fun q => by
        exact hL q
      backstep := 3
      backstep_positive := by norm_num
      left_backstep := fun _ => le_rfl
      window_room := by intro q; linarith
      bound := max constant bound
      bound_positive := lt_max_of_lt_left hconstantPos
      constant_bound := by
        intro q
        exact le_trans (by simpa [isolated, terminalIsolationOfSuccessor] using hconstantBound q)
          (le_max_left _ _)
      precision := precision
      precision_positive := hprecisionPos
      precision_bound := by
        intro q
        simpa [isolated, terminalIsolationOfSuccessor] using hprecisionBound q
      sourceCount := PT.coupling.coupled.sourceCount
      source_count := fun q sign => PT.coupling.source_count (q + N) sign
      costExponent := costExponent
      costExponent_positive := hcostPos
      cost_growth := by
        intro q sign j z hz hleft' hne
        rcases hz with ⟨hzdom, hzgood⟩
        have hzdom' : z ∈ terminalCoupledDomain (src q).narrowing.geometry sign last := by
          simpa [isolated, terminalIsolationOfSuccessor] using hzdom
        have hzgood' : signedHeight sign z <
            ((src q).narrowing.geometry.room sign last).good z.re := by
          simpa [isolated, terminalIsolationOfSuccessor] using hzgood
        have hsourceLeft : (src q).left < z.re := lt_trans (hleft q) hleft'
        simpa [isolated, terminalIsolationOfSuccessor] using
          hcost q sign j z hzdom' hzgood' hsourceLeft hne
      stripHeight := height
      stripHeight_positive := hheightPos
      strip := by
        intro q sign z hz hleft'
        rcases hz with ⟨hzdom, _⟩
        have hzdom' : z ∈ terminalCoupledDomain (src q).narrowing.geometry sign last := by
          simpa [isolated, terminalIsolationOfSuccessor] using hzdom
        have hsourceLeft : (src q).left < z.re := lt_trans (hleft q) hleft'
        simpa [isolated, terminalIsolationOfSuccessor] using hstrip q sign z hzdom' hsourceLeft
      geometry_bound := by
        intro q
        have hbound' : (isolated q).narrowing.geometry.constant ≤ bound := by
          simpa [isolated, terminalIsolationOfSuccessor] using (hgeometry q).1
        exact le_trans hbound' (le_max_right _ _)
      polylogPower := polylog
      polylog_bound := by
        intro q
        simpa [isolated, terminalIsolationOfSuccessor] using (hgeometry q).2.2.1
      bufferPower := buffer
      buffer_bound := by
        intro q
        simpa [isolated, terminalIsolationOfSuccessor] using (hgeometry q).2.2.2
      side_weight_bound := by
        intro q
        have hbound' : (isolated q).narrowing.geometry.sideWeight ≤ bound := by
          simpa [isolated, terminalIsolationOfSuccessor] using (hgeometry q).2.1
        exact le_trans hbound' (le_max_right _ _)
      epsilon := PT.source.geometry.epsilon
      epsilon_positive := PT.source.geometry.epsilon_positive
      epsilon_fixed := by
        intro q j
        simpa [isolated, terminalIsolationOfSuccessor] using hepsilon q j
      geometryError := error
      geometry_error := by
        intro q u
        simpa [isolated, terminalIsolationOfSuccessor] using herror q u
      ordinaryCompact := K
      ordinary_compact := hK
      coefficient_room := fun sign => terminalRoom.1 sign a (Or.inl rfl) ha.le
      ordinary_range := by
        intro q sign z hz hleft'
        have hz' : z ∈ closure
            (terminalCoupledDomain (src q).narrowing.geometry sign last ∩
              {z | signedHeight sign z < ((src q).narrowing.geometry.room sign last).good z.re}) := by
          simpa [terminalInnerSide, isolated, terminalIsolationOfSuccessor] using hz
        have hsrcLeft : (src q).left < z.re := lt_trans (hleft q) hleft'
        have hmem := hordinaryRange q sign z hz' hsrcLeft
        have hmem' : (isolated q).next.test.ordinary.value z ∈ R''.ordinary.larger := by
          simpa [isolated, terminalIsolationOfSuccessor, PT] using hmem
        exact room (refines_ordinary_larger hext.1 hmem') }
  have hsameFamilyMember (q : ℕ) :
      SamePacketPath (P.source.family.test (q + N)) (P.member (q + N)).test :=
    samePacketPath_of_heq_family (samePacketPath_refl (P.source.family.test (q + N)))
      (P.coupling.selection.request (q + N)) (P.coupling.selection.tests (q + N))
  refine ⟨N, isolated, T, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rfl
  · intro q
    exact HEq.rfl
  · intro q
    rfl
  · intro q
    apply samePacketPath_trans (hsameFamilyMember q)
    simpa [isolated, terminalIsolationOfSuccessor] using (samePacketPath_of_heq_ends
      (P.coupling.selection.request (q + N)) (P.coupling.selection.tests (q + N))
      (hrel (q + N)).1 (PT.coupling.selection.request (q + N))
      (PT.coupling.selection.tests (q + N)))
  · intro q
    calc
      ((isolated q).next.evaluation ()).lift = ((PT.member (q + N)).evaluation ()).lift := rfl
      _ = (PT.source.evaluation (q + N)).lift := PT.coupling.selection.lifts (q + N)
      _ = (P.source.evaluation (q + N)).lift := (hrel (q + N)).2.2.1
  · intro q
    simpa [T, isolated, terminalIsolationOfSuccessor] using hinterior q
  · intro q
    simpa [T, isolated, terminalIsolationOfSuccessor] using
      (src q).ray_covered true (anchor (q + N)) (by linarith [hleft q])
  · exact hwin

end Hilbert16.Separation
