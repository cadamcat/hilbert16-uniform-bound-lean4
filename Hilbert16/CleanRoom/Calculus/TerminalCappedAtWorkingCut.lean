import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PositiveCappedTerminalFamily
import Hilbert16.CleanRoom.Calculus.TerminalSourcesAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.Pending.CoupledRealValue
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalIsolationSuccessor
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.TerminalIsolation
/-! # Terminal isolation at the working cut
Source: `03-separation.tex:91–112,435–500,1118–1147,1335–1427`.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint Hilbert16.CleanRoom
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

open private terminalWindow_of_heq samePacketPath_of_heq_ends samePacketPath_of_heq_family
  samePacketPath_trans samePacketPath_refl anchor_le_of_heq_ends successor_join_of_heq_ends from Hilbert16.CleanRoom.Calculus.PositiveCappedTerminalFamily

/-- A terminal recoupling records the successor actually used at the capped request. -/
structure WorkingCutRecoupling {D : PacketData C} {ell : Space m}
    (P : TerminalWorkingPrefix D (packetLastBand C) ell) (cap : ℝ) where
  next : TerminalWorkingPrefix D (packetLastBand C) ell
  shift : ℝ
  shift_nonneg : 0 ≤ shift
  relation : P.source.Successor shift next.source
  later : LaterRequestExtension P.request next.request
  joins : next.request.retainedJoins = P.request.retainedJoins
  rooms : ∀ (q : ℕ) (sign : Bool) (j : Fin m), ((next.source.family.test q).geometry.room sign j).domain ⊆
    ((P.source.family.test q).geometry.room sign j).domain
  angles : ∀ j, next.source.geometry.epsilon j ≤ P.request.maximumJoinEpsilon j
  angle : next.source.geometry.epsilon (packetLastBand C) ≤ cap
  labels : ∀ sign (j : Fin m), j ≤ packetLastBand C →
    (sign, (⟨j.castSucc, prefixCoefficients ell j⟩ : PacketLabel m)) ∈ next.request.labels

/-- The selected terminal family along the tail of prescribed anchors and its capped, certified successor. -/
def WorkingCutTerminalFamilyOn {D : PacketData C} {ell : Space m}
    (P : TerminalWorkingPrefix D (packetLastBand C) ell)
    (zero : ∀ q, EarlierTerminalZero (P.member q) (ell (packetLastBand C)))
    (K : Set (ComplexSpace n)) (cap : ℝ) (anchor : ℕ → ℝ) : Prop :=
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
        (isolated q).next.test.InWindow (isolated q).next.coupled.bounds.threshold z.re) ∧
      (∀ l, T.epsilon l ≤ P.request.maximumJoinEpsilon l) ∧ T.epsilon (packetLastBand C) ≤ cap ∧
      (∃ (R' : PacketRequest m n k b) (S' : ControlledHistoryFamily D R') (ρ : ℝ), 0 ≤ ρ ∧
        D.uniform_forward_anchors.certified R' S' ∧ P.source.Successor ρ S' ∧
        (∀ (q : ℕ) (sign : Bool) (j : Fin m), ((S'.family.test q).geometry.room sign j).domain ⊆
          ((P.source.family.test q).geometry.room sign j).domain) ∧
        ∀ q, (T.isolated q).next.request = R' ∧ HEq (T.isolated q).next.test (S'.family.test (q + N))) ∧
      (∀ q sign (j : Fin m), j ≤ packetLastBand C →
        (sign, (⟨j.castSucc, prefixCoefficients ell j⟩ : PacketLabel m)) ∈ (T.isolated q).next.request.labels) ∧
      T.backstep = 3

/-- The fixed terminal comparison window from sources at the indicated margin of the chosen recoupling.
Only the clock of the old packet threshold is needed to compare its value with the new packet.
Source: `03-separation.tex:91–112,1118–1147,1380–1394,1410–1427`. -/
theorem workingCutTerminalFamilyOn_of_sources {D : PacketData C} {ell : Space m}
    (P : TerminalWorkingPrefix D (packetLastBand C) ell)
    (zero : ∀ q, EarlierTerminalZero (P.member q) (ell (packetLastBand C)))
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (room : P.request.ordinary.larger ⊆ K)
    (coefficientRoom : ∀ sign, K ⊆ (C.coefficient sign (Function.update ell (packetLastBand C)
      (ell (packetLastBand C)))).domain)
    {cap : ℝ} (recoupling : WorkingCutRecoupling P cap) {Λsrc vOld : ℝ}
    (clock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (hsource : WorkingCutTerminalSources recoupling.next (ell (packetLastBand C)) (fun q => zero q) Λsrc)
    (anchor : ℕ → ℝ)
    (hanchor : ∀ᶠ q in atTop, (P.source.family.test q).workingAnchor +
      max (Λsrc + recoupling.shift) (1 + max 0 vOld + 4) ≤ anchor q) :
    WorkingCutTerminalFamilyOn P zero K cap anchor := by
  let last := packetLastBand C
  let a := ell last
  let PT := recoupling.next
  let S := PT.source
  let R'' := PT.request
  let ρ := recoupling.shift
  let s := 1 + max 0 vOld
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith [le_max_left 0 vOld]
  have hext := recoupling.later
  have hrel := recoupling.relation
  have hjoins := recoupling.joins
  have hρ0 := recoupling.shift_nonneg
  obtain ⟨Nready, hshift⟩ := eventually_ready_of_clockValuesAtMost P.source.family
    P.source.forward P.source.clock_split P.coupling.control.far.threshold
    P.coupling.control.far.expressions clock
  have hanchorPT : ∀ᶠ q in atTop, (PT.source.family.test q).workingAnchor + Λsrc ≤ anchor q := by
    filter_upwards [hanchor] with q hq
    rcases hrel q with ⟨_, hanc, _, _⟩
    change (S.family.test q).workingAnchor + Λsrc ≤ anchor q
    linarith [le_max_left (Λsrc + ρ) (s + 4)]
  obtain ⟨Nmin, hmin⟩ := Filter.eventually_atTop.mp hanchor
  obtain ⟨N, src, constant, precision, costExponent, height, bound, polylog, buffer, error,
      hN, hconstantPos, hprecisionPos, hcostPos, hheightPos, hboundPos, hconstantBound,
      hprecisionBound, hleft, hcost, hstrip, hgeometry, hepsilon, herror, hordinaryRange,
      hinterior, hwin⟩ := hsource anchor hanchorPT (max Nmin Nready)
  let L (q : ℕ) := max (src q).left ((P.source.family.test (q + N)).workingAnchor + s)
  have hL (q : ℕ) : L q < anchor (q + N) - 3 := by
    refine max_lt (hleft q) ?_
    have h := hmin (q + N) (((le_max_left _ _).trans hN).trans (Nat.le_add_left _ _))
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
      P.coupling.control.far.packet_ready _ _
        (hshift _ (((le_max_right _ _).trans hN).trans (Nat.le_add_left _ _)) _ hsu)⟩
  have hanchorTail : Tendsto (fun q => anchor (q + N)) atTop atTop := by
    have hwork := P.source.anchors_far.comp (tendsto_add_atTop_nat N)
    rw [tendsto_atTop]
    intro x
    filter_upwards [hwork.eventually_ge_atTop (x - max (Λsrc + ρ) (s + 4))] with q hw
    have h := hmin (q + N) (((le_max_left _ _).trans hN).trans (Nat.le_add_left _ _))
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
      coefficient_room := coefficientRoom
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
  refine ⟨N, isolated, T, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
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
  · intro l
    exact recoupling.angles l
  · exact recoupling.angle
  · refine ⟨R'', S, ρ, hρ0, PT.certified, hrel, recoupling.rooms, fun q => ?_⟩
    show (PT.member (q + N)).request = R'' ∧ HEq (PT.member (q + N)).test (S.family.test (q + N))
    exact ⟨PT.coupling.selection.request (q + N), PT.coupling.selection.tests (q + N)⟩
  · intro q sign j hj
    show (sign, (⟨j.castSucc, prefixCoefficients ell j⟩ : PacketLabel m)) ∈ (PT.member (q + N)).request.labels
    rw [PT.coupling.selection.request (q + N)]
    exact recoupling.labels sign j hj


#print axioms workingCutTerminalFamilyOn_of_sources

end Hilbert16.Separation
