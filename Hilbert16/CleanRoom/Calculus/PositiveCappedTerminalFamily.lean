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
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PositiveRebaseRooms
import Hilbert16.CleanRoom.Calculus.TailReadiness
import Hilbert16.CleanRoom.Calculus.TerminalSourceAt
import Hilbert16.Retest.FormalArray
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.Pending.CoupledRealValue
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.Pending.TerminalRequestExtension
import Hilbert16.Separation.Pending.TerminalRequestRoomFits
import Hilbert16.Separation.Pending.UniformCouplingOfExact
import Hilbert16.Separation.Pending.UniformTerminalCoupling
import Hilbert16.Separation.Pending.UniformTerminalFacts
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.Pending.UniformTerminalSource
import Hilbert16.Separation.StrongerFarControl
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalIsolationSuccessor
import Hilbert16.Separation.TerminalRequest
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.TerminalIsolation
/-!
# The uniform terminal isolation below an angle cap at the last band

The terminal request with its join parameter at the last band at most a given cap; the request without the cap
refines it, so the facts of the terminal request pass to the requests reached from the capped one. Along a uniform
prefix family at the last band, the successor family at the capped request gives one controlled terminal family as in
`exists_uniform_terminal_family`, with angles at most those of the family's request and at most the cap at the last
band, its next tests the members of a successor of the family's source, and the prefix labels of every band in their
requests.
Source: 03-separation.tex:106–112,435–500,1118–1147,1226–1238,1335–1374,1410–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint Hilbert16.CleanRoom
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The terminal request with its join parameter at the band `p` at most `ε`. -/
def cappedTerminalRequestAt (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (p : Fin m) (ell : Space m)
    (a : ℝ) (room : OrdinaryRoom n b) (ε : ℝ) (hε : 0 < ε) : PacketRequest m n k b :=
  { terminalRequestAt C R p ell a room with
    maximumJoinEpsilon := fun j => if j = p then min (R.maximumJoinEpsilon j) ε else R.maximumJoinEpsilon j
    maximumJoinEpsilon_positive := fun j => by
      by_cases h : j = p
      · rw [if_pos h]
        exact lt_min (R.maximumJoinEpsilon_positive j) hε
      · rw [if_neg h]
        exact R.maximumJoinEpsilon_positive j }

section Capped

variable {R : PacketRequest m n k b} {p : Fin m} {ell : Space m} {a : ℝ} {room : OrdinaryRoom n b} {ε : ℝ}
  {hε : 0 < ε}

/-- The terminal request refines the capped one. -/
theorem terminalRequestAt_refines_capped (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (p : Fin m)
    (ell : Space m) (a : ℝ) (room : OrdinaryRoom n b) (ε : ℝ) (hε : 0 < ε) :
    (terminalRequestAt C R p ell a room).Refines (cappedTerminalRequestAt C R p ell a room ε hε) := by
  refine ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun j => ?_, fun _ h => h, Subset.rfl,
    le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩
  show (if j = p then min (R.maximumJoinEpsilon j) ε else R.maximumJoinEpsilon j) ≤ R.maximumJoinEpsilon j
  by_cases h : j = p
  · rw [if_pos h]
    exact min_le_left _ _
  · rw [if_neg h]

/-- The angles of the capped request are at most those of the request. -/
theorem cappedTerminalRequestAt_max_le (j : Fin m) :
    (cappedTerminalRequestAt C R p ell a room ε hε).maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j := by
  show (if j = p then min (R.maximumJoinEpsilon j) ε else R.maximumJoinEpsilon j) ≤ R.maximumJoinEpsilon j
  by_cases h : j = p
  · rw [if_pos h]
    exact min_le_left _ _
  · rw [if_neg h]

/-- The angle of the capped request at its band is at most the cap. -/
theorem cappedTerminalRequestAt_max_at :
    (cappedTerminalRequestAt C R p ell a room ε hε).maximumJoinEpsilon p ≤ ε := by
  show (if p = p then min (R.maximumJoinEpsilon p) ε else R.maximumJoinEpsilon p) ≤ ε
  rw [if_pos rfl]
  exact min_le_right _ _

/-- The capped request extends the request as the terminal request does, when its band is no retained join. -/
theorem cappedTerminalRequestAt_extension (h : LaterRequestExtension R (terminalRequestAt C R p ell a room))
    (hp : p ∉ R.retainedJoins) : LaterRequestExtension R (cappedTerminalRequestAt C R p ell a room ε hε) := by
  refine ⟨h.1.trans (terminalRequestAt_refines_capped C R p ell a room ε hε), fun j hj => ?_, h.2.2⟩
  have hjp : j ≠ p := fun e => hp (e ▸ hj)
  show R.maximumJoinEpsilon j ≤ (if j = p then min (R.maximumJoinEpsilon j) ε else R.maximumJoinEpsilon j)
  rw [if_neg hjp]

/-- The room fits the capped request as it fits the terminal request. -/
theorem cappedTerminalRequestAt_roomFits (h : OrdinaryRoomFits C R (terminalRequestAt C R p ell a room)) :
    OrdinaryRoomFits C R (cappedTerminalRequestAt C R p ell a room ε hε) :=
  h

end Capped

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

/-- A terminal recoupling records the successor actually used at the capped request. -/
structure CappedTerminalRecoupling {D : PacketData C} {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell) (cap : ℝ) where
  next : UniformPrefixFamily D (packetLastBand C) ell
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
def CappedTerminalFamilyOn {D : PacketData C} {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell)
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
theorem cappedTerminalFamilyOn_of_sources {D : PacketData C} {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell)
    (zero : ∀ q, EarlierTerminalZero (P.member q) (ell (packetLastBand C)))
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (room : P.request.ordinary.larger ⊆ K)
    (coefficientRoom : ∀ sign, K ⊆ (C.coefficient sign (Function.update ell (packetLastBand C)
      (ell (packetLastBand C)))).domain)
    {cap : ℝ} (recoupling : CappedTerminalRecoupling P cap) {Λsrc vOld : ℝ}
    (clock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (hsource : TerminalSourcesAtMargin recoupling.next (ell (packetLastBand C)) (fun q => zero q) Λsrc)
    (anchor : ℕ → ℝ)
    (hanchor : ∀ᶠ q in atTop, (P.source.family.test q).workingAnchor +
      max (Λsrc + recoupling.shift) (1 + max 0 vOld + 4) ≤ anchor q) :
    CappedTerminalFamilyOn P zero K cap anchor := by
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

/-- Along a uniform prefix family at the last band with its ordinary room in a compact terminal room, the late
members' terminal isolations at the capped terminal request form one controlled terminal family anchored along any
sequence which lies, eventually, one margin `Λ` past their working anchors (`exists_uniform_terminal_family`), with angles at most those of the
family's request and at most the cap at the last band; its next tests are the members of a successor of the family's
source certified too, with its rooms inside those of the source, and their requests ask the prefix labels of every
band.
Source: 03-separation.tex:106–112,435–500,1118–1147,1226–1238,1335–1374,1410–1427. -/
theorem exists_uniform_terminal_family_capped (D : PacketData C)
    (successors : Hilbert16.CleanRoom.PacketSuccessorRooms D) {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell)
    (zero : ∀ q, EarlierTerminalZero (P.member q) (ell (packetLastBand C)))
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (room : P.request.ordinary.larger ⊆ K)
    (terminalRoom : TerminalRoomAt C (packetLastBand C) ell (ell (packetLastBand C)) K)
    (terminalItems : ∀ (R : PacketRequest m n k b) (room : OrdinaryRoom n b) (U : Set (ComplexSpace n)),
      PacketRequest.NewItemDomain C R
        (terminalRequestAt C R (packetLastBand C) ell (ell (packetLastBand C)) room) U → K ⊆ U)
    (cap : ℝ) (hcap : 0 < cap) :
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
        (isolated q).next.test.InWindow (isolated q).next.coupled.bounds.threshold z.re) ∧
      (∀ l, T.epsilon l ≤ P.request.maximumJoinEpsilon l) ∧ T.epsilon (packetLastBand C) ≤ cap ∧
      (∃ (R' : PacketRequest m n k b) (S' : ControlledHistoryFamily D R') (ρ : ℝ), 0 ≤ ρ ∧
        D.uniform_forward_anchors.certified R' S' ∧ P.source.Successor ρ S' ∧
        (∀ (q : ℕ) (sign : Bool) (j : Fin m), ((S'.family.test q).geometry.room sign j).domain ⊆
          ((P.source.family.test q).geometry.room sign j).domain) ∧
        ∀ q, (T.isolated q).next.request = R' ∧ HEq (T.isolated q).next.test (S'.family.test (q + N))) ∧
      ∀ q sign (j : Fin m), j ≤ packetLastBand C →
        (sign, (⟨j.castSucc, prefixCoefficients ell j⟩ : PacketLabel m)) ∈ (T.isolated q).next.request.labels := by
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
  have hrequestState0 : (D.pathSupply.state (P.member 0).history).request = P.request := by
    rw [P.coupling.history 0, P.source.request 0]
  have hlastNot : last ∉ P.request.retainedJoins := fun h =>
    lt_irrefl _ ((P.member 0).no_later_joins last (by rw [hrequestState0]; exact h))
  let terminalReqC := cappedTerminalRequestAt C P.request last ell a P.request.ordinary cap hcap
  have hterminalExtC : LaterRequestExtension P.request terminalReqC :=
    cappedTerminalRequestAt_extension hterminalExt hlastNot
  obtain ⟨R'', hrefinesC, hext, -, hjoinsRaw, hwindowRaw, hsuccessor⟩ :=
    successors P.request P.source P.certified terminalReqC hterminalExtC rfl
      (cappedTerminalRequestAt_roomFits (terminalRequestAt_roomFits P.request ell P.request.ordinary
        (closure_minimal room hK.isClosed) terminalRoom.1 (terminalRoom.2.2 last)
        (terminalItems P.request P.request.ordinary)))
  have hrefines : terminalReq.Refines R'' :=
    (terminalRequestAt_refines_capped C P.request last ell a P.request.ordinary cap hcap).trans hrefinesC
  obtain ⟨ρ, hρ0, -, hsuccessor⟩ := hsuccessor
  obtain ⟨S, hexact, floor, hrel, hexpr, hclock, hphase, hcert, hrooms⟩ := hsuccessor ρ le_rfl
  have hjoins : R''.retainedJoins = P.request.retainedJoins := hjoinsRaw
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
  rcases hrequestFacts with ⟨hlabelsR, _, _, _, _, _, hwindow, _, _, _⟩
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
  have hepsS : ∀ l, S.controls.epsilon l ≤ terminalReqC.maximumJoinEpsilon l := fun l => by
    rw [← S.controls.epsilon_fixed 0 l]
    exact ((S.family.test 0).join_epsilon_guard l).trans (hrefinesC.2.2.2.2.2.1 l)
  obtain ⟨Λsrc, hsource⟩ := exists_uniform_terminal_source D PT a (fun q => zero q) hproperties.1
    hproperties.2.1 hproperties.2.2.1 hproperties.2.2.2 floor hfarPT
  let selected : CappedTerminalRecoupling P cap := {
    next := PT
    shift := ρ
    shift_nonneg := hρ0
    relation := hrel
    later := hext
    joins := hjoins
    rooms := hrooms
    angles := fun l => (hepsS l).trans (cappedTerminalRequestAt_max_le l)
    angle := (hepsS last).trans cappedTerminalRequestAt_max_at
    labels := hlabelsR }
  let vOld := clockAllowance P.coupling.control.far.threshold 0
  have oldClock : ClockValuesAtMost P.coupling.control.far.threshold vOld := by
    intro comparison he hc
    simpa [vOld] using (le_clockAllowance (extra := 0) he hc)
  let Λ := max (Λsrc + ρ) (1 + max 0 vOld + 4)
  refine ⟨Λ, fun anchor past => ?_⟩
  have source : TerminalSourcesAtMargin PT a (fun q => zero q) Λsrc := hsource
  obtain ⟨N, I, T, sel, iso, anc, compact, path, lift, interior, inner, window, eps, angle, step, labels, _⟩ :=
    cappedTerminalFamilyOn_of_sources P zero K hK room
      (fun sign => terminalRoom.1 sign a (Or.inl rfl) ha.le) selected oldClock source anchor past
  exact ⟨N, I, T, sel, iso, anc, compact, path, lift, interior, inner, window, eps, angle, step, labels⟩

#print axioms cappedTerminalRequestAt
#print axioms terminalRequestAt_refines_capped
#print axioms cappedTerminalRequestAt_extension
#print axioms cappedTerminalRequestAt_roomFits
#print axioms cappedTerminalFamilyOn_of_sources
#print axioms exists_uniform_terminal_family_capped

end Hilbert16.Separation
