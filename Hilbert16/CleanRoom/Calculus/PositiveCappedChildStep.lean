import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveRebaseRooms
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildCollarChoice
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.Pending.ChildCollarChoiceRefines
import Hilbert16.Separation.Pending.ChildIsolationEstimate
import Hilbert16.Separation.Pending.ChildIsolationSuccessor
import Hilbert16.Separation.Pending.ChildRealIdentity
import Hilbert16.Separation.Pending.EarlierCollarPlacement
import Hilbert16.Separation.Pending.UniformChildCoupling
import Hilbert16.Separation.Pending.UniformChildEpsilon
import Hilbert16.Separation.Pending.UniformChildFacts
import Hilbert16.Separation.Pending.UniformCouplingOfExact
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# The uniform finite child transition below an angle cap

Along a uniform prefix family at level `p` whose earlier children are upgraded with common
constants, one common join-parameter ceiling gives one child request; the successor family at it
carries the family-level coupling at level `p + 1`, and every member has its child isolation with
the member of the new family as its next prefix. The join parameter of the child request is taken at most a given cap,
so the angles of the new request are at most those of the old one and at most the cap at the band of the step; the new
source is a successor of the old one.
Source: 03-separation.tex:1065–1116,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem childRequest_extension_local {D : PacketData C} {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix D.pathSupply p ell) (a ε : ℝ) (hε : 0 < ε) :
    LaterRequestExtension G.request (childRequest G a ε hε) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, le_rfl,
    le_max_left _ _, ?_, ?_⟩
  · exact Finset.subset_union_left
  · intro j hj
    exact Finset.mem_insert_of_mem hj
  · exact subset_rfl
  · intro u hu
    exact hu
  · exact le_max_left _ _
  · intro j
    simp only [childRequest]
    split_ifs with h
    · subst h
      exact min_le_left _ _
    · exact le_rfl
  · intro t ht
    exact List.mem_append_left _ ht
  · intro r hr
    simp only [childRequest, Finset.mem_union]
    exact Or.inl hr
  · exact le_rfl
  · exact le_max_left _ _
  · exact le_rfl
  · exact subset_rfl
  · exact ⟨subset_rfl, fun _ hU => hU⟩
  · intro j hj
    have hjp : j ≠ p := ne_of_lt (G.no_later_joins j hj)
    simp only [childRequest, ite_eq_right hjp]
    exact le_rfl
  · intro q hq
    exact hq
  · intro r hr hnot j0 hj0 l hl
    simp only [childRequest, Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h | ⟨j', -, rfl⟩
    · exact absurd h hnot
    · have hlt : l < p := lt_of_le_of_lt hl (G.no_later_joins j0 hj0)
      have hcond : ¬(j' ≤ l ∧ l = p) := fun hc => (ne_of_lt hlt) hc.2
      simp only [childNormalization, ite_eq_right hcond]
  · intro t ht hj
    simp only [childRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact old
    · exact (lt_irrefl p (G.no_later_joins p hj)).elim
    · exact (lt_irrefl p (G.no_later_joins p hj)).elim

private theorem samePacketPath_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} (hreq : R = R') (h : HEq T U) :
    SamePacketPath T U := by
  cases hreq
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem samePacketPath_trans {R₁ R₂ R₃ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (h₁ : SamePacketPath T₁ T₂) (h₂ : SamePacketPath T₂ T₃) : SamePacketPath T₁ T₃ := by
  exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1,
    h₁.2.2.2.2.2.trans h₂.2.2.2.2.2⟩

private theorem samePacketPath_symm {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SamePacketPath T U) : SamePacketPath U T :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm,
    h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

private theorem packetGeometryEpsilon_eq_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} (hreq : R = R') (h : HEq T U)
    (j : Fin m) : T.geometry.epsilon j = U.geometry.epsilon j := by
  cases hreq
  cases h
  rfl

private theorem packetRoomStart_eq_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} (hreq : R = R') (h : HEq T U)
    (sign : Bool) (j : Fin m) :
    (T.geometry.room sign j).start = (U.geometry.room sign j).start := by
  cases hreq
  cases h
  rfl

private theorem packetRoomGood_eq_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} (hreq : R = R') (h : HEq T U)
    (sign : Bool) (j : Fin m) (u : ℝ) :
    (T.geometry.room sign j).good u = (U.geometry.room sign j).good u := by
  cases hreq
  cases h
  rfl

private theorem packetWorkingAnchor_eq_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} (hreq : R = R') (h : HEq T U) :
    T.workingAnchor = U.workingAnchor := by
  cases hreq
  cases h
  rfl

/-- The uniform child isolation retains a property of the actual chosen
successor family, such as its contour side power, and a property `shiftOK` of the least shift chosen with its
request: the common shift of the step is that least shift.
Source: 03-separation.tex:1065 to 1116, 1211–1287, 1336–1427. -/
theorem exists_uniform_child_step_keeping_capped (D : PacketData C)
    {p : Fin m} {ell : Space m} (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (cap : ℝ) (hcap : 0 < cap)
    (U : UniformEarlierUpgrades P a)
    (hfits : ∀ ε (hε : 0 < ε),
      OrdinaryRoomFits C P.request (childRequestAt C P.request p ell a ε hε))
    (keeps : ∀ R', SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R' → Prop)
    (shiftOK : ℝ → Prop)
    (successors : ∀ ε (hε : 0 < ε),
      let R' := childRequestAt C P.request p ell a ε hε
      LaterRequestExtension P.request R' → HeldDemandsKept P.request R' →
      OrdinaryRoomFits C P.request R' →
      ∃ R'', R'.Refines R'' ∧ LaterRequestExtension P.request R'' ∧
        R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
        ∃ minShift : ℝ, 0 ≤ minShift ∧ shiftOK minShift ∧ R''.backstep ≤ P.request.backstep + minShift ∧
          ∀ ρ : ℝ, minShift ≤ ρ →
            ∃ S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R'',
              S'.Exact ∧ S'.StartFloor ∧ P.source.Successor ρ S' ∧
              ExpressionsKept P.source.family S'.family ∧
              (∃ e ∈ S'.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor) ∧
              UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R'' S' ∧ keeps R'' S') :
    ∃ (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p a))
      (I : ∀ q, ChildIsolation (P.member q) a (U.upgrades q) hp),
      (∀ q, (I q).next = P'.member q) ∧ LaterRequestExtension P.request P'.request ∧
      P'.request.ordinary.larger ⊆ P.request.ordinary.larger ∧ keeps P'.request P'.source ∧
      (∀ l, P'.request.maximumJoinEpsilon l ≤ P.request.maximumJoinEpsilon l) ∧ P'.request.maximumJoinEpsilon p ≤ cap ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ shiftOK ρ ∧ P.source.Successor ρ P'.source ∧
      ∀ q, SamePacketPath (P.source.family.test q) (P'.source.family.test q) ∧
        (P'.source.family.test q).workingAnchor = (P.source.family.test q).workingAnchor + ρ ∧
        (P'.source.evaluation q).lift = (P.source.evaluation q).lift := by
  classical
  obtain ⟨ε₀, hε₀, hsmall₀⟩ := exists_uniform_child_epsilon U
  let ε := min ε₀ cap
  have hε : 0 < ε := lt_min hε₀ hcap
  have hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision := by
    intro c hc
    have hac : 0 ≤ a - c := sub_nonneg.mpr hc.2.le
    have hle : ε ≤ ε₀ := min_le_left _ _
    exact ⟨(by linarith : 2 * ε ≤ 2 * ε₀).trans (hsmall₀ c hc).1,
      (mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 4 * (a - c))).trans (hsmall₀ c hc).2⟩
  let R₁ := childRequestAt C P.request p ell a ε hε
  have hmember_request (q : ℕ) : (P.member q).request = P.request :=
    P.coupling.selection.request q
  have hmember_lift (q : ℕ) : ((P.member q).evaluation ()).lift = (P.source.evaluation q).lift :=
    P.coupling.selection.lifts q
  have hext₁ : LaterRequestExtension P.request R₁ := by
    have h := childRequest_extension_local (P.member 0) a ε hε
    rw [childRequest_eq_childRequestAt] at h
    rw [hmember_request 0] at h
    simpa [R₁] using h
  have held : HeldDemandsKept P.request R₁ := by
    have h := childRequest_heldDemandsKept (P.member 0) a ε hε hp
    rw [childRequest_eq_childRequestAt, hmember_request 0] at h
    exact h
  obtain ⟨R₂, hrefines, hext, hjoins, hwindow, successor⟩ :=
    successors ε hε hext₁ held (hfits ε hε)
  obtain ⟨ρ, hρ0, hρok, -, successor⟩ := successor
  obtain ⟨S', hexact, hfloor, hsuccessor, hexpr, hclock, hphase, hcert, hkeeps⟩ :=
    successor ρ le_rfl
  obtain ⟨G, hGcontrol⟩ :=
    exists_uniform_child_coupling D P a hp U ε hε hsmall S' hrefines hext hjoins
      hexact hfloor hρ0 hsuccessor hexpr hphase
  let Q : CoupledQuantitativeControl G := Classical.choice hGcontrol
  have hfacts := uniform_child_request_facts P a ε hε hp S' hrefines hext hjoins
  rcases hfacts with ⟨_, _, _, hzeroth, _, _, _, _, _, hbelow⟩
  obtain ⟨UC, _⟩ := exists_uniform_coupling_of_exact S' hexact G Q hbelow
  have hwindow' : 2 ≤ R₂.collarWindowConstant := by
    exact (le_max_right P.request.collarWindowConstant 2).trans hwindow
  have hoffset : ∃ M : ℝ, ∀ q,
      (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + M := by
    obtain ⟨M, hM⟩ := P.anchor_offset
    refine ⟨M + ρ, ?_⟩
    intro q
    rcases hsuccessor q with ⟨hpath, hanchor, _, _⟩
    calc
      (S'.family.test q).workingAnchor = (P.source.family.test q).workingAnchor + ρ := hanchor
      _ ≤ (P.source.family.test q).path.anchor + M + ρ := by linarith [hM q]
      _ = (S'.family.test q).path.anchor + (M + ρ) := by rw [hpath.2.2.2.2.1]; ring
  let P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p a) :=
    { request := R₂
      source := S'
      coupling := UC
      window := hwindow'
      clock := hclock
      anchor_offset := hoffset
      certified := hcert }
  have hnew_request (q : ℕ) : (P'.member q).request = R₂ :=
    P'.coupling.selection.request q
  have hnew_lift (q : ℕ) : ((P'.member q).evaluation ()).lift = (S'.evaluation q).lift :=
    P'.coupling.selection.lifts q
  have hpath (q : ℕ) : SamePacketPath (P.member q).test (P'.member q).test := by
    exact samePacketPath_trans
      (samePacketPath_trans (samePacketPath_of_heq (hmember_request q)
        (P.coupling.selection.tests q))
        (hsuccessor q).1)
      (samePacketPath_symm (samePacketPath_of_heq (hnew_request q)
        (P'.coupling.selection.tests q)))
  have hlift (q : ℕ) : ((P'.member q).evaluation ()).lift = ((P.member q).evaluation ()).lift := by
    calc
      ((P'.member q).evaluation ()).lift = (S'.evaluation q).lift := hnew_lift q
      _ = (P.source.evaluation q).lift := (hsuccessor q).2.2.1
      _ = ((P.member q).evaluation ()).lift := (hmember_lift q).symm
  have hanchor (q : ℕ) : (P.member q).test.workingAnchor ≤ (P'.member q).test.workingAnchor := by
    calc
      (P.member q).test.workingAnchor = (P.source.family.test q).workingAnchor :=
        packetWorkingAnchor_eq_of_heq (hmember_request q) (P.coupling.selection.tests q)
      _ ≤ (S'.family.test q).workingAnchor := by rw [(hsuccessor q).2.1]; linarith
      _ = (P'.member q).test.workingAnchor :=
        (packetWorkingAnchor_eq_of_heq (hnew_request q) (P'.coupling.selection.tests q)).symm
  have hretained (q : ℕ) {j : Fin m} (hj : j < p) : j ∈ P.request.retainedJoins := by
    have h := (P.member q).control.retained_joins j hj
    simpa only [hmember_request q] using h
  have hjoins_member (q : ℕ) : ∀ sign (j : Fin m), j < p →
      (P'.member q).test.geometry.epsilon j = (P.member q).test.geometry.epsilon j ∧
      ∀ u, ((P'.member q).test.geometry.room sign j).start < u →
        ((P.member q).test.geometry.room sign j).start < u →
        ((P'.member q).test.geometry.room sign j).good u =
          ((P.member q).test.geometry.room sign j).good u := by
    intro sign j hj
    constructor
    · calc
        (P'.member q).test.geometry.epsilon j = (S'.family.test q).geometry.epsilon j :=
          packetGeometryEpsilon_eq_of_heq (hnew_request q) (P'.coupling.selection.tests q) j
        _ = (P.source.family.test q).geometry.epsilon j :=
          ((hsuccessor q).2.2.2 sign j (hretained q hj)).1
        _ = (P.member q).test.geometry.epsilon j :=
          (packetGeometryEpsilon_eq_of_heq (hmember_request q)
            (P.coupling.selection.tests q) j).symm
    · intro u hnextStart hparentStart
      have hnextStart' : ((S'.family.test q).geometry.room sign j).start < u := by
        rw [← packetRoomStart_eq_of_heq (hnew_request q)
          (P'.coupling.selection.tests q) sign j]
        exact hnextStart
      have hparentStart' : ((P.source.family.test q).geometry.room sign j).start < u := by
        rw [← packetRoomStart_eq_of_heq (hmember_request q)
          (P.coupling.selection.tests q) sign j]
        exact hparentStart
      calc
        ((P'.member q).test.geometry.room sign j).good u =
            ((S'.family.test q).geometry.room sign j).good u :=
          packetRoomGood_eq_of_heq (hnew_request q) (P'.coupling.selection.tests q) sign j u
        _ = ((P.source.family.test q).geometry.room sign j).good u :=
          ((hsuccessor q).2.2.2 sign j (hretained q hj)).2.1 u hnextStart' hparentStart'
        _ = ((P.member q).test.geometry.room sign j).good u :=
          (packetRoomGood_eq_of_heq (hmember_request q)
            (P.coupling.selection.tests q) sign j u).symm
  have hreal (q : ℕ) : ∀ sign (u : ℝ),
      (u : ℂ) ∈ coupledDomain (P.member q).test.geometry sign p →
      (u : ℂ) ∈ coupledDomain (P'.member q).test.geometry sign ⟨p.val + 1, hp⟩ →
      (P.member q).test.InWindow (P.member q).coupled.bounds.threshold u →
      (P'.member q).test.InWindow (P'.member q).coupled.bounds.threshold u →
      ((P'.member q).coupled.packet () sign).value u =
        ((P.member q).coupled.packet () sign).value u *
          Complex.exp ((a : ℂ) * ((P.member q).test.geometry.determination sign C.firstBand).scale p u) := by
    exact child_real_identity (P.member q) a hp (P'.member q) (hpath q) (hlift q)
  have hI_exists : ∀ q, ∃ Iq : ChildIsolation (P.member q) a (U.upgrades q) hp,
      Iq.next = P'.member q := by
    intro q
    let Gq := P.member q
    let next := P'.member q
    have hreq : Gq.request = P.request := hmember_request q
    have hnext_req : next.request = R₂ := hnew_request q
    have hchoice_refines : (childRequest Gq a ε hε).Refines next.request := by
      rw [childRequest_eq_childRequestAt, hreq, hnext_req]
      exact hrefines
    have hsmall_q : ∀ c (hc : c ∈ earlierChildSet C p ell a),
        2 * ε ≤ (U.upgrades q c hc).selected.geometry.epsilon p ∧
        4 * (a - c) * ε ≤ (U.upgrades q c hc).precision := by
      intro c hc
      rcases hsmall c hc with ⟨he, hpref⟩
      exact ⟨he.trans ((U c hc).epsilon_bound q),
        hpref.trans ((U c hc).precision_bound q)⟩
    let choice := childCollarChoice_of_refines Gq a (U.upgrades q) ε hε hsmall_q
      next.history hchoice_refines
    have hzeroth_q : [] ∈ next.request.derivatives := by
      simpa [hnext_req] using hzeroth
    obtain ⟨evaluation, constant, precision, hconstant, hprecision, hisolation⟩ :=
      exists_child_isolation_estimate hp Gq a (U.upgrades q) next.history (hpath q)
        (hlift q) choice hzeroth_q
    have hnext_extension : LaterRequestExtension Gq.request next.request := by
      rw [hreq, hnext_req]
      exact hext
    have hcollar : ∀ c (hc : c ∈ earlierChildSet C p ell a), ∀ᶠ u in atTop,
        ∀ sign (z : ℂ), z.re = u → z ∈ (next.test.geometry.room sign p).collar →
          z ∈ ((U.upgrades q c hc).selected.geometry.room sign p).fringe ∧
            ((U.upgrades q c hc).selected.geometry.room sign p).good z.re +
              ((U.upgrades q c hc).selected.geometry.room sign p).collarWidth z.re <
                signedHeight sign z := by
      intro c hc
      exact earlier_collar_eventually Gq (U.upgrades q c hc) next.history (hpath q)
        choice.taylor (choice.epsilon_earlier c hc)
    exact childIsolation_of_parts_successor Gq a (U.upgrades q) hp next hnext_extension
      (hpath q) (hanchor q) (hlift q) (hjoins_member q) (hreal q) evaluation constant precision
      hconstant hprecision hisolation hcollar
  choose I hIusing using hI_exists
  have hmax₁ : ∀ l, R₁.maximumJoinEpsilon l ≤ P.request.maximumJoinEpsilon l := by
    intro l
    show (if l = p then min (P.request.maximumJoinEpsilon p) ε else P.request.maximumJoinEpsilon l) ≤ _
    split_ifs with h
    · rw [h]; exact min_le_left _ _
    · exact le_rfl
  have hmaxp : R₁.maximumJoinEpsilon p ≤ cap := by
    show (if p = p then min (P.request.maximumJoinEpsilon p) ε else P.request.maximumJoinEpsilon p) ≤ cap
    rw [if_pos rfl]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨P', I, ?_, ?_, ?_, hkeeps, fun l => (hrefines.2.2.2.2.2.1 l).trans (hmax₁ l),
    (hrefines.2.2.2.2.2.1 p).trans hmaxp, ?_⟩
  · exact hIusing
  · simpa [P'] using hext
  · exact refines_ordinary_larger hext.1
  · refine ⟨ρ, hρ0, hρok, hsuccessor, ?_⟩
    intro q
    rcases hsuccessor q with ⟨hpath', hanchor', hlifts', _⟩
    exact ⟨hpath', hanchor', hlifts'⟩

/-- The uniform finite child transition: a uniform prefix family at level `p + 1` on the successor
family at one child request (its ordinary room inside the family's), its working anchors moved by
one common nonnegative shift, and every member's child isolation into its member, once the
family's room fits every child request
at `a` (`OrdinaryRoomFits`; its new terminal labels are the background trees' zero-prefix children
at the last band, `childRequestAt_roomFits`).
Source: 03-separation.tex:1065 to 1116, 1146–1162, 1336–1427. -/
theorem exists_uniform_child_step_capped (D : PacketData C) (successors : PacketSuccessorFamilies D)
    {p : Fin m} {ell : Space m} (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (cap : ℝ) (hcap : 0 < cap)
    (U : UniformEarlierUpgrades P a)
    (hfits : ∀ ε (hε : 0 < ε),
      OrdinaryRoomFits C P.request (childRequestAt C P.request p ell a ε hε) ∧
      BackgroundRoomFits C P.request (childRequestAt C P.request p ell a ε hε)) :
    ∃ (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p a))
      (I : ∀ q, ChildIsolation (P.member q) a (U.upgrades q) hp),
      (∀ q, (I q).next = P'.member q) ∧ LaterRequestExtension P.request P'.request ∧
      P'.request.ordinary.larger ⊆ P.request.ordinary.larger ∧
      (∀ l, P'.request.maximumJoinEpsilon l ≤ P.request.maximumJoinEpsilon l) ∧ P'.request.maximumJoinEpsilon p ≤ cap ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ P.source.Successor ρ P'.source ∧
      ∀ q, SamePacketPath (P.source.family.test q) (P'.source.family.test q) ∧
        (P'.source.family.test q).workingAnchor = (P.source.family.test q).workingAnchor + ρ ∧
        (P'.source.evaluation q).lift = (P.source.evaluation q).lift := by
  let keep : ∀ R' (_ : SelectedHistoryFamily D.availability
      D.uniform_forward_anchors.rateConstant R'), Prop := fun _ _ => True
  obtain ⟨P', I, hnext, extension, inside, _, maxle, maxcap, ρ, hρ, -, shift⟩ :=
    exists_uniform_child_step_keeping_capped D P a hp cap hcap U (fun ε hε => (hfits ε hε).1)
      keep (fun _ => True) (by
      intro ε hε demand hext held hfit
      obtain ⟨R'', hrefines, extension, _, joins, window, minShift, hshift, backstep, next⟩ :=
        successors P.request P.source P.certified demand hext held rfl hfit (hfits ε hε).2
      refine ⟨R'', hrefines, extension, joins, window, minShift, hshift, trivial, backstep, ?_⟩
      intro ρ hρ
      obtain ⟨S', hexact, hfloor, hrelation, hexpr, hclock, hphase, hcert⟩ := next ρ hρ
      exact ⟨S', hexact, hfloor, hrelation, hexpr, hclock, hphase, hcert, trivial⟩)
  exact ⟨P', I, hnext, extension, inside, maxle, maxcap, ρ, hρ, shift⟩

/-- `exists_uniform_child_step_capped` from the certified successor families with nested rooms whose least shifts have
a property `ok`: the source of the child family also has its angular rooms inside those of the family's source, and
the common shift of the step has the property `ok`.
Source: 03-separation.tex:1065 to 1116, 1146–1162, 1211–1287, 1336–1427. -/
theorem exists_uniform_child_step_capped_rooms (D : PacketData C) {ok : ℝ → Prop}
    (successors : Hilbert16.CleanRoom.PacketSuccessorRoomsAtSameBackstep D ok)
    {p : Fin m} {ell : Space m} (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (cap : ℝ) (hcap : 0 < cap)
    (U : UniformEarlierUpgrades P a)
    (hfits : ∀ ε (hε : 0 < ε),
      OrdinaryRoomFits C P.request (childRequestAt C P.request p ell a ε hε)) :
    ∃ (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p a))
      (I : ∀ q, ChildIsolation (P.member q) a (U.upgrades q) hp),
      (∀ q, (I q).next = P'.member q) ∧ LaterRequestExtension P.request P'.request ∧
      P'.request.ordinary.larger ⊆ P.request.ordinary.larger ∧
      (∀ l, P'.request.maximumJoinEpsilon l ≤ P.request.maximumJoinEpsilon l) ∧ P'.request.maximumJoinEpsilon p ≤ cap ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ok ρ ∧ P.source.Successor ρ P'.source ∧
      (∀ (q : ℕ) (sign : Bool) (j : Fin m), ((P'.source.family.test q).geometry.room sign j).domain ⊆
        ((P.source.family.test q).geometry.room sign j).domain) ∧
      ∀ q, SamePacketPath (P.source.family.test q) (P'.source.family.test q) ∧
        (P'.source.family.test q).workingAnchor = (P.source.family.test q).workingAnchor + ρ ∧
        (P'.source.evaluation q).lift = (P.source.evaluation q).lift := by
  let keep : ∀ R' (_ : SelectedHistoryFamily D.availability
      D.uniform_forward_anchors.rateConstant R'), Prop := fun _ S' =>
    ∀ (q : ℕ) (sign : Bool) (j : Fin m), ((S'.family.test q).geometry.room sign j).domain ⊆
      ((P.source.family.test q).geometry.room sign j).domain
  obtain ⟨P', I, hnext, extension, inside, hkeep, maxle, maxcap, ρ, hρ, hρok, hsucc, shift⟩ :=
    exists_uniform_child_step_keeping_capped D P a hp cap hcap U hfits keep ok (by
      intro _ _ demand hext _held hfit
      obtain ⟨R'', hrefines, extension, _, joins, window, minShift, hshift, hok, backstep, next⟩ :=
        successors P.request P.source P.certified demand hext rfl hfit
      refine ⟨R'', hrefines, extension, joins, window, minShift, hshift, hok rfl, backstep, ?_⟩
      intro ρ hρ
      obtain ⟨S', hexact, hfloor, hrelation, hexpr, hclock, hphase, hcert, hrooms⟩ := next ρ hρ
      exact ⟨S', hexact, hfloor, hrelation, hexpr, hclock, hphase, hcert, hrooms⟩)
  exact ⟨P', I, hnext, extension, inside, maxle, maxcap, ρ, hρ, hρok, hsucc, hkeep, shift⟩

#print axioms exists_uniform_child_step_keeping_capped
#print axioms exists_uniform_child_step_capped
#print axioms exists_uniform_child_step_capped_rooms

end Hilbert16.Separation
