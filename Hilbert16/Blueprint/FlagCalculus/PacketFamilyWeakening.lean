import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
/-!
# Weakening of finite demands and prepared transports

Forgetting demands keeps the actual path, independent ordinary function,
geometry and local representatives. A prepared forward evaluation transports
request-level label growth and full differentiated bounds from any controlled
base family to the same family with the output evaluations.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

theorem PacketRequest.refines_refl {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) : R.Refines R := by
  exact ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl,
    fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl,
    Subset.rfl, Subset.rfl, fun _ h => h⟩

theorem PacketRequest.Refines.trans {m n k : ℕ} {b : Space n}
    {R O Q : PacketRequest m n k b} (hRO : R.Refines O) (hOQ : O.Refines Q) :
    R.Refines Q := by
  rcases hRO with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg, hr⟩
  rcases hOQ with ⟨hl', hj', hd', hu', hw', he', ht', hn', hjet', hTaylor', hb', hs', hg', hr'⟩
  exact ⟨hl.trans hl', hj.trans hj', hd.trans hd', fun u h => hu' u (hu u h), hw.trans hw',
    fun j => (he' j).trans (he j), fun t h => ht' t (ht t h), hn.trans hn',
    hjet.trans hjet', hTaylor.trans hTaylor', hb.trans hb', hs'.trans hs, hg'.trans hg,
    fun U h => hr' U (hr U h)⟩

/-- Lowering the requested ordinary jet order keeps the actual holomorphic
function and its complete forward domain. -/
def OrdinaryTest.weaken {n N M : ℕ} {b : Space n} (T : OrdinaryTest n b N) (h : M ≤ N) :
    OrdinaryTest n b M where
  domain := T.domain
  domain_open := T.domain_open
  value := T.value
  holomorphic := T.holomorphic
  real_symmetric := T.real_symmetric
  start := T.start
  halfWidth := T.halfWidth
  halfWidth_positive := T.halfWidth_positive
  forward_domain := T.forward_domain
  real_reference := T.real_reference
  real_agreement := T.real_agreement
  return_to_germ := T.return_to_germ
  slow_jets := fun j a ha haM => T.slow_jets j a ha (haM.trans h)

/-- The common start of a test lies before the cut of any weaker request. -/
theorem PacketTest.commonStart_le_weakenCut {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O) :
    T.geometry.commonStart ≤ T.workingAnchor - R.backstep := by
  rw [T.geometry_backstep]; exact sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _

/-- Forget only demands. The path, independent ordinary function and working anchor are retained
literally; the rooms are cut on the left at the cut of the weaker request.
Source: 04-calculus.tex:34–42,101–127,223–241. -/
def PacketTest.weaken {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O) :
    PacketTest F n b R :=
  have hcut : T.workingAnchor - O.backstep ≤ T.workingAnchor - R.backstep :=
    sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _
  have hs : T.geometry.commonStart ≤ T.workingAnchor - R.backstep := T.commonStart_le_weakenCut h
  { path := T.path
    ordinary := T.ordinary.weaken h.2.2.2.2.2.2.2.2.1
    workingAnchor := T.workingAnchor
    working_anchor_after_tuning := T.working_anchor_after_tuning
    geometry := T.geometry.restrictStart (T.workingAnchor - R.backstep) hs
    geometry_order :=
      (Nat.add_le_add h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1).trans T.geometry_order
    side_weight_guard := h.2.2.2.2.1.trans T.side_weight_guard
    join_epsilon_guard := fun j => (T.join_epsilon_guard j).trans (h.2.2.2.2.2.1 j)
    full_ordinary_range := fun sign j z hz hf =>
      ⟨(T.full_ordinary_range sign j z (T.geometry.restrictStart_domain_subset _ hs hz)
          (hcut.trans hf)).1,
        h.2.2.2.2.2.2.2.2.2.2.2.2.1 (T.full_ordinary_range sign j z
          (T.geometry.restrictStart_domain_subset _ hs hz) (hcut.trans hf)).2⟩
    backstep_room := T.backstep_room.trans hcut
    path_backstep := T.path_backstep.trans hcut
    geometry_backstep := rfl }

/-- The rooms of a weakened test lie in the rooms of the test. -/
theorem PacketTest.weaken_domain_subset {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ ((T.weaken h).geometry.room sign j).domain) :
    z ∈ (T.geometry.room sign j).domain :=
  T.geometry.restrictStart_domain_subset _ (T.commonStart_le_weakenCut h) hz

theorem PacketTest.weaken_collar_subset {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ ((T.weaken h).geometry.room sign j).collar) :
    z ∈ (T.geometry.room sign j).collar := by
  have h' := hz
  change z ∈ ((T.geometry.restrictStart (T.workingAnchor - R.backstep)
    (T.commonStart_le_weakenCut h)).room sign j).collar at h'
  rw [AngularGeometry.restrictStart_collar] at h'
  exact h'.1

theorem PacketTest.weaken_fringe_subset {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ ((T.weaken h).geometry.room sign j).fringe) :
    z ∈ (T.geometry.room sign j).fringe := by
  have h' := hz
  change z ∈ ((T.geometry.restrictStart (T.workingAnchor - R.backstep)
    (T.commonStart_le_weakenCut h)).room sign j).fringe at h'
  rw [AngularGeometry.restrictStart_fringe] at h'
  exact h'.1

/-- A weakened test keeps the room points past the cut of the weaker request. -/
theorem PacketTest.weaken_domain {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O) (sign : Bool)
    (j : Fin m) :
    ((T.weaken h).geometry.room sign j).domain =
      (T.geometry.room sign j).domain ∩ {z | T.workingAnchor - R.backstep < z.re} :=
  T.geometry.restrictStart_domain _ (T.commonStart_le_weakenCut h) sign j

/-- A weakening to a request with a smaller backstep has its rooms inside those of a weakening to
a request with a larger one. -/
theorem PacketTest.weaken_domain_mono {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R S O : PacketRequest m n k b} (T : PacketTest F n b O) (hR : R.Refines O)
    (hS : S.Refines O) (hB : R.backstep ≤ S.backstep) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((T.weaken hR).geometry.room sign j).domain) :
    z ∈ ((T.weaken hS).geometry.room sign j).domain := by
  rw [T.weaken_domain hR] at hz
  rw [T.weaken_domain hS]
  exact ⟨hz.1, lt_of_le_of_lt (sub_le_sub_left hB _) hz.2⟩

theorem PacketTest.weaken_collar_mono {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R S O : PacketRequest m n k b} (T : PacketTest F n b O) (hR : R.Refines O)
    (hS : S.Refines O) (hB : R.backstep ≤ S.backstep) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((T.weaken hR).geometry.room sign j).collar) :
    z ∈ ((T.weaken hS).geometry.room sign j).collar :=
  ⟨T.weaken_domain_mono hR hS hB hz.1, hz.2⟩

theorem PacketTest.weaken_fringe_mono {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R S O : PacketRequest m n k b} (T : PacketTest F n b O) (hR : R.Refines O)
    (hS : S.Refines O) (hB : R.backstep ≤ S.backstep) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((T.weaken hR).geometry.room sign j).fringe) :
    z ∈ ((T.weaken hS).geometry.room sign j).fringe :=
  ⟨T.weaken_domain_mono hR hS hB hz.1, hz.2⟩

theorem PacketTest.weaken_input {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O) :
    (T.weaken h).input = T.input := rfl

/-- A room point past the cut of the weaker request is a point of the weakened room. -/
theorem PacketTest.mem_weaken_domain {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (hcut : T.workingAnchor - R.backstep < z.re) :
    z ∈ ((T.weaken h).geometry.room sign j).domain := by
  rw [T.weaken_domain h]
  exact ⟨hz, hcut⟩

/-- Every point of a weakened room lies past the cut of the weaker request. -/
theorem PacketTest.cut_lt_of_mem_weaken_domain {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O)
    {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((T.weaken h).geometry.room sign j).domain) :
    T.workingAnchor - R.backstep < z.re := by
  rw [T.weaken_domain h] at hz
  exact hz.2

/-- A band room restricted at its own start is the same room. -/
theorem restrictBandRoom_eq_self {sign : Bool} (B : BandRoom sign) (s : ℝ) (h : B.start ≤ s)
    (hs : s = B.start) : restrictBandRoom B s h = B := by
  cases B
  subst hs
  rfl

/-- A weakening to a request with the same backstep keeps every room: the cut is the common
start. -/
theorem PacketTest.weaken_room_of_backstep {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O)
    (hB : R.backstep = O.backstep) (sign : Bool) (j : Fin m) :
    (T.weaken h).geometry.room sign j = T.geometry.room sign j := by
  change restrictBandRoom (T.geometry.room sign j) (T.workingAnchor - R.backstep)
    (by rw [T.geometry.common_start sign j]; exact T.commonStart_le_weakenCut h) = _
  exact restrictBandRoom_eq_self _ _ _
    (by rw [hB, ← T.geometry_backstep, T.geometry.common_start sign j])

/-- A weakening to a request with the same backstep keeps the common start. -/
theorem PacketTest.weaken_commonStart_of_backstep {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O)
    (hB : R.backstep = O.backstep) :
    (T.weaken h).geometry.commonStart = T.geometry.commonStart := by
  change T.workingAnchor - R.backstep = _
  rw [hB, T.geometry_backstep]

/-- At the same backstep the restriction keeps the entire angular geometry. -/
theorem PacketTest.weaken_geometry_of_backstep {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O)
    (hB : R.backstep = O.backstep) :
    (T.weaken h).geometry = T.geometry := by
  have restrict_self (G : AngularGeometry T.path) (s : ℝ) (hs : G.commonStart ≤ s)
      (at_start : s = G.commonStart) : G.restrictStart s hs = G := by
    subst s
    have rooms : (G.restrictStart G.commonStart hs).room = G.room := by
      funext sign j
      exact restrictBandRoom_eq_self _ _ (G.common_start sign j).le
        (G.common_start sign j).symm
    cases G
    unfold AngularGeometry.restrictStart restrictAngularGeometry
    congr 1
  change T.geometry.restrictStart (T.workingAnchor - R.backstep)
    (T.commonStart_le_weakenCut h) = T.geometry
  exact restrict_self _ _ _ (by rw [hB, T.geometry_backstep])

theorem PacketTest.weaken_trans {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O Q : PacketRequest m n k b} (T : PacketTest F n b Q)
    (hRO : R.Refines O) (hOQ : O.Refines Q) :
    (T.weaken hOQ).weaken hRO = T.weaken (hRO.trans hOQ) := rfl

/-- A smaller backward interval restricts the band, its collar and its fringe.
See 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109. -/
theorem PacketTest.ownerRegion_weaken_mono {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R S O : PacketRequest m n k b} (T : PacketTest F n b O)
    (hR : R.Refines O) (hS : S.Refines O) (hB : R.backstep ≤ S.backstep)
    (sign : Bool) (j : Fin m) (r : PacketRegion) :
    (T.weaken hR).ownerRegion sign j r ⊆ (T.weaken hS).ownerRegion sign j r := by
  cases r
  · exact fun _ hz => ⟨T.weaken_domain_mono hR hS hB hz.1, hz.2⟩
  · exact fun _ hz => T.weaken_collar_mono hR hS hB hz
  · exact fun _ hz => T.weaken_fringe_mono hR hS hB hz

/-- Each weakened occurrence stays on its original region.
See 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109. -/
theorem PacketTest.ownerRegion_weaken_subset {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O)
    (sign : Bool) (j : Fin m) (r : PacketRegion) :
    (T.weaken h).ownerRegion sign j r ⊆ T.ownerRegion sign j r := by
  cases r
  · exact fun _ hz => ⟨T.weaken_domain_subset h hz.1, hz.2⟩
  · exact fun _ hz => T.weaken_collar_subset h hz
  · exact fun _ hz => T.weaken_fringe_subset h hz

/-- Restrict the demands of an actual evaluation without changing any
domain, local representative, lift or independent jet.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def PacketEvaluation.weaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} (E : PacketEvaluation C T) (h : R.Refines O) :
    PacketEvaluation C (T.weaken h) where
  domain := E.domain
  domain_open := E.domain_open
  raw := E.raw
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := by
    intro sign j α hlabel z hz
    have hback : R.backstep ≤ O.backstep := h.2.2.2.2.2.2.2.2.2.2.1
    exact E.requested_band sign j α (h.1 hlabel)
      ⟨T.ownerRegion_weaken_subset h _ _ _ hz.1, (sub_le_sub_left hback _).trans hz.2.1, hz.2.2⟩
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background := fun sign j l =>
    (E.background sign j l).restrict (fun z hz => T.weaken_domain_subset h hz)
  logarithm := fun sign j l =>
    (E.logarithm sign j l).restrict (fun z hz => T.weaken_domain_subset h hz)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := fun sign j l z hz =>
    E.background_identity sign j l z (T.weaken_domain_subset h hz)
  logarithm_identity := fun sign j l z hz =>
    E.logarithm_identity sign j l z (T.weaken_domain_subset h hz)
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := fun l sign j z hz =>
    E.background_zero_prefix l sign j (T.weaken_domain_subset h hz)
  background_zero_value := fun l sign j word z hz =>
    E.background_zero_value l sign j word z (T.weaken_domain_subset h hz)
  requested_domains := by
    have hback : R.backstep ≤ O.backstep := h.2.2.2.2.2.2.2.2.2.2.1
    have hreg : ∀ sign j r, (T.weaken h).admittedRegion E.coverageThreshold sign j r ⊆
        T.admittedRegion E.coverageThreshold sign j r :=
      fun sign j r z hz => ⟨T.ownerRegion_weaken_subset h _ _ _ hz.1, (sub_le_sub_left hback _).trans hz.2.1, hz.2.2⟩
    intro u hu hown
    have hE := E.requested_domains u (h.2.2.2.1 u hu) hown
    cases hb : u.backgroundNode with
    | none =>
      rw [hb] at hE
      dsimp only at hE ⊢
      exact (hreg _ _ _).trans hE
    | some l =>
      rw [hb] at hE
      dsimp only at hE ⊢
      exact (hreg _ _ _).trans hE
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

/-- Two requests share all numerical and order controls outside `labels`,
`domainUses`, `transitions`, and `ordinary`. -/
structure PacketRequest.ControlsSame {m n k : ℕ} {b : Space n}
    (A B : PacketRequest m n k b) : Prop where
  retainedJoins : A.retainedJoins = B.retainedJoins
  derivatives : A.derivatives = B.derivatives
  minimumSideWeight : A.minimumSideWeight = B.minimumSideWeight
  maximumJoinEpsilon : A.maximumJoinEpsilon = B.maximumJoinEpsilon
  normalizations : A.normalizations = B.normalizations
  jetOrder : A.jetOrder = B.jetOrder
  taylorOrder : A.taylorOrder = B.taylorOrder
  backstep : A.backstep = B.backstep
  angularBufferPowers : A.angularBufferPowers = B.angularBufferPowers
  safeIntervalLength : A.safeIntervalLength = B.safeIntervalLength
  collarWindowConstant : A.collarWindowConstant = B.collarWindowConstant

theorem PacketRequest.ControlsSame.refl {m n k : ℕ} {b : Space n}
    (A : PacketRequest m n k b) : A.ControlsSame A :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PacketRequest.ControlsSame.symm {m n k : ℕ} {b : Space n}
    {A B : PacketRequest m n k b} (h : A.ControlsSame B) :
    B.ControlsSame A :=
  ⟨h.retainedJoins.symm, h.derivatives.symm, h.minimumSideWeight.symm,
    h.maximumJoinEpsilon.symm, h.normalizations.symm, h.jetOrder.symm,
    h.taylorOrder.symm, h.backstep.symm, h.angularBufferPowers.symm,
    h.safeIntervalLength.symm, h.collarWindowConstant.symm⟩

theorem PacketRequest.ControlsSame.trans {m n k : ℕ} {b : Space n}
    {A B C : PacketRequest m n k b}
    (hAB : A.ControlsSame B) (hBC : B.ControlsSame C) :
    A.ControlsSame C :=
  ⟨hAB.retainedJoins.trans hBC.retainedJoins,
    hAB.derivatives.trans hBC.derivatives,
    hAB.minimumSideWeight.trans hBC.minimumSideWeight,
    hAB.maximumJoinEpsilon.trans hBC.maximumJoinEpsilon,
    hAB.normalizations.trans hBC.normalizations,
    hAB.jetOrder.trans hBC.jetOrder,
    hAB.taylorOrder.trans hBC.taylorOrder,
    hAB.backstep.trans hBC.backstep,
    hAB.angularBufferPowers.trans hBC.angularBufferPowers,
    hAB.safeIntervalLength.trans hBC.safeIntervalLength,
    hAB.collarWindowConstant.trans hBC.collarWindowConstant⟩


def ControlledBackground.cast {N M : ℕ} (h : N = M) (B : ControlledBackground N) :
    ControlledBackground M :=
  h ▸ B

@[simp]
theorem ControlledBackground.cast_domain {N M : ℕ} (h : N = M) (B : ControlledBackground N) :
    (B.cast h).domain = B.domain := by
  cases h
  rfl

@[simp]
theorem ControlledBackground.cast_value {N M : ℕ} (h : N = M) (B : ControlledBackground N) :
    (B.cast h).value = B.value := by
  cases h
  rfl

@[simp]
theorem ControlledBackground.cast_reference {N M : ℕ} (h : N = M) (B : ControlledBackground N) :
    (B.cast h).reference = B.reference := by
  cases h
  rfl

@[simp]
theorem ControlledBackground.cast_constant {N M : ℕ} (h : N = M) (B : ControlledBackground N) :
    (B.cast h).constant = B.constant := by
  cases h
  rfl

/-- Forget only request demands across a controlled test family with the same
requested Taylor order; all family members, common bounds, small-jet moduli,
thresholds and background controls are retained. -/
def ControlledPacketTests.weaken {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b O ι)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder) :
    ControlledPacketTests F b R ι :=
  have hjet : R.jetOrder ≤ O.jetOrder := h.2.2.2.2.2.2.2.2.1
  have hcut : ∀ i, (A.test i).workingAnchor - O.backstep ≤ (A.test i).workingAnchor - R.backstep :=
    fun _ => sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _
  have hsub : ∀ i sign j, (((A.test i).weaken h).geometry.room sign j).domain ⊆
      ((A.test i).geometry.room sign j).domain := fun i _ _ _ hz => (A.test i).weaken_domain_subset h hz
  { test := fun i => (A.test i).weaken h
    ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict id (fun _ => rfl)
      (fun _ => rfl) hsub htaylor.le
    ordinary_forward_strip := fun i z hz hf hw =>
      A.ordinary_forward_strip i z (by
        rw [(A.test i).geometry_backstep]
        exact lt_of_le_of_lt (hcut i) hz) ((hcut i).trans hf) hw
    ordinary_room_width := fun i sign j z hz => A.ordinary_room_width i sign j z (hsub i sign j hz)
    anchorFloor := A.anchorFloor
    anchor_floor := A.anchor_floor
    startFloor := A.startFloor
    start_floor := fun i sign j hj => by
      have hfloor := A.start_floor i sign j hj
      rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep] at hfloor
      exact hfloor.trans (hcut i)
    polylogBound := A.polylogBound
    polylog_bound := A.polylog_bound
    bufferBound := A.bufferBound
    buffer_bound := A.buffer_bound
    free_rules := A.free_rules
    cap_control := A.cap_control.reindex id (fun _ => rfl) hcut
    commonBound := A.commonBound
    commonBound_positive := A.commonBound_positive
    smallJets := A.smallJets
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := A.comparisons_diverge
    ordinary_jet_bound := fun i j a ha u hu hf =>
      A.ordinary_jet_bound i j a (ha.trans hjet) u hu ((hcut i).trans hf)
    positive_jet_small := fun L i j a ha0 ha u hu hf hw =>
      A.positive_jet_small L i j a ha0 (ha.trans hjet) u hu ((hcut i).trans hf) hw
    backgroundControl := fun i sign j l =>
      (A.backgroundControl i sign j l).cast htaylor.symm
    background_domain := by
      intro i sign j l z hz
      rw [ControlledBackground.cast_domain]
      exact A.background_domain i sign j l ⟨hsub i sign j hz.1, (hcut i).trans hz.2⟩
    background_value := by
      intro i sign j l
      rw [ControlledBackground.cast_value]
      exact (A.background_value i sign j l).mono (hsub i sign j)
    background_reference := by
      intro i sign j l u
      rw [ControlledBackground.cast_reference]
      exact A.background_reference i sign j l u
    background_bound := by
      intro i sign j l
      rw [ControlledBackground.cast_constant]
      exact A.background_bound i sign j l
    geometry_bound := A.geometry_bound
    geometry_error := A.geometry_error
    geometry_error_bound := fun i u hf => A.geometry_error_bound i u ((hcut i).trans hf)
    individual_return := A.individual_return
    ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth
      ⟨K, fun i sign j z hz hf hr => hK i sign j z (hsub i sign j hz) ((hcut i).trans hf) hr⟩
    ordinary_room_drift := let ⟨C, hC⟩ := A.ordinary_room_drift
      ⟨C, fun i sign j z hz hf hv => hC i sign j z (hsub i sign j hz) ((hcut i).trans hf) hv⟩ }

/-- Only the backstep and its nonnegativity proof change.
Source: 03-separation.tex:91–112,1335–1374. -/
def PacketRequest.withBackstep {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) (backstep : ℝ) (hle : R.backstep ≤ backstep) :
    PacketRequest m n k b :=
  { R with
    backstep := backstep
    backstep_positive := R.backstep_positive.trans_le hle }

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A geometry restricted at its common start is the geometry. -/
theorem restrictAngularGeometry_self {P : FreePath F} (G : AngularGeometry P) {s : ℝ} (hs : s = G.commonStart)
    (h : G.commonStart ≤ s) : restrictAngularGeometry G s h = G := by
  have rooms : restrictedRoom G s h = G.room := by
    funext sign j
    exact restrictBandRoom_eq_self _ _ _ (hs.trans (G.common_start sign j).symm)
  cases G
  subst hs
  simp only [restrictAngularGeometry]
  congr

/-- A test weakened to its own request is the test. -/
theorem PacketTest.weaken_self {R : PacketRequest m n k b} (T : PacketTest F n b R) (h : R.Refines R) :
    T.weaken h = T := by
  have geometry : T.geometry.restrictStart (T.workingAnchor - R.backstep) (T.commonStart_le_weakenCut h) =
      T.geometry :=
    restrictAngularGeometry_self _ T.geometry_backstep.symm _
  cases T
  simp only [PacketTest.weaken]
  congr

/-- A controlled family weakened to its own request is the family. -/
theorem ControlledPacketTests.weaken_self {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (h : R.Refines R) : A.weaken h rfl = A := by
  have tests : (fun i => (A.test i).weaken h) = A.test := funext fun i => (A.test i).weaken_self h
  cases A
  simp only [ControlledPacketTests.weaken]
  congr

#print axioms restrictAngularGeometry_self
#print axioms PacketTest.weaken_self
#print axioms ControlledPacketTests.weaken_self

end Hilbert16.Blueprint
