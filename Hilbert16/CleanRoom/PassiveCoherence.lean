import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftCompare
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthCompare
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListLaw
import Hilbert16.CleanRoom.PassiveJoint
import Hilbert16.CleanRoom.SectionCoherence
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.OrdinaryPacketPackages.Passive.Push
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveCoherence
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.CertifiedSourceCutRebase
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProjectionDeriv
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProjectionDrift
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePushFacts
/-! # Coherence of a passive extension

A request of the extended core projects to an old request with the same controls, the passive-free
words and the image of its ordinary room. A test of the request projects to a test of the old
request, and an evaluation of the extended core along it is an evaluation of the old core along the
projected test, reading the lifted words. A plan of the extended core gives a plan of the old core
at the projected working request, with the same truncations and no comparisons. Two projected
tests with equivalent jets have equivalent jets, so the old coherence identifies the germs of every
old atom at the projected inputs, and the germs of the pulled atoms agree. The old plans are indexed
by the projected working requests themselves, so the projection need not be injective.
Source: `03-separation.tex:101–103`; `04-calculus.tex:46–77,90–109,223–232,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}

/-! ### Projected requests and tests -/

/-- The push of a request of the extended germ with the image of its ordinary room. -/
def projectRequest (r : Space q) (Q : PacketRequest m (n + q) k (Fin.append b r)) : PacketRequest m n k b :=
  (passivePushRequest r Q).withRoom (passiveProjectedRoom r Q.ordinary)

/-- The projection of a test. -/
def projectTest {Q : PacketRequest m (n + q) k (Fin.append b r)} (T : PacketTest F (n + q) (Fin.append b r) Q) :
    PacketTest F n b (projectRequest r Q) where
  path := T.path
  ordinary := passivePushOrdinary (k := k) T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range sign j z hz hcut :=
    ⟨(T.full_ordinary_range sign j z hz hcut).1, mem_image_of_mem _ (T.full_ordinary_range sign j z hz hcut).2⟩
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

theorem projectTest_input {Q : PacketRequest m (n + q) k (Fin.append b r)}
    (T : PacketTest F (n + q) (Fin.append b r) Q) (z : ℂ) :
    passiveInputProjection (𝕜 := ℂ) n q k (T.input z) = (projectTest T).input z :=
  (passivePushFacts n q k).2.2.1 _ _

/-- The projection of a controlled family. -/
def projectFamily {Q : PacketRequest m (n + q) k (Fin.append b r)} {ι : Type}
    (A : ControlledPacketTests F (Fin.append b r) Q ι) : ControlledPacketTests F b (projectRequest r Q) ι where
  test i := projectTest (A.test i)
  ordinary_forward_strip := A.ordinary_forward_strip
  ordinary_room_width := A.ordinary_room_width
  anchorFloor := A.anchorFloor
  anchor_floor := A.anchor_floor
  startFloor := A.startFloor
  start_floor := A.start_floor
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound
  free_rules := A.free_rules
  cap_control := A.cap_control
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := A.comparisons_diverge
  ordinary_jet_bound i j a := A.ordinary_jet_bound i (Fin.castAdd q j) a
  positive_jet_small L i j a := A.positive_jet_small L i (Fin.castAdd q j) a
  backgroundControl := A.backgroundControl
  background_domain := A.background_domain
  background_value := A.background_value
  background_reference := A.background_reference
  background_bound := A.background_bound
  geometry_bound := A.geometry_bound
  geometry_error := A.geometry_error
  geometry_error_bound := A.geometry_error_bound
  individual_return U hU hb i :=
    A.individual_return _ ((passivePushFacts n q k).2.1 b r U hU hb).1
      ((passivePushFacts n q k).2.1 b r U hU hb).2 i
  ordinary_room_growth :=
    OrdinaryRoomGrowth.of_deriv_le A.ordinary_room_growth (fun i => projectTest (A.test i))
      A.threshold id A.bufferBound A.buffer_bound 1 0 zero_le_one le_rfl
      (fun _ _ _ _ hz _ => hz) (fun _ _ _ _ _ h => h)
      (fun i sign j z hz _ _ => by
        rw [one_mul, add_zero]
        exact passiveOrdinaryProjection_deriv_le (A.test i).ordinary z
          ((A.test i).room_ordinary_range hz).1)
      (fun _ _ _ _ _ _ => le_rfl) (fun _ => le_rfl)
  ordinary_room_drift :=
    OrdinaryRoomDrift.of_le A.ordinary_room_drift (fun i => projectTest (A.test i)) id 1
      zero_le_one (fun _ _ _ _ hz _ => hz)
      (fun i _ _ z _ _ => (passiveOrdinaryProjection_drift_le ((A.test i).ordinary.value z)
        ((A.test i).ordinary.real_reference z.re)).trans (one_mul _).symm.le)
      (fun _ => le_rfl)
  ordinary_derivative_taylor := A.ordinary_derivative_taylor.coordinates
    (fun _ _ _ => Set.Subset.rfl) le_rfl (by
      intro i j
      refine Or.inl ⟨j.castAdd q, ?_, ?_⟩
      · funext z
        simp [projectTest, passivePushOrdinary, passiveOrdinaryProjection, coordinateSelector_apply]
      · funext u
        simp [projectTest, passivePushOrdinary, passiveOrdinaryProjection, coordinateSelector_apply])

/-! ### Projected evaluations -/

section Evaluations

variable {P : RealPacketField Tag F n b} {Q : PacketRequest m (n + q) k (Fin.append b r)}
  {T : PacketTest F (n + q) (Fin.append b r) Q}

/-- An evaluation of the extended core along a test is an evaluation of the old core along its projection. -/
def projectEvaluation (E : PacketEvaluation (passiveCore P q r) T) : PacketEvaluation P.core (projectTest T) where
  domain := E.domain
  domain_open := E.domain_open
  raw sign α := passivePushLifted (projectTest_input T) (E.raw sign α)
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background sign j l := passivePushLifted (projectTest_input T) (E.background sign j l)
  logarithm sign j l := passivePushLifted (projectTest_input T) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α := passivePushLifted (projectTest_input T) (E.backgroundRaw l sign α)
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value l sign j word z hz := E.background_zero_value l sign j (passiveLiftWord n q k word) z hz
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff c := passivePushLifted (projectTest_input T) (E.cutoff c)

/-- The flag atoms of the extended core along a test are flag atoms of the old core along its projection. -/
def projectFlagAtoms (E : PacketFlagAtomEvaluation (passiveCore P q r) T) :
    PacketFlagAtomEvaluation P.core (projectTest T) where
  lift := E.lift
  root_lifts := E.root_lifts
  background sign j l := passivePushLifted (projectTest_input T) (E.background sign j l)
  logarithm sign j l := passivePushLifted (projectTest_input T) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff c := passivePushLifted (projectTest_input T) (E.cutoff c)
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α := passivePushLifted (projectTest_input T) (E.backgroundRaw l sign α)
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value l sign j word z hz := E.background_zero_value l sign j (passiveLiftWord n q k word) z hz

end Evaluations

/-! ### Germs and jets -/

/-- A representative of a pulled function at a point gives one of the old function at the projected point. -/
def pullRepresentative {g : LiftedFunction Tag (n + k)} {lift : Tag} {x : ComplexSpace ((n + q) + k)}
    {y : ComplexSpace (n + k)} (hy : y = passiveInputProjection (𝕜 := ℂ) n q k x)
    (ρ : RepresentativeAt (passivePull n q k g) lift x) : RepresentativeAt g lift y where
  representative := ρ.representative
  contains := by
    rw [hy]
    exact ρ.contains
  same_lift := ρ.same_lift

theorem germ_passive (g : LiftedFunction Tag (n + k)) {x : ComplexSpace ((n + q) + k)} {y : ComplexSpace (n + k)}
    (hy : y = passiveInputProjection (𝕜 := ℂ) n q k x) {ρ ρ' : g.Representative}
    (h : g.value ρ =ᶠ[𝓝 y] g.value ρ') :
    (passivePull n q k g).value ρ =ᶠ[𝓝 x] (passivePull n q k g).value ρ' := by
  subst hy
  exact h.comp_tendsto ((passiveInputProjection (𝕜 := ℂ) n q k).continuous.tendsto x)

theorem passiveOrdinaryProjection_coord (x : Space (n + q)) (i : Fin n) :
    passiveOrdinaryProjection (𝕜 := ℝ) n q x i = x (Fin.castAdd q i) := by
  simp [passiveOrdinaryProjection, coordinateSelector_apply]

theorem testsJet_project {Q Q' : PacketRequest m (n + q) k (Fin.append b r)}
    {T : PacketTest F (n + q) (Fin.append b r) Q} {T' : PacketTest F (n + q) (Fin.append b r) Q'}
    {order : ℕ} {z : ℂ} (h : TestsJetEquivalent order T T' z) :
    TestsJetEquivalent order (projectTest T) (projectTest T') z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun a ha i => ?_⟩
  · change passiveOrdinaryProjection (𝕜 := ℂ) n q (T.ordinary.value z) =
      passiveOrdinaryProjection (𝕜 := ℂ) n q (T'.ordinary.value z)
    rw [h2]
  · change realJet a (fun u => (passiveOrdinaryProjection (𝕜 := ℝ) n q (T.ordinary.real_reference u) i : ℂ)) z.re =
      realJet a (fun u => (passiveOrdinaryProjection (𝕜 := ℝ) n q (T'.ordinary.real_reference u) i : ℂ)) z.re
    simp only [passiveOrdinaryProjection_coord]
    exact h3 a ha (Fin.castAdd q i)

/-! ### Old plans -/

/-- A truncation of the extended tree is one of the old tree: the children are the old ones. -/
def unpassiveTruncation {T : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (Pt : PrefixTruncation (passiveTree r T) sign j α M) : PrefixTruncation T sign j α M :=
  ⟨Pt.cutoff, Pt.deeper, Pt.terms, Pt.exact_terms⟩

/-- The old plan at the projected working request of a plan of the extended core. -/
def oldPlan {P : RealPacketField Tag F n b} {R : PacketRequest m (n + q) k (Fin.append b r)}
    (Pl : PlannedPacketRequest (passiveCore P q r) R) : PlannedPacketRequest P.core (projectRequest r Pl.working) where
  working := projectRequest r Pl.working
  refines := PacketRequest.refines_refl _
  comparisons := []
  comparisons_clockFree e h := by simp at h
  buffer_requests _ h := h
  safe_interval := le_rfl
  collar_window := le_rfl
  truncation t ht := unpassiveTruncation (Pl.truncation t ht)
  truncation_terms := Pl.truncation_terms
  child_use := Pl.child_use
  backgroundTruncation l sign j t ht matchAt := unpassiveTruncation (Pl.backgroundTruncation l sign j t ht matchAt)
  backgroundTruncation_terms := Pl.backgroundTruncation_terms
  background_child_use := Pl.background_child_use

/-! ### Coherence of pairs -/

/-- The coherence of a core on families of two working requests with given comparisons. -/
def PairCoherentAt {b : Space n} (C : PacketCore Tag F n b) (order : ℕ) (W : PacketRequest m n k b)
    (c : List (RateExpression m)) (W' : PacketRequest m n k b) (c' : List (RateExpression m)) : Prop :=
  ∀ (ι ι' : Type) (A : ControlledPacketTests F b W ι) (A' : ControlledPacketTests F b W' ι')
    (E : ∀ i, PacketEvaluation C (A.test i)) (E' : ∀ i, PacketEvaluation C (A'.test i)),
    A.Covers c → A'.Covers c' →
    ∃ H H' : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' z (a : PacketAtom C),
      order ≤ W.jetOrder → order ≤ W'.jetOrder →
      ((z.re : ℂ) ∈ (A.test i).ordinary.domain) → ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
      TestsJetEquivalent order (A.test i) (A'.test i') z →
      C.primitiveLift ((a.evaluation (E i)).lift) = C.primitiveLift ((a.evaluation (E' i')).lift) →
      z ∈ a.domain (E i) → z ∈ a.domain (E' i') →
      H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
      ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
        (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift) ((A'.test i').input z)),
        a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)] a.function.value r'.representative

/-- The flag coherence of a core on families of two working requests with given comparisons. -/
def PairFlagCoherentAt {b : Space n} (C : PacketCore Tag F n b) (order : ℕ) (W : PacketRequest m n k b)
    (c : List (RateExpression m)) (W' : PacketRequest m n k b) (c' : List (RateExpression m)) : Prop :=
  ∀ (ι ι' : Type) (A : ControlledPacketTests F b W ι) (A' : ControlledPacketTests F b W' ι')
    (E : ∀ i, PacketFlagAtomEvaluation C (A.test i)) (E' : ∀ i, PacketFlagAtomEvaluation C (A'.test i)),
    A.Covers c → A'.Covers c' →
    ∃ H H' : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' z (a : PacketFlagAtom C),
      order ≤ W.jetOrder → order ≤ W'.jetOrder →
      ((z.re : ℂ) ∈ (A.test i).ordinary.domain) → ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
      TestsJetEquivalent order (A.test i) (A'.test i') z →
      C.primitiveLift ((a.evaluation (E i)).lift) = C.primitiveLift ((a.evaluation (E' i')).lift) →
      z ∈ a.domain (E i) → z ∈ a.domain (E' i') →
      H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
      ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
        (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift) ((A'.test i').input z)),
        a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)] a.function.value r'.representative

section Pairs

variable {b : Space n} {C : PacketCore Tag F n b} {order : ℕ} {X Y Y' : PacketRequest m n k b}

theorem pairCoherent_iff {P : PlannedPacketRequest C X} {P' : PlannedPacketRequest C Y} :
    SectionLaw.PairCoherent C order P P' ↔ PairCoherentAt C order P.working P.comparisons P'.working P'.comparisons :=
  Iff.rfl

theorem pairFlagCoherent_iff {P : PlannedPacketRequest C X} {P' : PlannedPacketRequest C Y} :
    SectionLaw.PairFlagCoherent C order P P' ↔
      PairFlagCoherentAt C order P.working P.comparisons P'.working P'.comparisons :=
  Iff.rfl

/-- The coherence of a pair of plans reads only the second working request and its comparisons. -/
theorem pairCoherent_congr {P : PlannedPacketRequest C X} {P₁ : PlannedPacketRequest C Y}
    {P₂ : PlannedPacketRequest C Y'} (hw : P₁.working = P₂.working) (hc : P₁.comparisons = P₂.comparisons)
    (h : SectionLaw.PairCoherent C order P P₁ ∧ SectionLaw.PairFlagCoherent C order P P₁) :
    SectionLaw.PairCoherent C order P P₂ ∧ SectionLaw.PairFlagCoherent C order P P₂ := by
  rw [pairCoherent_iff, pairFlagCoherent_iff] at h ⊢
  rw [← hw, ← hc]
  exact h

end Pairs

section Passive

variable {P : RealPacketField Tag F n b} {order : ℕ} {R R' : PacketRequest m (n + q) k (Fin.append b r)}
  {Pl : PlannedPacketRequest (passiveCore P q r) R} {Pl' : PlannedPacketRequest (passiveCore P q r) R'}

/-- The coherence of the old plans at the projected working requests gives that of the extended plans. -/
theorem pairCoherent_passive (h : SectionLaw.PairCoherent P.core order (oldPlan Pl) (oldPlan Pl')) :
    SectionLaw.PairCoherent (passiveCore P q r) order Pl Pl' := by
  intro ι ι' A A' E E' _ _
  obtain ⟨H, H', hH, hH', hold⟩ := h ι ι' (projectFamily A) (projectFamily A')
    (fun i => projectEvaluation (E i)) (fun i => projectEvaluation (E' i)) (fun _ h => by cases h)
    (fun _ h => by cases h)
  refine ⟨H, H', hH, hH', fun i i' z a ho ho' hz hz' hjet hlift hd hd' hr hr' ρ ρ' => ?_⟩
  have hin := (projectTest_input (A.test i) z).symm
  have hin' := (projectTest_input (A'.test i') z).symm
  have hjet' := testsJet_project hjet
  cases a with
  | raw sign α =>
    have hg := hold i i' z (.raw sign α) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pullRepresentative (g := P.core.raw sign α) hin ρ) (pullRepresentative (g := P.core.raw sign α) hin' ρ')
    exact germ_passive (P.core.raw sign α) hin hg
  | backgroundRaw l sign α =>
    have hg := hold i i' z (.backgroundRaw l sign α) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pullRepresentative (g := (P.core.backgroundAtlas l).raw sign α) hin ρ)
      (pullRepresentative (g := (P.core.backgroundAtlas l).raw sign α) hin' ρ')
    exact germ_passive ((P.core.backgroundAtlas l).raw sign α) hin hg
  | background sign j l =>
    have hg := hold i i' z (.background sign j l) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pullRepresentative (g := P.core.background sign j l) hin ρ)
      (pullRepresentative (g := P.core.background sign j l) hin' ρ')
    exact germ_passive (P.core.background sign j l) hin hg
  | logarithm sign j l =>
    have hg := hold i i' z (.logarithm sign j l) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pullRepresentative (g := P.core.logarithm sign j l) hin ρ)
      (pullRepresentative (g := P.core.logarithm sign j l) hin' ρ')
    exact germ_passive (P.core.logarithm sign j l) hin hg
  | cutoff c =>
    have hg := hold i i' z (.cutoff c) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pullRepresentative (g := P.core.cutoff c) hin ρ) (pullRepresentative (g := P.core.cutoff c) hin' ρ')
    exact germ_passive (P.core.cutoff c) hin hg

/-- The flag coherence of the old plans at the projected working requests gives that of the extended plans. -/
theorem pairFlagCoherent_passive (h : SectionLaw.PairFlagCoherent P.core order (oldPlan Pl) (oldPlan Pl')) :
    SectionLaw.PairFlagCoherent (passiveCore P q r) order Pl Pl' := by
  intro ι ι' A A' E E' _ _
  obtain ⟨H, H', hH, hH', hold⟩ := h ι ι' (projectFamily A) (projectFamily A')
    (fun i => projectFlagAtoms (E i)) (fun i => projectFlagAtoms (E' i)) (fun _ h => by cases h)
    (fun _ h => by cases h)
  refine ⟨H, H', hH, hH', fun i i' z a ho ho' hz hz' hjet hlift hd hd' hr hr' ρ ρ' => ?_⟩
  have hin := (projectTest_input (A.test i) z).symm
  have hin' := (projectTest_input (A'.test i') z).symm
  have hjet' := testsJet_project hjet
  cases a with
  | backgroundRaw l sign α =>
    have hg := hold i i' z (.backgroundRaw l sign α) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pullRepresentative (g := (P.core.backgroundAtlas l).raw sign α) hin ρ)
      (pullRepresentative (g := (P.core.backgroundAtlas l).raw sign α) hin' ρ')
    exact germ_passive ((P.core.backgroundAtlas l).raw sign α) hin hg
  | background sign j l =>
    have hg := hold i i' z (.background sign j l) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pullRepresentative (g := P.core.background sign j l) hin ρ)
      (pullRepresentative (g := P.core.background sign j l) hin' ρ')
    exact germ_passive (P.core.background sign j l) hin hg
  | logarithm sign j l =>
    have hg := hold i i' z (.logarithm sign j l) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pullRepresentative (g := P.core.logarithm sign j l) hin ρ)
      (pullRepresentative (g := P.core.logarithm sign j l) hin' ρ')
    exact germ_passive (P.core.logarithm sign j l) hin hg
  | cutoff c =>
    have hg := hold i i' z (.cutoff c) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pullRepresentative (g := P.core.cutoff c) hin ρ) (pullRepresentative (g := P.core.cutoff c) hin' ρ')
    exact germ_passive (P.core.cutoff c) hin hg

end Passive

/-! ### Coherence -/

/-- A field with coherent core has a coherent passive extension. -/
theorem passiveCoherenceLaw : PassiveCoherenceLaw := by
  intro Tag m n k F b P h q r
  classical
  obtain ⟨order, hK⟩ := h
  refine ⟨order, fun plan => ?_⟩
  have pair : ∀ R R' : PacketRequest m (n + q) k (Fin.append b r),
      SectionLaw.PairCoherent (passiveCore P q r) order (plan R) (plan R') ∧
        SectionLaw.PairFlagCoherent (passiveCore P q r) order (plan R) (plan R') := by
    intro R R'
    let X := projectRequest r (plan R).working
    let X' := projectRequest r (plan R').working
    let base : ∀ Y : PacketRequest m n k b, PlannedPacketRequest P.core Y := fun Y => (initialSourcePlan P.core Y).choose
    let old : ∀ Y : PacketRequest m n k b, PlannedPacketRequest P.core Y := fun Y =>
      if h1 : Y = X then h1 ▸ oldPlan (plan R) else if h2 : Y = X' then h2 ▸ oldPlan (plan R') else base Y
    have e1 : old X = oldPlan (plan R) := by
      simp only [old, dif_pos]
    have hold : SectionLaw.PairCoherent P.core order (oldPlan (plan R)) (oldPlan (plan R')) ∧
        SectionLaw.PairFlagCoherent P.core order (oldPlan (plan R)) (oldPlan (plan R')) := by
      by_cases hXX : X' = X
      · exact pairCoherent_congr (P₁ := oldPlan (plan R)) (P₂ := oldPlan (plan R')) hXX.symm rfl
          (SectionLaw.pairCoherent_of_eq (hK old) e1 e1)
      · have e2 : old X' = oldPlan (plan R') := by
          simp only [old, dif_neg hXX, dif_pos]
        exact SectionLaw.pairCoherent_of_eq (hK old) e1 e2
    exact ⟨pairCoherent_passive hold.1, pairFlagCoherent_passive hold.2⟩
  exact ⟨fun R R' => (pair R R').1, fun R R' => (pair R R').2⟩

#print axioms projectFamily
#print axioms projectEvaluation
#print axioms projectFlagAtoms
#print axioms oldPlan
#print axioms pairCoherent_passive
#print axioms pairFlagCoherent_passive
#print axioms passiveCoherenceLaw

end Hilbert16.CleanRoom.PassiveLaw
