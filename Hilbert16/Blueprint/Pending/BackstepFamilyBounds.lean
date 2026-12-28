import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.AngularControlTransport
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftSameGeometry
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthSameGeometry
import Hilbert16.Blueprint.Systems
namespace Hilbert16.Blueprint

lemma geometry_room_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (sign : Bool) (j : Fin m) :
    G1.room sign j = G2.room sign j := by
  subst hp
  cases hg
  rfl

private lemma geometry_commonStart_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.commonStart = G2.commonStart := by
  subst hp; cases hg; rfl

/-- Tests with the same geometry have the same cut: each common start is the backstep before
its working anchor. -/
private lemma transport_cut_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (hg : HEq U.geometry T.geometry) :
    U.workingAnchor - (R.withBackstep backstep hle).backstep =
      T.workingAnchor - R.backstep := by
  rw [← U.geometry_backstep, ← T.geometry_backstep]
  exact geometry_commonStart_eq hp hg

lemma geometry_constant_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.constant = G2.constant := by
  subst hp; cases hg; rfl

lemma geometry_error_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.error = G2.error := by
  subst hp; cases hg; rfl

lemma geometry_epsilon_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) (j : Fin m) :
    G1.epsilon j = G2.epsilon j := by
  subst hp; cases hg; rfl

lemma geometry_sidePower_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.sidePower = G2.sidePower := by
  subst hp; cases hg; rfl

lemma geometry_determination_logarithm_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G1.determination sign j).logarithm l z = (G2.determination sign j).logarithm l z := by
  subst hp; cases hg; rfl

lemma geometry_determination_background_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G1.determination sign j).background z l = (G2.determination sign j).background z l := by
  subst hp; cases hg; rfl

lemma geometry_determination_scale_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (sign : Bool) (j : Fin m) (z : ℂ) :
    (G1.determination sign j).scale j z = (G2.determination sign j).scale j z := by
  subst hp; cases hg; rfl

lemma geometry_determination_any_scale_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G1.determination sign j).scale l z = (G2.determination sign j).scale l z := by
  subst hp; cases hg; rfl

lemma packetTest_input_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {backstep : ℝ} {hle : R.backstep ≤ backstep}
    (T : PacketTest F n b R) (U : PacketTest F n b (R.withBackstep backstep hle))
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary) :
    U.input = T.input := by
  funext z
  dsimp [PacketTest.input]
  rw [hp, ho]

private def transportLiftedEvaluation {Tag : Type} {n : ℕ}
    {g : LiftedFunction Tag n} {D D' : Set ℂ} {input input' : ℂ → ComplexSpace n}
    (hD : D' = D) (hinput : input' = input) (E : LiftedEvaluation g D input) :
    LiftedEvaluation g D' input' where
  lift := E.lift
  jet := E.jet
  locally_represented := by
    subst hD; subst hinput
    exact E.locally_represented

/-- Owner regions read only the geometry.
See 03-separation.tex:115–147,1380–1392 and 04-calculus.tex:95–109. -/
lemma ownerRegion_eq_of_geometry {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (hp : U.path = T.path) (hg : HEq U.geometry T.geometry) (sign : Bool) (j : Fin m)
    (r : PacketRegion) : U.ownerRegion sign j r = T.ownerRegion sign j r := by
  cases r <;> simp only [PacketTest.ownerRegion, geometry_room_eq hp hg sign j]

/-- Same geometry and a window that starts no earlier keep admitted points.
Source: 03-separation.tex:91–147,1380–1392; 04-calculus.tex:46–77. -/
lemma admittedRegion_of_geometry {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (hp : U.path = T.path) (hg : HEq U.geometry T.geometry)
    (hs : T.workingAnchor - R.backstep ≤ U.workingAnchor - R'.backstep)
    {H : RateThreshold m} {sign : Bool} {j : Fin m} {r : PacketRegion} :
    U.admittedRegion H sign j r ⊆ T.admittedRegion H sign j r :=
  PacketTest.admittedRegion_mono (ownerRegion_eq_of_geometry hp hg sign j r).subset hs
    (fun u h => by rw [← hp]; exact h)

/-- A transported main demand is a demand of the original test: the request keeps its labels
and uses, and the owner regions read only the geometry.
See 03-separation.tex:115–147,1380–1392 and 04-calculus.tex:95–109. -/
lemma mainDemandAt_backstep {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (hg : HEq U.geometry T.geometry) {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (h : U.MainDemandAt (R.withBackstep backstep hle) sign α z) :
    T.MainDemandAt R sign α z := by
  unfold PacketTest.MainDemandAt at h ⊢
  simp only [ownerRegion_eq_of_geometry hp hg] at h
  exact h

/-- A transported background demand is a demand of the original test.
See 03-separation.tex:115–147,1380–1392 and 04-calculus.tex:95–109. -/
lemma backgroundDemandAt_backstep {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (hg : HEq U.geometry T.geometry) {l : Fin m} {sign : Bool}
    {α : PacketLabel m} {z : ℂ}
    (h : U.BackgroundDemandAt (R.withBackstep backstep hle) l sign α z) :
    T.BackgroundDemandAt R l sign α z := by
  unfold PacketTest.BackgroundDemandAt at h ⊢
  simp only [ownerRegion_eq_of_geometry hp hg] at h
  exact h

/-- A transported loss demand is a loss demand of the original test.
See 03-separation.tex:174–205,1380–1392 and 04-calculus.tex:407–429. -/
lemma mainLossDemandAt_backstep {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (hg : HEq U.geometry T.geometry) {sign : Bool}
    {α : PacketLabel m} {z : ℂ}
    (h : U.MainLossDemandAt (R.withBackstep backstep hle) sign α z) :
    T.MainLossDemandAt R sign α z := by
  unfold PacketTest.MainLossDemandAt at h ⊢
  exact h.imp (mainDemandAt_backstep hp hg) fun h => h

/-- A transported source demand is a source demand of the original test.
See 03-separation.tex:174–205,1380–1392 and 04-calculus.tex:407–429. -/
lemma sourceDemandAt_backstep {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (hg : HEq U.geometry T.geometry) {a : PacketAtom C} {z : ℂ}
    (h : U.SourceDemandAt a z) : T.SourceDemandAt a z := by
  cases a with
  | raw sign α => exact mainDemandAt_backstep hp hg h
  | backgroundRaw l sign α => exact backgroundDemandAt_backstep hp hg h
  | background => trivial
  | logarithm => trivial
  | cutoff => trivial

/-- With the window starting no earlier, the transported source region lies in the original one.
Source: 03-separation.tex:91–147,174–205; 04-calculus.tex:46–77. -/
lemma sourceRegion_backstep {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (hg : HEq U.geometry T.geometry)
    (hs : T.workingAnchor - R.backstep ≤ U.workingAnchor - backstep)
    {H : RateThreshold m} {sign : Bool} {j : Fin m} {a : PacketAtom C} :
    U.sourceRegion H sign j a ⊆ T.sourceRegion H sign j a :=
  fun _ hz => ⟨admittedRegion_of_geometry hp hg hs hz.1, sourceDemandAt_backstep hp hg hz.2⟩

/-- With the window starting no earlier, a transported window time is an original one.
See 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–53,66–77. -/
lemma inWindow_backstep {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (hs : T.workingAnchor - R.backstep ≤ U.workingAnchor - backstep)
    {H : RateThreshold m} {u : ℝ} (h : U.InWindow H u) : T.InWindow H u :=
  ⟨hs.trans h.1, by rw [← hp]; exact h.2⟩

/-- The evaluation's own comparisons together with its own start: the transported test
reads the evaluation only where the original window has started.
Source: 03-separation.tex:91–112,1380–1392; 04-calculus.tex:46–77. -/
def backstepCoverageThreshold {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (H : RateThreshold m) :
    RateThreshold m :=
  ⟨H.comparisons ++ [(.sinceAnchor, T.workingAnchor - R.backstep - T.path.anchor)]⟩

/-- The enlarged comparison list enforces the original backward endpoint.
See 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–53,66–77. -/
lemma backstepCoverageThreshold_ready {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {H : RateThreshold m} {u : ℝ}
    (h : (backstepCoverageThreshold T H).Ready T.path u) :
    T.workingAnchor - R.backstep ≤ u ∧ H.Ready T.path u := by
  refine ⟨?_, fun e he => h e (List.mem_append_left _ he)⟩
  have hc := h _ (List.mem_append_right _ (List.mem_singleton_self _))
  simp only [RateExpression.eval] at hc
  linarith

/-- The added clock comparison eventually holds along each original path.
See 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–53,66–77. -/
lemma backstepCoverageThreshold_eventually {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {H : RateThreshold m}
    (h : ∀ᶠ u in Filter.atTop, H.Ready T.path u) :
    ∀ᶠ u in Filter.atTop, (backstepCoverageThreshold T H).Ready T.path u := by
  filter_upwards [h, Filter.eventually_ge_atTop (T.workingAnchor - R.backstep)] with u hu hu'
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hu e he
  · rw [List.mem_singleton] at he
    subst he
    simp only [RateExpression.eval]
    linarith

/-- Admitted points of the transported test at the extended comparisons are admitted points of
the original test.
See 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–53,66–77. -/
lemma backstep_admitted {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (hp : U.path = T.path) (hg : HEq U.geometry T.geometry) {H : RateThreshold m}
    {sign : Bool} {j : Fin m} {r : PacketRegion} :
    U.admittedRegion (backstepCoverageThreshold T H) sign j r ⊆ T.admittedRegion H sign j r := by
  intro z hz
  have hready := hz.2.2
  rw [hp] at hready
  obtain ⟨hwin, hH⟩ := backstepCoverageThreshold_ready hready
  refine ⟨?_, hwin, hH⟩
  rw [← ownerRegion_eq_of_geometry hp hg]
  exact hz.1

/-- When the backward allowance changes, retain the actual evaluation with its original
start enforced by a comparison.
See 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–53,66–77. -/
noncomputable def transportPacketEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (E : PacketEvaluation C T) : PacketEvaluation C U where
  domain := E.domain
  domain_open := E.domain_open
  raw := fun sign α => transportLiftedEvaluation rfl (packetTest_input_eq T U hp ho) (E.raw sign α)
  coverageThreshold := backstepCoverageThreshold T E.coverageThreshold
  coverage_ready := by
    rw [hp]
    exact backstepCoverageThreshold_eventually E.coverage_ready
  requested_band := by
    intro sign j α hlabel
    exact (backstep_admitted hp hg).trans (E.requested_band sign j α hlabel)
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background := fun sign j l =>
    have hroom := congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
    transportLiftedEvaluation hroom (packetTest_input_eq T U hp ho) (E.background sign j l)
  logarithm := fun sign j l =>
    have hroom := congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
    transportLiftedEvaluation hroom (packetTest_input_eq T U hp ho) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := by
    intro sign j l z hz
    have hroom := congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
    have hzT : z ∈ (T.geometry.room sign j).domain := by rwa [← hroom]
    have hbg := E.background_identity sign j l z hzT
    have hdet := geometry_determination_background_eq hp hg sign j l z
    exact hbg.trans hdet.symm
  logarithm_identity := by
    intro sign j l z hz
    have hroom := congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
    have hzT : z ∈ (T.geometry.room sign j).domain := by rwa [← hroom]
    have hlog := E.logarithm_identity sign j l z hzT
    have hdet := geometry_determination_logarithm_eq hp hg sign j l z
    exact hlog.trans (hdet.symm)
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := fun l sign α =>
    transportLiftedEvaluation rfl (packetTest_input_eq T U hp ho) (E.backgroundRaw l sign α)
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := by
    intro l sign j
    have hroom := congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
    rw [hroom]
    exact E.background_zero_prefix l sign j
  background_zero_value := by
    intro l sign j word z hz
    have hroom := congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
    have hzT : z ∈ (T.geometry.room sign j).domain := by rwa [← hroom]
    exact E.background_zero_value l sign j word z hzT
  requested_domains := by
    intro u hu hown
    have hrequested := E.requested_domains u hu hown
    cases hn : u.backgroundNode <;>
      simp only [hn] at hrequested ⊢ <;>
      exact (backstep_admitted hp hg).trans hrequested
  cutoffDomain := E.cutoffDomain
  cutoff := fun c => transportLiftedEvaluation rfl (packetTest_input_eq T U hp ho) (E.cutoff c)

/-- The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
noncomputable def transportControlledPacketTests {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    (A : ControlledPacketTests F b R ι)
    (tests : ι → PacketTest F n b (R.withBackstep backstep hle))
    (hp : ∀ i, (tests i).path = (A.test i).path)
    (ho : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hg : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests) :
    ControlledPacketTests F b (R.withBackstep backstep hle) ι where
  test := tests
  ordinary_forward_strip := fun i z hz hf hw => by
    rw [geometry_commonStart_eq (hp i) (hg i)] at hz
    rw [transport_cut_eq (hp i) (hg i)] at hf
    rw [ho i] at hw ⊢
    exact A.ordinary_forward_strip i z hz hf hw
  ordinary_room_width := fun i sign j z hz => by
    rw [congrArg BandRoom.domain (geometry_room_eq (hp i) (hg i) sign j)] at hz
    rw [ho i]
    exact A.ordinary_room_width i sign j z hz
  startFloor := (sameGeometryAngularControls A.test tests A.angularControls hp hg).startFloor
  start_floor := (sameGeometryAngularControls A.test tests A.angularControls hp hg).start_floor
  anchorFloor := A.anchorFloor
  anchor_floor := fun i => by
    rw [hp i]
    exact A.anchor_floor i
  polylogBound := (sameGeometryAngularControls A.test tests A.angularControls hp hg).polylogBound
  polylog_bound := (sameGeometryAngularControls A.test tests A.angularControls hp hg).polylog_bound
  bufferBound := (sameGeometryAngularControls A.test tests A.angularControls hp hg).bufferBound
  buffer_bound := (sameGeometryAngularControls A.test tests A.angularControls hp hg).buffer_bound
  free_rules := fun i => (hp i).symm ▸ A.free_rules i
  cap_control := caps
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := fun i e he => by
    rw [hp i]
    exact A.comparisons_diverge i e he
  ordinary_jet_bound := fun i j a ha u hu hf => by
    have ho_i := ho i
    rw [ho_i] at hu ⊢
    rw [transport_cut_eq (hp i) (hg i)] at hf
    exact A.ordinary_jet_bound i j a ha u hu hf
  positive_jet_small := fun L i j a hpos ha u hu hf hL => by
    have ho_i := ho i
    rw [ho_i] at hu ⊢
    rw [transport_cut_eq (hp i) (hg i)] at hf
    rw [hp i] at hL
    exact A.positive_jet_small L i j a hpos ha u hu hf hL
  backgroundControl := A.backgroundControl
  background_domain := fun i sign j l => by
    have hroom := congrArg BandRoom.domain (geometry_room_eq (hp i) (hg i) sign j)
    rw [hroom, transport_cut_eq (hp i) (hg i)]
    exact A.background_domain i sign j l
  background_value := fun i sign j l => by
    have hroom := congrArg BandRoom.domain (geometry_room_eq (hp i) (hg i) sign j)
    have hbg := geometry_determination_background_eq (hp i) (hg i)
    intro z hz
    rw [hroom] at hz
    have hzval := A.background_value i sign j l hz
    dsimp only at hzval ⊢
    rw [hzval, hbg sign j l z]
  background_reference := fun i sign j l u => by
    rw [hp i]
    exact A.background_reference i sign j l u
  background_bound := A.background_bound
  geometry_bound := fun i => by
    rw [geometry_constant_eq (hp i) (hg i)]
    exact A.geometry_bound i
  geometry_error := A.geometry_error
  geometry_error_bound := fun i u hf => by
    rw [geometry_error_eq (hp i) (hg i)]
    rw [transport_cut_eq (hp i) (hg i)] at hf
    exact A.geometry_error_bound i u hf
  individual_return := fun W hW hb i => by
    have ho_i := ho i
    rw [ho_i]
    exact A.individual_return W hW hb i
  ordinary_room_growth := OrdinaryRoomGrowth.of_sameGeometry A.ordinary_room_growth tests hp
    (fun i => congrArg OrdinaryTest.value (ho i)) hg (fun i => (transport_cut_eq (hp i) (hg i)).ge)
  ordinary_room_drift := OrdinaryRoomDrift.of_sameGeometry A.ordinary_room_drift tests hp
    (fun i => congrArg OrdinaryTest.value (ho i)) (fun i => congrArg OrdinaryTest.real_reference (ho i)) hg
    (fun i => (transport_cut_eq (hp i) (hg i)).ge)
  ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict id
    (fun i => congrArg OrdinaryTest.value (ho i)) (fun i => congrArg OrdinaryTest.real_reference (ho i))
    (fun i sign j z hz => by
      change z ∈ ((A.test i).geometry.room sign j).domain
      rwa [← congrArg BandRoom.domain (geometry_room_eq (hp i) (hg i) sign j)])
    le_rfl

lemma packetAtom_lift_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (E : PacketEvaluation C T) (a : PacketAtom C) :
    (a.evaluation (transportPacketEvaluation hp ho hg E)).lift =
      (a.evaluation E).lift := by
  cases a <;> rfl

lemma packetAtom_domain_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (E : PacketEvaluation C T) (a : PacketAtom C) :
    a.domain (transportPacketEvaluation hp ho hg E) = a.domain E := by
  cases a with
  | raw sign α => rfl
  | backgroundRaw l sign α => rfl
  | background sign j l => exact congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
  | logarithm sign j l => exact congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
  | cutoff c => rfl

lemma packetAtom_jet_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (E : PacketEvaluation C T) (a : PacketAtom C) :
    (a.evaluation (transportPacketEvaluation hp ho hg E)).jet =
      (a.evaluation E).jet := by
  cases a <;> rfl

def transportFormulaEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (E : PacketEvaluation C T)
    (f : PacketFormula C) (D D' : Set ℂ) (hD : D' = D)
    (FE : FormulaEvaluation E f D) :
    FormulaEvaluation (transportPacketEvaluation hp ho hg E) f D' where
  atom_domains := by
    intro a ha
    rw [hD, packetAtom_domain_eq hp ho hg E a]
    exact FE.atom_domains a ha
  jet := FE.jet
  local_formula := by
    intro z hz
    rw [hD] at hz
    obtain ⟨W, v, hW, hzin, hrep, hreg, hjet⟩ := FE.local_formula z hz
    refine ⟨W, v, hW, ?_, ?_, hreg, ?_⟩
    · rw [packetTest_input_eq T U hp ho]
      exact hzin
    · intro a ha
      obtain ⟨r, htag, hWdom, heqOn⟩ := hrep a ha
      refine ⟨r, ?_, hWdom, heqOn⟩
      rw [packetAtom_lift_eq hp ho hg E a, htag]
    · intro word
      rw [packetTest_input_eq T U hp ho]
      exact hjet word

/-- The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
noncomputable def transportUniformTransition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    (hp : ∀ i, (tests i).path = (A.test i).path)
    (ho : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hg : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests)
    (hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (t : TransitionRequest m) (H : RateThreshold m) (K : ℝ)
    (ut : UniformTransition A E t H K) :
    UniformTransition (transportControlledPacketTests A tests hp ho hg caps)
      (fun i => transportPacketEvaluation (hp i) (ho i) (hg i) (E i))
      t H K where
  truncation := ut.truncation
  truncation_terms := ut.truncation_terms
  evaluation := fun i =>
    transportFormulaEvaluation (hp i) (ho i) (hg i) (E i)
      (PacketFormula.transition t.sign t.band t.prefixValues ut.truncation.terms.toList)
      ((tests i).admittedRegion H t.sign t.band .fringe)
      ((tests i).admittedRegion H t.sign t.band .fringe) rfl
      ((ut.evaluation i).restrict (admittedRegion_of_geometry (hp i) (hg i) (hs i)))
  estimate := by
    intro i word hword z hz
    dsimp only [transportControlledPacketTests] at hz ⊢
    have hest := ut.estimate i word hword z (admittedRegion_of_geometry (hp i) (hg i) (hs i) hz)
    have hscale := geometry_determination_scale_eq (hp i) (hg i) t.sign t.band z
    have hscale' : (((A.test i).geometry.determination t.sign t.band).scale t.band z).re =
        (((tests i).geometry.determination t.sign t.band).scale t.band z).re := by rw [hscale]
    rw [hscale'] at hest
    exact hest

/-- The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
noncomputable def transportUniformBackgroundTransition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    (hp : ∀ i, (tests i).path = (A.test i).path)
    (ho : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hg : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests)
    (hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (l : Fin m) (sign : Bool) (j : Fin m) (M : ℝ) (H : RateThreshold m) (K : ℝ)
    (ubt : UniformBackgroundTransition A E l sign j M H K) :
    UniformBackgroundTransition (transportControlledPacketTests A tests hp ho hg caps)
      (fun i => transportPacketEvaluation (hp i) (ho i) (hg i) (E i))
      l sign j M H K where
  truncation := ubt.truncation
  truncation_terms := ubt.truncation_terms
  cutoff_positive := ubt.cutoff_positive
  evaluation := fun i =>
    transportFormulaEvaluation (hp i) (ho i) (hg i) (E i)
      (PacketFormula.backgroundTransition l sign j ubt.truncation.terms.toList)
      ((tests i).admittedRegion H sign j .fringe)
      ((tests i).admittedRegion H sign j .fringe) rfl
      ((ubt.evaluation i).restrict (admittedRegion_of_geometry (hp i) (hg i) (hs i)))
  estimate := by
    intro i word hword z hz
    dsimp only [transportControlledPacketTests] at hz ⊢
    have hest := ubt.estimate i word hword z (admittedRegion_of_geometry (hp i) (hg i) (hs i) hz)
    have hscale := geometry_determination_scale_eq (hp i) (hg i) sign j z
    have hscale' : (((A.test i).geometry.determination sign j).scale j z).re =
        (((tests i).geometry.determination sign j).scale j z).re := by rw [hscale]
    rw [hscale'] at hest
    exact hest
  zero_child := by
    intro i h word hword z hz
    dsimp only [transportControlledPacketTests] at hz ⊢
    exact ubt.zero_child i h word hword z (admittedRegion_of_geometry (hp i) (hg i) (hs i) hz)

/-- The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
noncomputable def transportUniformBackgroundLabelTransition {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    (hp : ∀ i, (tests i).path = (A.test i).path)
    (ho : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hg : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests)
    (hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) (H : RateThreshold m)
    (K : ℝ)
    (ubt : UniformBackgroundLabelTransition A E l sign j α M H K) :
    UniformBackgroundLabelTransition (transportControlledPacketTests A tests hp ho hg caps)
      (fun i => transportPacketEvaluation (hp i) (ho i) (hg i) (E i))
      l sign j α M H K where
  truncation := ubt.truncation
  truncation_terms := ubt.truncation_terms
  evaluation := fun i =>
    transportFormulaEvaluation (hp i) (ho i) (hg i) (E i)
      (PacketFormula.backgroundLabelTransition l sign j α ubt.truncation.terms.toList)
      ((tests i).admittedRegion H sign j .fringe)
      ((tests i).admittedRegion H sign j .fringe) rfl
      ((ubt.evaluation i).restrict (admittedRegion_of_geometry (hp i) (hg i) (hs i)))
  estimate := by
    intro i word hword z hz
    dsimp only [transportControlledPacketTests] at hz ⊢
    have hest := ubt.estimate i word hword z (admittedRegion_of_geometry (hp i) (hg i) (hs i) hz)
    have hscale := geometry_determination_scale_eq (hp i) (hg i) sign j z
    have hscale' : (((A.test i).geometry.determination sign j).scale j z).re =
        (((tests i).geometry.determination sign j).scale j z).re := by rw [hscale]
    rw [hscale'] at hest
    exact hest

/-- Transfer the selected column and its entering collar on the common interval.
See 03-separation.tex:149–172,1380–1392 and 04-calculus.tex:46–77. -/
lemma transportSafeColumn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (hs : T.workingAnchor - R.backstep ≤ U.workingAnchor - backstep)
    {E : PacketEvaluation C T} {H : RateThreshold m} {K u : ℝ}
    (sc : SafeColumn E H K u) :
    SafeColumn (transportPacketEvaluation hp ho hg E) H K u where
  growth := by
    intro sign j α word hword z hz hzre hready hdem
    have hroom := congrArg BandRoom.belowSide (geometry_room_eq hp hg sign j)
    have hz' : z ∈ (T.geometry.room sign j).belowSide := by rw [← hroom]; exact hz
    have hg_eval := sc.growth sign j α word hword z hz' hzre (inWindow_backstep hp hs hready)
      (mainDemandAt_backstep hp hg hdem)
    have hscale := geometry_determination_scale_eq hp hg sign j z
    rw [hscale]
    exact hg_eval
  entering := by
    intro sign j hj α hscale word hword z hzcol hzdom hready hdem hwindow
    have hroom_col := congrArg BandRoom.collar (geometry_room_eq hp hg sign ⟨j.val - 1, by omega⟩)
    have hroom_dom := congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
    have hzcol' : z ∈ (T.geometry.room sign ⟨j.val - 1, by omega⟩).collar := by rw [← hroom_col]; exact hzcol
    have hzdom' : z ∈ (T.geometry.room sign j).domain := by rw [← hroom_dom]; exact hzdom
    have hside : U.geometry.sidePower = T.geometry.sidePower := geometry_sidePower_eq hp hg
    have hscale' := hscale
    rw [hside] at hscale'
    rw [hp] at hscale'
    have hwindow' := hwindow
    rw [hp] at hwindow'
    have he := sc.entering sign j hj α hscale' word hword z hzcol' hzdom'
      (inWindow_backstep hp hs hready) (mainDemandAt_backstep hp hg hdem) hwindow'
    have hscale_det := geometry_determination_scale_eq hp hg sign j z
    rw [hscale_det]
    exact he
  background_growth := by
    intro sign j α l hlabel word hword z hz hzre hready hdem
    have hroom := congrArg BandRoom.belowSide (geometry_room_eq hp hg sign j)
    have hz' : z ∈ (T.geometry.room sign j).belowSide := by rw [← hroom]; exact hz
    have hg_eval := sc.background_growth sign j α l hlabel word hword z hz' hzre
      (inWindow_backstep hp hs hready) (backgroundDemandAt_backstep hp hg hdem)
    have hscale := geometry_determination_scale_eq hp hg sign j z
    rw [hscale]
    exact hg_eval
  background_entering := by
    intro sign j hj α l hlabel hscale word hword z hzcol hzdom hready hdem hwindow
    have hroom_col := congrArg BandRoom.collar (geometry_room_eq hp hg sign ⟨j.val - 1, by omega⟩)
    have hroom_dom := congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
    have hzcol' : z ∈ (T.geometry.room sign ⟨j.val - 1, by omega⟩).collar := by rw [← hroom_col]; exact hzcol
    have hzdom' : z ∈ (T.geometry.room sign j).domain := by rw [← hroom_dom]; exact hzdom
    have hside : U.geometry.sidePower = T.geometry.sidePower := geometry_sidePower_eq hp hg
    have hscale' := hscale
    rw [hside] at hscale'
    rw [hp] at hscale'
    have hwindow' := hwindow
    rw [hp] at hwindow'
    have he := sc.background_entering sign j hj α l hlabel hscale' word hword z hzcol' hzdom'
      (inWindow_backstep hp hs hready) (backgroundDemandAt_backstep hp hg hdem) hwindow'
    have hscale_det := geometry_determination_scale_eq hp hg sign j z
    rw [hscale_det]
    exact he

def transportPacketSource {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) :
    PacketSource (transportPacketEvaluation hp ho hg E) sign j H where
  mechanism := s.mechanism
  value := s.value
  support := by
    have hreg : s.mechanism.region (transportPacketEvaluation hp ho hg E) sign =
        s.mechanism.region E sign := by
      cases s.mechanism with
      | cutoff rule node earlier dep child cos later =>
        rfl
      | join node earlier =>
        dsimp [SourceMechanism.region]
        exact congrArg BandRoom.collar (geometry_room_eq hp hg sign node)
    rw [hreg]
    exact s.support
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := by
    intro z hz hready hnz
    have hroom := congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
    have hz' : z ∈ (T.geometry.room sign j).domain := by rw [← hroom]; exact hz
    have hready' : H.Ready T.path z.re := by rwa [← hp]
    have hcomp := s.cost_comparison z hz' hready' hnz
    have hbase : s.mechanism.baseline sign U z = s.mechanism.baseline sign T z := by
      cases s.mechanism with
      | cutoff rule node earlier dep child cos later =>
        cases cos with
        | none =>
          dsimp [SourceMechanism.baseline]
          rw [geometry_determination_logarithm_eq hp hg sign j node z]
        | some l_1 =>
          dsimp [SourceMechanism.baseline]
          rw [geometry_determination_logarithm_eq hp hg sign j node z,
              geometry_determination_logarithm_eq hp hg sign j l_1 z]
      | join node earlier =>
        dsimp [SourceMechanism.baseline]
        rw [hp]
    rw [hbase]
    exact hcomp
  cost_positive := by
    intro z hz hready hnz
    have hroom := congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
    have hz' : z ∈ (T.geometry.room sign j).domain := by rw [← hroom]; exact hz
    have hready' : H.Ready T.path z.re := by rwa [← hp]
    exact s.cost_positive z hz' hready' hnz
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := by
    intro z hz hready
    have hroom := congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
    have hz' : z ∈ (T.geometry.room sign j).domain := by rw [← hroom]; exact hz
    have hready' : H.Ready T.path z.re := by rwa [← hp]
    exact s.estimate z hz' hready'

/-- Transfer the source sum on the part of the interval covered by the original
decomposition.
See 03-separation.tex:174–205,1380–1392 and 04-calculus.tex:407–429. -/
def transportSourceDecomposition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (hs : T.workingAnchor - R.backstep ≤ U.workingAnchor - backstep)
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    (a : PacketAtom C) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (sd : SourceDecomposition E sign j a word direction H) :
    SourceDecomposition (transportPacketEvaluation hp ho hg E) sign j a word direction H where
  count := sd.count
  source := fun q => transportPacketSource hp ho hg (sd.source q)
  atom_domain := by
    rw [packetAtom_domain_eq hp ho hg E a]
    exact (sourceRegion_backstep hp hg hs).trans sd.atom_domain
  exact_sum := by
    intro z hz
    have hsum := sd.exact_sum z (sourceRegion_backstep hp hg hs hz)
    have hdefect : liftedDefect (a.evaluation (transportPacketEvaluation hp ho hg E)) word direction z =
        liftedDefect (a.evaluation E) word direction z := by
      have hjet := packetAtom_jet_eq hp ho hg E a
      cases direction with
      | independent i0 =>
        dsimp [liftedDefect]
        rw [hjet]
      | path =>
        dsimp [liftedDefect]
        rw [hjet]
    rw [hdefect, hsum]
    rfl
  root_count := sd.root_count

/-- The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
noncomputable def transportUniformPacketBounds {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    (hp : ∀ i, (tests i).path = (A.test i).path)
    (ho : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hg : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests)
    (hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) :
    UniformPacketBounds (transportControlledPacketTests A tests hp ho hg caps)
      (fun i => transportPacketEvaluation (hp i) (ho i) (hg i) (E i)) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := by
    intro i z hz
    have hc := B.coverage i z (inWindow_backstep (hp i) (hs i) hz)
    refine ⟨fun sign α hd => hc.1 sign α (mainDemandAt_backstep (hp i) (hg i) hd), ?_⟩
    intro v hv l hl hown hzv
    exact hc.2 v hv l hl hown (by rw [← ownerRegion_eq_of_geometry (hp i) (hg i)]; exact hzv)
  comparisons_diverge := fun i e he => by
    dsimp only [transportControlledPacketTests]
    rw [hp i]
    exact B.comparisons_diverge i e he
  raw_growth := by
    intro i sign j α word hword z hz
    dsimp only [transportControlledPacketTests] at hz ⊢
    have hz' : z ∈ (A.test i).mainRegion R B.threshold sign j α :=
      ⟨admittedRegion_of_geometry (hp i) (hg i) (hs i) hz.1,
        mainDemandAt_backstep (hp i) (hg i) hz.2⟩
    have hrg := B.raw_growth i sign j α word hword z hz'
    have hscale := geometry_determination_scale_eq (hp i) (hg i) sign j z
    have hscale' : (((A.test i).geometry.determination sign j).scale j z).re =
        (((tests i).geometry.determination sign j).scale j z).re := by rw [hscale]
    have hpath_exc : (A.test i).path.enteringExceptional j =
        (tests i).path.enteringExceptional j := by rw [hp i]
    rw [hscale', hpath_exc] at hrg
    exact hrg
  side_growth := by
    intro i sign j α word hword z hz hdem
    dsimp only [transportControlledPacketTests] at hz hdem ⊢
    have hsg := B.side_growth i sign j α word hword z
      (admittedRegion_of_geometry (hp i) (hg i) (hs i) hz) (mainDemandAt_backstep (hp i) (hg i) hdem)
    have hscale := geometry_determination_scale_eq (hp i) (hg i) sign j z
    have hscale' : (((A.test i).geometry.determination sign j).scale j z).re =
        (((tests i).geometry.determination sign j).scale j z).re := by rw [hscale]
    rw [hscale'] at hsg
    exact hsg
  background_raw_growth := by
    intro i sign j α l hlabel word hword z hz hready hdem
    dsimp only [transportControlledPacketTests] at hz hready hdem ⊢
    have hroom := congrArg BandRoom.belowSide (geometry_room_eq (hp i) (hg i) sign j)
    rw [hroom] at hz
    have hbrg := B.background_raw_growth i sign j α l hlabel word hword z hz (inWindow_backstep (hp i) (hs i) hready)
      (backgroundDemandAt_backstep (hp i) (hg i) hdem)
    have hscale := geometry_determination_scale_eq (hp i) (hg i) sign j z
    have hscale' : (((A.test i).geometry.determination sign j).scale j z).re =
        (((tests i).geometry.determination sign j).scale j z).re := by rw [hscale]
    have hpath_exc : (A.test i).path.enteringExceptional j =
        (tests i).path.enteringExceptional j := by rw [hp i]
    rw [hscale', hpath_exc] at hbrg
    exact hbrg
  background_raw_side := by
    intro i sign j α l hlabel word hword z hz hready hdem
    dsimp only [transportControlledPacketTests] at hz hready hdem ⊢
    have hroom := congrArg BandRoom.fringe (geometry_room_eq (hp i) (hg i) sign j)
    rw [hroom] at hz
    have hbrs := B.background_raw_side i sign j α l hlabel word hword z hz (inWindow_backstep (hp i) (hs i) hready)
      (backgroundDemandAt_backstep (hp i) (hg i) hdem)
    have hscale := geometry_determination_scale_eq (hp i) (hg i) sign j z
    have hscale' : (((A.test i).geometry.determination sign j).scale j z).re =
        (((tests i).geometry.determination sign j).scale j z).re := by rw [hscale]
    rw [hscale'] at hbrs
    exact hbrs
  background_jets := by
    obtain ⟨K, hK⟩ := B.background_jets
    refine ⟨K, fun i sign j l word hword z hz hready => ?_⟩
    dsimp only [transportControlledPacketTests] at hz hready ⊢
    have hroom := congrArg BandRoom.belowSide (geometry_room_eq (hp i) (hg i) sign j)
    rw [hroom] at hz
    have hready' : B.threshold.Ready (A.test i).path z.re := by rwa [← hp i]
    exact hK i sign j l word hword z hz hready'
  safe_columns := by
    intro i a ha hready
    dsimp only [transportControlledPacketTests] at ha hready ⊢
    have ha' : (A.test i).geometry.commonStart < a := by
      rw [← geometry_commonStart_eq (hp i) (hg i)]; exact ha
    have hready' : ∀ u ∈ Set.Icc a (a + R.safeIntervalLength), B.threshold.Ready (A.test i).path u := by
      intro u hu
      have hu' := hready u hu
      rwa [hp i] at hu'
    obtain ⟨u, hu, hsc⟩ := B.safe_columns i a ha' hready'
    refine ⟨u, hu, transportSafeColumn (hp i) (ho i) (hg i) (hs i) hsc⟩
  transition := fun t ht => transportUniformTransition hp ho hg caps hs t B.threshold B.constant (B.transition t ht)
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := by
    intro i sign j h l z hz hready
    dsimp only [transportControlledPacketTests] at hz hready ⊢
    have hroom := congrArg BandRoom.collar (geometry_room_eq (hp i) (hg i) sign j)
    rw [hroom] at hz
    have hready' : B.threshold.Ready (A.test i).path z.re := by rwa [← hp i]
    have hbj := B.background_join i sign j h l z hz hready'
    have hcost : (A.test i).path.joinCost j z.re = (tests i).path.joinCost j z.re := by rw [hp i]
    rw [hcost] at hbj
    exact hbj
  background_fringe := by
    intro i sign j h l z hz hready
    dsimp only [transportControlledPacketTests] at hz hready ⊢
    have hroom := congrArg BandRoom.fringe (geometry_room_eq (hp i) (hg i) sign j)
    rw [hroom] at hz
    have hready' : B.threshold.Ready (A.test i).path z.re := by rwa [← hp i]
    have hbf := B.background_fringe i sign j h l z hz hready'
    have hscale := geometry_determination_scale_eq (hp i) (hg i) sign j z
    have hscale' : (((A.test i).geometry.determination sign j).scale j z).re =
        (((tests i).geometry.determination sign j).scale j z).re := by rw [hscale]
    rw [hscale'] at hbf
    exact hbf
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j a ha word hword dir =>
    transportSourceDecomposition (hp i) (ho i) (hg i) (hs i) a word dir B.threshold (B.sources i sign j a ha word hword dir)
  source_count := fun i sign j a ha word hw dir => B.source_count i sign j a ha word hw dir
  source_precision := fun i sign j a ha word hw dir q => B.source_precision i sign j a ha word hw dir q
  source_prefactor := fun i sign j a ha word hw dir q => B.source_prefactor i sign j a ha word hw dir q
  source_cost_lower := fun i sign j a ha word hw dir q => B.source_cost_lower i sign j a ha word hw dir q






/-- The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57.
The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
def PacketSourceIndex.toOld
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    {hp : ∀ i, (tests i).path = (A.test i).path}
    {ho : ∀ i, (tests i).ordinary = (A.test i).ordinary}
    {hg : ∀ i, HEq (tests i).geometry (A.test i).geometry}
    {caps : FamilyCapControl tests}
    {hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (transportUniformPacketBounds hp ho hg caps hs B)) :
    PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom
  requested := s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

/-- An active point of a transported source is active for the original source.
See 03-separation.tex:174–205,1380–1392 and 04-calculus.tex:407–429. -/
lemma packetSourceIndex_active_subset
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    {hp : ∀ i, (tests i).path = (A.test i).path}
    {ho : ∀ i, (tests i).ordinary = (A.test i).ordinary}
    {hg : ∀ i, HEq (tests i).geometry (A.test i).geometry}
    {caps : FamilyCapControl tests}
    {hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (transportUniformPacketBounds hp ho hg caps hs B)) :
    s.active ⊆ s.toOld.active :=
  fun _ hz => ⟨sourceRegion_backstep (hp s.member) (hg s.member) (hs s.member) hz.1, hz.2⟩

/-- Transport the same source data along identical paths and geometry.
Choose the normalization and join reserve before the numerical loss level,
then retain the original event witnesses, active sets, costs and readiness.
Source: 03-separation.tex:91–112,1335–1374; 04-calculus.tex:34–42.
The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
noncomputable def transportDifferentiatedPacketBounds
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    (hp : ∀ i, (tests i).path = (A.test i).path)
    (ho : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hg : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests)
    (hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds (transportControlledPacketTests A tests hp ho hg caps)
      (fun i => transportPacketEvaluation (hp i) (ho i) (hg i) (E i)) where
  toUniformPacketBounds := transportUniformPacketBounds hp ho hg caps hs B.toUniformPacketBounds
  fixedSourceLossData := {
    normalization := fun i sign r hr =>
      have hroom := congrArg BandRoom.domain (geometry_room_eq (hp i) (hg i) sign r.band)
      transportFormulaEvaluation (hp i) (ho i) (hg i) (E i)
        (PacketFormula.normalization sign r.band r.exponent)
        ((A.test i).geometry.room sign r.band).domain
        (((tests i).geometry.room sign r.band).domain)
        hroom
        (B.normalization i sign r hr)
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := B.joinReserve
    joinReserve_positive := B.joinReserve_positive
    joinReserve_lt_one := B.joinReserve_lt_one
    join_precision_room := by
      intro s j hjoin
      dsimp only [PacketSourceIndex.toOld, transportControlledPacketTests]
      have hconst := geometry_constant_eq (hp s.member) (hg s.member)
      have heps := geometry_epsilon_eq (hp s.member) (hg s.member) j
      have hroom := B.join_precision_room s.toOld j hjoin
      dsimp only [PacketSourceIndex.toOld] at hroom
      rw [hconst, heps]
      exact hroom
  }
  sourceLossEvent := by
    intro epsilon hε
    obtain ⟨K₀, H₀, hallowed, hlater⟩ := B.sourceLossEvent epsilon hε
    refine ⟨K₀, H₀, hallowed, ?_⟩
    intro K H hK₀ hH₀
    obtain ⟨hKnn, hrest⟩ := hlater K H hK₀ hH₀
    refine ⟨hKnn, ?_⟩
    intro hcmp
    have hNum := hrest hcmp
    exact {
      cost_large := fun s z hz hready => by
        dsimp only [transportControlledPacketTests] at hready
        have hz_old : z ∈ s.toOld.active := packetSourceIndex_active_subset s hz
        have hready_old : H.Ready (A.test s.member).path z.re := by
          rw [hp s.member] at hready
          exact hready
        exact hNum.cost_large s.toOld z hz_old hready_old
      cutoff_raw_loss := fun s hjoin sign α word hword z hz hready hdem hzdom => by
        dsimp only [transportControlledPacketTests] at hready
        have hz_old : z ∈ s.toOld.active := packetSourceIndex_active_subset s hz
        have hready_old : H.Ready (A.test s.member).path z.re := by
          rw [hp s.member] at hready
          exact hready
        exact hNum.cutoff_raw_loss s.toOld hjoin sign α word hword z hz_old hready_old
          (mainLossDemandAt_backstep (hp s.member) (hg s.member) hdem)
          (PacketEvaluation.lossDomain_mono (E s.member)
            (transportPacketEvaluation (hp s.member) (ho s.member) (hg s.member) (E s.member))
            (fun j => (congrArg BandRoom.belowSide
              (geometry_room_eq (hp s.member) (hg s.member) sign j)).le)
            subset_rfl hzdom)
      cutoff_background_raw_loss := fun s hjoin sign j α l hlabel word hword z hz hready hdem
          hzdom => by
        dsimp only [transportControlledPacketTests] at hready
        have hz_old : z ∈ s.toOld.active := packetSourceIndex_active_subset s hz
        have hready_old : H.Ready (A.test s.member).path z.re := by
          rw [hp s.member] at hready
          exact hready
        exact hNum.cutoff_background_raw_loss s.toOld hjoin sign j α l hlabel word hword z
          hz_old hready_old (backgroundDemandAt_backstep (hp s.member) (hg s.member) hdem) hzdom
      cutoff_background_loss := fun s hjoin l word hword z hz hready => by
        dsimp only [transportControlledPacketTests] at hready
        have hz_old : z ∈ s.toOld.active := packetSourceIndex_active_subset s hz
        have hready_old : H.Ready (A.test s.member).path z.re := by
          rw [hp s.member] at hready
          exact hready
        exact hNum.cutoff_background_loss s.toOld hjoin l word hword z hz_old hready_old
      cutoff_rule_loss := fun s c r hr hd hl cos hc hmech word hword z hz hready => by
        dsimp only [transportControlledPacketTests] at hready
        have hz_old : z ∈ s.toOld.active := packetSourceIndex_active_subset s hz
        have hready_old : H.Ready (A.test s.member).path z.re := by
          rw [hp s.member] at hready
          exact hready
        exact hNum.cutoff_rule_loss s.toOld c r hr hd hl cos hc hmech word hword z hz_old hready_old
      cutoff_normalization_loss := fun s hjoin r hr hband word hword z hz hready => by
        dsimp only [transportControlledPacketTests] at hready
        have hz_old : z ∈ s.toOld.active := packetSourceIndex_active_subset s hz
        have hready_old : H.Ready (A.test s.member).path z.re := by
          rw [hp s.member] at hready
          exact hready
        exact hNum.cutoff_normalization_loss s.toOld hjoin r hr hband word hword z hz_old hready_old
      cutoff_scale_loss := fun s hjoin sign j l hjl z hz hready hroom => by
        dsimp only [transportControlledPacketTests] at hready hroom ⊢
        have hz_old : z ∈ s.toOld.active := packetSourceIndex_active_subset s hz
        have hready_old : H.Ready (A.test s.member).path z.re := by
          rw [hp s.member] at hready
          exact hready
        have hroom_old : z ∈ ((A.test s.member).geometry.room sign j).domain := by
          have h := congrArg BandRoom.domain
            (geometry_room_eq (hp s.member) (hg s.member) sign j)
          exact h ▸ hroom
        have h := hNum.cutoff_scale_loss s.toOld hjoin sign j l hjl z hz_old hready_old hroom_old
        have key : ((tests s.member).geometry.determination sign j).scale l z =
            ((A.test s.member).geometry.determination sign j).scale l z :=
          geometry_determination_any_scale_eq (hp s.member) (hg s.member) sign j l z
        rw [key]
        exact h
      join_normalization_loss := fun s j hjoin r hr hband word hword z hz hready hzcol => by
        dsimp only [transportControlledPacketTests] at hready hzcol ⊢
        have hz_old : z ∈ s.toOld.active := packetSourceIndex_active_subset s hz
        have hready_old : H.Ready (A.test s.member).path z.re := by
          rw [hp s.member] at hready
          exact hready
        have hroom_col := congrArg BandRoom.collar
          (geometry_room_eq (hp s.member) (hg s.member) s.sign j)
        have hzcol' : z ∈ ((A.test s.member).geometry.room s.sign j).collar := by
          rw [← hroom_col]; exact hzcol
        have hloss := hNum.join_normalization_loss s.toOld j hjoin r hr hband word hword z
          hz_old hready_old hzcol'
        dsimp only [PacketSourceIndex.toOld, transportControlledPacketTests] at hloss
        have hscale := geometry_determination_scale_eq (hp s.member) (hg s.member) s.sign j z
        have hscale' : (((A.test s.member).geometry.determination s.sign j).scale j z).re =
            (((tests s.member).geometry.determination s.sign j).scale j z).re := by rw [hscale]
        have hcost : (A.test s.member).path.joinCost j z.re =
            (tests s.member).path.joinCost j z.re := by rw [hp s.member]
        rw [hscale', hcost] at hloss
        exact hloss
      later_join_normalization_loss := fun s j hjoin r hr hlt word hword z hz hready hzdom => by
        dsimp only [transportControlledPacketTests] at hready hzdom ⊢
        have hz_old : z ∈ s.toOld.active := packetSourceIndex_active_subset s hz
        have hready_old : H.Ready (A.test s.member).path z.re := by
          rw [hp s.member] at hready
          exact hready
        have hroom_dom := congrArg BandRoom.domain
          (geometry_room_eq (hp s.member) (hg s.member) s.sign r.band)
        have hzdom' : z ∈ ((A.test s.member).geometry.room s.sign r.band).domain := by
          rw [← hroom_dom]; exact hzdom
        have hloss := hNum.later_join_normalization_loss s.toOld j hjoin r hr hlt word hword z
          hz_old hready_old hzdom'
        dsimp only [PacketSourceIndex.toOld, transportControlledPacketTests] at hloss
        have hcost : (A.test s.member).path.joinCost j z.re =
            (tests s.member).path.joinCost j z.re := by rw [hp s.member]
        rw [hcost] at hloss
        exact hloss
      join_factor_loss := fun s j hjoin z hz hready => by
        dsimp only [transportControlledPacketTests] at hready ⊢
        have hz_old : z ∈ s.toOld.active := packetSourceIndex_active_subset s hz
        have hready_old : H.Ready (A.test s.member).path z.re := by
          rw [hp s.member] at hready
          exact hready
        have h := hNum.join_factor_loss s.toOld j hjoin z hz_old hready_old
        dsimp only [PacketSourceIndex.toOld] at h
        have hroom : ∀ sign l, z ∈ ((tests s.member).geometry.room sign l).domain →
            z ∈ ((A.test s.member).geometry.room sign l).domain := fun sign l hz' =>
          (congrArg BandRoom.domain (geometry_room_eq (hp s.member) (hg s.member) sign l)) ▸ hz'
        have hcost : (A.test s.member).path.joinCost j z.re =
            (tests s.member).path.joinCost j z.re := by rw [hp s.member]
        show JoinFactorsBoundedAt _ _ s.member j z
          (epsilon * (tests s.member).path.joinCost j z.re + K)
        rw [← hcost]
        refine ⟨fun sign l α hjl hα word hw hzr hd =>
            h.1 sign l α hjl (mainDemandAt_backstep (hp s.member) (hg s.member) hα) word hw
              (hroom sign l hzr) hd,
          fun sign l α l' hjl hl word hw hzr hd hdom =>
            h.2.1 sign l α l' hjl hl word hw (hroom sign l hzr)
              (backgroundDemandAt_backstep (hp s.member) (hg s.member) hd) hdom,
          fun sign l l' hjl word hw hzr =>
            h.2.2.1 sign l l' hjl word hw (hroom sign l hzr),
          fun sign l l' hjl hll hzr => ?_⟩
        have key : ((tests s.member).geometry.determination sign l).scale l' z =
            ((A.test s.member).geometry.determination sign l).scale l' z :=
          geometry_determination_any_scale_eq (hp s.member) (hg s.member) sign l l' z
        show |(((tests s.member).geometry.determination sign l).scale l' z).re| +
          logPlusNorm (((tests s.member).geometry.determination sign l).scale l' z) ≤ _
        rw [key]
        exact h.2.2.2 sign l l' hjl hll (hroom sign l hzr)
    }
  background_transition := fun l sign j t ht matchAt =>
    transportUniformBackgroundTransition hp ho hg caps hs l sign j t.budget B.threshold B.constant
      (B.background_transition l sign j t ht matchAt)
  background_label_transition := fun l sign j α t ht hα hl =>
    transportUniformBackgroundLabelTransition hp ho hg caps hs l sign j α t.budget B.threshold B.constant
      (B.background_label_transition l sign j α t ht hα hl)
  differentiated_background_join := by
    intro i sign j h l word hword z hz hready
    dsimp only [transportControlledPacketTests] at hz hready ⊢
    have hroom := congrArg BandRoom.collar (geometry_room_eq (hp i) (hg i) sign j)
    have hz' : z ∈ ((A.test i).geometry.room sign j).collar := by rw [← hroom]; exact hz
    have hready' : B.threshold.Ready (A.test i).path z.re := by rwa [← hp i]
    have hdj := B.differentiated_background_join i sign j h l word hword z hz' hready'
    have hcost : (A.test i).path.joinCost j z.re = (tests i).path.joinCost j z.re := by rw [hp i]
    rw [hcost] at hdj
    exact hdj

/-- Copy the controlled family onto the supplied tests. Path, ordinary,
geometry are exact; the request changes only the backstep, and the supplied
window starts no earlier than the original one. Transport evaluations fieldwise along the
input/domain equalities. Copy UniformPacketBounds and then differentiated
fields, converting PacketSource/PacketSourceIndex records fieldwise when
their phantom request/test indices change. Preserve all scalar reserves.
This is a transport of GIVEN bounds, not a new bound or path constructor.
Source: 03-separation.tex:91–112,1335–1374 and 04-calculus.tex:34–42.
The comparison is supplied on the tests with their enlarged backward interval.
Source: 02-flags.tex:288–322,470–487 and 03-separation.tex:91–112.
See 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–53,66–77. -/
theorem backstep_family_bounds
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (backstep : ℝ) (hle : R.backstep ≤ backstep)
    (tests : ι → PacketTest F n b (R.withBackstep backstep hle))
    (path : ∀ i, (tests i).path = (A.test i).path)
    (ordinary : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (geometry : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (anchor : ∀ i, (tests i).workingAnchor = (A.test i).workingAnchor)
    (caps : FamilyCapControl tests)
    (start : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep) :
    ∃ (A' : ControlledPacketTests F b (R.withBackstep backstep hle) ι)
      (E' : ∀ i, PacketEvaluation C (A'.test i))
      (B' : DifferentiatedPacketBounds A' E'),
      A'.test = tests ∧
      (∀ i sign α, (E' i).domain sign α = (E i).domain sign α ∧
        ((E' i).raw sign α).jet = ((E i).raw sign α).jet ∧
        ((E' i).raw sign α).lift = ((E i).raw sign α).lift) ∧
      (∀ i, (E' i).lift = (E i).lift) ∧
      B'.constant = B.constant ∧ B'.threshold = B.threshold ∧
      B'.sourceCount = B.sourceCount ∧ B'.sourcePrecision = B.sourcePrecision ∧
      B'.joinPrecision = B.joinPrecision ∧ B'.fringePrecision = B.fringePrecision ∧
      B'.joinWeight = B.joinWeight := by
  have _ := anchor
  let A' := transportControlledPacketTests A tests path ordinary geometry caps
  let E' : ∀ i, PacketEvaluation C (A'.test i) :=
    fun i => transportPacketEvaluation (path i) (ordinary i) (geometry i) (E i)
  let B' : DifferentiatedPacketBounds A' E' :=
    transportDifferentiatedPacketBounds path ordinary geometry caps start B
  refine ⟨A', E', B', rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i sign α; exact ⟨rfl, rfl, rfl⟩
  · intro i; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end Hilbert16.Blueprint
