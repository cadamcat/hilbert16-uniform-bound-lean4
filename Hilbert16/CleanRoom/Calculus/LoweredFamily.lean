import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.LoweredTests
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TaylorReferenceBackground
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.PackageProofs.PathEstimates.Construction.TaylorPoly
import Hilbert16.RequestRooms.AngularRooms
/-! # A controlled family with the side powers below an outer one

Every member of a controlled family whose side power exceeds an outer one is replaced by its test of side power two.
The new tests keep the free paths, the marks, the real backgrounds and the ordinary functions, and their rooms lie
in the rooms of the old ones; all controls pass to them. They are the evaluation tests of the family in a chart.
Source: `02-flags.tex:338–364,581–697,729–774`; `03-separation.tex:91–147`;
`04-calculus.tex:46–77,675–687,729–786,795–812`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.PackageProofs.PathEstimates
open scoped Topology ContDiff

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- A test keeps the real path data of a member, and its rooms lie in the rooms of the member.
Source: `02-flags.tex:289–336,581–634`; `04-calculus.tex:46–77,795–812`. -/
structure KeepsMember (A : ControlledPacketTests F b R ι) (i : ι) (T : PacketTest F n b R) : Prop where
  free_log : T.path.freeLog = (A.test i).path.freeLog
  anchor : T.path.anchor = (A.test i).path.anchor
  marks : T.path.uncappedAnchor = (A.test i).path.uncappedAnchor
  background : T.path.referenceBackground = (A.test i).path.referenceBackground
  reference : T.path.referenceLog = (A.test i).path.referenceLog
  evaluate : ∀ e : RateExpression m, e.eval T.path = e.eval (A.test i).path
  rules : FollowsFreeRules T.path
  ordinary : T.ordinary = (A.test i).ordinary
  later : (A.test i).workingAnchor - R.backstep ≤ T.workingAnchor - R.backstep
  contained : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
    ∃ sign' j', z ∈ ((A.test i).geometry.room sign' j').domain

theorem KeepsMember.refl (A : ControlledPacketTests F b R ι) (i : ι) : KeepsMember A i (A.test i) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, A.free_rules i, rfl, le_rfl, fun sign j _ h => ⟨sign, j, h⟩⟩

theorem LoweredTest.keeps {A : ControlledPacketTests F b R ι} {i : ι} {p : AngularParameters m} {K : ℝ} {power : ℕ}
    {error : VanishingModulus} {s : ℝ} {T : PacketTest F n b R} (h : LoweredTest A i p K power error s T)
    (cut : (A.test i).workingAnchor - R.backstep ≤ s) : KeepsMember A i T := by
  refine ⟨by rw [h.path]; rfl, by rw [h.path]; rfl, by rw [h.path]; rfl, by rw [h.path]; rfl, by rw [h.path]; rfl,
    fun e => ?_, by rw [h.path]; exact A.free_rules i, h.ordinary, ?_, fun sign j z hz => (h.contained sign j z hz).2⟩
  · rw [h.path]
    induction e with
    | constant c => rfl
    | logarithm j => rfl
    | scale j => rfl
    | speed j => rfl
    | add a b ha hb => simp only [RateExpression.eval, ha, hb]
    | mul a b ha hb => simp only [RateExpression.eval, ha, hb]
    | inv a ha => simp only [RateExpression.eval, ha]
    | exp a ha => simp only [RateExpression.eval, ha]
    | log a ha => simp only [RateExpression.eval, ha]
    | sinceAnchor => rfl
  · rw [← T.geometry_backstep, h.start]
    exact cut

/-- The derivatives of the ordinary functions are bounded at the points of the rooms of height at most one.
Source: `04-calculus.tex:46–57,745–784`. -/
theorem ordinary_deriv_bound (A : ControlledPacketTests F b R ι) :
    ∃ D : ℝ, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1 →
      ‖deriv (A.test i).ordinary.value z‖ ≤ D := by
  obtain ⟨K, K0, taylor⟩ := A.ordinary_derivative_taylor
  let M := max K A.commonBound
  have KM : K ≤ M := le_max_left _ _
  have M0 : 0 ≤ M := K0.trans KM
  refine ⟨3 * M, fun i sign j z hz low => ?_⟩
  let O := (A.test i).ordinary
  have cut := (A.test i).cut_lt_re_of_mem_room hz
  have inside := ((A.test i).room_ordinary_range hz).1
  have real : ((z.re : ℝ) : ℂ) ∈ O.domain := by
    refine A.ordinary_forward_strip i _ ?_ (by simpa using cut.le) (by simpa using O.halfWidth_positive)
    rw [(A.test i).geometry_backstep]
    simpa using cut
  have identity : ((z.re : ℝ) : ℂ) + Complex.I * ((z.im : ℝ) : ℂ) = z := by apply Complex.ext <;> simp
  have dv : HasDerivAt O.value (deriv O.value z) z := (O.holomorphic z inside).differentiableAt.hasDerivAt
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
  obtain ⟨jets, comparison⟩ := taylor i sign j l z.re z.im (by rw [identity]; exact hz)
  have near := comparison 1 1 (le_max_left _ _) le_rfl le_rfl
  have line : HasDerivAt (fun y : ℝ => ((z.re : ℝ) : ℂ) + Complex.I * (y : ℂ)) Complex.I z.im := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := z.im)).const_mul Complex.I).const_add ((z.re : ℝ) : ℂ)
  have component : HasDerivAt (fun w => O.value w l) (deriv O.value z l)
      (((z.re : ℝ) : ℂ) + Complex.I * ((z.im : ℝ) : ℂ)) := by rw [identity]; exact hasDerivAt_pi.mp dv l
  have vertical : realJet 1 (fun y : ℝ => O.value ((z.re : ℂ) + Complex.I * y) l) z.im =
      deriv O.value z l * Complex.I := by
    simp only [realJet, Function.iterate_one]
    exact (component.scomp_of_eq z.im line rfl).deriv.trans (by rw [smul_eq_mul, mul_comm])
  have centre : ‖realJet 1 (realTaylor 1 (fun x => (O.real_reference x l : ℂ)) z.re) z.im‖ ≤ ((1 : ℕ) + 1) * M := by
    refine norm_realJet_realTaylor_le 1 _ z.re 1 low fun h small => ?_
    rcases Nat.eq_zero_or_pos h with rfl | positive
    · exact (A.ordinary_jet_bound i l 0 (Nat.zero_le _) z.re real cut.le).trans (le_max_right _ _)
    · exact (jets h positive (small.trans (le_max_left _ _))).trans KM
  have size : ‖deriv O.value z l‖ = ‖deriv O.value z l * Complex.I‖ := by
    rw [norm_mul, Complex.norm_I, mul_one]
  rw [size, ← vertical]
  have total := norm_add_le
    (realJet 1 (fun y : ℝ => O.value ((z.re : ℂ) + Complex.I * y) l) z.im -
      realJet 1 (realTaylor 1 (fun x => (O.real_reference x l : ℂ)) z.re) z.im)
    (realJet 1 (realTaylor 1 (fun x => (O.real_reference x l : ℂ)) z.re) z.im)
  rw [sub_add_cancel] at total
  have height : K * |z.im| ^ (1 + 1 - 1) ≤ M := by
    have : K * |z.im| ^ (1 + 1 - 1) ≤ K * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) low) K0
    linarith
  push_cast at centre
  linarith [near.trans height]

/-- The multiplier of the constant in an ordinary room growth bound is nonnegative. -/
theorem ordinaryRoomGrowthFactor_nonneg {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) : 0 ≤ ((G.determination sign j).scale j z).re + P.enteringExceptional j := by
  have L := G.reference_positive sign j j z.re hz.1
  have scale : 0 ≤ P.scale j z.re / (1 + P.referenceLog j z.re) ^ G.bufferPower :=
    div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
  refine add_nonneg (scale.trans (G.retained_buffer sign j j z le_rfl hz)) ?_
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · cases h : P.uncappedAnchor ⟨j.val - 1, by omega⟩ with
    | none => simp [FreePath.exceptional, h]
    | some x =>
      have hx := P.uncapped_positive ⟨j.val - 1, by omega⟩ x h
      simpa [FreePath.exceptional, h] using (Real.log_nonneg (by linarith))
  · exact le_rfl

/-- The members of a controlled family and its tests of side power two form a controlled family with the same
threshold. Source: `02-flags.tex:338–364,581–697`; `04-calculus.tex:46–77,705–711,745–786`. -/
theorem exists_familyOfLowered (A : ControlledPacketTests F b R ι) {p : AngularParameters m} {K : ℝ} {power : ℕ}
    {error : VanishingModulus} (T : ι → PacketTest F n b R)
    (each : ∀ i, T i = A.test i ∨
      ∃ s, (A.test i).workingAnchor - R.backstep ≤ s ∧ LoweredTest A i p K power error s (T i)) :
    ∃ B : ControlledPacketTests F b R ι, B.test = T ∧ B.threshold = A.threshold ∧ (∀ i, KeepsMember A i (T i)) ∧
      ∀ M, Nonempty (OrdinaryTaylorControl A M) → Nonempty (OrdinaryTaylorControl B M) := by
  classical
  have keeps (i : ι) : KeepsMember A i (T i) := by
    rcases each i with same | ⟨s, cut, low⟩
    · rw [same]; exact KeepsMember.refl A i
    · exact low.keeps cut
  have after (i : ι) {u : ℝ} (cut : (T i).workingAnchor - R.backstep ≤ u) :
      (A.test i).workingAnchor - R.backstep ≤ u := (keeps i).later.trans cut
  have M0 := A.commonBound_positive
  have controls (i : ι) (sign : Bool) (j l : Fin m) : ∃ B : ControlledBackground R.taylorOrder,
      ((T i).geometry.room sign j).domain ⊆ B.domain ∧
      EqOn B.value (fun z => ((T i).geometry.determination sign j).background z l) ((T i).geometry.room sign j).domain ∧
      (∀ u, B.reference u = ((T i).path.referenceBackground u l : ℂ)) ∧ B.constant ≤ A.commonBound := by
    rw [(keeps i).background]
    rcases each i with same | ⟨s, cut, low⟩
    · rw [same]
      exact ⟨A.backgroundControl i sign j l,
        fun z hz => A.background_domain i sign j l ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩,
        A.background_value i sign j l, A.background_reference i sign j l, A.background_bound i sign j l⟩
    · refine ⟨ControlledBackground.ofReferenceTaylor R.taylorOrder
        (fun t => ((A.test i).path.referenceBackground t l : ℂ))
        (Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp (A.test i).path.referenceBackground_smooth l))
        (D := {z | (A.test i).workingAnchor - R.backstep < z.re}) (isOpen_lt continuous_const Complex.continuous_re)
        A.commonBound M0 (fun a small u hu => ?_), fun z hz => ?_, fun z _ => (low.background sign j z l).symm,
        fun _ => rfl, le_rfl⟩
      · obtain ⟨v, hv⟩ := hu
        exact reference_jet_le A i (by simpa using hv) l small
      · obtain ⟨sign', j', old⟩ := (keeps i).contained sign j z hz
        exact (A.test i).cut_lt_re_of_mem_room old
  choose background inBackground sameBackground referenceBackground smallBackground using controls
  obtain ⟨K₁, growth⟩ := A.ordinary_room_growth
  obtain ⟨D, slope⟩ := ordinary_deriv_bound A
  obtain ⟨K₂, grown⟩ := OrdinaryRoomGrowth.of_deriv_bound
    (fun x : {i // ∃ s, LoweredTest A i p K power error s (T i)} => T x.1) A.threshold 8
    (fun x => x.2.choose_spec.buffer_eq.le) D (fun x sign j z hz _ _ => by
      obtain ⟨low, sign', j', old⟩ := x.2.choose_spec.contained sign j z hz
      rw [x.2.choose_spec.ordinary]
      exact slope x.1 sign' j' z old low)
  let total : VanishingModulus := {
    value := fun u => A.geometry_error.value u + error.value u
    nonnegative := fun u => add_nonneg (A.geometry_error.nonnegative u) (error.nonnegative u)
    tends_zero := by simpa only [add_zero] using A.geometry_error.tends_zero.add error.tends_zero }
  have ready (i : ι) {u : ℝ} (h : A.threshold.Ready (T i).path u) : A.threshold.Ready (A.test i).path u :=
    fun e he => by rw [← (keeps i).evaluate]; exact h e he
  let B : ControlledPacketTests F b R ι := { A with
    test := T
    ordinary_forward_strip := fun i z past cut width => by
      rw [(keeps i).ordinary] at width ⊢
      refine A.ordinary_forward_strip i z ?_ (after i cut) width
      rw [(T i).geometry_backstep] at past
      rw [(A.test i).geometry_backstep]
      exact (keeps i).later.trans_lt past
    ordinary_room_width := fun i sign j z hz => by
      obtain ⟨sign', j', old⟩ := (keeps i).contained sign j z hz
      rw [(keeps i).ordinary]
      exact A.ordinary_room_width i sign' j' z old
    start_floor := fun i sign j positive => by
      rw [(keeps i).anchor, (T i).geometry.common_start sign j, (T i).geometry_backstep]
      refine (A.start_floor i sign j positive).trans ?_
      rw [(A.test i).geometry.common_start sign j, (A.test i).geometry_backstep]
      exact (keeps i).later
    anchor_floor := fun i => by rw [(keeps i).anchor]; exact A.anchor_floor i
    polylogBound := max A.polylogBound power
    polylog_bound := fun i => by
      rcases each i with same | ⟨s, _, low⟩
      · rw [same]; exact (A.polylog_bound i).trans (le_max_left _ _)
      · exact low.power_le.trans (le_max_right _ _)
    bufferBound := max A.bufferBound 8
    buffer_bound := fun i => by
      rcases each i with same | ⟨s, _, low⟩
      · rw [same]; exact (A.buffer_bound i).trans (le_max_left _ _)
      · exact low.buffer_eq.le.trans (le_max_right _ _)
    free_rules := fun i => (keeps i).rules
    cap_control := capControl_of_free A.cap_control T id
      (fun i l => congrFun (keeps i).reference (F.freeNode l)) (fun i => (keeps i).later)
    commonBound := max A.commonBound K
    commonBound_positive := M0.trans_le (le_max_left _ _)
    comparisons_diverge := fun i e he => by rw [(keeps i).evaluate]; exact A.comparisons_diverge i e he
    ordinary_jet_bound := fun i j a small u domain cut => by
      rw [(keeps i).ordinary] at domain ⊢
      exact (A.ordinary_jet_bound i j a small u domain (after i cut)).trans (le_max_left _ _)
    positive_jet_small := fun L i j a positive small u domain cut near => by
      rw [(keeps i).ordinary] at domain ⊢
      rw [(keeps i).anchor] at near
      exact A.positive_jet_small L i j a positive small u domain (after i cut) near
    backgroundControl := background
    background_domain := fun i sign j l z hz => inBackground i sign j l hz.1
    background_value := fun i sign j l => sameBackground i sign j l
    background_reference := fun i sign j l u => referenceBackground i sign j l u
    background_bound := fun i sign j l => (smallBackground i sign j l).trans (le_max_left _ _)
    geometry_bound := fun i => by
      rcases each i with same | ⟨s, _, low⟩
      · rw [same]; exact (A.geometry_bound i).trans (le_max_left _ _)
      · exact low.constant_le.trans (le_max_right _ _)
    geometry_error := total
    geometry_error_bound := fun i u cut => by
      change _ ≤ A.geometry_error.value u + error.value u
      rcases each i with same | ⟨s, _, low⟩
      · rw [same]
        exact (A.geometry_error_bound i u (after i cut)).trans (le_add_of_nonneg_right (error.nonnegative u))
      · rw [low.error_eq]
        exact le_add_of_nonneg_left (A.geometry_error.nonnegative u)
    individual_return := fun W openW inside i => by
      rw [(keeps i).ordinary]; exact A.individual_return W openW inside i
    ordinary_room_growth := by
      refine ⟨max K₁ K₂, fun i sign j z hz cut paid => ?_⟩
      have positive := ordinaryRoomGrowthFactor_nonneg (T i).geometry hz
      rcases each i with same | ⟨s, cutS, low⟩
      · have h := growth i sign j z (same ▸ hz) (after i cut) (ready i paid)
        rw [same] at positive ⊢
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) positive)
      · exact (grown ⟨i, s, low⟩ sign j z hz cut paid).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) positive)
    ordinary_room_drift := by
      obtain ⟨L, drift⟩ := A.ordinary_room_drift
      refine ⟨L, fun i sign j z hz cut low => ?_⟩
      obtain ⟨sign', j', old⟩ := (keeps i).contained sign j z hz
      rw [(keeps i).ordinary]
      exact drift i sign' j' z old (after i cut) low
    ordinary_derivative_taylor := by
      obtain ⟨L, L0, taylor⟩ := A.ordinary_derivative_taylor
      refine ⟨L, L0, fun i sign j l u v hz => ?_⟩
      obtain ⟨sign', j', old⟩ := (keeps i).contained sign j _ hz
      have h := taylor i sign' j' l u v old
      simp only [(keeps i).ordinary]
      exact h }
  refine ⟨B, rfl, rfl, keeps, ?_⟩
  rintro M ⟨O⟩
  exact ⟨{
    constant := O.constant
    constant_positive := O.constant_positive
    smallJets := O.smallJets
    real_jet_bound := fun i j a small u domain cut => by
      change (u : ℂ) ∈ (T i).ordinary.domain at domain
      change ‖realJet a (fun v => ((T i).ordinary.real_reference v j : ℂ)) u‖ ≤ _
      rw [(keeps i).ordinary] at domain ⊢
      exact O.real_jet_bound i j a small u domain (after i cut)
    positive_jet_small := fun L i j a positive small u domain cut near => by
      change (u : ℂ) ∈ (T i).ordinary.domain at domain
      change |u - (T i).path.anchor| ≤ L at near
      change ‖realJet a (fun v => ((T i).ordinary.real_reference v j : ℂ)) u‖ ≤ _
      rw [(keeps i).ordinary] at domain ⊢
      rw [(keeps i).anchor] at near
      exact O.positive_jet_small L i j a positive small u domain (after i cut) near
    comparison := fun i sign band j u v hz cut => by
      obtain ⟨sign', j', old⟩ := (keeps i).contained sign band _ hz
      change ‖(T i).ordinary.value _ j - realTaylor M (fun w => ((T i).ordinary.real_reference w j : ℂ)) u v‖ ≤ _
      rw [(keeps i).ordinary]
      exact O.comparison i sign' j' j u v old (after i cut) }⟩

/-- Every controlled tuned family in common angular rooms has a second family with the same paths, real backgrounds
and ordinary functions whose side powers are at most a given outer one. Its members start before every column which
pays one common threshold. Source: `02-flags.tex:581–697,729–774,793–835`; `03-separation.tex:91–147`;
`04-calculus.tex:46–77,675–687,795–812`. -/
theorem controlledFamily_loweredFamily (anchors : PacketRegimeWitness C) (A : ControlledPacketTests F b R ι)
    (order : 2 ≤ R.jetOrder) (taylor : 7 ≤ R.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (A.test i).path) {p : AngularParameters m}
    (angular : ∀ i, (A.test i).InAngularRoomsAt p) {outer : ℝ} (outer2 : 2 < outer) :
    ∃ (H : RateThreshold m) (B : ControlledPacketTests F b R ι), CommonFar A H ∧
      (∀ i, KeepsMember A i (B.test i)) ∧ (∀ i, (B.test i).InAngularRoomsAt p) ∧
      (∀ i, (B.test i).geometry.sidePower ≤ outer) ∧ (∀ i, TunedFreeRules (B.test i).path) ∧
      B.threshold = A.threshold ∧
      (∀ M, Nonempty (OrdinaryTaylorControl A M) → Nonempty (OrdinaryTaylorControl B M)) ∧
      ∀ i u, (A.test i).workingAnchor - R.backstep ≤ u → H.Ready (A.test i).path u →
        (B.test i).workingAnchor - R.backstep ≤ u := by
  classical
  obtain ⟨H₀, K, power, error, common₀, lowered⟩ :=
    controlledFamily_loweredTests anchors A order taylor tuned angular outer2
  obtain ⟨H, common, columns⟩ := common₀.first_persistent_column
  choose s cut _ first later using columns
  have member (i : ι) : ∃ T : PacketTest F n b R, (T = A.test i ∧ (A.test i).geometry.sidePower ≤ outer) ∨
      LoweredTest A i p K power error (s i) T := by
    rcases le_or_gt (A.test i).geometry.sidePower outer with le | gt
    · exact ⟨A.test i, .inl ⟨rfl, le⟩⟩
    · obtain ⟨T, low⟩ := lowered i (s i) (cut i) (fun u hu => (later i u hu.le).2) gt
      exact ⟨T, .inr low⟩
  choose T each using member
  obtain ⟨B, tests, threshold, keeps, controls⟩ := exists_familyOfLowered A (p := p) (K := K) (power := power)
    (error := error) T fun i => (each i).imp And.left fun low => ⟨s i, cut i, low⟩
  subst tests
  refine ⟨H, B, common, keeps, fun i => ?_, fun i => ?_, fun i => ?_, threshold, controls, fun i u after ready => ?_⟩
  · rcases each i with ⟨same, _⟩ | low
    · rw [same]; exact angular i
    · exact low.angular
  · rcases each i with ⟨same, le⟩ | low
    · rw [same]; exact le
    · rw [low.side_power]; exact outer2.le
  · have k := keeps i
    exact (tuned i).of_same_free k.free_log k.anchor (fun l => congrFun k.marks _) fun l => congrFun k.reference _
  · rcases each i with ⟨same, _⟩ | low
    · rw [same]; exact after
    · rw [← (B.test i).geometry_backstep, low.start]
      exact first i u after ready

/-- A family which keeps the paths and real backgrounds of the reference family, and which starts before every ready
column, evaluates the reference family in every chart.
Source: `04-calculus.tex:46–77,675–687,795–812,839–855`. -/
def evaluationFamilyOfKeeps {q : ℕ} {Tag' : Type} {u : Space q} {P : OrdinaryImplicitProblem Tag' F n q b u}
    {system : RealSquarePacketSystem P} {room : PacketRealImplicitRoom system}
    {branch : RealOrdinaryBranch room.problem} (A B : ControlledPacketTests F b R ι)
    (keeps : ∀ i, KeepsMember A i (B.test i)) (threshold : B.threshold = A.threshold)
    (oldSource : Set (Space (n + k))) (oldFree : Set (Space k)) (far : RateThreshold m)
    (starts : ∀ i u, (A.test i).workingAnchor - R.backstep ≤ u → far.Ready (A.test i).path u →
      (B.test i).workingAnchor - R.backstep ≤ u) : GraphEvaluationFamily oldSource oldFree A far where
  actual := B
  free_log_eq i z _ := by rw [(keeps i).free_log]
  ordinary_eq i := (keeps i).ordinary
  free_anchor_eq i := (keeps i).anchor
  uncapped_anchor_eq i := (keeps i).marks
  anchor_le i := by linarith [(keeps i).later]
  real_background_eq i t _ _ := by rw [(keeps i).background]
  ready i z target := by
    refine ⟨starts i z.re target.1.1 target.1.2.2, fun e he shape => ?_, fun e he => ?_⟩
    · rw [(keeps i).evaluate]
      exact target.1.2.1 e (threshold ▸ he) shape
    · rw [(keeps i).evaluate]
      exact target.1.2.2 e he

#print axioms controlledFamily_loweredFamily

end Hilbert16.CleanRoom
