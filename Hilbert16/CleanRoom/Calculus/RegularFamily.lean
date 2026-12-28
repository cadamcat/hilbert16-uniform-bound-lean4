import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EarlierAnchor
import Hilbert16.CleanRoom.Calculus.HolomorphicDetermination
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.RegularBlocks
import Hilbert16.CleanRoom.Calculus.RegularContours
import Hilbert16.CleanRoom.Calculus.RegularPathEstimates
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagPaths.ExplicitFamilyCaps
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.OneRateLayers.PathSupply.Pending.StandardThreshold
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
import Hilbert16.OneRateLayers.Pending.FlagLogDependent
import Hilbert16.OneRateLayers.Pending.FlagLogFree
import Hilbert16.RequestRooms.AngularRooms
/-! # The controlled family of a regular sequence

A regular sequence has explicit paths through its late values. With zero backgrounds they have uniform
estimates and contours, and with constant ordinary tests they form a controlled family in angular rooms,
whose cuts lie at the prescribed distance before the anchors. Every common far threshold is ready on the
full range of all late members.
Source: `02-flags.tex:288–350,366–407,581–727`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagPaths

open Hilbert16.Blueprint Hilbert16.Blueprint.FamilyCapControl
open Set Filter
open scoped Topology

section Cap

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {T : ι → PacketTest F n b R}
  {A : FlagSequence F} {B : ℝ} {X : ExplicitFlagPaths A B} {q : ι → ℕ}

open private explicit_pair from Hilbert16.FlagPaths.ExplicitFamilyCaps

/-- The selected tests follow a reindexing of an explicit construction.
The ordinary determinations may vary. Every free path has already started
at the left endpoint of the prescribed interval.
Source: 02-flags.tex:288–322,470–493, 03-separation.tex:91–112 and
04-calculus.tex:46–57,785–786. -/
theorem RegularBlocks.capControl (sat : RegularBlocks A) (X : ExplicitFlagPaths A B)
    (T : ι → PacketTest F n b R) (q : ι → ℕ)
    (same : ∀ i, (T i).path.freeLog = (X.path (q i)).freeLog)
    (early : ∀ i, (X.path (q i)).start < (T i).workingAnchor - R.backstep) :
    FamilyCapControl T := by
  refine of_gt fun d e j next lt lead run => ?_
  obtain ⟨c, rfl⟩ := run j lt.le le_rfl
  have aux : ∀ t : ℕ, ∀ a : Fin m, e ≤ a → a.val + t = (F.freeNode c).val →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ i, (T i).workingAnchor - R.backstep < u →
        (T i).path.referenceLog a u - (T i).path.referenceLog (F.freeNode c) u ≤
          ε * Real.exp ((T i).path.referenceLog (F.freeNode c) u) ∧
        (T i).path.rate a u - (T i).path.rate (F.freeNode c) u ≤
          ε * Real.exp ((T i).path.referenceLog (F.freeNode c) u) * (T i).path.rate (F.freeNode c) u := by
    intro t
    induction t with
    | zero =>
      intro a _ h ε pos
      have eq : a = F.freeNode c := Fin.ext (by omega)
      refine Eventually.of_forall fun u i hu => ?_
      have rate := (T i).geometry.rates_positive true (F.freeNode c) u
        (((T i).geometry.common_start true _).trans_lt ((T i).geometry_backstep.trans_lt hu))
      rw [eq, sub_self, sub_self]
      constructor <;> positivity
    | succ t ih =>
      intro a ha h ε pos
      have ac : a < F.freeNode c := Fin.lt_def.mpr (by omega)
      let b' : Fin m := ⟨a.val + 1, by omega⟩
      have hb : b'.val = a.val + 1 := rfl
      have eb : e ≤ b' := ha.trans (Fin.le_def.mpr (by omega))
      have bc : b' ≤ F.freeNode c := Fin.le_def.mpr (by omega)
      obtain ⟨l, hl⟩ := run a ha ac.le
      obtain ⟨r, hr⟩ := run b' eb bc
      have link : (F.freeNode r).val = (F.freeNode l).val + 1 := by rw [hl, hr, hb]
      have owner := RegularBlocks.capOwner_of_between sat lead.1 next (run e le_rfl lt.le) lead
        (show d < F.freeNode l by rw [hl]; exact lt_of_lt_of_le (Fin.lt_def.mpr (by omega)) ha)
        (by rwa [hl])
      have step := explicit_pair same early link owner (half_pos pos)
      rw [hl, hr] at step
      filter_upwards [step, ih b' eb (by omega) _ (half_pos pos)] with u left right
      intro i hu
      obtain ⟨vl, dl⟩ := left i hu
      obtain ⟨vr, dr⟩ := right i hu
      constructor
      · linarith only [vl, vr]
      · linarith only [dl, dr]
  intro ε pos
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (aux ((F.freeNode c).val - e.val) e le_rfl (by rw [Fin.lt_def] at lt; omega) ε pos)
  exact ⟨U, fun i u hu => hU u hu i⟩


end Cap

section Family

open Hilbert16.CleanRoom Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {m n k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}

open private flagLogIterate_analyticAt from Hilbert16.CleanRoom.Calculus.HolomorphicDetermination

/-- The determination of an entire free path with zero backgrounds.
Source: `02-flags.tex:338–364`. -/
def zeroDetermination (P : FreePath F) (whole : P.domain = univ) : BandDetermination P where
  domain := univ
  domain_open := isOpen_univ
  background := fun _ _ => 0
  background_smooth := contDiffOn_const
  logarithm := fun i z => flagLogVector F (fun _ => 0) (P.freeLog z) i
  logarithm_smooth := fun i => by
    have logs : AnalyticOnNhd ℂ (fun z => flagLogVector F (fun _ => 0) (P.freeLog z) i) univ :=
      fun z _ => flagLogIterate_analyticAt P (g := fun _ _ => 0) m i (whole ▸ mem_univ z) analyticAt_const
    exact (logs.contDiffOn isOpen_univ.uniqueDiffOn).restrict_scalars ℝ
  free_identity := fun z _ i => flagLogVector_free F _ _ i
  dependency_identity := fun z _ _ hi => flagLogVector_dependent F _ _ hi

/-- Explicit paths carry entire determinations with zero backgrounds of every order.
Source: `02-flags.tex:338–364`. -/
theorem exists_zeroVariation (X : ExplicitFlagPaths A B) (tuned : ∀ q, CleanRoom.TunedFreeRules (X.path q)) (J : ℕ) :
    ∃ V : ControlledPathVariations X J, V.width = 4 ∧
      (∀ q, CleanRoom.TunedFreeRules (V.path q)) ∧
      (∀ q l, (V.path q).referenceLog (F.freeNode l) = (X.path q).referenceLog (F.freeNode l)) ∧
      (∀ q u, (V.path q).referenceBackground u = fun _ => 0) ∧
      ∀ q σ j z l, (V.determination q σ j).background z l = 0 := by
  let Q (q : ℕ) : FreePath F := FreePath.withReferenceBackground
    (FreePath.entireContinuation (X.path q) (tuned q).follows) (fun _ _ => 0) contDiff_const
  have real (q : ℕ) (l : Fin k) : (Q q).referenceLog (F.freeNode l) = (X.path q).referenceLog (F.freeNode l) :=
    FreePath.withReferenceBackground_log_eq _ _ contDiff_const (mem_range_self l)
  refine ⟨{
    path := Q
    same_free := fun _ => rfl
    same_anchor := fun _ => rfl
    same_exceptional := fun _ => rfl
    backstep := X.backstep
    first := 0
    width := 4
    width_large := le_rfl
    constant := 1
    constant_positive := zero_lt_one
    determination := fun q _ _ => zeroDetermination (Q q) rfl
    background := fun _ _ _ _ => zeroControlledBackground J
    path_domain := fun _ _ _ => subset_univ _
    domain := fun _ _ _ _ => subset_univ _
    background_domain := fun _ _ _ _ _ => subset_univ _
    current_background := fun _ _ _ _ _ _ _ => rfl
    real_background := fun _ _ _ _ _ => Complex.ofReal_zero.symm
    background_bound := fun _ _ _ _ => le_rfl
    background_defect := fun _ _ _ _ _ => ⟨0, fun z _ => ?_⟩ }, rfl, fun q => ?_, real, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩
  · have flat : fderiv ℝ (fun _ : ℂ => (0 : ℂ)) z = 0 := by simp
    change ‖fderiv ℝ (fun _ : ℂ => (0 : ℂ)) z 1 + Complex.I * fderiv ℝ (fun _ : ℂ => (0 : ℂ)) z Complex.I‖ ≤ _
    rw [flat]
    simp
  · exact (tuned q).of_same_free rfl rfl (fun _ => rfl) (real q)

/-- The late members of given explicit paths of a regular sequence form a controlled family of tuned paths in angular
rooms, with constant ordinary tests and zero backgrounds. The paths keep their free logarithms, anchors and marks, the
working anchors are the anchors, and every common far threshold is ready on the longer ray of all late members.
Source: `02-flags.tex:288–350,366–407,581–727`; `04-calculus.tex:46–77`. -/
theorem RegularBlocks.exists_familyOn (hA : RegularBlocks A) {b : Space n} (R : PacketRequest m n k b)
    (X : ExplicitFlagPaths A (2 * R.backstep)) (tuned : ∀ q, CleanRoom.TunedFreeRules (X.path q)) :
    ∃ (first : ℕ) (S : ControlledPacketTests F b R ℕ), S.InAngularRooms ∧
      Nonempty (OrdinaryTaylorControl S R.taylorOrder) ∧
      (∀ q, (S.test q).workingAnchor = (S.test q).path.anchor ∧
        (S.test q).path.start < (S.test q).path.anchor - 2 * R.backstep ∧
        (S.test q).path.freeLog = (X.path (q + first)).freeLog ∧ (S.test q).path.anchor = (X.path (q + first)).anchor ∧
        (S.test q).path.uncappedAnchor = (X.path (q + first)).uncappedAnchor ∧
        (∀ l, (S.test q).path.referenceLog (F.freeNode l) = (X.path (q + first)).referenceLog (F.freeNode l)) ∧
        ∀ u, (S.test q).path.referenceBackground u = fun _ => 0) ∧
      ∀ far, CommonFar S far → ∀ᶠ q in atTop, ∀ u, (S.test q).path.anchor - 2 * R.backstep < u →
        far.Ready (S.test q).path u := by
  classical
  have backPositive := R.backstep_positive
  let N := R.jetOrder + R.taylorOrder
  let J := max N 2
  obtain ⟨V, width, tunedV, real, zero, flat⟩ := exists_zeroVariation X tuned J
  obtain ⟨U⟩ := RegularBlocks.uniform_estimates (V := V) hA (le_max_of_le_right (by norm_num) : 1 ≤ J)
    (le_max_right N 2) le_rfl (le_max_left N 2)
  let ceiling (j : Fin m) := min (R.maximumJoinEpsilon j) (1 / 2)
  have ceilingPositive (j : Fin m) : 0 < ceiling j := lt_min (R.maximumJoinEpsilon_positive j) (by norm_num)
  obtain ⟨W, shape⟩ := RegularBlocks.exists_uniformContours U (by linarith) R.minimumSideWeight 2
    R.minimumSideWeight_positive ⟨le_rfl, by norm_num⟩ ceiling ceilingPositive hA (le_max_right N 2)
  -- the rates are large on all late rooms
  have speeds : Tail (startOf V) fun q u => ∀ j : Fin m, 16 ≤ (V.path q).rate j u := Tail.all fun j =>
    RegularBlocks.standardKind_tail_large V hA (le_max_of_le_right (by norm_num)) (e := .speed j)
      (Or.inr (Or.inl ⟨j, rfl⟩)) 16
  obtain ⟨q₁, fast⟩ := speeds
  let first := max W.first q₁
  have afterW (q : ℕ) : W.first ≤ q + first := (le_max_left _ _).trans (Nat.le_add_left _ _)
  have afterFast (q : ℕ) : q₁ ≤ q + first := (le_max_right _ _).trans (Nat.le_add_left _ _)
  let C (q : ℕ) := W.construction (q + first) (afterW q)
  choose G startG det weightG powerG epsG constantG errorG jetG polyG bufferG shrinks sideWidth lowest using
    fun q => AngularGeometry.exists_chartCut (C q).geometry
  have startS (q : ℕ) : (G q).commonStart = (V.path (q + first)).anchor - R.backstep := by
    rw [startG q, (shape _ (afterW q)).1]
    ring
  have order (q : ℕ) : N ≤ (G q).jetOrder := by rw [jetG]; exact (C q).order
  have narrow (q : ℕ) (σ : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ ((G q).room σ j).domain) : |z.im| < 1 / 2 := by
    have inRoom := (C q).broad_range σ j ((shrinks q σ j).2 hz)
    have speed : 16 ≤ (V.path (q + first)).rate j z.re := fast _ (afterFast q) z.re inRoom.1 j
    have thin := inRoom.2
    rw [width] at thin
    refine thin.trans_le ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  let O : StripTests n b ℕ := constantStrips b one_pos fun q => (V.path (q + first)).anchor - R.backstep
  let T (q : ℕ) : PacketTest F n b R := {
    path := V.path (q + first)
    ordinary := O.test R.jetOrder q
    workingAnchor := (V.path (q + first)).anchor
    working_anchor_after_tuning := le_rfl
    geometry := G q
    geometry_order := order q
    side_weight_guard := by rw [weightG]; exact (C q).side_weight
    join_epsilon_guard := fun j => by rw [epsG]; exact ((C q).epsilon_bound j).trans (min_le_left _ _)
    full_ordinary_range := fun σ j z hz _ => by
      refine ⟨?_, R.ordinary.closure_inside (subset_closure R.ordinary.contains_germ)⟩
      change |z.im| < 1
      linarith [narrow q σ j z hz]
    backstep_room := le_rfl
    path_backstep := by have := V.backstep (q + first); linarith
    geometry_backstep := startS q }
  obtain ⟨H, complete₁, complete₂, complete₃, complete₄, kinds⟩ := exists_standardThreshold m
  have complete (e : RateExpression m) (h : RateGapExpression e) : ∃ t ∈ H.comparisons, t.1 = e := by
    rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, ordered, rfl⟩ | ⟨i, j, ordered, rfl⟩
    · exact complete₁ j
    · exact complete₂ j
    · exact complete₃ i j ordered
    · exact complete₄ i j ordered
  have anchors : Tendsto (fun q => (V.path (q + first)).anchor) atTop atTop := by
    have h := X.anchors_diverge.comp (tendsto_add_atTop_nat first)
    exact h.congr fun q => (V.same_anchor _).symm
  obtain ⟨low, floor⟩ := Filter.bddBelow_range_of_tendsto_atTop_atTop anchors
  have cap : FamilyCapControl T := RegularBlocks.capControl hA X T (fun q => q + first)
    (fun q => V.same_free _) fun q => by
      have h := X.backstep (q + first)
      change (X.path (q + first)).start < (V.path (q + first)).anchor - R.backstep
      rw [V.same_anchor]
      linarith
  obtain ⟨S, tests, _, taylor⟩ := exists_stripFamily (R := R) O T (fun _ => rfl)
    (constantStrips_slow b one_pos _ _ _) (fun q σ j z hz => narrow q σ j z hz) H kinds complete
    (anchorFloor := -low) (fun q => by
      have h := floor (mem_range_self q)
      change - -low ≤ (V.path (q + first)).anchor
      rw [neg_neg]
      exact h)
    (fun q => (tunedV _).follows) cap (constant := W.constant) (bound := 1) one_pos (power := W.polylogPower)
    (buffer := max W.bufferPower 6) W.error
    (fun q => ⟨(constantG q).le.trans (W.bound _ _), (polyG q).le.trans (W.polylog_bound _ _),
      (bufferG q).le.trans (max_le_max (W.buffer_bound _ _) le_rfl), fun u _ => by
        change (G q).error.value u ≤ _
        rw [errorG]
        exact W.error_bound _ _ u⟩)
    (fun _ _ _ _ => zeroControlledBackground R.taylorOrder)
    (fun q σ j l => ⟨le_rfl, fun u => by
      change (0 : ℂ) = ((V.path (q + first)).referenceBackground u l : ℂ)
      rw [zero]
      exact Complex.ofReal_zero.symm, fun z _ => ⟨mem_univ z, by
        change (0 : ℂ) = ((G q).determination σ j).background z l
        rw [det, (C q).determination, flat]⟩⟩)
  have testAt (q : ℕ) : S.test q = T q := congrFun tests q
  refine ⟨first, S, ⟨⟨max R.minimumSideWeight (FlagContours.dominanceWeight F), ceiling⟩, le_max_left _ _,
    fun q => ?_⟩, taylor, fun q => ?_, fun far common => ?_⟩
  · rw [testAt]
    refine ⟨fun j => ?_, ?_, ?_, ?_, ?_⟩
    · exact (congrFun (epsG q) j).trans ((C q).epsilon_eq j (min_le_right _ _))
    · exact (weightG q).trans (shape _ (afterW q)).2
    · intro σ j u pastU
      exact sideWidth q σ j u (((G q).common_start σ j).ge.trans_lt pastU)
    · change (G q).sidePower + 2 ≤ (G q).bufferPower
      rw [powerG, (C q).side_power, bufferG]
      have six : ((6 : ℕ) : ℝ) ≤ (max (C q).geometry.bufferPower 6 : ℕ) := by exact_mod_cast le_max_right _ 6
      push_cast at six ⊢
      linarith
    · intro σ j first u pastU
      exact lowest q σ j first u (((G q).common_start σ j).ge.trans_lt pastU)
  · rw [testAt]
    exact ⟨rfl, V.backstep _, V.same_free _, V.same_anchor _, V.same_exceptional _, fun l => real _ l, zero _⟩
  · obtain ⟨q₂, ready⟩ := RegularBlocks.tail_ready V hA (le_max_of_le_right (by norm_num)) far common
    filter_upwards [eventually_ge_atTop q₂] with q hq u past
    rw [testAt] at past ⊢
    exact ready (q + first) (by omega) u past

/-- The late members of the explicit paths of a regular sequence form a controlled family of tuned paths
in angular rooms, with constant ordinary tests and zero backgrounds. The working anchors are the anchors,
where the paths pass through the values of the sequence, and every common far threshold is ready after
the cuts of all late members.
Source: `02-flags.tex:288–350,366–407,581–727`; `04-calculus.tex:46–77`. -/
theorem RegularBlocks.exists_family (hA : RegularBlocks A) (hm : 0 < m) {b : Space n} (R : PacketRequest m n k b) :
    ∃ (first : ℕ) (S : ControlledPacketTests F b R ℕ), S.InAngularRooms ∧
      Nonempty (OrdinaryTaylorControl S R.taylorOrder) ∧
      (∀ q, CleanRoom.TunedFreeRules (S.test q).path ∧ (S.test q).workingAnchor = (S.test q).path.anchor ∧
        (S.test q).path.anchor = Real.log (Real.log (A.scale (q + first) ⟨m - 1, by omega⟩)) ∧
        (∀ l, (S.test q).path.referenceLog (F.freeNode l) (S.test q).path.anchor =
          Real.log (A.scale (q + first) (F.freeNode l))) ∧
        ∀ u, (S.test q).path.referenceBackground u = fun _ => 0) ∧
      ∀ far, CommonFar S far → ∀ᶠ q in atTop, ∀ u, (S.test q).workingAnchor - R.backstep < u →
        far.Ready (S.test q).path u := by
  obtain ⟨X, q₀, late, tuned⟩ := hA.exists_paths hm (B := 2 * R.backstep) (by linarith [R.backstep_positive])
  obtain ⟨first, S, angular, taylor, tests, forward⟩ := hA.exists_familyOn R X tuned
  refine ⟨q₀ + first, S, angular, taylor, fun q => ?_, fun far common => ?_⟩
  · obtain ⟨working, start, free, anchor, marks, real, zero⟩ := tests q
    have index : X.subsequence (q + first) = q + (q₀ + first) := by rw [late]; omega
    have last : X.smallest = ⟨m - 1, by omega⟩ := Fin.ext (by have := X.smallest_last; dsimp only; omega)
    refine ⟨(tuned (q + first)).of_same_free free anchor (fun l => congrFun marks _) real, working, ?_, fun l => ?_, zero⟩
    · rw [anchor, X.anchor_parameter, index, last]
    · rw [real, anchor, X.through_anchor, index]
  · filter_upwards [forward far common] with q ready u past
    refine ready u ?_
    rw [(tests q).1] at past
    linarith [R.backstep_positive]

#print axioms RegularBlocks.exists_familyOn
#print axioms RegularBlocks.exists_family

end Family

end Hilbert16.FlagPaths
