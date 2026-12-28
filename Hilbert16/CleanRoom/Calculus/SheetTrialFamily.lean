import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.BroadTaylorFit
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRay
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.HigherJetTargetTrials
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.RequestRooms.AngularRooms
/-! # One family of trials through the states of all bands and the segments between them

Over a tuned family of tests of the new chart take all points of all usable bands above the real ray, and in each
fibre all pairs of states within a fixed multiple of the Taylor error of the branch. The segment between the two
states of a pair consists of such states too, so one family of trials of the wide chart runs through all points of all
these segments: through every state, as the segment from it to itself, and through every segment between two states,
for all members, signs and bands together. At their columns the trials run over the real branch.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,663–709,795–869,889–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

open private scalarTaylor_gap from Hilbert16.CleanRoom.Calculus.BroadTaylorFit

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

private theorem jet_abs_real (f : ℝ → ℝ) (e : ℕ) (t : ℝ) :
    ‖realJet e (fun s => (f s : ℂ)) t‖ = |iteratedDeriv e f t| := by
  rw [show realJet e (fun s => (f s : ℂ)) t = ((iteratedDeriv e f t : ℝ) : ℂ) from
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal e f) t, Complex.norm_real, Real.norm_eq_abs]

/-- The segment between two joined vectors with one first part is the joined vector of the segment. -/
theorem segmentAt_append {p r : ℕ} (o : ComplexSpace p) (v v' : ComplexSpace r) (t : ℝ) :
    segmentAt (Fin.append o v : ComplexSpace (p + r)) (Fin.append o v') t = Fin.append o (segmentAt v v' t) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp only [segmentAt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Fin.append_left, sub_self, smul_zero, add_zero]
  · simp only [segmentAt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Fin.append_right]

/-- All usable sheet targets are prescribed before choosing the trial frames.
The ordinary and branch jets at their columns give one bound and one
vanishing modulus. The height gate can include another numerical threshold
selected with the interpolation room.
Source: `04-calculus.tex:46–77,663–709,795–855,889–925`. -/
theorem exists_sheetTrialTargets_atOrder {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} {N₁ : Set (Space n)} {jets₂ : ℕ} {ρ : ℝ}
    (branch : X.square.BranchTestJetsIn room B (J + 2) N₁ jets₂ ρ) :
    ∃ jets : ℕ, ∀ {N₂ : Set (Space (n + q))} {R : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b R ι), jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
      (∀ i, TunedFreeRules (A.test i).path) → Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
      SlowForward A → ∀ E : ℝ, 0 ≤ E →
      ∃ M E' : ℝ, 0 < M ∧ 0 ≤ E' ∧ ∀ height : ℝ, 0 < height → ∀ extra : RateThreshold m, CommonFar A extra →
        ∃ (far : RateThreshold m) (Index : Type) (data : TargetData W.chart order (J) M E' N₂ A Index)
          (other : Index → ComplexSpace (n + q)),
          CommonFar A far ∧ data.SlowAll ∧ (∀ a, |(data.point a).im| ≤ height) ∧
          (∀ a, extra.Ready (A.test (data.member a)).path (data.point a).re) ∧
          (∀ a l, ‖other a l - realTaylor (J + 2) (fun t => (data.curve a t l : ℂ))
              (data.point a).re (data.point a).im‖ ≤ E' * |(data.point a).im| ^ (J + 3)) ∧
          (∀ a, data.curve a (data.point a).re =
            Fin.append ((A.test (data.member a)).ordinary.real_reference (data.point a).re)
              (B.value (packetRealSourcePath (A.test (data.member a)) (data.point a).re))) ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            far.Ready (A.test i).path z.re → BranchColumn W.chart room B N₁ (A.test i) z.re →
            Fin.append ((A.test i).ordinary.real_reference z.re) (B.value (packetRealSourcePath (A.test i) z.re)) ∈ N₂ →
            ∀ v v' : ComplexSpace q,
              ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
              ‖v' - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
              ∃ a : Index, data.member a = i ∧ data.sign a = sign ∧ data.band a = j ∧ data.point a = z ∧
                data.target a = Fin.append ((A.test i).ordinary.value z) v ∧ other a = Fin.append ((A.test i).ordinary.value z) v' := by
  classical
  refine ⟨max jets₂ (J + 2), ?_⟩
  intro N₂ R ι A jet taylor tuned control slowA E E0
  obtain ⟨control⟩ := control
  obtain ⟨μ, slowBound⟩ := slowA
  have jetsOf {x : ℕ} (h : max jets₂ (J + 2) ≤ x) : jets₂ ≤ x ∧ J + 2 ≤ x :=
    ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  obtain ⟨K, farB, K0, commonB, estimate⟩ := branch A (jetsOf jet).1 (jetsOf taylor).1 tuned
  obtain ⟨farR, commonR, rays⟩ := controlledFamily_farRay anchors.flag_saturated A tuned W.level_nonneg
  let c₀ := A.commonBound
  have c₀0 : 0 < c₀ := A.commonBound_positive
  let M₁ : ℝ := c₀ + K * (c₀ + 1)
  have M₁0 : 0 < M₁ := by positivity
  let D₁ : ℝ := control.constant + control.constant * ((R.taylorOrder + 1 - (J + 3) : ℕ) : ℝ)
  have cc := control.constant_positive
  have D₁0 : 0 ≤ D₁ := by positivity
  refine ⟨M₁, max E D₁, M₁0, E0.trans (le_max_left _ _), ?_⟩
  intro least least0 extra extraCommon
  -- far heights are small
  have shrink : Tendsto (fun t : ℝ => c₀ ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c₀ ^ 2)
  obtain ⟨U, low⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds (lt_min one_pos least0)))
  obtain ⟨farU, commonU, late⟩ := exists_commonFar_clock A U
  let far₀ : RateThreshold m := ⟨farB.comparisons ++ (farR.comparisons ++ (farU.comparisons ++ extra.comparisons))⟩
  have common₀ : CommonFar A far₀ := commonB.append (commonR.append (commonU.append extraCommon))
  let κ := {p : ι × Bool × Fin m × ℂ × ComplexSpace q × ComplexSpace q //
    p.2.2.2.1 ∈ usablePacketBand (A.test p.1) p.2.1 p.2.2.1 ∧
    0 < signedHeight p.2.1 p.2.2.2.1 ∧ far₀.Ready (A.test p.1).path p.2.2.2.1.re ∧
    BranchColumn W.chart room B N₁ (A.test p.1) p.2.2.2.1.re ∧
    Fin.append ((A.test p.1).ordinary.real_reference p.2.2.2.1.re)
      (B.value (packetRealSourcePath (A.test p.1) p.2.2.2.1.re)) ∈ N₂ ∧
    ‖p.2.2.2.2.1 - branchTaylor B.value (A.test p.1) (J + 2) p.2.2.2.1‖ ≤ E * |p.2.2.2.1.im| ^ (J + 3) ∧
    ‖p.2.2.2.2.2 - branchTaylor B.value (A.test p.1) (J + 2) p.2.2.2.1‖ ≤ E * |p.2.2.2.1.im| ^ (J + 3)}
  let member (a : κ) : ι := a.1.1
  let point (a : κ) : ℂ := a.1.2.2.2.1
  let state (a : κ) : ComplexSpace q := a.1.2.2.2.2.1
  let other (a : κ) : ComplexSpace q := a.1.2.2.2.2.2
  let T (a : κ) := A.test (member a)
  have usable (a : κ) : point a ∈ usablePacketBand (T a) a.1.2.1 a.1.2.2.1 := a.2.1
  have column (a : κ) : BranchColumn W.chart room B N₁ (T a) (point a).re := a.2.2.2.2.1
  have cut (a : κ) : (T a).workingAnchor - R.backstep < (point a).re := (T a).cut_lt_re_of_mem_room (usable a).1
  have readyB (a : κ) : farB.Ready (T a).path (point a).re := fun e he => a.2.2.2.1 e (List.mem_append_left _ he)
  have readyR (a : κ) : farR.Ready (T a).path (point a).re := fun e he =>
    a.2.2.2.1 e (List.mem_append_right _ (List.mem_append_left _ he))
  have readyU (a : κ) : farU.Ready (T a).path (point a).re := fun e he =>
    a.2.2.2.1 e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))
  have height (a : κ) : |(point a).im| ≤ c₀ ^ 2 * Real.exp (-(point a).re) := roomHeight_le A (usable a).1
  have small (a : κ) : |(point a).im| ≤ min 1 least := (height a).trans (low _ (late _ _ (cut a) (readyU a)))
  have dom (a : κ) : (((point a).re : ℝ) : ℂ) ∈ (T a).ordinary.domain := PacketTest.real_mem_domain _ (cut a)
  have branchAt (a : κ) := estimate (member a) (point a).re (cut a) (readyB a) (column a).near (column a).source
  have ordinaryJet (a : κ) (l : Fin n) (e : ℕ) (high : e ≤ J + 2) :
      ‖realJet e (fun s => ((T a).ordinary.real_reference s l : ℂ)) (point a).re‖ ≤ c₀ :=
    A.ordinary_jet_bound (member a) l e (high.trans (jetsOf jet).2) _ (dom a) (cut a).le
  choose lower after before ray using fun a : κ => rays (member a) (point a).re (cut a) (readyR a)
  have positive : 0 < m := by
    have := X.square.context.firstBand.isLt
    omega
  have pathAnalytic (a : κ) : AnalyticAt ℝ (packetRealSourcePath (T a)) (point a).re :=
    realTestPath_analyticAt_backstep (T a) ⟨0, positive⟩ rfl (cut a)
  let curve (a : κ) (s : ℝ) : Space (n + q) :=
    Fin.append ((T a).ordinary.real_reference s) (B.value (packetRealSourcePath (T a) s))
  have curveJet (a : κ) {η : ℝ} (nonneg : 0 ≤ η)
      (ordinary : ∀ l e, 1 ≤ e → e ≤ J + 2 →
        ‖realJet e (fun s => ((T a).ordinary.real_reference s l : ℂ)) (point a).re‖ ≤ η) (e : ℕ) (low : 0 < e)
      (high : e ≤ J + 2) (j : Fin (n + q)) :
      |iteratedDeriv e (fun s => curve a s j) (point a).re| ≤ η + K * (η + Real.exp (-Real.exp (point a).re)) := by
    have rest : 0 ≤ K * (η + Real.exp (-Real.exp (point a).re)) := by positivity
    rw [← jet_abs_real]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [curve, Fin.append_left] using (ordinary l e low high).trans (le_add_of_nonneg_right rest)
    · simpa only [curve, Fin.append_right] using
        ((branchAt a).2 η nonneg ordinary e low high l).trans (le_add_of_nonneg_left nonneg)
  have stateError (a : κ) (v : ComplexSpace q)
      (close : ‖v - branchTaylor B.value (T a) (J + 2) (point a)‖ ≤ E * |(point a).im| ^ (J + 3)) (j : Fin (n + q)) :
      ‖Fin.append ((T a).ordinary.value (point a)) v j -
        realTaylor (J + 2) (fun t => (curve a t j : ℂ)) (point a).re (point a).im‖ ≤
          max E D₁ * |(point a).im| ^ (J + 3) := by
    have unit : |(point a).im| ≤ 1 := (small a).trans (min_le_left _ _)
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [curve, Fin.append_left]
      have own : ((point a).re : ℂ) + Complex.I * ((point a).im : ℂ) = point a := by
        rw [mul_comm]; exact Complex.re_add_im _
      have h := control.comparison (member a) a.1.2.1 a.1.2.2.1 l (point a).re (point a).im
        (by rw [own]; exact (usable a).1) (cut a).le
      rw [own] at h
      have gap := scalarTaylor_gap (fun s => ((T a).ordinary.real_reference s l : ℂ)) (point a).re (point a).im
        control.constant (lo := J + 3) (hi := R.taylorOrder + 1) (by omega)
        (by have := (jetsOf taylor).2; omega) unit cc.le (fun e he => by
          obtain ⟨_, he⟩ := Finset.mem_Ico.mp he
          exact control.real_jet_bound (member a) l e (by omega) _ (dom a) (cut a).le)
      rw [Nat.add_sub_cancel, show J + 3 - 1 = J + 2 from rfl] at gap
      have order' : |(point a).im| ^ (R.taylorOrder + 1) ≤ |(point a).im| ^ (J + 3) :=
        pow_le_pow_of_le_one (abs_nonneg _) unit (by have := (jetsOf taylor).2; omega)
      have total := norm_add_le _ _ |>.trans (add_le_add h gap)
      rw [sub_add_sub_cancel] at total
      refine total.trans ?_
      calc
        _ ≤ control.constant * |(point a).im| ^ (J + 3) +
            control.constant * ((R.taylorOrder + 1 - (J + 3) : ℕ) : ℝ) * |(point a).im| ^ (J + 3) := by gcongr
        _ = D₁ * |(point a).im| ^ (J + 3) := by dsimp only [D₁]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · simp only [curve, Fin.append_right]
      have h := (norm_le_pi_norm _ l).trans close
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let data : TargetData W.chart order J M₁ (max E D₁) N₂ A κ := {
    member := member
    sign := fun a => a.1.2.1
    band := fun a => a.1.2.2.1
    point := point
    curve := curve
    target := fun a => Fin.append ((T a).ordinary.value (point a)) (state a)
    lower := lower
    usable := usable
    upward := fun a => a.2.2.1
    before := before
    after := after
    ray := fun a t ht => W.region (ray a t ht)
    smooth := fun a => by
      refine contDiffAt_pi.mpr fun j => ?_
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · have h := (analyticAt_pi_iff.mp (pathAnalytic a)) (Fin.castAdd k l)
        simp only [packetRealSourcePath, Fin.append_left] at h
        simpa only [curve, Fin.append_left] using h.contDiffAt
      · have h := (analyticAt_pi_iff.mp ((B.analytic _ (column a).source).comp (pathAnalytic a))) l
        simpa only [curve, Fin.append_right, Function.comp_apply] using h.contDiffAt
    value := fun a => a.2.2.2.2.2.1
    jets := fun a e low high j => by
      refine (curveJet a c₀0.le (fun l e _ high => ordinaryJet a l e high) e low high j).trans ?_
      have clock : Real.exp (-Real.exp (point a).re) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
      dsimp only [M₁]
      gcongr
    error := fun a j => stateError a (state a) a.2.2.2.2.2.2.1 j
    background := fun a l e _ => by
      have germ : (fun s => (W.chart.realBackgroundFunction (freePathInput (T a).path (curve a) s) l : ℂ))
          =ᶠ[𝓝 (point a).re] fun s => ((T a).path.referenceBackground s l : ℂ) := by
        filter_upwards [(column a).frame] with s hs
        rw [hs]
        exact congrArg (fun x => (W.chart.realBackgroundFunction x l : ℂ))
          (freePathInput_graph (T a).path (T a).ordinary.real_reference B.value s)
      simpa only [realJet, ← iteratedDeriv_eq_iterate] using germ.iteratedDeriv_eq e }
  -- the heights and the jets of the curves are at most one modulus at every point
  have slow : data.SlowAll := by
    have clock : Tendsto (fun t : ℝ => Real.exp (-Real.exp t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_exp_atTop
    refine ⟨{
      value := fun t => c₀ ^ 2 * Real.exp (-t) + (μ.value t + K * (μ.value t + Real.exp (-Real.exp t)))
      nonnegative := fun t => add_nonneg (by positivity) (add_nonneg (μ.nonnegative t)
        (mul_nonneg K0.le (add_nonneg (μ.nonnegative t) (Real.exp_pos _).le)))
      tends_zero := by
        simpa using shrink.add (μ.tends_zero.add ((μ.tends_zero.add clock).const_mul K)) }, fun a => ⟨?_, ?_⟩⟩
    · exact (height a).trans (le_add_of_nonneg_right (add_nonneg (μ.nonnegative _)
        (mul_nonneg K0.le (add_nonneg (μ.nonnegative _) (Real.exp_pos _).le))))
    · intro e low high j
      exact (curveJet a (μ.nonnegative _) (fun l e low high =>
        slowBound (member a) l e low (high.trans (jetsOf taylor).2) _ (cut a).le) e low high j).trans
          (le_add_of_nonneg_left (by positivity))
  let otherTarget (a : κ) : ComplexSpace (n + q) := Fin.append ((T a).ordinary.value (point a)) (other a)
  have otherError (a : κ) (j : Fin (n + q)) : ‖otherTarget a j - realTaylor (J + 2)
      (fun t => (data.curve a t j : ℂ)) (data.point a).re (data.point a).im‖ ≤
        max E D₁ * |(data.point a).im| ^ (J + 3) :=
    stateError a (other a) a.2.2.2.2.2.2.2 j
  refine ⟨far₀, κ, data, otherTarget, common₀, slow, fun a => (small a).trans (min_le_right _ _), ?_,
    otherError, fun _ => rfl, ?_⟩
  · intro a e he
    exact a.2.2.2.1 e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
  · intro i sign j z usable upward ready column value v v' close close'
    let a : κ := ⟨(i, sign, j, z, v, v'), usable, upward, ready, column, value, close, close'⟩
    exact ⟨a, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The sheet interpolation targets at the order used by its segment
construction. -/
abbrev exists_sheetTrialTargets {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} {N₁ : Set (Space n)} {jets₂ : ℕ} {ρ : ℝ}
    (branch : X.square.BranchTestJetsIn room B (higherOrder J 0 + 2) N₁ jets₂ ρ) :=
  exists_sheetTrialTargets_atOrder (order := order) X anchors room B branch

/-- One family of trials of the wide chart through all states of all usable bands above the real ray of a tuned family
slow on its whole forward range, within a fixed multiple of the Taylor error of the branch, and through all segments between two such states of one
point. The trials of a point run in its band and over the real branch at its column.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,663–709,795–869,889–1004`. -/
theorem exists_sheetTrialFamily {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J + 1) {N₁ : Set (Space n)} {jets₂ : ℕ} {ρ : ℝ}
    (branch : X.square.BranchTestJetsIn room B (higherOrder J 0 + 2) N₁ jets₂ ρ) :
    ∃ jets : ℕ, ∀ {near box₀ : Set (ComplexSpace (n + q))} {N₂ : Set (Space (n + q))},
      HigherJetTrials W.chart near box₀ N₂ → ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
      jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      Nonempty (OrdinaryTaylorControl A R.taylorOrder) → SlowForward A → ∀ E : ℝ, 0 ≤ E →
      ∃ (far : RateThreshold m) (Index : Type) (member : Index → ι)
        (Y : FrameTrials W.chart near order (A.reindex member)),
        CommonFar A far ∧ Y.box ⊆ box₀ ∧
        (∀ a, Y.tests.reference a (Y.point a).re =
          Fin.append ((A.test (member a)).ordinary.real_reference (Y.point a).re)
            (B.value (packetRealSourcePath (A.test (member a)) (Y.point a).re))) ∧
        ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
          far.Ready (A.test i).path z.re → BranchColumn W.chart room B N₁ (A.test i) z.re →
          Fin.append ((A.test i).ordinary.real_reference z.re) (B.value (packetRealSourcePath (A.test i) z.re)) ∈ N₂ →
          ∀ v v' : ComplexSpace q,
            ‖v - branchTaylor B.value (A.test i) (higherOrder J 0 + 2) z‖ ≤ E * |z.im| ^ (higherOrder J 0 + 3) →
            ‖v' - branchTaylor B.value (A.test i) (higherOrder J 0 + 2) z‖ ≤ E * |z.im| ^ (higherOrder J 0 + 3) →
            ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, member a = i ∧ Y.sign a = sign ∧ Y.band a = j ∧ Y.point a = z ∧
              Y.input a = ordinaryGraphInput ((A.test i).input z) (segmentAt v v' t) := by
  obtain ⟨jets, targets⟩ := exists_sheetTrialTargets (order := order) X anchors room B branch
  refine ⟨jets, ?_⟩
  intro near box₀ N₂ trials R ι A jet taylor tuned control slow E E0
  obtain ⟨M, E', M0, E'0, make⟩ := targets (N₂ := N₂) A jet taylor tuned control slow E E0
  obtain ⟨least, least0, through⟩ := trials.segments order J 0 orders M E' M0 E'0
  obtain ⟨far, κ, data, other, common, slowData, low, _, error, curve, covers⟩ :=
    make least least0 ⟨[]⟩ (fun _ h => (List.not_mem_nil h).elim)
  obtain ⟨Y, boxed, signs, bands, points, inputs, references, -, -⟩ := through A κ data slowData low other error
    (fun _ _ => 0) (fun _ _ => 0) (fun _ k k0 hk => absurd hk (by omega)) (fun _ k k0 hk => absurd hk (by omega))
  refine ⟨far, κ × Icc (0 : ℝ) 1, fun a => data.member a.1, Y, common, boxed, fun a => ?_, ?_⟩
  · rw [points]
    exact (references a).trans (curve a.1)
  intro i sign j z usable upward ready column value v v' close close' t ht
  obtain ⟨a, memberA, signA, bandA, pointA, targetA, otherA⟩ :=
    covers i sign j z usable upward ready column value v v' close close'
  refine ⟨(a, ⟨t, ht⟩), memberA, (congrFun signs _).trans signA, (congrFun bands _).trans bandA,
    (congrFun points _).trans pointA, (inputs (a, ⟨t, ht⟩)).trans ?_⟩
  change Fin.append (segmentAt (data.target a) (other a) t)
    (fun l => Complex.exp ((A.test (data.member a)).path.freeLog (data.point a) l)) = _
  rw [targetA, otherA, memberA, pointA, segmentAt_append]
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
      simp only [ordinaryGraphInput, PacketTest.input, Fin.append_left, Fin.append_right]
  · simp only [ordinaryGraphInput, PacketTest.input, Fin.append_right]

/-- The old service of one request serves those of one family of trials through all states of all bands and the
segments between them which are served with its lead (`FrameTrials.ServedWith`), over every tuned family explicit from its cuts, slow on its
whole forward range of a request which follows the old one: the side weight, the lead and the orders are chosen after
the old request, the trials and the serving after the family.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,663–709,795–869,889–1004`. -/
theorem exists_servedSheetTrials {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J + 1) {N₁ : Set (Space n)} {jets₂ : ℕ} {ρ : ℝ}
    (branch : X.square.BranchTestJetsIn room B (higherOrder J 0 + 2) N₁ jets₂ ρ)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near₀ : Set (ComplexSpace (n + q))} :
    ∃ jetsT : ℕ, ∀ {O : PacketRequest m (n + q) k (Fin.append b u)} {jetsS : ℕ}
      (_serve : JointGrowth.ServesRequestWith W.chart mark order power near₀ jetsS O),
    ∃ side lead : ℝ, 0 ≤ lead ∧ ∀ {c : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b c ι),
      side ≤ c.minimumSideWeight → (∀ j, 4 * c.maximumJoinEpsilon j ≤ O.maximumJoinEpsilon j) →
      max jetsS jetsT ≤ c.jetOrder → max jetsS jetsT ≤ c.taylorOrder → c.backstep < O.backstep → A.InAngularRooms →
      (∀ i, TunedFreeRules (A.test i).path) → (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - c.backstep)) →
      Nonempty (OrdinaryTaylorControl A c.taylorOrder) → SlowForward A →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near box₀ : Set (ComplexSpace (n + q))} {N₂ : Set (Space (n + q))}, HigherJetTrials W.chart near box₀ N₂ →
      box₀ ⊆ near₀ → box₀ ⊆ O.ordinary.larger → ∀ E : ℝ, 0 ≤ E →
      ∃ (far : RateThreshold m) (Index : Type) (member : Index → ι)
        (Y : FrameTrials W.chart near order (A.reindex member)),
        Nonempty (FrameServing W.chart mark power O (Y.reindex (Subtype.val : {a // Y.ServedWith far lead a} → Index))) ∧
        CommonFar A far ∧ Y.box ⊆ box₀ ∧
        (∀ a, Y.tests.reference a (Y.point a).re =
          Fin.append ((A.test (member a)).ordinary.real_reference (Y.point a).re)
            (B.value (packetRealSourcePath (A.test (member a)) (Y.point a).re))) ∧
        ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
          far.Ready (A.test i).path z.re → BranchColumn W.chart room B N₁ (A.test i) z.re →
          Fin.append ((A.test i).ordinary.real_reference z.re) (B.value (packetRealSourcePath (A.test i) z.re)) ∈ N₂ →
          ∀ v v' : ComplexSpace q,
            ‖v - branchTaylor B.value (A.test i) (higherOrder J 0 + 2) z‖ ≤ E * |z.im| ^ (higherOrder J 0 + 3) →
            ‖v' - branchTaylor B.value (A.test i) (higherOrder J 0 + 2) z‖ ≤ E * |z.im| ^ (higherOrder J 0 + 3) →
            ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, member a = i ∧ Y.sign a = sign ∧ Y.band a = j ∧ Y.point a = z ∧
              Y.input a = ordinaryGraphInput ((A.test i).input z) (segmentAt v v' t) := by
  classical
  obtain ⟨jetsT, family⟩ := exists_sheetTrialFamily X anchors room B orders branch
  refine ⟨jetsT, fun {O jetsS} serve => ?_⟩
  obtain ⟨side, lead, lead0, families⟩ := serve
  refine ⟨side, lead, lead0, ?_⟩
  intro c ι A sideLe joins jet taylor back angular tuned explicit control slowA inner less powers near box₀ N₂ trials
    inNear inRoom
    E E0
  obtain ⟨far₀, Index, member, Y, common₀, boxed, references, through⟩ := family trials A
    ((le_max_right _ _).trans jet) ((le_max_right _ _).trans taylor) tuned control slowA E E0
  obtain ⟨p, side_, rooms⟩ := angular
  obtain ⟨farS, commonS, served⟩ := families (A.reindex member) sideLe joins ((le_max_left _ _).trans jet)
    ((le_max_left _ _).trans taylor) back ⟨p, side_, fun a => rooms (member a)⟩ (fun a => explicit (member a)) inner less
    (fun a => powers (member a)) Y (boxed.trans inNear) (boxed.trans inRoom)
  let far : RateThreshold m := ⟨far₀.comparisons ++ farS.comparisons⟩
  obtain ⟨serving⟩ := served {a // Y.ServedWith far lead a} Subtype.val fun a =>
    a.2.weaken fun e he => List.mem_append_right _ he
  refine ⟨far, Index, member, Y, ⟨serving⟩, common₀.append commonS, boxed, references, ?_⟩
  intro i sign j z hz upward ready col value v v' close close' t ht
  have ready₀ : far₀.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_left _ he)
  exact through i sign j z hz upward ready₀ col value v v' close close' t ht

#print axioms segmentAt_append
#print axioms exists_sheetTrialTargets_atOrder
#print axioms exists_sheetTrialFamily
#print axioms exists_servedSheetTrials

end Hilbert16.CleanRoom
