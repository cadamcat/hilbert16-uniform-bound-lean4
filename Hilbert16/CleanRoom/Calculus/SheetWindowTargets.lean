import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRay
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.SheetTrialFamily
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowTargetData
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Prescribed sheet targets with anchor-window smallness -/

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

/-- Prescribe the sheet targets for every column that passes the finite
numerical gate. Jets are uniformly bounded, and are small when the
columns lie on the incoming family's fixed anchor windows.
Source: `04-calculus.tex:48–57,663–709,795–855,889–925`. -/
theorem exists_sheetWindowTrialTargets_with_curve {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} {N₁ : Set (Space n)} {jets₂ : ℕ} {ρ : ℝ}
    (branch : X.square.BranchTestJetsIn room B (J + 2) N₁ jets₂ ρ) :
    ∃ jets : ℕ, jets = max jets₂ (J + 2) ∧ ∀ {N₂ : Set (Space (n + q))} {R : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b R ι), jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
      (∀ i, TunedFreeRules (A.test i).path) → Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
      ∀ E : ℝ, 0 ≤ E →
      ∃ M E' : ℝ, 0 < M ∧ 0 ≤ E' ∧ ∀ height : ℝ, 0 < height → ∀ extra : RateThreshold m, CommonFar A extra →
        ∃ (far : RateThreshold m) (Index : Type) (data : TargetData W.chart order (J) M E' N₂ A Index)
          (other : Index → ComplexSpace (n + q)),
          CommonFar A far ∧ data.Slow ∧ (∀ a, |(data.point a).im| ≤ height) ∧
          (∀ a, extra.Ready (A.test (data.member a)).path (data.point a).re) ∧
          (∀ a l, ‖other a l - realTaylor (J + 2) (fun t => (data.curve a t l : ℂ))
              (data.point a).re (data.point a).im‖ ≤ E' * |(data.point a).im| ^ (J + 3)) ∧
          (∀ a t, data.curve a t =
            Fin.append ((A.test (data.member a)).ordinary.real_reference t)
              (B.value (packetRealSourcePath (A.test (data.member a)) t))) ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            far.Ready (A.test i).path z.re → BranchColumn W.chart room B N₁ (A.test i) z.re →
            Fin.append ((A.test i).ordinary.real_reference z.re) (B.value (packetRealSourcePath (A.test i) z.re)) ∈ N₂ →
            ∀ v v' : ComplexSpace q,
              ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
              ‖v' - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
              ∃ a : Index, data.member a = i ∧ data.sign a = sign ∧ data.band a = j ∧ data.point a = z ∧
                data.target a = Fin.append ((A.test i).ordinary.value z) v ∧ other a = Fin.append ((A.test i).ordinary.value z) v' := by
  classical
  refine ⟨max jets₂ (J + 2), rfl, ?_⟩
  intro N₂ R ι A jet taylor tuned control E E0
  obtain ⟨control⟩ := control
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
  have slow : data.Slow :=
    data.slow_of_branchJetBound control (jetsOf taylor).2 K0.le
      (fun a {_} hη ordinary e positive order j => curveJet a hη ordinary e positive order j)
  let otherTarget (a : κ) : ComplexSpace (n + q) := Fin.append ((T a).ordinary.value (point a)) (other a)
  have otherError (a : κ) (j : Fin (n + q)) : ‖otherTarget a j - realTaylor (J + 2)
      (fun t => (data.curve a t j : ℂ)) (data.point a).re (data.point a).im‖ ≤
        max E D₁ * |(data.point a).im| ^ (J + 3) :=
    stateError a (other a) a.2.2.2.2.2.2.2 j
  refine ⟨far₀, κ, data, otherTarget, common₀, slow, fun a => (small a).trans (min_le_right _ _), ?_,
    otherError, fun _ _ => rfl, ?_⟩
  · intro a e he
    exact a.2.2.2.1 e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
  · intro i sign j z usable upward ready column value v v' close close'
    let a : κ := ⟨(i, sign, j, z, v, v'), usable, upward, ready, column, value, close, close'⟩
    exact ⟨a, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The window target reader with the real input recorded only at its column. -/
theorem exists_sheetWindowTrialTargets {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} {N₁ : Set (Space n)} {jets₂ : ℕ} {ρ : ℝ}
    (branch : X.square.BranchTestJetsIn room B (J + 2) N₁ jets₂ ρ) :
    ∃ jets : ℕ, ∀ {N₂ : Set (Space (n + q))} {R : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b R ι), jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
      (∀ i, TunedFreeRules (A.test i).path) → Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
      ∀ E : ℝ, 0 ≤ E →
      ∃ M E' : ℝ, 0 < M ∧ 0 ≤ E' ∧ ∀ height : ℝ, 0 < height → ∀ extra : RateThreshold m, CommonFar A extra →
        ∃ (far : RateThreshold m) (Index : Type) (data : TargetData W.chart order (J) M E' N₂ A Index)
          (other : Index → ComplexSpace (n + q)),
          CommonFar A far ∧ data.Slow ∧ (∀ a, |(data.point a).im| ≤ height) ∧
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
  obtain ⟨jets, _, prepare⟩ := exists_sheetWindowTrialTargets_with_curve X anchors room B branch (order := order)
  refine ⟨jets, fun {_ _ _} A jet taylor tuned control E E0 => ?_⟩
  obtain ⟨M, E', positive, nonnegative, read⟩ := prepare A jet taylor tuned control E E0
  refine ⟨M, E', positive, nonnegative, fun height height0 extra commonExtra => ?_⟩
  obtain ⟨far, Index, data, other, common, slow, low, ready, error, curve, covers⟩ :=
    read height height0 extra commonExtra
  exact ⟨far, Index, data, other, common, slow, low, ready, error, fun a => curve a (data.point a).re, covers⟩

#print axioms exists_sheetWindowTrialTargets_with_curve
#print axioms exists_sheetWindowTrialTargets

end Hilbert16.CleanRoom
