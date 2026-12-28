import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.BranchTubes
import Hilbert16.CleanRoom.Calculus.BroadTaylorFit
import Hilbert16.CleanRoom.Calculus.CentreComparison
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FiberTube
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FreeColumnAllOrders
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian
import Hilbert16.CleanRoom.Calculus.LogBranchJets
import Hilbert16.CleanRoom.Calculus.OldJacobianFromTerminal
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PathRoots
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RecordedSheets
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestCurves
import Hilbert16.CleanRoom.Calculus.TubeRootWith
import Hilbert16.CleanRoom.Calculus.TubeTrialAt
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.RequestRooms.AngularRooms
/-! # The recorded roots of the tests of a family

At every far target of a tuned family of the new chart the equations of a square have one contracted root on the
broad comparison tube around the branch, and the sheet of this root is recorded: in the first band by the far
curve of the test, and in the later bands by its free path.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,223–241,663–709,825–939,998–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open Hilbert16.OneRateLayers.PathSupply Hilbert16.ExponentialMonomial
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The room points of a family are as low as one likes far out.
Source: `02-flags.tex:288–295,352–364`. -/
theorem exists_lowRooms {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {s : ℝ} (s0 : 0 < s) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      far.Ready (A.test i).path z.re → |z.im| ≤ s := by
  have shrink : Tendsto (fun t : ℝ => A.commonBound ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (A.commonBound ^ 2)
  obtain ⟨U, low⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds s0))
  obtain ⟨far, common, late⟩ := exists_commonFar_clock A U
  exact ⟨far, common, fun i sign j z hz ready =>
    (roomHeight_le A hz).trans (low z.re (late i z.re ((A.test i).cut_lt_re_of_mem_room hz) ready))⟩

/-- The last free logarithm of a path with the free rules is the exponential of the time.
Source: `02-flags.tex:288–304`. -/
theorem exists_lastFree {P : FreePath F} (rules : FollowsFreeRules P) :
    ∃ last : Fin k, (F.freeNode last).val + 1 = m ∧ ∀ z, P.freeLog z last = Complex.exp z := by
  obtain ⟨last, hit⟩ := P.smallest_free
  have isLast : (F.freeNode last).val + 1 = m := by rw [hit]; exact P.smallest_last
  refine ⟨last, isLast, ?_⟩
  obtain ⟨A, r, B, η, rule⟩ := rules
  rcases rule last with ⟨_, terminal⟩ | ⟨next, adjacent, _⟩ | ⟨d, chain, _, _, head, _⟩
  · exact fun z => (terminal z).1
  · have := (F.freeNode next).isLt
    omega
  · have := (chain 0).isLt
    omega

/-- The contracted root lies near the working Taylor centre.
Source: `04-calculus.tex:857–906`. -/
theorem TubeRootAt.close {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
    {branch : RealOrdinaryBranch R.problem} {W : PacketRequest m n k b} {test : PacketTest F n b W} {sign : Bool}
    {band : Fin m} {z : ℂ} {mark : Tag} {N broad : ℕ} {broadRadius C : ℝ}
    {value : ComplexSpace (n + k) → ComplexSpace q}
    (h : TubeRootAt branch test sign band z mark N broad broadRadius C value) :
    ‖value (test.input z) - branchTaylor branch.value test (N - 1) z‖ ≤ C * |z.im| ^ N := by
  obtain ⟨E, _, trial, _, root, _, source, _, _, _, reference, anchor, height, radius, _, germ⟩ := h
  have inside := root.inside _ source
  have centre : trial.center (test.input z) = branchTaylor branch.value test (N - 1) z := by
    funext l
    simp only [ComplexTubeTrial.center, reference, anchor, height]
    rfl
  rw [centre, height, germ.eq_of_nhds] at inside
  exact inside.trans (mul_le_mul_of_nonneg_right radius (by positivity))

/-- Two functions with one germ along a test have the same Taylor polynomial there. -/
theorem branchTaylor_congr {R : PacketRequest m n k b} {T : PacketTest F n b R} {f g : Space (n + k) → Space q} {z : ℂ}
    (same : ∀ᶠ s in 𝓝 z.re, f (packetRealSourcePath T s) = g (packetRealSourcePath T s)) (M : ℕ) :
    branchTaylor f T M z = branchTaylor g T M z := by
  funext l
  have germ : (fun s => (f (packetRealSourcePath T s) l : ℂ)) =ᶠ[𝓝 z.re] fun s => (g (packetRealSourcePath T s) l : ℂ) :=
    same.mono fun s h => by simp only [h]
  change realTaylor M (fun s => (f (packetRealSourcePath T s) l : ℂ)) z.re z.im =
    realTaylor M (fun s => (g (packetRealSourcePath T s) l : ℂ)) z.re z.im
  unfold realTaylor
  exact Finset.sum_congr rfl fun a _ => by rw [realJet_congr_nhds germ a]

/-- The marks of the recorded sheets of a free path. -/
def pathMark (old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (first : Fin m) (path : ℂ → Fin k → ℂ) (sign : Bool)
    (band : Fin m) : PathLift Tag k := by
  classical
  exact (old path sign band, if band = first then none else some path)

/-- The recorded root of one test at one target, for every branch with the germ of the given one. Under a
condition on the rooms of the test it lies inside a side contour of the chart.
Source: `04-calculus.tex:223–241,825–939`. -/
structure TestRoot (S : RealSquarePacketSystem P) (Y : CentreScheme F n q) (branch : Space (n + k) → Space q)
    (old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) {W : PacketRequest m n k b} (T : PacketTest F n b W) (sign : Bool)
    (band : Fin m) (z : ℂ) (N broad : ℕ) (broadRadius C weight₀ power₀ : ℝ) (inside : Prop) : Prop where
  low : |z.im| < Real.pi
  inner : |(Complex.exp z).im| < Real.pi
  root : ∀ (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem),
    (∀ᶠ s in 𝓝 z.re, B.value (packetRealSourcePath T s) = branch (packetRealSourcePath T s)) →
    ∃ sheet : TestedSheet P sign band (T.input z), sheet.lift = old T.path.freeLog sign band ∧
      (inside → InsideSide S.context weight₀ power₀ sign band (old T.path.freeLog sign band)
        (ordinaryGraphInput (T.input z) (sheet.graph (T.input z)))) ∧
      TubeRootAt B T sign band z (old T.path.freeLog sign band) N broad broadRadius C sheet.graph ∧
      ∀ᶠ w in 𝓝 (T.input z), Recorded P Y sign band (pathMark old S.context.firstBand T.path.freeLog sign band) w (sheet.graph w)
  sheetRoot : ∃ sheet : TestedSheet P sign band (T.input z), sheet.lift = old T.path.freeLog sign band ∧
      (inside → InsideSide S.context weight₀ power₀ sign band (old T.path.freeLog sign band)
        (ordinaryGraphInput (T.input z) (sheet.graph (T.input z)))) ∧
      TubeRootWith S branch (squareRealLinearization P) T sign band z (old T.path.freeLog sign band) N broad broadRadius C
        sheet.graph ∧
      ∀ᶠ w in 𝓝 (T.input z), Recorded P Y sign band (pathMark old S.context.firstBand T.path.freeLog sign band) w (sheet.graph w)

/-- The recorded contracted roots of the equations of a square at every far target of a tuned family over real points of
`V`, after the side weight, the join ceilings, the orders and the backstep of the family.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,223–241,663–709,825–939,998–1004`. -/
def TestRootsIn {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ) (N broad : ℕ)
    (Y : CentreScheme F n q) (weight₀ power₀ outer β : ℝ) (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ)
    (jets : ℕ) (lead : ℝ) : Prop :=
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
        side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) → jets ≤ R.jetOrder →
        jets ≤ R.taylorOrder → R.backstep ≤ β → A.InAngularRooms → (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)) → SlowForward A →
        (∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u) →
        Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
          ∃ (broadRadius C : ℝ) (far : RateThreshold m), 0 < broadRadius ∧ 0 < C ∧ CommonFar A far ∧
            ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
              far.Ready (A.test i).path z.re → (A.test i).workingAnchor - R.backstep + lead ≤ z.re →
              BranchColumn W.chart room B V (A.test i) z.re →
              (∀ sign, mark (A.test i).path.freeLog sign W.chart.firstBand =
                W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                  (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
              (∀ a ≤ N, ∀ l, ‖realJet a (fun s => (B.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re‖ ≤ C) ∧
              TestRoot S Y B.value mark (A.test i) sign j z N broad broadRadius C weight₀ power₀
                (weight₀ ≤ (A.test i).geometry.sideWeight ∧ (A.test i).geometry.sidePower ≤ outer)

/-- Common contracted roots on a chosen reading family. -/
def TestRootsForFamily {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (N broad : ℕ)
    (Y : CentreScheme F n q) (weight₀ power₀ outer : ℝ) (V : Set (Space n)) (lead : ℝ)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) : Prop :=
  ∃ (broadRadius C : ℝ) (far : RateThreshold m), 0 < broadRadius ∧ 0 < C ∧ CommonFar A far ∧
    ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      far.Ready (A.test i).path z.re → (A.test i).workingAnchor - R.backstep + lead ≤ z.re →
      BranchColumn W.chart room B V (A.test i) z.re →
      (∀ sign, mark (A.test i).path.freeLog sign W.chart.firstBand =
        W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
          (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
      (∀ a ≤ N, ∀ l, ‖realJet a (fun s => (B.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re‖ ≤ C) ∧
      TestRoot S Y B.value mark (A.test i) sign j z N broad broadRadius C weight₀ power₀
        (weight₀ ≤ (A.test i).geometry.sideWeight ∧ (A.test i).geometry.sidePower ≤ outer)

/-- The tube argument contracts the roots using the estimates on a chosen
family. Source: `04-calculus.tex:825–939`. -/
theorem exists_testRootsForFamily {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J : ℕ} {Y : CentreScheme F n q}
    (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power) (fine : J + 3 ≤ Y.broad)
    (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N) (deep : Y.broad < N)
    {weight₀ power₀ outer : ℝ} {V : Set (Space n)} {lead : ℝ}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (jet₂ : 2 ≤ R.jetOrder) (jet₃ : Y.order + 1 ≤ R.jetOrder) (taylor₃ : Y.order + 1 ≤ R.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (A.test i).path) (control : Nonempty (OrdinaryTaylorControl A R.taylorOrder))
    (tubes : BranchTubesForFamily X room B mark J N (max N (Y.order + 1)) 1 weight₀ power₀ outer V lead A) :
    TestRootsForFamily X room B mark N broad Y weight₀ power₀ outer (V ∩ Y.room) lead A := by
  classical
  let d := max N (Y.order + 1)
  obtain ⟨Cb, Cb0, tubes⟩ := tubes
  obtain ⟨size, farC, size1, commonC, curves⟩ := exists_testCurves Y anchors scheme.height_positive
    (zero_le_one.trans scheme.level_one) exponent A jet₂ (by omega) (by omega) tuned control.some
  let Jac := limitingComplexJacobian (squareRealLinearization P)
  let κ : ℝ := ‖((Jac.restrictScalars ℝ).symm : ComplexSpace q →L[ℝ] ComplexSpace q)‖
  let broadRadius : ℝ := Cb * N + 1
  have broad0 : 0 < broadRadius := by positivity
  let e : ℝ := Cb * broad + Cb * N + broadRadius + 5
  have e0 : 0 ≤ e := by positivity
  obtain ⟨slope, farT, slope0, commonT, tubes⟩ := tubes e e0
  let radius : ℝ := 2 * κ * slope + 1
  have radius0 : 0 < radius := by positivity
  let C : ℝ := Cb + radius + slope
  have C0 : 0 < C := by positivity
  let total : ℝ := C + Cb * N + Cb * (Y.order + 1) + 1
  have total0 : 0 < total := by positivity
  let s₀ : ℝ := min (1 / 2) (1 / (2 * total))
  have s₀0 : 0 < s₀ := by positivity
  obtain ⟨farS, commonS, small⟩ := exists_lowRooms A s₀0
  refine ⟨broadRadius, C, ⟨farC.comparisons ++ (farT.comparisons ++ farS.comparisons)⟩, broad0, C0,
    commonC.append (commonT.append commonS), ?_⟩
  intro i sign j z hz upward ready farther column
  let T := A.test i
  have readyC : farC.Ready T.path z.re := fun x hx => ready x (List.mem_append_left _ hx)
  have readyT : farT.Ready T.path z.re := fun x hx => ready x (List.mem_append_right _ (List.mem_append_left _ hx))
  have readyS : farS.Ready T.path z.re := fun x hx => ready x (List.mem_append_right _ (List.mem_append_right _ hx))
  obtain ⟨_, first, ⟨jetsB, E, chart, lift, source, linear, ball_, residual⟩, inside⟩ := tubes i sign j z hz upward readyT
    farther ⟨column.near.1, column.source, column.frame⟩
  have curve := curves i sign j z hz.1 upward readyC column.near.2
  have cut : T.workingAnchor - R.backstep < z.re := T.cut_lt_re_of_mem_room hz.1
  have past : T.path.start < z.re := T.path_backstep.trans_lt cut
  let v := signedHeight sign z
  have value : |z.im| = v := by
    rw [← im_eq_signedHeight sign z, abs_mul, show |lateralSign sign| = 1 by simpa using lateralSign_abs_pow sign 1,
      one_mul, abs_of_pos upward]
  have v0 : 0 < v := upward
  have short : v ≤ s₀ := by rw [← value]; exact small i sign j z hz.1 readyS
  have half : v ≤ 1 / 2 := short.trans (min_le_left _ _)
  have unit : v ≤ 1 := by linarith
  have unit' : |z.im| ≤ 1 := by rw [value]; exact unit
  have cheap : total * v ≤ 1 / 2 := by
    have h := short.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have nonreal : z.im ≠ 0 := by
    intro h
    rw [h, abs_zero] at value
    exact v0.ne value
  have gap {lo hi : ℕ} (one : 0 < lo) (le : lo ≤ hi) (top : hi ≤ d + 1) :
      ‖branchTaylor B.value T (hi - 1) z - branchTaylor B.value T (lo - 1) z‖ ≤ Cb * hi * v ^ lo := by
    have h := branchTaylor_gap B.value T z Cb one le unit' Cb0.le fun a ha l =>
      jetsB a (by have := (Finset.mem_Ico.mp ha).2; omega) l
    rw [value] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ Cb0.le) (by positivity))
    exact_mod_cast Nat.sub_le _ _
  have Nd : N ≤ d := le_max_left _ _
  have Yd : Y.order + 1 ≤ d := le_max_right _ _
  have lower {a c : ℕ} (h : c ≤ a) : v ^ a ≤ v ^ c := pow_le_pow_of_le_one v0.le unit h
  have rootWith : ∀ (g : Space (n + k) → Space q) (lin : Space q ≃L[ℝ] Space q),
      (∀ v : Space q, Jac (fun j => (v j : ℂ)) = fun j => (lin v j : ℂ)) →
      (∀ᶠ s in 𝓝 z.re, g (packetRealSourcePath T s) = B.value (packetRealSourcePath T s)) →
      ∃ sheet : TestedSheet P sign j (T.input z), sheet.lift = mark T.path.freeLog sign j ∧
        ((weight₀ ≤ T.geometry.sideWeight ∧ T.geometry.sidePower ≤ outer) →
          InsideSide S.context weight₀ power₀ sign j (mark T.path.freeLog sign j)
            (ordinaryGraphInput (T.input z) (sheet.graph (T.input z)))) ∧
        TubeRootWith S g lin T sign j z (mark T.path.freeLog sign j) N broad broadRadius C sheet.graph ∧
        ∀ᶠ w in 𝓝 (T.input z),
          Recorded P Y sign j (pathMark mark S.context.firstBand T.path.freeLog sign j) w (sheet.graph w) := by
    intro g lin realJac same
    have taylorSame (M : ℕ) : branchTaylor g T M z = branchTaylor B.value T M z := branchTaylor_congr same M
    have positive : 0 < m := T.path.smallestNode.pos
    have smooth : ContDiffAt ℝ N (fun s => g (packetRealSourcePath T s)) z.re := by
      have h : ContDiffAt ℝ N (fun s => B.value (packetRealSourcePath T s)) z.re :=
        ContDiffAt.comp z.re (B.analytic _ column.source).contDiffAt
          (realTestPath_analyticAt_backstep T ⟨0, positive⟩ rfl cut).contDiffAt
      exact h.congr_of_eventuallyEq same
    have radiusV : radius * v ≤ 1 := by
      have : radius ≤ total := by
        have h₁ : 0 ≤ Cb * N := by positivity
        have h₂ : 0 ≤ Cb * (Y.order + 1) := by positivity
        dsimp only [total, C]
        linarith
      have := mul_le_mul_of_nonneg_right this v0.le
      linarith
    obtain ⟨sheet, sheetLift, root⟩ := tubeRootWith_of_broadTrial (system := S) g lin T sign j z chart source
      (N := N) (broad := broad) (by omega) nonreal smooth Jac linear realJac (broadRadius := broadRadius)
      (C := C) (radius := radius) (slope := slope) radius0 slope0 (by dsimp only [C]; linarith) (by dsimp only [C]; linarith)
      (by
        rw [linear]
        change 2 * κ * slope ≤ radius
        dsimp only [radius]
        linarith)
      (fun x hx => by
        rw [taylorSame, value] at hx
        refine ball_ x ?_
        rw [value]
        have h := gap (lo := J + 3) (hi := broad) (by omega) low (by omega)
        have h' := norm_add_le (x - branchTaylor B.value T (broad - 1) z)
          (branchTaylor B.value T (broad - 1) z - branchTaylor B.value T (J + 3 - 1) z)
        rw [sub_add_sub_cancel] at h'
        have h'' : broadRadius * v ^ broad ≤ broadRadius * v ^ (J + 3) := mul_le_mul_of_nonneg_left (lower low) broad0.le
        calc
          _ ≤ broadRadius * v ^ (J + 3) + Cb * broad * v ^ (J + 3) := h'.trans (add_le_add (hx.trans h'') h)
          _ = (broadRadius + Cb * broad) * v ^ (J + 3) := by ring
          _ ≤ e * v ^ (J + 3) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : 0 ≤ Cb * N := by positivity
            dsimp only [e]
            linarith)
      (by
        rw [taylorSame, taylorSame, value]
        have h := gap (lo := broad) (hi := N) (by omega) mid.le (by omega)
        have e : (Cb * N + 1) * v ^ broad = Cb * N * v ^ broad + v ^ broad := by ring
        dsimp only [broadRadius]
        linarith)
      (by
        rw [taylorSame, taylorSame, value]
        have h := gap (lo := broad) (hi := N) (by omega) mid.le (by omega)
        have h' : radius * v ^ N ≤ v ^ broad := by
          calc radius * v ^ N ≤ radius * v ^ (broad + 1) := mul_le_mul_of_nonneg_left (lower mid) radius0.le
            _ = radius * v * v ^ broad := by ring
            _ ≤ 1 * v ^ broad := mul_le_mul_of_nonneg_right radiusV (by positivity)
            _ = _ := one_mul _
        dsimp only [broadRadius]
        linarith)
      (by rw [taylorSame]; exact residual)
    rw [lift] at root
    rw [lift] at sheetLift
    have near' := root.close
    rw [taylorSame, value] at near'
    have continuous : ContinuousAt sheet.graph (T.input z) :=
      sheet.graph_smooth.continuousOn.continuousAt (sheet.domain_open.mem_nhds sheet.contains)
    -- the root lies in the tube of the side condition
    have cv : C * v ≤ 1 := by
      have : C ≤ total := by
        have h₁ : 0 ≤ Cb * N := by positivity
        have h₂ : 0 ≤ Cb * (Y.order + 1) := by positivity
        dsimp only [total]
        linarith
      have := mul_le_mul_of_nonneg_right this v0.le
      linarith
    have rootLow : C * v ^ N ≤ v ^ (J + 3) := by
      calc C * v ^ N ≤ C * v ^ (J + 3 + 1) := mul_le_mul_of_nonneg_left (lower (by omega)) C0.le
        _ = C * v * v ^ (J + 3) := by ring
        _ ≤ 1 * v ^ (J + 3) := mul_le_mul_of_nonneg_right cv (by positivity)
        _ = _ := one_mul _
    have rootNear : ‖sheet.graph (T.input z) - branchTaylor B.value T (J + 2) z‖ ≤ e * |z.im| ^ (J + 3) := by
      have h₂ := norm_add_le (sheet.graph (T.input z) - branchTaylor B.value T (N - 1) z)
        (branchTaylor B.value T (N - 1) z - branchTaylor B.value T (J + 3 - 1) z)
      rw [sub_add_sub_cancel] at h₂
      have h₃ := gap (lo := J + 3) (hi := N) (by omega) (by omega) (by omega)
      rw [value]
      calc
        _ ≤ v ^ (J + 3) + Cb * N * v ^ (J + 3) := by
          change ‖sheet.graph (T.input z) - branchTaylor B.value T (J + 3 - 1) z‖ ≤ _
          linarith
        _ = (1 + Cb * N) * v ^ (J + 3) := by ring
        _ ≤ e * v ^ (J + 3) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ Cb * broad := by positivity
          dsimp only [e]
          linarith
    refine ⟨sheet, sheetLift, fun h => (inside h.1 h.2 _ rootNear).of_logarithm W.logarithm.symm, root, ?_⟩
    -- the root lies near the centre of the record
    have toBroad := gap (lo := Y.broad + 1) (hi := N) (by omega) deep (by omega)
    have fromBroad := gap (lo := Y.broad + 1) (hi := Y.order + 1) (by omega) (by omega) (by omega)
    have centre : ‖sheet.graph (T.input z) - curveCentre Y.branch Y.order (testCurve T sign z.re) v‖ < v ^ Y.broad := by
      rw [scheme.branch, curveCentre_testCurve T sign B.value Y.order past]
      have h₁ := norm_add_le (sheet.graph (T.input z) - branchTaylor B.value T (N - 1) z)
        (branchTaylor B.value T (N - 1) z - branchTaylor B.value T (Y.broad + 1 - 1) z)
      rw [sub_add_sub_cancel] at h₁
      have h₂ := norm_add_le (sheet.graph (T.input z) - branchTaylor B.value T (Y.broad + 1 - 1) z)
        (branchTaylor B.value T (Y.broad + 1 - 1) z - branchTaylor B.value T (Y.order + 1 - 1) z)
      rw [sub_add_sub_cancel, norm_sub_rev (branchTaylor B.value T (Y.broad + 1 - 1) z)] at h₂
      simp only [Nat.add_sub_cancel] at h₁ h₂ toBroad fromBroad
      have h₃ : C * v ^ N ≤ C * v ^ (Y.broad + 1) := mul_le_mul_of_nonneg_left (lower deep) C0.le
      push_cast at fromBroad
      have paid : (C + Cb * N + Cb * (Y.order + 1)) * v ^ (Y.broad + 1) ≤ 1 / 2 * v ^ Y.broad := by
        have h : (C + Cb * N + Cb * (Y.order + 1)) * v ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_right (by dsimp only [total]; linarith) v0.le).trans cheap
        calc _ = (C + Cb * N + Cb * (Y.order + 1)) * v * v ^ Y.broad := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
      have strict : 1 / 2 * v ^ Y.broad < v ^ Y.broad := by linarith [pow_pos v0 Y.broad]
      calc
        _ ≤ (C + Cb * N + Cb * (Y.order + 1)) * v ^ (Y.broad + 1) := by
          refine h₂.trans ?_
          linarith
        _ ≤ _ := paid
        _ < _ := strict
    -- the equations have a single zero in the ball of the record
    have singles := fiberTube_single chart source (g := sheet.graph) (ρ := 4 * v ^ Y.broad) (by positivity) continuous
      (fun x hx => by
        refine ball_ x ?_
        rw [value]
        have h₁ := norm_add_le (x - sheet.graph (T.input z)) (sheet.graph (T.input z) - branchTaylor B.value T (N - 1) z)
        rw [sub_add_sub_cancel] at h₁
        have h₂ := norm_add_le (x - branchTaylor B.value T (N - 1) z)
          (branchTaylor B.value T (N - 1) z - branchTaylor B.value T (J + 3 - 1) z)
        rw [sub_add_sub_cancel] at h₂
        have h₃ := gap (lo := J + 3) (hi := N) (by omega) (by omega) (by omega)
        have h₄ : 4 * v ^ Y.broad ≤ 4 * v ^ (J + 3) := mul_le_mul_of_nonneg_left (lower fine) (by norm_num)
        calc
          _ ≤ 4 * v ^ (J + 3) + v ^ (J + 3) + Cb * N * v ^ (J + 3) := by
            change ‖x - branchTaylor B.value T (J + 3 - 1) z‖ ≤ _
            linarith
          _ = (5 + Cb * N) * v ^ (J + 3) := by ring
          _ ≤ e * v ^ (J + 3) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : 0 ≤ Cb * broad := by positivity
            dsimp only [e]
            linarith)
    rw [lift] at singles
    have zeros := testedSheet_zero_near sheet
    rw [sheetLift] at zeros
    have sample : CurveSample Y (T.input z) (sheet.graph (T.input z)) v size (testCurve T sign z.re) :=
      ⟨v0, curve.short, size1, curve.cheap, curve.curve, curve.ordinary, centre⟩
    have node : S.context.firstBand.val = 0 := S.context.firstBand_zero
    unfold pathMark
    by_cases atFirst : j = S.context.firstBand
    · have zero : j.val = 0 := by rw [atFirst]; exact node
      simp only [if_pos atFirst]
      exact sample.firstBand_near (E := fun i => (P.equation i).central) continuous
        (zeros.mono fun w h => h.central_of_first zero) (singles.mono fun w h => h.2 zero) fun l =>
          ⟨T.path.freeLog z l, by simp only [PacketTest.input, Fin.append_right], curve.first zero l⟩
    · simp only [if_neg atFirst]
      obtain ⟨last, isLast, terminal⟩ := exists_lastFree (tuned i).follows
      exact sample.path_near (E := fun i => (P.equation i).raw sign ⟨j.castSucc, 0⟩) (path := T.path.freeLog) (sign := sign)
        (z := z) continuous zeros (singles.mono fun w h => h.1)
        (fun s l => by simp only [testCurve, Fin.append_right]) curve.smooth isLast curve.low curve.inner
        (by simp only [PacketTest.input, Fin.append_right]; rw [terminal])
  refine ⟨first, fun a ha l => (jetsB a (ha.trans Nd) l).trans (by dsimp only [C]; linarith), ⟨curve.low, curve.inner,
    fun R' B' same => (rootWith B'.value R'.problem.linearization
      (PacketRealImplicitRoom.limitingComplexJacobian_real R') same).imp fun _ h =>
        ⟨h.1, h.2.1, tubeRootAt_of_with h.2.2.1, h.2.2.2⟩,
    rootWith B.value (squareRealLinearization P) (fun v => limitingComplexJacobian_real (squareRealLinearization P) v)
      (Eventually.of_forall fun _ => rfl)⟩⟩

/-- The recorded contracted roots of the equations from their comparison tubes around the branch.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,223–241,663–709,825–939,998–1004`. -/
theorem exists_testRoots_at {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {J : ℕ} {Y : CentreScheme F n q}
    (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power) (fine : J + 3 ≤ Y.broad)
    (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N) (deep : Y.broad < N)
    {weight₀ power₀ outer β : ℝ} {V : Set (Space n)} {side : ℝ} {join : Fin m → ℝ} {jets : ℕ} {lead : ℝ}
    (tubes : BranchTubesIn X room B mark power J N (max N (Y.order + 1)) 1 weight₀ power₀ outer β V side join jets lead) :
    TestRootsIn X room B mark power N broad Y weight₀ power₀ outer β (V ∩ Y.room) side join
      (max jets (max 2 (Y.order + 1))) lead := by
  intro R ι A weight joins jet taylor back angular tuned explicit slowA floor control inner less powers
  have jet₂ : 2 ≤ R.jetOrder := ((le_max_left _ _).trans (le_max_right _ _)).trans jet
  have jet₃ : Y.order + 1 ≤ R.jetOrder := ((le_max_right _ _).trans (le_max_right _ _)).trans jet
  have taylor₃ : Y.order + 1 ≤ R.taylorOrder := ((le_max_right _ _).trans (le_max_right _ _)).trans taylor
  exact exists_testRootsForFamily X anchors room B scheme exponent fine centred low mid deep A jet₂ jet₃ taylor₃ tuned control
    (tubes A weight joins ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor) back
      angular tuned explicit slowA floor control inner less powers)

/-- The equations of a square have a recorded contracted root at every far target of a tuned family, with one lead for
every backstep and every join ceilings below a cap.
Source: `03-separation.tex:91–147,191–204`; `04-calculus.tex:46–77,95–109,223–241,663–709,825–939,998–1004`. -/
theorem exists_testRoots {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    {power : ℝ} (leads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart power mark) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem)
    {order : ℕ} (serve : ServesFrame W.chart mark order power) {J : ℕ} (orders : order ≤ J)
    {Y : CentreScheme F n q} (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power)
    (fine : J + 3 ≤ Y.broad) (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N)
    (deep : Y.broad < N) (sharp : 7 ≤ order) {weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀)
    (top : power₀ ≤ 4) (lowPower : 2 ≤ power₀) (held : Finset (Fin m)) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧ ∃ lead : ℝ, 0 ≤ lead ∧ ∀ (β : ℝ) {ceiling : Fin m → ℝ}
    (ceiling0 : ∀ j, 0 < ceiling j), (∀ j, 4 * ceiling j ≤ cap j) →
    ∃ (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
      (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧
      TestRootsIn X room B mark power N broad Y weight₀ power₀ outer β V side join jets lead := by
  classical
  obtain ⟨cap, cap0, tubesAll⟩ := exists_branchTubes X leads anchors room B serve
    orders (N := N) (d := max N (Y.order + 1)) (by omega) (le_max_left _ _) one_pos sharp weight0 strict top lowPower
    held
  obtain ⟨lead, lead0, tubesLed⟩ := tubesAll
  refine ⟨cap, cap0, lead, lead0, fun β ceiling ceiling0 capped => ?_⟩
  obtain ⟨V, side, join, jets, openV, inV, join0, tubes⟩ := tubesLed β ceiling0 capped
  exact ⟨V ∩ Y.room, side, join, _, openV.inter scheme.room_open, ⟨inV, scheme.room_contains⟩, join0,
    (exists_testRoots_at X anchors room B scheme exponent fine centred low mid deep tubes)⟩

/-- Over a square read in one room up to each order and a chart which serves every request in one neighbourhood with
the starts of the trials and one lead per class, with angular laws of one room, the equations of the square have
recorded contracted roots, below one cap of the join ceilings fixed before the orders and a floor of the ceilings of
the service, for each bound of the orders in one neighbourhood for every sheet order up to the bound, with one lead for
every backstep.
Source: `03-separation.tex:91–147,191–204`; `04-calculus.tex:46–77,95–109,223–241,663–709,825–939,998–1004`. -/
theorem exists_roomTestRoots {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near₀ : Set (ComplexSpace (n + q))}
    (serves : OrderJetCeilings (JointGrowth.ServesStartsLed W.chart mark order power near₀))
    (opened₀ : IsOpen near₀) (inside₀ : complexify (Fin.append b u) ∈ near₀)
    (leads : ∀ c, RoomReadLeads (S.tuple.core c) W.chart power mark) {J : ℕ} (orders : order ≤ J)
    {Y : CentreScheme F n q} (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power)
    (fine : J + 3 ≤ Y.broad) (centred : Y.broad ≤ Y.order) {broad : ℕ} (low : J + 3 ≤ broad) (sharp : 7 ≤ order)
    {weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4)
    (lowPower : 2 ≤ power₀) (held : Finset (Fin m)) {floor : Fin m → ℝ} (floor0 : ∀ j, 0 < floor j)
    (floorServes : ∀ T : ℕ, ∃ jets : ℕ, ∀ Wf : PacketRequest m (n + q) k (Fin.append b u), Wf.jetOrder ≤ T →
      Wf.taylorOrder ≤ T → (∀ j, Wf.maximumJoinEpsilon j ≤ floor j) →
      JointGrowth.ServesStartsLed W.chart mark order power near₀ jets Wf) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧
    ∀ T : ℕ, ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧ ∀ {N : ℕ}, broad < N → Y.broad < N → N ≤ T →
      ∃ jets : ℕ, ∃ lead : ℝ, 0 ≤ lead ∧ ∀ (β : ℝ) {ceiling : Fin m → ℝ}
      (ceiling0 : ∀ j, 0 < ceiling j), (∀ j, 4 * ceiling j ≤ cap j) → ∃ (side : ℝ) (join : Fin m → ℝ),
      (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧
      TestRootsIn X room B mark power N broad Y weight₀ power₀ outer β V side join jets lead := by
  classical
  obtain ⟨cap, cap0, tubesAllT⟩ := exists_roomBranchTubes X oneRoom anchors room B serves opened₀ inside₀ leads
    one_pos sharp weight0 strict top lowPower held floor0 floorServes
  refine ⟨cap, cap0, fun T => ?_⟩
  obtain ⟨V, openV, inV, tubesAll⟩ := tubesAllT (max T (Y.order + 1))
  refine ⟨V ∩ Y.room, openV.inter scheme.room_open, ⟨inV, scheme.room_contains⟩, fun {N} mid deep belowN => ?_⟩
  obtain ⟨jets, tubesN⟩ := tubesAll (J := J) (N := N) (d := max N (Y.order + 1)) orders (by omega)
    (le_max_left _ _) (max_le_max belowN le_rfl)
  obtain ⟨lead, lead0, tubesLed⟩ := tubesN
  refine ⟨max jets (max 2 (Y.order + 1)), lead, lead0, fun β ceiling ceiling0 capped => ?_⟩
  obtain ⟨side, join, join0, tubes⟩ := tubesLed β ceiling0 capped
  exact ⟨side, join, join0, exists_testRoots_at X anchors room B scheme exponent fine centred low mid deep tubes⟩
#print axioms exists_testRootsForFamily
#print axioms exists_testRoots_at
#print axioms exists_testRoots
#print axioms exists_roomTestRoots

end Hilbert16.CleanRoom
