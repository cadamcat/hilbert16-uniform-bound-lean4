import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathEquation
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealTimeUnknownPoint
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealVectorIndependentJet
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchRayJets
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.ClockMixedWeights
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.JetStrips
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PrescribedFamily
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RealPathFrameWeights
import Hilbert16.CleanRoom.Calculus.RealTimeComparisonGraph
import Hilbert16.CleanRoom.Calculus.SampledPacketTimeJets
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.StripHardConstants
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The branch of a wide square

The jets of the real branch over a far region along far rays, and the bounds of the backgrounds of a solved
chart on it. The proofs read the estimates of the square at far real points only.
Source: `04-calculus.tex:46–77,540–605,663–694,795–869,943–967`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CoreSquare

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped Topology ContDiff

variable {Tag T₀ Lift : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

open private realTimeEquation_smoothAt realTimeFrame_eq from Hilbert16.CleanRoom.Calculus.RealTimeComparisonGraph

/-- The real branch is as close as wanted to the limiting root, and its positive jets are paid by those of the ordinary
tests and by the smallest clock, at all far columns of the tuned families with strips in one neighbourhood.
Source: `04-calculus.tex:46–77,540–605,675–687,839–869,943–967`. -/
def BranchRayJetsIn (S : CoreSquare P) (room : CoreRoom S) (B : RealOrdinaryBranch room.problem) (d : ℕ)
    (near : Set (ComplexSpace n)) (jets : ℕ) (ρ : ℝ) : Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι),
    jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
    (∀ i, TunedFreeRules (A.test i).path) →
    ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
      (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
      O.SlowAbout (fun i => (A.test i).path.anchor) O.start →
      ∃ (K : ℝ) (far : RateThreshold m), 0 < K ∧ CommonFar A far ∧
        ∀ i (lower t : ℝ), lower < t → (A.test i).workingAnchor - R₁.backstep ≤ lower →
          O.start i ≤ lower → FreeRay S.context (A.test i).path lower → far.Ready (A.test i).path t →
          freePathInput (A.test i).path (O.reference i) t ∈ room.problem.sourceDomain →
          ‖B.value (freePathInput (A.test i).path (O.reference i) t) - u‖ < ρ ∧
          ∀ η : ℝ, 0 ≤ η →
            (∀ l a, 1 ≤ a → a ≤ d → ‖realJet a (fun s => (O.reference i s l : ℂ)) t‖ ≤ η) →
            ∀ a, 0 < a → a ≤ d → ∀ l,
              ‖realJet a (fun s => (B.value (freePathInput (A.test i).path (O.reference i) s) l : ℂ)) t‖ ≤
                K * (η + Real.exp (-Real.exp t))

/-- The real branch is as close as wanted to the limiting root at the far columns of the tuned families with strips
in one ball about the ordinary point; the ball does not depend on the order.
Source: `04-calculus.tex:46–77,540–605,675–687,839–869,943–967`. -/
theorem branchRayJets_at (S : CoreSquare P) (anchors : PacketRegimeWitness C₀) (room : CoreRoom S)
    (B : RealOrdinaryBranch room.problem) {N : Set (Space (n + q))} (opened : IsOpen N) (inside : Fin.append b u ∈ N)
    {ρ : ℝ} (radius : 0 < ρ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ d jets : ℕ, S.PointReadsIn N d jets →
      BranchRayJetsIn S room B d (ball (Blueprint.complexify b) κ₀) (max jets (d + 2)) ρ := by
  classical
  -- the ordinary neighbourhood and the distance of the branch from the limiting root
  let size := ‖room.problem.linearization.symm.toContinuousLinearMap‖
  have sized : 0 ≤ size := norm_nonneg _
  obtain ⟨σ, σPositive, σFit⟩ := Metric.isOpen_iff.mp opened _ inside
  let r := min σ ρ
  have rPositive : 0 < r := lt_min σPositive radius
  let ε := r / (8 * (size + 1))
  have εPositive : 0 < ε := by positivity
  obtain ⟨τ, τPositive, τFit⟩ := Metric.eventually_nhds_iff_ball.mp (leadingCoefficient_small P εPositive)
  let κ₀ := min 1 (min σ τ)
  have κPositive : 0 < κ₀ := lt_min one_pos (lt_min σPositive τPositive)
  refine ⟨κ₀, κPositive, fun d jets reads => ?_⟩
  intro n₁ b₁ R₁ ι A jetOrder taylorOrder tuned O box compact fit range flat
  let W : PacketRequest m n k b :=
    { (ExactZeroCharts.packet_request_nonempty m n k b).some with
      jetOrder := d
      taylorOrder := 0
      backstep := R₁.backstep + 1
      backstep_positive := by linarith [R₁.backstep_positive]
      ordinary := concentricRoom b one_pos
      ordinaryDomainRequirements := [] }
  obtain ⟨M, mPositive, paid⟩ := reads A ((le_max_left _ _).trans jetOrder) ((le_max_left _ _).trans taylorOrder)
    tuned
  obtain ⟨H, common, member⟩ := controlledFamily_prescribedFamily anchors A W
    ((Nat.le_add_left 2 d).trans ((le_max_right _ _).trans jetOrder))
    (by change d + 0 + 2 ≤ R₁.jetOrder + R₁.taylorOrder; have := (le_max_right jets (d + 2)).trans jetOrder; omega)
    (lt_add_one _ : R₁.backstep < R₁.backstep + 1) tuned (size := 1) one_pos O.width_positive
  -- one auxiliary family runs over all far columns
  let κ := {p : ι × ℝ × ℝ // H.Ready (A.test p.1).path p.2.2 ∧ p.2.1 < p.2.2 ∧
    (A.test p.1).workingAnchor - R₁.backstep ≤ p.2.1 ∧ O.start p.1 ≤ p.2.1}
  have wide : box ⊆ W.ordinary.larger := fun x hx =>
    ball_subset_ball (by have := min_le_left 1 (min σ τ); linarith) (fit hx)
  obtain ⟨V, -, -, data, floors⟩ := member κ (fun a => a.1.1) (fun a => a.1.2.2) (fun a => a.1.2.1) (fun _ _ => 0)
    (O.reindex fun a : κ => a.1.1) rfl (fun a z hz => wide (range a.1.1 hz)) (fun a => a.2.2.2.2)
    ((flat.reindex fun a : κ => a.1.1).later fun a => a.2.2.2.2) (fun a => a.2.1) (fun a => a.2.2.1)
    (fun a => a.2.2.2.1) (fun _ => analyticOnNhd_const) (fun _ _ _ _ => by simp) (fun _ _ _ => rfl)
  let weight : ℝ := (d : ℝ) * V.commonBound + 1
  let count := timeJetChainCount ((n + k) + q) d * (max 1 V.commonBound ^ d * max M 1)
  have countNonneg : 0 ≤ count := by
    have : 0 ≤ timeJetChainCount ((n + k) + q) d := timeJetChainCount_nonneg _ _
    positivity
  let total := count * max 1 V.commonBound
  have totalNonneg : 0 ≤ total := by positivity
  obtain ⟨K, kNonneg, pay⟩ := realTimeComparison_sampled_jet_le B d totalNonneg
  obtain ⟨H₁, common₁, first⟩ := paid 0 ε εPositive
  obtain ⟨H₂, common₂, second⟩ := paid weight 1 one_pos
  obtain ⟨H₃, common₃, orderly⟩ := referenceLog_antitone_at_commonFar V
  obtain ⟨H₄, common₄, carried⟩ := floors H₃ common₃
  refine ⟨K * count + 1, ⟨((H.comparisons ++ H₁.comparisons) ++ H₂.comparisons) ++ H₄.comparisons⟩, by positivity,
    ((common.append common₁).append common₂).append common₄, ?_⟩
  intro i lower t before cut started ray ready source
  obtain ⟨ready', ready₄⟩ := (RateThreshold.ready_append ⟨(H.comparisons ++ H₁.comparisons) ++ H₂.comparisons⟩ H₄).mp ready
  obtain ⟨ready'', ready₂⟩ := (RateThreshold.ready_append ⟨H.comparisons ++ H₁.comparisons⟩ H₂).mp ready'
  obtain ⟨ready₀, ready₁⟩ := (RateThreshold.ready_append H H₁).mp ready''
  let y := freePathInput (A.test i).path (O.reference i) t
  have ordinaryPart : packetOrdinaryInput y = O.reference i t := by
    funext j; simp only [y, packetOrdinaryInput, freePathInput, Fin.append_left]
  have freePart : packetFreeInput y = pathFreePoint (A.test i).path t := by
    funext j; simp only [y, packetFreeInput, freePathInput, Fin.append_right, pathFreePoint]
  have projected (x : Space q) : squareRealProjection n k q (Fin.append y x) =
      Fin.append (Fin.append (O.reference i t) x) (pathFreePoint (A.test i).path t) := by
    rw [squareRealProjection_append, realOrdinaryGraphInput, ordinaryPart, freePart]
  -- the ordinary part is near the ordinary point
  have close : ‖O.reference i t - b‖ < κ₀ := by
    have hit := fit (range i (O.onStrip t))
    rw [O.real_value] at hit
    refine (pi_norm_lt_iff κPositive).mpr fun j => ?_
    have h := (norm_le_pi_norm _ j).trans_lt (mem_ball_iff_norm.mp hit)
    have read : ((fun j => (O.reference i t j : ℂ)) - Blueprint.complexify b) j =
        (((O.reference i t - b) j : ℝ) : ℂ) := by simp [Blueprint.complexify]
    rw [read, Complex.norm_real] at h
    exact h
  have joined {x : Space q} {s : ℝ} (positive : 0 < s) (left : ‖O.reference i t - b‖ < s) (right : ‖x - u‖ < s) :
      Fin.append (O.reference i t) x ∈ ball (Fin.append b u) s := by
    refine mem_ball_iff_norm.mpr ((pi_norm_lt_iff positive).mpr fun j => ?_)
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [Pi.sub_apply, Fin.append_left] using (norm_le_pi_norm _ l).trans_lt left
    · simpa only [Pi.sub_apply, Fin.append_right] using (norm_le_pi_norm _ l).trans_lt right
  have closeσ : ‖O.reference i t - b‖ < σ := close.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have closeτ : ‖O.reference i t - b‖ < τ := close.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the equation at the limiting root
  have limit := first i lower t before cut ray ready₁ (Fin.append (O.reference i t) u)
    (σFit (joined σPositive closeσ (by rwa [sub_self, norm_zero]))) (Fin.append y u) (projected u)
  have residual : ‖room.problem.equation (Fin.append y u)‖ ≤ 2 * ε := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun c => ?_
    rw [room.actual_equation]
    have value := limit.value c
    have leading := τFit _ (joined τPositive closeτ (by rwa [sub_self, norm_zero])) c
    have triangle := norm_add_le ((S.equation (Fin.append y u) c : ℂ) -
      ((P.equation c).coefficient true 0).value (Blueprint.complexify (Fin.append (O.reference i t) u)))
      (((P.equation c).coefficient true 0).value (Blueprint.complexify (Fin.append (O.reference i t) u)))
    rw [sub_add_cancel, Complex.norm_real] at triangle
    linarith
  have distance : ‖B.value y - u‖ < r := by
    have h := B.correction y source
    rw [room.root_eq] at h
    have operator := room.problem.linearization.symm.toContinuousLinearMap.le_opNorm
      (room.problem.equation (Fin.append y u))
    change ‖room.problem.linearization.symm (room.problem.equation (Fin.append y u))‖ ≤
      size * ‖room.problem.equation (Fin.append y u)‖ at operator
    have product : size * ‖room.problem.equation (Fin.append y u)‖ ≤ (size + 1) * (2 * ε) :=
      mul_le_mul (by linarith) residual (norm_nonneg _) (by positivity)
    have value : (size + 1) * (2 * ε) = r / 4 := by
      dsimp only [ε]
      field_simp
      ring
    linarith
  refine ⟨distance.trans_le (min_le_right _ _), fun η nonneg ordinary => ?_⟩
  -- the equation at the branch
  have root := second i lower t before cut ray ready₂ (Fin.append (O.reference i t) (B.value y))
    (σFit (joined σPositive closeσ (distance.trans_le (min_le_left _ _)))) (Fin.append y (B.value y))
    (projected (B.value y))
  let a : κ := ⟨(i, lower, t), ready₀, before, cut, started⟩
  have freeLog : (V.test a).path.freeLog = (A.test i).path.freeLog := (data a).2.1
  have testReference : (V.test a).ordinary.real_reference = O.reference i := by
    rw [(data a).1]
    exact (O.reindex fun a : κ => a.1.1).test_reference _ a
  have path (s : ℝ) : packetRealSourcePath (V.test a) s = freePathInput (A.test i).path (O.reference i) s := by
    simp only [packetRealSourcePath, freePathInput, freeLog, testReference]
  have input : packetRealSourcePath (V.test a) = freePathInput (A.test i).path (O.reference i) := funext path
  have past : (V.test a).workingAnchor - W.backstep < t := by
    rw [← (V.test a).geometry_backstep]
    exact (data a).2.2.2.2.2.2.1
  have pathStart : (V.test a).path.start < t := (V.test a).path_backstep.trans_lt past
  have oldStart : (A.test i).path.start < t := ((A.test i).path_backstep.trans cut).trans_lt before
  have logs (l : Fin k) : (V.test a).path.referenceLog (F.freeNode l) t = (A.test i).path.referenceLog (F.freeNode l) t := by
    rw [FreePath.free_agreement _ l _ pathStart, FreePath.free_agreement _ l _ oldStart, freeLog]
  let modulus : VanishingModulus := {
    value := fun s => if s ≤ t then η else 0
    nonnegative := fun s => by split_ifs; exacts [nonneg, le_rfl]
    tends_zero := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop t] with s later
      rw [if_neg (not_le.mpr later)] }
  have here : modulus.value t = η := if_pos le_rfl
  have bandRoom := (data a).2.2.2.2.2.2.2.1 true S.context.firstBand S.context.firstBand_zero
  have frames := realTimePacket_frameBounds V a true S.context.firstBand S.context.firstBand_zero
    (P := room.problem) (u := t) (x := B.value y) (d := d) (C := M) bandRoom.1
    (orderly a t (carried a ready₄)) le_rfl modulus
    (fun l e low high => by rw [testReference, here]; exact ordinary l e low high)
    (by
      rw [input, room.actual_equation]
      exact (squareRealEquation_analytic S _ root.room).contDiffAt)
    (fun e _ high word nonfree => by
      rw [input, room.actual_equation]
      exact root.ordinary e high word nonfree)
    (fun e _ high word l uses earliest => by
      rw [input, room.actual_equation, logs]
      exact root.free e high word l uses earliest)
  have analytic : AnalyticAt ℝ (packetRealSourcePath (V.test a)) t :=
    realTestPath_analyticAt_backstep (V.test a) S.context.firstBand S.context.firstBand_zero past
  have admitted : packetRealSourcePath (V.test a) t ∈ room.problem.sourceDomain := by rw [path]; exact source
  have same : B.value (packetRealSourcePath (V.test a) t) = B.value y := by rw [path]
  have smooth := realTimeEquation_smoothAt B (d := d) analytic.contDiffAt admitted
  have words (word : List (Fin (1 + q))) (short : word.length ≤ d) :
      realVectorIndependentJet word (realImplicitPathEquation room.problem (packetRealSourcePath (V.test a)))
        (realTimeUnknownPoint t (B.value (packetRealSourcePath (V.test a) t))) =
      iteratedFDeriv ℝ word.length (realImplicitPathEquation room.problem (packetRealSourcePath (V.test a)))
        (realTimeUnknownPoint t (B.value (packetRealSourcePath (V.test a) t)))
        (fun e => (realFrame (1 + q)).vec (word.get e)) := by
    have h := realTimeFrame_eq smooth short word.get
    rwa [List.ofFn_get] at h
  have clock : (mixedClockModulus modulus).value t = η + Real.exp (-Real.exp t) := by
    change modulus.value t + _ = _
    rw [here]
  have mixedNonneg : 0 ≤ count * (η + Real.exp (-Real.exp t)) := by positivity
  intro e low high l
  have result := pay (packetRealSourcePath (V.test a)) t analytic.contDiffAt admitted
    (fun word long short => by
      rw [words word short, same]
      exact (frames word.length long short word.get).1)
    (count * (η + Real.exp (-Real.exp t))) mixedNonneg
    (fun word time short => by
      rw [words word short, same]
      obtain ⟨e, he⟩ := List.mem_iff_get.mp time
      have h := (frames word.length (List.length_pos_of_mem time) short word.get).2 ⟨e, he⟩
      rwa [clock] at h)
    e low high l
  rw [input] at result
  refine result.trans ?_
  have factor : 0 ≤ η + Real.exp (-Real.exp t) := by positivity
  nlinarith

/-- The real branch is as close as wanted to the limiting root, and its positive jets are paid by those of
the ordinary tests and by the smallest clock, at all far columns of the tuned paths of a family.
Source: `04-calculus.tex:46–77,540–605,675–687,839–869,943–967`. -/
theorem branchRayJets (S : CoreSquare P) (points : S.PointReads)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom S)
    (B : RealOrdinaryBranch room.problem) (d : ℕ) {ρ : ℝ} (radius : 0 < ρ) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
        (∀ i, TunedFreeRules (A.test i).path) →
        ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
          (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
          O.SlowAbout (fun i => (A.test i).path.anchor) O.start →
          ∃ (K : ℝ) (far : RateThreshold m), 0 < K ∧ CommonFar A far ∧
            ∀ i (lower t : ℝ), lower < t → (A.test i).workingAnchor - R₁.backstep ≤ lower →
              O.start i ≤ lower → FreeRay S.context (A.test i).path lower → far.Ready (A.test i).path t →
              freePathInput (A.test i).path (O.reference i) t ∈ room.problem.sourceDomain →
              ‖B.value (freePathInput (A.test i).path (O.reference i) t) - u‖ < ρ ∧
              ∀ η : ℝ, 0 ≤ η →
                (∀ l a, 1 ≤ a → a ≤ d → ‖realJet a (fun s => (O.reference i s l : ℂ)) t‖ ≤ η) →
                ∀ a, 0 < a → a ≤ d → ∀ l,
                  ‖realJet a (fun s => (B.value (freePathInput (A.test i).path (O.reference i) s) l : ℂ)) t‖ ≤
                    K * (η + Real.exp (-Real.exp t)) := by
  obtain ⟨N, jets, opened, inside, reads⟩ := points d
  obtain ⟨κ₀, κPositive, all⟩ := branchRayJets_at S anchors room B opened inside radius
  exact ⟨ball (Blueprint.complexify b) κ₀, max jets (d + 2), isOpen_ball, mem_ball_self κPositive, all d jets reads⟩

/-- At one order, a solved chart has slow real backgrounds in a neighbourhood inside the ball of the branch rays and
the ball of the jet strips of the old chart, when the old chart has them at that order.
Source: `04-calculus.tex:46–77,663–694,795–855,943–967`. -/
theorem slowBackground_at (S : CoreSquare P) (room : CoreRoom S) (B : RealOrdinaryBranch room.problem)
    (Z : PacketCore Lift F n b) (source : Z.realDomain ⊆ room.problem.sourceDomain)
    (freeInside : Z.freeDomain ⊆ S.context.freeDomain)
    (backgrounds : ∀ x ∈ Z.realDomain, Z.realBackgroundFunction x =
      S.context.realBackgroundFunction (realOrdinaryGraphInput x (B.value x))) (J : ℕ)
    {near₂ : Set (ComplexSpace (n + q))} (slow : JointGrowth.SlowBackgroundsIn S.context near₂ J)
    {box₂ : Set (ComplexSpace (n + q))} {N : Set (Space (n + q))} (compact₂ : IsCompact box₂) (fit₂ : box₂ ⊆ near₂)
    (strips : JetStripsIn (Fin.append b u) box₂ N)
    {ρ : ℝ} (radius : 0 < ρ) (ρFit : ball (Fin.append b u) ρ ⊆ N) {near₁ : Set (ComplexSpace n)} {jets₁ : ℕ}
    (branch : BranchRayJetsIn S room B J near₁ jets₁ ρ) {near : Set (ComplexSpace n)}
    (nearRoom : RealNeighbourhood Z near) (inBranch : near ⊆ near₁) (inBall : near ⊆ ball (Blueprint.complexify b) ρ) :
    JointGrowth.SlowBackgroundsIn Z near J := by
  classical
  obtain ⟨jets₂, slowly⟩ := slow
  refine ⟨max jets₁ jets₂, ?_⟩
  intro n₁ b₁ R₁ ι A jetOrder taylorOrder tuned O box compact fit range flat
  obtain ⟨K, far, positive, common, estimates⟩ := branch A ((le_max_left _ _).trans jetOrder)
    ((le_max_left _ _).trans taylorOrder) tuned O box compact (fit.trans inBranch) range (flat.slowAbout _)
  let κ := {p : ι × ℝ × ℝ // p.2.1 < p.2.2 ∧ (A.test p.1).workingAnchor - R₁.backstep ≤ p.2.1 ∧
    O.start p.1 ≤ p.2.1 ∧ FreeRay Z (A.test p.1).path p.2.1 ∧ far.Ready (A.test p.1).path p.2.2}
  let input (a : κ) : ℝ → Space (n + k) := freePathInput (A.test a.1.1).path (O.reference a.1.1)
  let composite (a : κ) (s : ℝ) : Space (n + q) := Fin.append (O.reference a.1.1 s) (B.value (input a s))
  have real (a : κ) {s : ℝ} (past : a.1.2.1 < s) : input a s ∈ Z.realDomain :=
    freePathInput_mem nearRoom fit range a.2.2.2.2.1 a.1.1 past
  have estimate (a : κ) := estimates a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2.1 a.2.2.2.1
    (fun s hs => freeInside (a.2.2.2.2.1 s hs)) a.2.2.2.2.2 (source (real a a.2.1))
  let v (a : κ) (e : ℕ) : Space (n + q) := fun j => iteratedDeriv e (fun s => composite a s j) a.1.2.2
  have read (a : κ) (e : ℕ) (j : Fin (n + q)) :
      realJet e (fun s => (composite a s j : ℂ)) a.1.2.2 = (v a e j : ℂ) :=
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal e _) a.1.2.2
  -- the jets of the composite are paid by those of the test and the clock
  have paid (a : κ) {η : ℝ} (nonneg : 0 ≤ η)
      (ordinary : ∀ l e, 1 ≤ e → e ≤ J → ‖realJet e (fun s => (O.reference a.1.1 s l : ℂ)) a.1.2.2‖ ≤ η)
      {e : ℕ} (low : 0 < e) (high : e ≤ J) : ‖v a e‖ ≤ η + K * (η + Real.exp (-Real.exp a.1.2.2)) := by
    have rest : 0 ≤ K * (η + Real.exp (-Real.exp a.1.2.2)) := by positivity
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have h : ‖realJet e (fun s => (composite a s j : ℂ)) a.1.2.2‖ ≤ η + K * (η + Real.exp (-Real.exp a.1.2.2)) := by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simpa only [composite, Fin.append_left] using (ordinary l e low high).trans (le_add_of_nonneg_right rest)
      · simpa only [composite, Fin.append_right] using
          ((estimate a).2 η nonneg ordinary e low high l).trans (le_add_of_nonneg_left nonneg)
    rwa [read, Complex.norm_real] at h
  let size := O.totalBound J
  have sized : 0 < size := O.totalBound_positive J
  obtain ⟨back₂, backPositive, serve⟩ := strips J (size + K * (size + 1)) (by positivity)
  have value (a : κ) : v a 0 ∈ N := by
    have zero : v a 0 = composite a a.1.2.2 := by funext j; simp only [v, iteratedDeriv_zero]
    rw [zero]
    have hit := inBall (fit (range a.1.1 (O.onStrip a.1.2.2)))
    rw [O.real_value] at hit
    refine ρFit (mem_ball_iff_norm.mpr ((pi_norm_lt_iff radius).mpr fun j => ?_))
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · have h := (norm_le_pi_norm _ l).trans_lt (mem_ball_iff_norm.mp hit)
      have same : ((fun j => (O.reference a.1.1 a.1.2.2 j : ℂ)) - Blueprint.complexify b) l =
          (((O.reference a.1.1 a.1.2.2 l - b l : ℝ)) : ℂ) := by simp [Blueprint.complexify]
      rw [same, Complex.norm_real] at h
      simpa only [Pi.sub_apply, composite, Fin.append_left] using h
    · simpa only [Pi.sub_apply, composite, Fin.append_right] using
        (norm_le_pi_norm _ l).trans_lt (estimate a).1
  obtain ⟨O₂, range₂, jets, started, -, flat₂⟩ := serve κ (fun a => a.1.2.2) v value fun a e low high => by
    refine (paid a sized.le (fun l e _ high => O.jet_le_total a.1.1 l high _) low high).trans ?_
    have clock : Real.exp (-Real.exp a.1.2.2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
    have := mul_le_mul_of_nonneg_left (show size + Real.exp (-Real.exp a.1.2.2) ≤ size + 1 by linarith) positive.le
    linarith
  obtain ⟨small, window⟩ := flat.upTo J
  have slow₂ := flat₂ (by
    refine ⟨{
      value := fun s => small.value s + K * (mixedClockModulus small).value s
      nonnegative := fun s => add_nonneg (small.nonnegative s)
        (mul_nonneg positive.le ((mixedClockModulus small).nonnegative s))
      tends_zero := by
        simpa only [mul_zero, add_zero] using
          small.tends_zero.add ((mixedClockModulus small).tends_zero.const_mul K) }, fun a e low high => ?_⟩
    exact paid a (small.nonnegative _) (fun l e low high => window e low high a.1.1 l a.1.2.2
      (a.2.2.2.1.trans a.2.1.le)) low high) O₂.start
  obtain ⟨M, H, mPositive, common₂, bound⟩ := slowly (A.reindex fun a : κ => a.1.1)
    ((le_max_right _ _).trans jetOrder) ((le_max_right _ _).trans taylorOrder) (fun a => tuned a.1.1) O₂ box₂
    compact₂ fit₂ range₂ slow₂
  refine ⟨M, ⟨far.comparisons ++ H.comparisons⟩, mPositive, common.append common₂, ?_⟩
  intro i lower t before cut start ray ready l e low
  obtain ⟨readyFar, readyH⟩ := (RateThreshold.ready_append far H).mp ready
  let a : κ := ⟨(i, lower, t), before, cut, start, ray, readyFar⟩
  have old := bound a (max lower (t - back₂)) t (max_lt before (by linarith)) (cut.trans (le_max_left _ _))
    ((started a).le.trans (le_max_right _ _)) (fun s hs => freeInside (ray s ((le_max_left _ _).trans_lt hs)))
    readyH l e low
  -- the two inputs of the old chart have the same finite jets
  have past : (A.test i).workingAnchor - R₁.backstep < t := cut.trans_lt before
  have here := source (real a before)
  have own (x : ℝ → Space n) (smooth : ContDiffAt ℝ J x t) : ContDiffAt ℝ J (freePathInput (A.test i).path x) t :=
    freePathInput_contDiffAt (A.test i) S.context.firstBand S.context.firstBand_zero past smooth
  have branchSmooth : ContDiffAt ℝ J (fun s => B.value (input a s)) t :=
    (B.analytic _ here).contDiffAt.comp t (own _ (O.reference_contDiffAt i J t))
  have compositeSmooth : ContDiffAt ℝ J (composite a) t := by
    refine contDiffAt_pi.mpr fun j => ?_
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [composite, Fin.append_left] using (contDiffAt_pi.mp (O.reference_contDiffAt i J t)) l
    · simpa only [composite, Fin.append_right] using (contDiffAt_pi.mp branchSmooth) l
  have curves (r : ℕ) (hr : r ≤ J) (j : Fin ((n + q) + k)) :
      realJet r (fun s => (freePathInput (A.test i).path (composite a) s j : ℂ)) t =
        realJet r (fun s => (freePathInput (A.test i).path (O₂.reference a) s j : ℂ)) t := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [freePathInput, Fin.append_left]
      exact (read a r l).trans (jets a r hr l).symm
    · simp only [freePathInput, Fin.append_right]
  have position : freePathInput (A.test i).path (composite a) t ∈ S.context.realDomain := by
    have h := room.context_room (input a t) here (B.value (input a t)) (room.root_room B here)
    rwa [← freePathInput_graph] at h
  let L : Space m →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)
  have compare := realJet_comp_eq (g := fun x => L (S.context.realBackgroundFunction x))
    (freePathInput_contDiffAt (A.test i) S.context.firstBand S.context.firstBand_zero past compositeSmooth)
    (freePathInput_contDiffAt (A.test i) S.context.firstBand S.context.firstBand_zero past
      (O₂.reference_contDiffAt a J t))
    (L.contDiff.comp_contDiffAt _ (S.context.realBackground_analytic _ position).contDiffAt) curves e low
  have germ : (fun s => Z.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) l) =ᶠ[𝓝 t]
      fun s => S.context.realBackgroundFunction (freePathInput (A.test i).path (composite a) s) l := by
    filter_upwards [eventually_gt_nhds before] with s late
    rw [backgrounds _ (real a late)]
    exact congrArg (fun x => S.context.realBackgroundFunction x l)
      (freePathInput_graph (A.test i).path (O.reference i) B.value s).symm
  have turn (f : ℝ → ℝ) : realJet e (fun s => (f s : ℂ)) t = ((iteratedDeriv e f t : ℝ) : ℂ) :=
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal e f) t
  change realJet e (fun s => (S.context.realBackgroundFunction (freePathInput (A.test i).path (composite a) s) l : ℂ)) t =
    realJet e (fun s => (S.context.realBackgroundFunction (freePathInput (A.test i).path (O₂.reference a) s) l : ℂ)) t
    at compare
  rw [turn, turn] at compare
  rw [germ.iteratedDeriv_eq e, Complex.ofReal_injective compare]
  exact old

/-- A solved chart has slow real backgrounds when the old chart has.
Source: `04-calculus.tex:46–77,663–694,795–855,943–967`. -/
theorem slowBackgrounds_of_branch (S : CoreSquare P) (points : S.PointReads)
    (slow : SlowBackgrounds S.context) (anchors : PacketRegimeWitness C₀) (room : CoreRoom S)
    (B : RealOrdinaryBranch room.problem) (Z : PacketCore Lift F n b)
    (source : Z.realDomain ⊆ room.problem.sourceDomain) (freeInside : Z.freeDomain ⊆ S.context.freeDomain)
    (backgrounds : ∀ x ∈ Z.realDomain, Z.realBackgroundFunction x =
      S.context.realBackgroundFunction (realOrdinaryGraphInput x (B.value x))) :
    SlowBackgrounds Z := by
  classical
  intro J
  obtain ⟨near₂, jets₂, room₂, slowly⟩ := slow J
  obtain ⟨box₂, N, compact₂, fit₂, openN, inN, strips⟩ :=
    exists_jetStrips (Fin.append b u) room₂.opened room₂.contains
  obtain ⟨ρ, radius, ρFit⟩ := Metric.isOpen_iff.mp openN _ inN
  obtain ⟨near₁, jets₁, open₁, in₁, branch⟩ := branchRayJets S points anchors room B J radius
  have own := realPart_neighbourhood Z.ordinaryDomain_open Z.ordinary_contains
  let near := near₁ ∩ (ball (Blueprint.complexify b) ρ ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ Z.ordinaryDomain})
  have nearRoom : RealNeighbourhood Z near := ⟨open₁.inter (isOpen_ball.inter own.1),
    ⟨in₁, mem_ball_self radius, own.2.1⟩, fun x hx => own.2.2 x hx.2.2⟩
  obtain ⟨jets, slowZ⟩ := slowBackground_at S room B Z source freeInside backgrounds J ⟨jets₂, slowly⟩ compact₂ fit₂
    strips radius ρFit branch nearRoom inter_subset_left fun _ hx => hx.2.1
  exact ⟨near, jets, nearRoom, slowZ⟩

#print axioms branchRayJets_at
#print axioms branchRayJets
#print axioms slowBackground_at
#print axioms slowBackgrounds_of_branch

end Hilbert16.CleanRoom.CoreSquare
