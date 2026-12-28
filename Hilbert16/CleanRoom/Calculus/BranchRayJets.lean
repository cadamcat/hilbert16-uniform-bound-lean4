import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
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
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.ClockMixedWeights
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PrescribedFamily
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RealPathFrameWeights
import Hilbert16.CleanRoom.Calculus.RealTimeComparisonGraph
import Hilbert16.CleanRoom.Calculus.SampledPacketTimeJets
import Hilbert16.CleanRoom.Calculus.SquarePointReads
import Hilbert16.CleanRoom.Calculus.SquareRealReads
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateTreeFacts
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real branch along far real rays

The real branch of a regular square is close to its limiting root at the far columns of every tuned
family, and its positive real jets along the rays of ordinary strip tests are bounded by those of the
tests and by the smallest clock. In particular they are bounded at all far columns and small on every
window on which the jets of the tests are small.
Source: `04-calculus.tex:46–77,540–605,675–687,839–869,943–967`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

open private realTimeEquation_smoothAt realTimeFrame_eq from Hilbert16.CleanRoom.Calculus.RealTimeComparisonGraph

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The leading coefficient of an equation is its limiting equation near the ordinary point.
Source: `04-calculus.tex:197–221`. -/
theorem leadingCoefficient_eventually (P : OrdinaryImplicitProblem Tag F n q b u) (c : Fin q) :
    ∀ᶠ v in 𝓝 (Fin.append b u), ((P.equation c).coefficient true 0).value (Blueprint.complexify v) =
      (P.limitingEquation v c : ℂ) := by
  have own := ((P.equation c).coefficient true 0).coefficient_germ
  have zero := P.zero_coefficient c true
  have index : ((P.equation c).tree.array true).coeff (exponentOfCoordinates m 0) =
      ((P.equation c).tree.array true).coeff 0 := by rw [exponentOfCoordinates_zero]
  exact Germ.coe_eq.mp (own.trans (congrArg Subtype.val (index.trans zero.symm)))

/-- The leading coefficients are small near the ordinary point. -/
theorem leadingCoefficient_small (P : OrdinaryImplicitProblem Tag F n q b u) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ v in 𝓝 (Fin.append b u), ∀ c,
      ‖((P.equation c).coefficient true 0).value (Blueprint.complexify v)‖ ≤ ε := by
  refine Filter.eventually_all.mpr fun c => ?_
  have continuous := (continuous_apply c).continuousAt.comp P.limiting_analytic.continuousAt
  have limit : Tendsto (fun v => P.limitingEquation v c) (𝓝 (Fin.append b u)) (𝓝 0) := by
    have h : Tendsto (fun v => P.limitingEquation v c) (𝓝 (Fin.append b u))
        (𝓝 (P.limitingEquation (Fin.append b u) c)) := continuous
    rwa [P.limiting_zero] at h
  filter_upwards [leadingCoefficient_eventually P c, limit.eventually (ball_mem_nhds 0 positive)] with v eq near
  rw [eq, Complex.norm_real]
  exact (mem_ball_zero_iff.mp near).le

/-- The real branch is as close as wanted to the limiting root, and its positive jets are paid by those of
the ordinary tests and by the smallest clock, at all far columns of the tuned paths of a family, explicit from their
working starts, which lie a lead past a lower end beyond the cut, where a threshold fixed with the family is ready and from one unit before which the free
inputs stay in the room. Source: `04-calculus.tex:46–77,540–605,675–687,839–869,943–967`. -/
theorem branchRayJets (S : RealSquarePacketSystem P) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (large : 2 < power) (serves : ServesFrame S.context mark order power)
    (slow : SlowBackgrounds S.context) (anchors : PacketRegimeWitness C₀)
    (laws : ∀ c, AngularChartLaw (S.tuple.core c) S.context power mark) (room : PacketRealImplicitRoom S)
    (B : RealOrdinaryBranch room.problem) (d : ℕ) {ρ : ℝ} (radius : 0 < ρ) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
          (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
          O.SlowAbout (fun i => (A.test i).path.anchor) O.start →
          ∃ (K L : ℝ) (start far : RateThreshold m), 0 < K ∧ 0 ≤ L ∧ CommonFar A start ∧ CommonFar A far ∧
            ∀ i (lower t : ℝ), (A.test i).workingAnchor - R₁.backstep < lower → O.start i ≤ lower →
              FreeRay S.context (A.test i).path (lower - 1) → start.Ready (A.test i).path lower → lower + L < t →
              far.Ready (A.test i).path t →
              freePathInput (A.test i).path (O.reference i) t ∈ room.problem.sourceDomain →
              ‖B.value (freePathInput (A.test i).path (O.reference i) t) - u‖ < ρ ∧
              ∀ η : ℝ, 0 ≤ η →
                (∀ l a, 1 ≤ a → a ≤ d → ‖realJet a (fun s => (O.reference i s l : ℂ)) t‖ ≤ η) →
                ∀ a, 0 < a → a ≤ d → ∀ l,
                  ‖realJet a (fun s => (B.value (freePathInput (A.test i).path (O.reference i) s) l : ℂ)) t‖ ≤
                    K * (η + Real.exp (-Real.exp t)) := by
  classical
  obtain ⟨N, jets, opened, inside, reads⟩ := squarePointReads S large serves slow anchors laws d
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
  refine ⟨ball (Blueprint.complexify b) κ₀, max jets (d + 2), isOpen_ball, mem_ball_self κPositive, ?_⟩
  intro n₁ b₁ R₁ ι A jetOrder taylorOrder tuned explicit O box compact fit range flat
  let W : PacketRequest m n k b :=
    { (ExactZeroCharts.packet_request_nonempty m n k b).some with
      jetOrder := d
      taylorOrder := 0
      backstep := R₁.backstep + 1
      backstep_positive := by linarith [R₁.backstep_positive]
      ordinary := concentricRoom b one_pos
      ordinaryDomainRequirements := [] }
  obtain ⟨start, M, lead, commonStart, mPositive, lead0, paid⟩ := reads A ((le_max_left _ _).trans jetOrder)
    ((le_max_left _ _).trans taylorOrder) tuned explicit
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
  refine ⟨K * count + 1, lead 0 ε + lead weight 1, start,
    ⟨((H.comparisons ++ H₁.comparisons) ++ H₂.comparisons) ++ H₄.comparisons⟩, by positivity,
    add_nonneg (lead0 0 ε) (lead0 weight 1), commonStart, ((common.append common₁).append common₂).append common₄, ?_⟩
  intro i lower t cut started ray readyStart leading ready source
  have lead₁ : lower + lead 0 ε < t := by linarith [lead0 weight 1]
  have lead₂ : lower + lead weight 1 < t := by linarith [lead0 0 ε]
  have before : lower < t := by linarith [lead0 0 ε]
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
  have limit := first i lower t cut ray readyStart lead₁ ready₁ (Fin.append (O.reference i t) u)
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
  have root := second i lower t cut ray readyStart lead₂ ready₂ (Fin.append (O.reference i t) (B.value y))
    (σFit (joined σPositive closeσ (distance.trans_le (min_le_left _ _)))) (Fin.append y (B.value y))
    (projected (B.value y))
  let a : κ := ⟨(i, lower, t), ready₀, before, cut.le, started⟩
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
  have oldStart : (A.test i).path.start < t := ((A.test i).path_backstep.trans cut.le).trans_lt before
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

#print axioms leadingCoefficient_eventually
#print axioms branchRayJets

end Hilbert16.CleanRoom
