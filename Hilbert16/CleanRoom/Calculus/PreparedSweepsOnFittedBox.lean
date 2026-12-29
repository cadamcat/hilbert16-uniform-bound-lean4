import Hilbert16.CleanRoom.Calculus.PreparedFarGraphTrialBox
import Hilbert16.CleanRoom.Calculus.SolvedColumnCurves
/-! # The selected sweeps in the ordinary graph neighbourhood -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}

def SheetGraph.SweepsOnPreimage (G : SheetGraph X L weight) (zone : Set (ComplexSpace n)) (bound₀ : ℕ) : Prop :=
  ∀ {U : Set (ComplexSpace (n + q))}, IsOpen U → Convex ℝ U → Blueprint.complexify (Fin.append b u) ∈ U →
      ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
        zone ∩ (L.complexDomain ∩ L.complexInput ⁻¹' U) ⊆ near ∧
      ∀ {σ : Type} (old : CurveSweeps W.chart σ), U ⊆ old.near → old.order ≤ bound₀ →
        ∃ next : CurveSweeps G.wideChartCore σ, next.near = near ∧ next.order = max bound₀ 2 ∧
          (∀ c y, next.value c y = old.value c (realOrdinaryGraphInput y (G.wide.value y))) ∧
          next.owner = old.owner ∧ next.offset = old.offset ∧ next.period = old.period

theorem SheetGraph.wideChartCore_sweeps_of_curveJets (G : SheetGraph X L weight)
    (anchors : PacketRegimeWitness C₀) {Vo : Set (Space n)} (openVo : IsOpen Vo) (inVo : b ∈ Vo) :
    ∃ zone : Set (ComplexSpace n), IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧
      ∀ bound₀, G.CurveJetsOn Vo bound₀ → G.SweepsOnPreimage zone bound₀ := by
  classical
  obtain ⟨zone, op, mem, read⟩ := G.preparedFarGraphTrials_onPreimage anchors.flag_saturated
  let real : ComplexSpace n → Space n := fun z j => (z j).re
  have realContinuous : Continuous real := continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
  refine ⟨zone ∩ real ⁻¹' Vo, op.inter (openVo.preimage realContinuous),
    ⟨mem, by simpa [real, Blueprint.complexify] using inVo⟩, ?_⟩
  intro bound₀ jets U opened convex centreIn
  obtain ⟨K, _, family⟩ := jets
  obtain ⟨graphNear, openGraph, germGraph, sub, readBox⟩ := read opened convex centreIn
  let near := graphNear ∩ real ⁻¹' Vo
  have germ : Blueprint.complexify b ∈ near := ⟨germGraph, by simpa [real, Blueprint.complexify] using inVo⟩
  have openedNear : IsOpen near := openGraph.inter (openVo.preimage realContinuous)
  refine ⟨near, openedNear, germ, fun _ h => ⟨sub ⟨h.1.1, h.2⟩, h.1.2⟩, ?_⟩
  intro σ old oldRoom oldOrder
  refine ⟨{ value := fun c y => old.value c (realOrdinaryGraphInput y (G.wide.value y))
            owner := old.owner
            offset := old.offset
            period := old.period
            period_positive := old.period_positive
            near := near
            near_open := openedNear
            near_mem := germ
            order := max bound₀ 2
            far := ?_ }, rfl, rfl, (fun _ _ => rfl), rfl, rfl, rfl⟩
  intro n₁ b₁ R₁ ι A jetD taylorD tuned box compact fit M
  obtain ⟨oldBox, δ, compactOld, _, boxFits, positive, graphAt⟩ :=
    readBox box compact (fit.trans inter_subset_left)
  have jet₀ : old.order ≤ R₁.jetOrder := oldOrder.trans ((le_max_left _ _).trans jetD)
  have taylor₀ : old.order ≤ R₁.taylorOrder := oldOrder.trans ((le_max_left _ _).trans taylorD)
  have two : 2 ≤ R₁.jetOrder := (le_max_right _ _).trans jetD
  obtain ⟨farW, commonW, curve⟩ := family A two tuned
  obtain ⟨farG, commonG, graph⟩ := graphAt A tuned
  have inner0 : (0 : ℝ) ≤ max (‖u‖ + G.room.problem.radius)
      (((n + k + 1 : ℕ) : ℝ) ^ bound₀ * (max 1 M ^ bound₀ * max K 1)) := by
    have h₁ : (0 : ℝ) ≤ max 1 M := zero_le_one.trans (le_max_left _ _)
    have h₂ : (0 : ℝ) ≤ max K 1 := zero_le_one.trans (le_max_right _ _)
    have h₃ : (0 : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by positivity
    exact (mul_nonneg (pow_nonneg h₃ _) (mul_nonneg (pow_nonneg h₁ _) h₂)).trans (le_max_right _ _)
  let bound : ℝ := (bound₀.factorial : ℝ) * max (‖u‖ + G.room.problem.radius)
    (((n + k + 1 : ℕ) : ℝ) ^ bound₀ * (max 1 M ^ bound₀ * max K 1))
  have bound0 : 0 ≤ bound := mul_nonneg (Nat.cast_nonneg _) inner0
  obtain ⟨Cst, hCst, far₀⟩ := old.far A jet₀ taylor₀ tuned oldBox compactOld (boxFits.trans oldRoom) (max M bound)
  refine ⟨Cst, hCst, fun Xf Vf => ?_⟩
  obtain ⟨H₀, common₀, data⟩ := far₀ Xf Vf
  refine ⟨⟨H₀.comparisons ++ (farG.comparisons ++ farW.comparisons)⟩, common₀.append (commonG.append commonW), ?_⟩
  intro i x t length start curves c s' t' hs ht
  let Q := (A.test i).path
  let xt : ℝ → Space (n + q) := fun s => Fin.append (x s) (G.wide.value (freePathInput Q x s))
  have pt (s : ℝ) : freePathInput Q xt s =
      realOrdinaryGraphInput (freePathInput Q x s) (G.wide.value (freePathInput Q x s)) :=
    freePathInput_graphCurve Q x G.wide.value s
  have each : ∀ s ∈ Icc t (t + length),
      H₀.Ready Q s ∧ RealCurveAt W.chart Q xt oldBox old.order (max M bound) s := by
    intro s hs
    obtain ⟨ready, cur⟩ := curves s hs
    have ready₀ : H₀.Ready Q s := fun e he => ready e (List.mem_append_left _ he)
    have readyG : farG.Ready Q s := fun e he => ready e (List.mem_append_right _ (List.mem_append_left _ he))
    have readyW : farW.Ready Q s := fun e he => ready e (List.mem_append_right _ (List.mem_append_right _ he))
    have cut : (A.test i).workingAnchor - R₁.backstep < s := by
      rw [← (A.test i).geometry_backstep]
      linarith [hs.1]
    have past : Q.start < s := (A.test i).path_backstep.trans_lt cut
    have pointVo : x s ∈ Vo := by
      have insideVo := (fit cur.inside).2
      simpa [real, Blueprint.complexify] using insideVo
    have smooth₀ : ContDiffAt ℝ (bound₀ : WithTop ℕ∞) x s :=
      cur.smooth.of_le (by exact_mod_cast le_max_left bound₀ 2)
    obtain ⟨source, branchJets⟩ := curve M i x s cut readyW pointVo smooth₀
      (fun e one le => cur.jets e one (le.trans (le_max_left _ _)))
    have insideOld : Blueprint.complexify (xt s) ∈ oldBox :=
      graph i s (x s) cut readyG cur.inside source (mem_closedBall_self positive.le)
    have smoothW : ContDiffAt ℝ (bound₀ : WithTop ℕ∞) (fun u => G.wide.value (freePathInput Q x u)) s :=
      ((G.wide.analytic _ source).contDiffAt.of_le (by exact_mod_cast le_top)).comp s
        (contDiffAt_freePathInput Q past smooth₀)
    refine ⟨ready₀, (contDiffAt_spaceAppend smooth₀ smoothW).of_le (by exact_mod_cast oldOrder),
      insideOld, fun e e0 le => ?_, ?_, ?_⟩
    · have leBound := le.trans oldOrder
      refine norm_iteratedDeriv_spaceAppend_le (smooth₀.of_le (by exact_mod_cast leBound))
        (smoothW.of_le (by exact_mod_cast leBound)) (bound0.trans (le_max_right _ _)) ?_ ?_
      · exact (cur.jets e e0 (leBound.trans (le_max_left _ _))).trans (le_max_left _ _)
      · refine ((branchJets e leBound).trans ?_).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le leBound) inner0
    · rw [pt s]
      exact G.wide_inside cur.real_room
    · rw [pt s]
      exact cur.background
  obtain ⟨y, hy, hy', ydata⟩ := data i xt t length start each c s' t' hs ht
  refine ⟨y, hy, hy', fun s hs' => ?_⟩
  obtain ⟨value, rest⟩ := ydata s hs'
  exact ⟨value.trans (congrArg (old.value c) (pt s)), rest⟩

end Hilbert16.CleanRoom
