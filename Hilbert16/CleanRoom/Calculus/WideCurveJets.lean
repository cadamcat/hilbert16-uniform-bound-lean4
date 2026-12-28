import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.CurveLogJets
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRay
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FreeColumnAllOrders
import Hilbert16.CleanRoom.Calculus.FreeColumnJets
import Hilbert16.CleanRoom.Calculus.LogBranchJets
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestCurves
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideBranchRays
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.PackageProofs.PathEstimates.Construction.VertCalc
/-! # The wide branch along slow real curves over far tuned paths

The recording scheme of the graph reads the wide branch in the free logarithms, where its derivatives are bounded in
the ordinary directions and smaller than every power of the earliest free scale in the free ones. Along a tuned path
the free logarithms have jets bounded by a power of the scale which the scheme pays. So along every real curve of
ordinary inputs in the room of the scheme with bounded jets, run on the free inputs of a far tuned path, the wide
branch has bounded jets, with a bound fixed by the bound of the curve alone.
Source: `02-flags.tex:288–304,352–407,508–552`; `04-calculus.tex:46–77,540–605,825–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The curve of ordinary inputs and real free logarithms of a path. -/
def logCurve (Q : FreePath F) (x : ℝ → Space n) (s : ℝ) : Space (n + k) :=
  Fin.append (x s) (fun l => Q.referenceLog (F.freeNode l) s)

theorem logInput_logCurve (Q : FreePath F) (x : ℝ → Space n) {s : ℝ} (past : Q.start < s) :
    logInput n k (logCurve Q x s) = freePathInput Q x s := by
  funext j
  refine Fin.addCases (fun c => ?_) (fun l => ?_) j
  · simp only [logInput, logCurve, freePathInput, Fin.append_left]
  · simp only [logInput, logCurve, freePathInput, Fin.append_right]
    rw [← pathFreePoint_eq Q past l]
    rfl

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- Along a real curve of ordinary inputs in the room of the scheme with bounded jets, run on the free inputs of a
far tuned path, the wide branch has jets bounded by a constant of the curve bound alone.
Source: `04-calculus.tex:46–77,540–605,825–855`. -/
theorem wideCurveJets (anchors : PacketRegimeWitness C₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι), 2 ≤ R₁.jetOrder → (∀ i, TunedFreeRules (A.test i).path) →
      ∃ far : RateThreshold m, CommonFar A far ∧ ∀ (M : ℝ) i (x : ℝ → Space n) (t : ℝ),
        (A.test i).workingAnchor - R₁.backstep < t → far.Ready (A.test i).path t → x t ∈ G.centre.room →
        ContDiffAt ℝ ((G.centre.order + 1 : ℕ) : WithTop ℕ∞) x t →
        (∀ a, 1 ≤ a → a ≤ G.centre.order + 1 → ‖iteratedDeriv a x t‖ ≤ M) →
        freePathInput (A.test i).path x t ∈ G.room.problem.sourceDomain ∧
        ∀ a, a ≤ G.centre.order + 1 →
          ‖iteratedDeriv a (fun s => G.wide.value (freePathInput (A.test i).path x s)) t‖ ≤
            (a.factorial : ℝ) * max (‖u‖ + G.room.problem.radius)
              (((n + k + 1 : ℕ) : ℝ) ^ (G.centre.order + 1) *
                (max 1 M ^ (G.centre.order + 1) * max K 1)) := by
  obtain ⟨K, K1, regular⟩ := G.regular
  refine ⟨K, K1, fun {n₁ b₁ R₁ ι} A two tuned => ?_⟩
  obtain ⟨farJ, commonJ, traces⟩ := controlledFamily_freeTrace_jets anchors A two tuned (G.centre.order + 1)
  obtain ⟨farF, commonF, region⟩ := controlledFamily_farFree anchors.flag_saturated A tuned
    (show 0 ≤ G.centre.level from zero_le_one.trans G.scheme.level_one)
  obtain ⟨farL, commonL, floors⟩ := controlledFamily_lateFloors A 1 (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨⟨farJ.comparisons ++ (farF.comparisons ++ farL.comparisons)⟩, commonJ.append (commonF.append commonL), ?_⟩
  intro M i x t cut ready room smooth jetsX
  let Q := (A.test i).path
  have readyJ : farJ.Ready Q t := fun e he => ready e (List.mem_append_left _ he)
  have readyF : farF.Ready Q t := fun e he => ready e (List.mem_append_right _ (List.mem_append_left _ he))
  have readyL : farL.Ready Q t := fun e he => ready e (List.mem_append_right _ (List.mem_append_right _ he))
  have past : Q.start < t := (A.test i).path_backstep.trans_lt cut
  have farPoint : pathFreePoint Q t ∈ farFree F G.centre.level := region i t cut readyF
  obtain ⟨_, nodes, _⟩ := floors i t past readyL
  have rate (l : Fin m) : 0 < Q.rate l t := one_pos.trans_le (nodes l).2
  let γ := logCurve Q x
  have ordPart : (fun j => γ t (Fin.castAdd k j)) = x t := by
    funext j
    simp only [γ, logCurve, Fin.append_left]
  have freePart : (fun l => Real.exp (γ t (Fin.natAdd n l))) = pathFreePoint Q t := by
    funext l
    simp only [γ, logCurve, Fin.append_right]
    exact (pathFreePoint_eq Q past l).symm
  obtain ⟨gSmooth, gJets⟩ := regular.jets (γ t) (by rw [ordPart]; exact room) (by rw [freePart]; exact farPoint)
  have input : logInput n k (γ t) = freePathInput Q x t := logInput_logCurve Q x past
  have source : freePathInput Q x t ∈ G.room.problem.sourceDomain := by
    rw [← input]
    refine G.scheme.source ⟨?_, ?_⟩
    · change (fun j => logInput n k (γ t) (Fin.castAdd k j)) ∈ G.centre.room
      simp only [logInput, Fin.append_left]
      rw [ordPart]
      exact room
    · change (fun l => logInput n k (γ t) (Fin.natAdd n l)) ∈ farFree F G.centre.level
      simp only [logInput, Fin.append_right]
      rw [freePart]
      exact farPoint
  refine ⟨source, fun a le => ?_⟩
  have power0 : 0 ≤ G.centre.power := (freeColumn_crude_order m (G.centre.order + 1)).1.trans G.exponent
  have hγ : ContDiffAt ℝ ((G.centre.order + 1 : ℕ) : WithTop ℕ∞) γ t := by
    refine contDiffAt_pi.mpr fun j => ?_
    refine Fin.addCases (fun c => ?_) (fun l => ?_) j
    · simp only [γ, logCurve, Fin.append_left]
      exact contDiffAt_pi.mp smooth c
    · simp only [γ, logCurve, Fin.append_right]
      exact (Q.referenceLog_smooth (F.freeNode l)).contDiffAt.of_le (by exact_mod_cast le_top)
  have big (l : Fin k) : 0 ≤ γ t (Fin.natAdd n l) := by
    simp only [γ, logCurve, Fin.append_right]
    exact zero_le_one.trans (nodes _).1
  have ordered (l r : Fin k) (h : l ≤ r) : γ t (Fin.natAdd n r) ≤ γ t (Fin.natAdd n l) := by
    have h₁ := regular.ordered (pathFreePoint Q t) farPoint l r h
    rw [pathFreePoint_eq Q past r, pathFreePoint_eq Q past l, Real.log_exp, Real.log_exp] at h₁
    simpa only [γ, logCurve, Fin.append_right] using h₁
  have ordJets (e : ℕ) (one : 1 ≤ e) (high : e ≤ G.centre.order + 1) (j : Fin n) :
      |iteratedDeriv e (fun s => γ s (Fin.castAdd k j)) t| ≤ max 1 M := by
    have coord := iteratedDeriv_coordinate (smooth.of_le (by exact_mod_cast high)) j
    simp only [γ, logCurve, Fin.append_left]
    rw [← coord, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (iteratedDeriv e x t) j).trans ((jetsX e one high).trans (le_max_right _ _))
  have freeJets (e : ℕ) (one : 1 ≤ e) (high : e ≤ G.centre.order + 1) (l : Fin k) :
      |iteratedDeriv e (fun s => γ s (Fin.natAdd n l)) t| ≤ Real.exp (G.centre.power * γ t (Fin.natAdd n l)) := by
    have taylorAt := freeLog_taylor (tuned i).follows past (traces i t cut readyJ l) (rate _)
    simp only [γ, logCurve, Fin.append_right]
    refine (taylorAt.1 e one high).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right G.exponent (zero_le_one.trans (nodes _).1)
  have paid : ((G.centre.order + 1 : ℕ) : ℝ) * G.centre.power ≤ 3 * (G.centre.order + 1) * G.centre.power := by
    push_cast
    nlinarith
  have bound := curve_logJets_le (g := G.centre.branch) (γ := γ) (gSmooth.of_le (by exact_mod_cast le_top)) hγ
    gJets (zero_le_one.trans K1) (le_max_left 1 M) power0 paid big ordered ordJets freeJets le
  have same : (fun s => G.wide.value (freePathInput Q x s)) =ᶠ[𝓝 t] G.centre.branch ∘ γ := by
    filter_upwards [Ioi_mem_nhds past] with s hs
    simp only [Function.comp_apply, G.scheme.branch, γ, logInput_logCurve Q x hs]
  rw [same.iteratedDeriv_eq a]
  have value : ‖G.centre.branch (γ t)‖ ≤ ‖u‖ + G.room.problem.radius := by
    have h := G.room.root_room G.wide source
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    rw [G.scheme.branch]
    change ‖G.wide.value (logInput n k (γ t))‖ ≤ _
    rw [input]
    calc ‖G.wide.value (freePathInput Q x t)‖ ≤ ‖u‖ + ‖G.wide.value (freePathInput Q x t) - u‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖u‖ + G.room.problem.radius := by linarith
  refine bound.trans (mul_le_mul_of_nonneg_left (max_le_max value le_rfl) (Nat.cast_nonneg _))

/-- The wide branch is as close as wanted to the root at the points of a neighbourhood of the ordinary point over the
far columns of a tuned family. Source: `04-calculus.tex:46–77,540–605,675–687`. -/
theorem wideClose_beforeRadius (anchors : PacketRegimeWitness C₀) :
    ∃ jets : ℕ, ∀ {ρ : ℝ}, 0 < ρ → ∃ N : Set (Space n), IsOpen N ∧ b ∈ N ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
        ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i (t : ℝ) (c : Space n),
          (A.test i).workingAnchor - R₁.backstep < t → far.Ready (A.test i).path t → c ∈ N →
          Fin.append c (pathFreePoint (A.test i).path t) ∈ G.room.problem.sourceDomain →
          ‖G.wide.value (Fin.append c (pathFreePoint (A.test i).path t)) - u‖ < ρ := by
  obtain ⟨U, J, openU, germU, read⟩ := X.reads.points anchors 0
  refine ⟨max J 2, fun {ρ} ρ0 => ?_⟩
  obtain ⟨κ, κ0, reads⟩ := X.square.branchRayJets_at anchors G.room G.wide openU germU ρ0
  have branch : X.square.BranchRayJetsIn G.room G.wide 0 (Metric.ball (Blueprint.complexify b) κ) (max J 2) ρ :=
    reads 0 J read
  obtain ⟨box, N, compact, fit, openN, inN, strips⟩ :=
    exists_pointStrips b (Metric.isOpen_ball (x := Blueprint.complexify b) (ε := κ)) (Metric.mem_ball_self κ0)
      (back := 1) one_pos
  refine ⟨N, openN, inN, fun {n₁ b₁ R₁ ι} A jetOrder taylorOrder tuned => ?_⟩
  obtain ⟨H₁, common₁, rays⟩ := controlledFamily_farRay anchors.flag_saturated A tuned X.level_nonneg
  let κ := {p : ι × ℝ × Space n // (A.test p.1).workingAnchor - R₁.backstep < p.2.1 ∧
    H₁.Ready (A.test p.1).path p.2.1 ∧ p.2.2 ∈ N}
  obtain ⟨O, range, value, started, slow⟩ := strips κ (fun a => a.1.2.1) (fun a => a.1.2.2) fun a => a.2.2.2
  obtain ⟨_, far, _, common, estimate⟩ := branch (A.reindex fun a : κ => a.1.1) jetOrder taylorOrder
    (fun a => tuned a.1.1) O box compact fit range (slow _)
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by
    rw [X.context]
    exact subset_rfl
  refine ⟨⟨H₁.comparisons ++ far.comparisons⟩, common₁.append common, fun i t c cut ready hc source => ?_⟩
  obtain ⟨ready₁, ready₂⟩ := (RateThreshold.ready_append H₁ far).mp ready
  obtain ⟨lower, after, before, ray⟩ := rays i t cut ready₁
  let a : κ := ⟨(i, t, c), cut, ready₁, hc⟩
  have point : freePathInput (A.test i).path (O.reference a) t = Fin.append c (pathFreePoint (A.test i).path t) := by
    have h : O.reference a t = c := value a
    simp only [freePathInput, h]
    rfl
  have result := estimate a (max lower (t - 1)) t (max_lt before (by linarith)) (after.trans (le_max_left _ _))
    ((started a).le.trans (le_max_right _ _)) (fun s hs => region (ray s ((le_max_left _ _).trans_lt hs))) ready₂
    (by
      change freePathInput (A.test i).path (O.reference a) t ∈ _
      rw [point]
      exact source)
  change ‖G.wide.value (freePathInput (A.test i).path (O.reference a) t) - u‖ < ρ ∧ _ at result
  rw [point] at result
  exact result.1

/-- The wide branch is as close as wanted to the root at the points of a neighbourhood of the ordinary point over the
far columns of a tuned family. Source: `04-calculus.tex:46–77,540–605,675–687`. -/
theorem wideClose (anchors : PacketRegimeWitness C₀) {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ (N : Set (Space n)) (jets : ℕ), IsOpen N ∧ b ∈ N ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
        ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i (t : ℝ) (c : Space n),
          (A.test i).workingAnchor - R₁.backstep < t → far.Ready (A.test i).path t → c ∈ N →
          Fin.append c (pathFreePoint (A.test i).path t) ∈ G.room.problem.sourceDomain →
          ‖G.wide.value (Fin.append c (pathFreePoint (A.test i).path t)) - u‖ < ρ := by
  obtain ⟨jets, close⟩ := G.wideClose_beforeRadius anchors
  obtain ⟨N, opened, germ, read⟩ := close ρ0
  exact ⟨N, jets, opened, germ, read⟩

end SheetGraph

#print axioms SheetGraph.wideCurveJets
#print axioms SheetGraph.wideClose_beforeRadius
#print axioms SheetGraph.wideClose

end Hilbert16.CleanRoom
