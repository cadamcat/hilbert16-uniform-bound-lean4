import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.BranchOneRoom
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.CurveLogJets
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FreeColumnAllOrders
import Hilbert16.CleanRoom.Calculus.FreeColumnJets
import Hilbert16.CleanRoom.Calculus.LogBranchJets
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedSlotCore
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestCurves
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideBranchJets
import Hilbert16.CleanRoom.Calculus.WideCore
import Hilbert16.CleanRoom.Calculus.WideCurveJets
import Hilbert16.CleanRoom.Calculus.WideOneRoom
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.PackageProofs.PathEstimates.Construction.VertCalc
/-! # The columns of the solved chart

A slow real curve of the solved chart, run on the free inputs of a far tuned path, together with the wide branch along
it is a slow real curve of the old chart over the same path. For each required order the wide branch has jets bounded
by the jets of the curve in an ordinary neighbourhood and stays near the limiting root. Its real
backgrounds are those of the solved chart. So the sweeps of an old answer, read through the wide branch, are sweeps of
the solved chart with the same owners and lattices: along every slow real curve of the solved chart, in a neighbourhood
of the ordinary point fixed with the answer, they have the controls which the old sweeps have along its graph curve.
Source: `03-separation.tex:91–98,149–172`; `04-calculus.tex:46–77,101–127,540–605,675–687,1077–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}

section Curves

variable {W : WideChart S.context} {X : WideSquare S W}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The order-dependent estimates on a given neighborhood of the
ordinary curve. Source: `04-calculus.tex:46–77,540–605,825–855`. -/
def CurveJetsOn (V : Set (Space n)) (d : ℕ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι), 2 ≤ R₁.jetOrder → (∀ i, TunedFreeRules (A.test i).path) →
      ∃ far : RateThreshold m, CommonFar A far ∧ ∀ (M : ℝ) i (x : ℝ → Space n) (t : ℝ),
        (A.test i).workingAnchor - R₁.backstep < t → far.Ready (A.test i).path t → x t ∈ V →
        ContDiffAt ℝ (d : WithTop ℕ∞) x t →
        (∀ a, 1 ≤ a → a ≤ d → ‖iteratedDeriv a x t‖ ≤ M) →
        freePathInput (A.test i).path x t ∈ G.room.problem.sourceDomain ∧
        ∀ a, a ≤ d →
          ‖iteratedDeriv a (fun s => G.wide.value (freePathInput (A.test i).path x s)) t‖ ≤
            (a.factorial : ℝ) * max (‖u‖ + G.room.problem.radius)
              (((n + k + 1 : ℕ) : ℝ) ^ d * (max 1 M ^ d * max K 1))

theorem curveJetsOn_of_far (anchors : PacketRegimeWitness C₀) {V : Set (Space n)} {d : ℕ}
    (sub : V ⊆ G.box) {T₁ K₀ : ℝ} (T₀le : G.level ≤ T₁) (K₀0 : 0 < K₀)
    (jets : ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, T₁ ≤ T ∧ ∀ c ∈ V, ∀ p ∈ farFree F T,
      CoreSquare.FarJets G.wide.value d K₀ weight ε (Fin.append c p) p) : G.CurveJetsOn V d := by
  classical
  have sat := anchors.flag_saturated
  let C : ℝ := 1 + ∑ a ∈ Finset.range (d + 1), (Fintype.card (OrderedFinpartition a) : ℝ)
  have C0 : 0 < C := by
    have : (0 : ℝ) ≤ ∑ a ∈ Finset.range (d + 1), (Fintype.card (OrderedFinpartition a) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    dsimp only [C]
    linarith
  let power : ℝ := crudeExponent m (d + 1) m
  have power0 : 0 ≤ power := (freeColumn_crude_order m (d + 1)).1
  let weight' : ℝ := d * power
  have weight0 : 0 ≤ weight' := by positivity
  obtain ⟨T₂, le₂, far₂⟩ := jets (weight' + (d : ℕ)) (1 / C) (by positivity)
  obtain ⟨T₃, order₃⟩ := eventually_atTop.mp (farFree_ordered (F := F) sat 0)
  let level := max (max G.level T₂) T₃
  have level₀ : G.level ≤ level := (le_max_left _ _).trans (le_max_left _ _)
  have level₂ : T₂ ≤ level := (le_max_right _ _).trans (le_max_left _ _)
  have level₃ : T₃ ≤ level := le_max_right _ _
  have T₂0 : 0 ≤ T₂ := G.level_nonneg.trans (T₀le.trans le₂)
  have level0 : 0 ≤ level := G.level_nonneg.trans level₀
  let K := max 1 (C * K₀)
  refine ⟨K, le_max_left _ _, fun {n₁ b₁ R₁ ι} A two tuned => ?_⟩
  obtain ⟨farJ, commonJ, traces⟩ := controlledFamily_freeTrace_jets anchors A two tuned (d + 1)
  obtain ⟨farF, commonF, region⟩ := controlledFamily_farFree sat A tuned level0
  obtain ⟨farL, commonL, floors⟩ := controlledFamily_lateFloors A 1 (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨⟨farJ.comparisons ++ (farF.comparisons ++ farL.comparisons)⟩, commonJ.append (commonF.append commonL), ?_⟩
  intro M i x t cut ready room smooth jetsX
  let Q := (A.test i).path
  have readyJ : farJ.Ready Q t := fun e he => ready e (List.mem_append_left _ he)
  have readyF : farF.Ready Q t := fun e he => ready e (List.mem_append_right _ (List.mem_append_left _ he))
  have readyL : farL.Ready Q t := fun e he => ready e (List.mem_append_right _ (List.mem_append_right _ he))
  have past : Q.start < t := (A.test i).path_backstep.trans_lt cut
  have farPoint : pathFreePoint Q t ∈ farFree F level := region i t cut readyF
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
  have input : logInput n k (γ t) = freePathInput Q x t := logInput_logCurve Q x past
  have source : freePathInput Q x t ∈ G.room.problem.sourceDomain := by
    rw [← input]
    refine G.wide_source ?_
    change Fin.append (fun j => γ t (Fin.castAdd k j)) (fun l => Real.exp (γ t (Fin.natAdd n l))) ∈ _
    rw [ordPart, freePart]
    exact append_mem_productSet.mpr ⟨sub room, farFree_mono F G.level_nonneg level₀ farPoint⟩
  refine ⟨source, fun a le => ?_⟩
  have wSmooth : ContDiffAt ℝ ∞ G.wide.value (logInput n k (γ t)) := by
    rw [input]
    exact (G.wide.analytic _ source).contDiffAt
  have gSmooth : ContDiffAt ℝ ∞ (G.wide.value ∘ logInput n k) (γ t) :=
    wSmooth.comp (γ t) (logInput_smooth n k).contDiffAt
  have hγ : ContDiffAt ℝ (d : WithTop ℕ∞) γ t := by
    refine contDiffAt_pi.mpr fun j => ?_
    refine Fin.addCases (fun c => ?_) (fun l => ?_) j
    · simp only [γ, logCurve, Fin.append_left]
      exact contDiffAt_pi.mp smooth c
    · simp only [γ, logCurve, Fin.append_right]
      exact (Q.referenceLog_smooth (F.freeNode l)).contDiffAt.of_le (by exact_mod_cast le_top)
  have big (l : Fin k) : 0 ≤ γ t (Fin.natAdd n l) := by
    simp only [γ, logCurve, Fin.append_right]
    exact zero_le_one.trans (nodes _).1
  have logOf (l : Fin k) : Real.log (pathFreePoint Q t l) = γ t (Fin.natAdd n l) := by
    rw [pathFreePoint_eq Q past l, Real.log_exp]
    simp only [γ, logCurve, Fin.append_right]
  have ordered (l r : Fin k) (h : l ≤ r) : γ t (Fin.natAdd n r) ≤ γ t (Fin.natAdd n l) := by
    rcases h.eq_or_lt with rfl | lt
    · exact le_rfl
    · have h₁ := order₃ level level₃ (pathFreePoint Q t) farPoint l r lt
      rw [logOf, logOf] at h₁
      linarith
  have gJets : LogJets (G.wide.value ∘ logInput n k) d K weight' 1 (γ t) := by
    have old := far₂ (fun j => γ t (Fin.castAdd k j)) (by rw [ordPart]; exact room)
      (fun l => Real.exp (γ t (Fin.natAdd n l)))
      (by rw [freePart]; exact farFree_mono F T₂0 level₂ farPoint)
    obtain ⟨C', _, same, h⟩ := old.logs (z := γ t) K₀0.le (by positivity) weight0
      (wSmooth.of_le (by exact_mod_cast le_top)) big ordered
    subst same
    exact h.weaken (le_max_right _ _) (le_of_eq (mul_one_div_cancel C0.ne'))
  have ordJets (e : ℕ) (one : 1 ≤ e) (high : e ≤ d) (j : Fin n) :
      |iteratedDeriv e (fun s => γ s (Fin.castAdd k j)) t| ≤ max 1 M := by
    have coord := iteratedDeriv_coordinate (smooth.of_le (by exact_mod_cast high)) j
    simp only [γ, logCurve, Fin.append_left]
    rw [← coord, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (iteratedDeriv e x t) j).trans ((jetsX e one high).trans (le_max_right _ _))
  have freeJets (e : ℕ) (one : 1 ≤ e) (high : e ≤ d) (l : Fin k) :
      |iteratedDeriv e (fun s => γ s (Fin.natAdd n l)) t| ≤ Real.exp (power * γ t (Fin.natAdd n l)) := by
    have taylorAt := freeLog_taylor (M := d) (tuned i).follows past (traces i t cut readyJ l) (rate _)
    simp only [γ, logCurve, Fin.append_right]
    exact taylorAt.1 e one (high.trans (Nat.le_succ d))
  have bound := curve_logJets_le (g := G.wide.value ∘ logInput n k) (γ := γ)
    (gSmooth.of_le (by exact_mod_cast le_top)) hγ gJets (zero_le_one.trans (le_max_left _ _)) (le_max_left 1 M)
    power0 le_rfl big ordered ordJets freeJets le
  have same : (fun s => G.wide.value (freePathInput Q x s)) =ᶠ[𝓝 t] (G.wide.value ∘ logInput n k) ∘ γ := by
    filter_upwards [Ioi_mem_nhds past] with s hs
    simp only [Function.comp_apply, γ, logInput_logCurve Q x hs]
  rw [same.iteratedDeriv_eq a]
  have value : ‖(G.wide.value ∘ logInput n k) (γ t)‖ ≤ ‖u‖ + G.room.problem.radius := by
    have h := G.room.root_room G.wide source
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    change ‖G.wide.value (logInput n k (γ t))‖ ≤ _
    rw [input]
    calc ‖G.wide.value (freePathInput Q x t)‖ ≤ ‖u‖ + ‖G.wide.value (freePathInput Q x t) - u‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖u‖ + G.room.problem.radius := by linarith
  exact bound.trans (mul_le_mul_of_nonneg_left (max_le_max value le_rfl) (Nat.cast_nonneg _))

/-- Along a real curve of ordinary inputs in a neighbourhood chosen for the required order, with bounded jets,
run on the free inputs of a far tuned path, the wide branch has jets of that order bounded by a constant of the curve
bound alone, when the square is read in one room up to that order.
Source: `04-calculus.tex:46–77,540–605,825–855,1077–1087`. -/
theorem wideCurveJets_oneRoom (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (d : ℕ) :
    ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧ V ⊆ G.box ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι), 2 ≤ R₁.jetOrder → (∀ i, TunedFreeRules (A.test i).path) →
      ∃ far : RateThreshold m, CommonFar A far ∧ ∀ (M : ℝ) i (x : ℝ → Space n) (t : ℝ),
        (A.test i).workingAnchor - R₁.backstep < t → far.Ready (A.test i).path t → x t ∈ V →
        ContDiffAt ℝ (d : WithTop ℕ∞) x t →
        (∀ a, 1 ≤ a → a ≤ d → ‖iteratedDeriv a x t‖ ≤ M) →
        freePathInput (A.test i).path x t ∈ G.room.problem.sourceDomain ∧
        ∀ a, a ≤ d →
          ‖iteratedDeriv a (fun s => G.wide.value (freePathInput (A.test i).path x s)) t‖ ≤
            (a.factorial : ℝ) * max (‖u‖ + G.room.problem.radius)
              (((n + k + 1 : ℕ) : ℝ) ^ d * (max 1 M ^ d * max K 1)) := by
  classical
  have sat := anchors.flag_saturated
  obtain ⟨V, T₁, openV, inV, sub, T₀le, every⟩ := CoreSquare.branchFarJets_oneRoom X.square sat G.room G.wide oneRoom
    G.box_open G.box_contains G.level_nonneg G.wide_source d
  obtain ⟨K₀, K₀0, jets⟩ := every d le_rfl
  exact ⟨V, openV, inV, sub, G.curveJetsOn_of_far anchors sub T₀le K₀0 jets⟩

end SheetGraph

end Curves

section Joined

variable {p r : ℕ}

/-- A curve joined from two curves is as smooth as both. -/
theorem contDiffAt_spaceAppend {f : ℝ → Space p} {g : ℝ → Space r} {t : ℝ} {N : WithTop ℕ∞}
    (hf : ContDiffAt ℝ N f t) (hg : ContDiffAt ℝ N g t) :
    ContDiffAt ℝ N (fun s => (Fin.append (f s) (g s) : Space (p + r))) t := by
  refine contDiffAt_pi.mpr fun j => ?_
  refine Fin.addCases (fun c => ?_) (fun l => ?_) j
  · simp only [Fin.append_left]
    exact contDiffAt_pi.mp hf c
  · simp only [Fin.append_right]
    exact contDiffAt_pi.mp hg l

/-- The jets of a curve joined from two curves are bounded by a common bound of the jets of both. -/
theorem norm_iteratedDeriv_spaceAppend_le {f : ℝ → Space p} {g : ℝ → Space r} {t : ℝ} {a : ℕ}
    (hf : ContDiffAt ℝ a f t) (hg : ContDiffAt ℝ a g t) {M : ℝ} (M0 : 0 ≤ M)
    (bf : ‖iteratedDeriv a f t‖ ≤ M) (bg : ‖iteratedDeriv a g t‖ ≤ M) :
    ‖iteratedDeriv a (fun s => (Fin.append (f s) (g s) : Space (p + r))) t‖ ≤ M := by
  have smooth := contDiffAt_spaceAppend hf hg
  refine (pi_norm_le_iff_of_nonneg M0).mpr fun j => Fin.addCases (fun c => ?_) (fun l => ?_) j
  · rw [iteratedDeriv_coordinate smooth]
    simp only [Fin.append_left]
    rw [← iteratedDeriv_coordinate hf c]
    exact (norm_le_pi_norm _ c).trans bf
  · rw [iteratedDeriv_coordinate smooth]
    simp only [Fin.append_right]
    rw [← iteratedDeriv_coordinate hg l]
    exact (norm_le_pi_norm _ l).trans bg

end Joined

/-- The real input over a free path is as smooth as the curve after the start of the path. -/
theorem contDiffAt_freePathInput (Pa : FreePath F) {x : ℝ → Space n} {t : ℝ} {N : ℕ} (past : Pa.start < t)
    (smooth : ContDiffAt ℝ (N : WithTop ℕ∞) x t) : ContDiffAt ℝ (N : WithTop ℕ∞) (freePathInput Pa x) t := by
  refine contDiffAt_pi.mpr fun j => ?_
  refine Fin.addCases (fun c => ?_) (fun l => ?_) j
  · simp only [freePathInput, Fin.append_left]
    exact contDiffAt_pi.mp smooth c
  · have same : (fun s => freePathInput Pa x s (Fin.natAdd n l)) =ᶠ[𝓝 t]
        fun s => Real.exp (Pa.referenceLog (F.freeNode l) s) := by
      filter_upwards [Ioi_mem_nhds past] with s hs
      simp only [freePathInput, Fin.append_right]
      exact pathFreePoint_eq Pa hs l
    have expSmooth : ContDiffAt ℝ (N : WithTop ℕ∞) (fun s => Real.exp (Pa.referenceLog (F.freeNode l) s)) t :=
      (Real.contDiff_exp.comp ((Pa.referenceLog_smooth (F.freeNode l)).of_le (by exact_mod_cast le_top))).contDiffAt
    exact expSmooth.congr_of_eventuallyEq same

/-- The real input over a free path of a curve joined with a branch along it is the graph input of the branch. -/
theorem freePathInput_graphCurve (Pa : FreePath F) (x : ℝ → Space n) (g : Space (n + k) → Space q) (v : ℝ) :
    freePathInput Pa (fun s => Fin.append (x s) (g (freePathInput Pa x s))) v =
      realOrdinaryGraphInput (freePathInput Pa x v) (g (freePathInput Pa x v)) := by
  have h₁ : packetOrdinaryInput (freePathInput Pa x v) = x v := by
    funext j
    simp only [packetOrdinaryInput, freePathInput, Fin.append_left]
  have h₂ : packetFreeInput (freePathInput Pa x v) = fun j => (Complex.exp (Pa.freeLog v j)).re := by
    funext l
    simp only [packetFreeInput, freePathInput, Fin.append_right]
  unfold realOrdinaryGraphInput
  rw [h₁, h₂]
  rfl

/-- Curves met in a neighbourhood are met in every smaller one. -/
theorem MeetsCurves.smaller {C : PacketCore Tag F n b} {Good : (ℂ → Fin k → ℂ) → Option (Fin m) → Set (Space (n + k))}
    {near near' : Set (ComplexSpace n)} {order : ℕ} {length Cw : ℝ} (meets : MeetsCurves C Good near order length Cw)
    (inside : near' ⊆ near) : MeetsCurves C Good near' order length Cw :=
  fun A jet taylor tuned box compact fit M => meets A jet taylor tuned box compact (fit.trans inside) M

section Columns

variable {W : WideChart S.context} {X : WideSquare S W}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- Old sweeps that fit a common room and order bound have their
pullbacks at one order of the solved chart, fixed before the choice of
ordinary room.
Source: `03-separation.tex:91–98,149–172`; `04-calculus.tex:46–77,101–127,540–605,675–687,1077–1087`. -/
theorem wideChartCore_sweeps_beforeRoom (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    (bound₀ : ℕ)
    {branch : Space (n + k) → Space q} (agree : ∀ y ∈ G.wideChartCore.realDomain, branch y = G.wide.value y) :
    ∃ jets : ℕ, ∀ {near₀ : Set (ComplexSpace (n + q))}, IsOpen near₀ →
      Blueprint.complexify (Fin.append b u) ∈ near₀ →
      ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ {σ : Type} (S₀ : CurveSweeps W.chart σ), near₀ ⊆ S₀.near → S₀.order ≤ bound₀ →
        ∃ T : CurveSweeps G.wideChartCore σ, T.near = near ∧ T.order = jets ∧
          (∀ c y, T.value c y = S₀.value c (realOrdinaryGraphInput y (branch y))) ∧
          T.owner = S₀.owner ∧ T.offset = S₀.offset ∧ T.period = S₀.period := by
  classical
  obtain ⟨jetsC, closeAt⟩ := G.wideClose_beforeRadius anchors
  let jets := max bound₀ (max jetsC 2)
  refine ⟨jets, fun {near₀} opened₀ germ₀ => ?_⟩
  obtain ⟨ρ₂, ρ₂0, ball₀⟩ := Metric.isOpen_iff.mp opened₀ _ germ₀
  have ρ0 : 0 < ρ₂ / 2 := half_pos ρ₂0
  obtain ⟨N, openN, inN, close⟩ := closeAt ρ0
  obtain ⟨Vo, openVo, inVo, -, K, -, family⟩ := G.wideCurveJets_oneRoom oneRoom anchors bound₀
  have reOpen : IsOpen {z : ComplexSpace n | (fun j => (z j).re) ∈ N ∩ Vo} :=
    (openN.inter openVo).preimage (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))
  let near := ball (Blueprint.complexify b) (ρ₂ / 2) ∩ {z | (fun j => (z j).re) ∈ N ∩ Vo}
  have opened : IsOpen near := isOpen_ball.inter reOpen
  have germ : Blueprint.complexify b ∈ near := ⟨mem_ball_self ρ0, inN, inVo⟩
  refine ⟨near, opened, germ, fun {σ} S₀ oldRoom oldOrder => ?_⟩
  refine ⟨{ value := fun c y => S₀.value c (realOrdinaryGraphInput y (branch y))
            owner := S₀.owner
            offset := S₀.offset
            period := S₀.period
            period_positive := S₀.period_positive
            near := near
            near_open := opened
            near_mem := germ
            order := jets
            far := ?_ }, rfl, rfl, (fun _ _ => rfl), rfl, rfl, rfl⟩
  intro n₁ b₁ R₁ ι A jetD taylorD tuned box compact fit M
  have jet₀ : S₀.order ≤ R₁.jetOrder := oldOrder.trans ((le_max_left _ _).trans jetD)
  have taylor₀ : S₀.order ≤ R₁.taylorOrder := oldOrder.trans ((le_max_left _ _).trans taylorD)
  have jetC : jetsC ≤ R₁.jetOrder := ((le_max_left _ _).trans (le_max_right _ _)).trans jetD
  have taylorC : jetsC ≤ R₁.taylorOrder := ((le_max_left _ _).trans (le_max_right _ _)).trans taylorD
  have two : 2 ≤ R₁.jetOrder := ((le_max_right _ _).trans (le_max_right _ _)).trans jetD
  obtain ⟨farW, commonW, curve⟩ := family A two tuned
  obtain ⟨farC, commonC, near'⟩ := close A jetC taylorC tuned
  have inner0 : (0 : ℝ) ≤ max (‖u‖ + G.room.problem.radius)
      (((n + k + 1 : ℕ) : ℝ) ^ bound₀ * (max 1 M ^ bound₀ * max K 1)) := by
    have h₁ : (0 : ℝ) ≤ max 1 M := zero_le_one.trans (le_max_left _ _)
    have h₂ : (0 : ℝ) ≤ max K 1 := zero_le_one.trans (le_max_right _ _)
    have h₃ : (0 : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) ^ bound₀ := by positivity
    exact (mul_nonneg h₃ (mul_nonneg (pow_nonneg h₁ _) h₂)).trans (le_max_right _ _)
  let bound : ℝ := (bound₀.factorial : ℝ) * max (‖u‖ + G.room.problem.radius)
    (((n + k + 1 : ℕ) : ℝ) ^ bound₀ * (max 1 M ^ bound₀ * max K 1))
  have bound0 : 0 ≤ bound := mul_nonneg (Nat.cast_nonneg _) inner0
  let box₀ : Set (ComplexSpace (n + q)) := closedBall (Blueprint.complexify (Fin.append b u)) (ρ₂ / 2)
  have fit₀ : box₀ ⊆ S₀.near := ((closedBall_subset_ball (half_lt_self ρ₂0)).trans ball₀).trans oldRoom
  obtain ⟨Cst, hCst, far₀⟩ := S₀.far A jet₀ taylor₀ tuned box₀ (isCompact_closedBall _ _) fit₀ (max M bound)
  refine ⟨Cst, hCst, fun Xf Vf => ?_⟩
  obtain ⟨H₀, common₀, data⟩ := far₀ Xf Vf
  refine ⟨⟨H₀.comparisons ++ (farC.comparisons ++ farW.comparisons)⟩, common₀.append (commonC.append commonW), ?_⟩
  intro i x t L start curves c s' t' hs ht
  let Q := (A.test i).path
  let xt : ℝ → Space (n + q) := fun s => Fin.append (x s) (G.wide.value (freePathInput Q x s))
  have pt (v : ℝ) : freePathInput Q xt v =
      realOrdinaryGraphInput (freePathInput Q x v) (G.wide.value (freePathInput Q x v)) :=
    freePathInput_graphCurve Q x G.wide.value v
  have each : ∀ s ∈ Icc t (t + L), H₀.Ready Q s ∧ RealCurveAt W.chart Q xt box₀ S₀.order (max M bound) s := by
    intro s hs
    obtain ⟨ready, cur⟩ := curves s hs
    have ready₀ : H₀.Ready Q s := fun e he => ready e (List.mem_append_left _ he)
    have readyC : farC.Ready Q s := fun e he => ready e (List.mem_append_right _ (List.mem_append_left _ he))
    have readyW : farW.Ready Q s := fun e he => ready e (List.mem_append_right _ (List.mem_append_right _ he))
    have cut : (A.test i).workingAnchor - R₁.backstep < s := by
      rw [← (A.test i).geometry_backstep]
      linarith [hs.1]
    have past : Q.start < s := (A.test i).path_backstep.trans_lt cut
    obtain ⟨inBall, inN', inVo'⟩ := fit cur.inside
    have smooth₀ : ContDiffAt ℝ (bound₀ : WithTop ℕ∞) x s :=
      cur.smooth.of_le (by exact_mod_cast le_max_left bound₀ (max jetsC 2))
    obtain ⟨source, branchJets⟩ := curve M i x s cut readyW inVo' smooth₀
      fun e one le => cur.jets e one (le.trans (le_max_left _ _))
    have near₁ := near' i s (x s) cut readyC inN' source
    have wSmooth : ContDiffAt ℝ (bound₀ : WithTop ℕ∞) (fun v => G.wide.value (freePathInput Q x v)) s :=
      ((G.wide.analytic _ source).contDiffAt.of_le (by exact_mod_cast le_top)).comp s
        (contDiffAt_freePathInput Q past smooth₀)
    refine ⟨ready₀, (contDiffAt_spaceAppend smooth₀ wSmooth).of_le (by exact_mod_cast oldOrder), ?_, fun e e0 le => ?_, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg ρ0.le).mpr fun j => Fin.addCases (fun c => ?_) (fun l => ?_) j
      · have e : (Blueprint.complexify (xt s) - Blueprint.complexify (Fin.append b u)) (Fin.castAdd q c) =
            (Blueprint.complexify (x s) - Blueprint.complexify b) c := by
          simp only [Pi.sub_apply, Blueprint.complexify, xt, Fin.append_left]
        rw [e]
        exact (norm_le_pi_norm _ c).trans (mem_ball_iff_norm.mp inBall).le
      · have e : (Blueprint.complexify (xt s) - Blueprint.complexify (Fin.append b u)) (Fin.natAdd n l) =
            ((G.wide.value (freePathInput Q x s) l - u l : ℝ) : ℂ) := by
          simp only [Pi.sub_apply, Blueprint.complexify, xt, Fin.append_right, Complex.ofReal_sub]
        rw [e, Complex.norm_real]
        exact (norm_le_pi_norm (G.wide.value (freePathInput Q x s) - u) l).trans near₁.le
    · have leBound := le.trans oldOrder
      refine norm_iteratedDeriv_spaceAppend_le (smooth₀.of_le (by exact_mod_cast leBound))
        (wSmooth.of_le (by exact_mod_cast leBound)) (bound0.trans (le_max_right _ _)) ?_ ?_
      · exact (cur.jets e e0 (leBound.trans (le_max_left _ _))).trans (le_max_left _ _)
      · refine ((branchJets e leBound).trans ?_).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le leBound) inner0
    · rw [pt s]
      exact G.wide_inside cur.real_room
    · rw [pt s]
      exact cur.background
  obtain ⟨y, hy, hy', ydata⟩ := data i xt t L start each c s' t' hs ht
  refine ⟨y, hy, hy', fun w hw => ?_⟩
  obtain ⟨value, rest⟩ := ydata w hw
  refine ⟨?_, rest⟩
  obtain ⟨-, curW⟩ := curves w ⟨hs.le.trans hw.1, hw.2.trans ht.le⟩
  show y w = S₀.value c (realOrdinaryGraphInput (freePathInput Q x w) (branch (freePathInput Q x w)))
  rw [agree _ curW.real_room, ← pt w]
  exact value

/-- Old sweeps that fit a common room and order bound have their
pullbacks in one room and at one order of the solved chart.
Source: `03-separation.tex:91–98,149–172`; `04-calculus.tex:46–77,101–127,540–605,675–687,1077–1087`. -/
theorem wideChartCore_sweeps_in (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    {near₀ : Set (ComplexSpace (n + q))} (opened₀ : IsOpen near₀)
    (germ₀ : Blueprint.complexify (Fin.append b u) ∈ near₀) (bound₀ : ℕ)
    {branch : Space (n + k) → Space q} (agree : ∀ y ∈ G.wideChartCore.realDomain, branch y = G.wide.value y) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ {σ : Type} (S₀ : CurveSweeps W.chart σ), near₀ ⊆ S₀.near → S₀.order ≤ bound₀ →
        ∃ T : CurveSweeps G.wideChartCore σ, T.near = near ∧ T.order = jets ∧
          (∀ c y, T.value c y = S₀.value c (realOrdinaryGraphInput y (branch y))) ∧
          T.owner = S₀.owner ∧ T.offset = S₀.offset ∧ T.period = S₀.period := by
  obtain ⟨jets, prepare⟩ := G.wideChartCore_sweeps_beforeRoom oneRoom anchors bound₀ agree
  obtain ⟨near, opened, germ, read⟩ := prepare opened₀ germ₀
  exact ⟨near, jets, opened, germ, read⟩

/-- The sweeps of one old answer pass to the wide solution chart. -/
theorem wideChartCore_sweeps (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    {σ : Type} (S₀ : CurveSweeps W.chart σ) {branch : Space (n + k) → Space q}
    (agree : ∀ y ∈ G.wideChartCore.realDomain, branch y = G.wide.value y) :
    ∃ T : CurveSweeps G.wideChartCore σ,
      (∀ c y, T.value c y = S₀.value c (realOrdinaryGraphInput y (branch y))) ∧
      T.owner = S₀.owner ∧ T.offset = S₀.offset ∧ T.period = S₀.period := by
  obtain ⟨_, _, _, _, lift⟩ := G.wideChartCore_sweeps_in oneRoom anchors S₀.near_open S₀.near_mem S₀.order agree
  obtain ⟨T, _, _, value, owner, offset, period⟩ := lift S₀ subset_rfl le_rfl
  exact ⟨T, value, owner, offset, period⟩

/-- The sweeps of the wide chart pass to every served chart with this chart.
Source: `03-separation.tex:91–98,149–172`; `04-calculus.tex:46–77,101–127,1077–1087`. -/
theorem servedChart_sweeps (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    {σ : Type} (S₀ : CurveSweeps W.chart σ) {branch : Space (n + k) → Space q}
    (agree : ∀ y ∈ G.wideChartCore.realDomain, branch y = G.wide.value y) {C' : PacketCore G.graph.Lift F n b}
    (V' : ServedChart C') (chart : V'.chart = G.wideChartCore) :
    ∃ T : CurveSweeps V'.chart σ,
      (∀ c y, T.value c y = S₀.value c (realOrdinaryGraphInput y (branch y))) ∧
      T.owner = S₀.owner ∧ T.offset = S₀.offset ∧ T.period = S₀.period := by
  rw [chart]
  exact G.wideChartCore_sweeps oneRoom anchors S₀ agree

/-- The wide-branch sweeps pay the columns of the solved answers, including for a restricted old frame.
Source: `03-separation.tex:91–98,149–172`; `04-calculus.tex:101–127,1077–1087`. -/
theorem solvedColumns_of_wideChart (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    {V : ServedChart S.context} (oldChart : V.chart = W.chart)
    {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
    {r : ℕ} {old : Fin r → FrameAtom Ko} {g : Fin r → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
    (A₀ : JointGrowth.ListAnswers (V.restrict frameCut) old g) {branch : Space (n + k) → Space q}
    (agree : ∀ y ∈ G.wideChartCore.realDomain, branch y = G.wide.value y) {C' : PacketCore G.graph.Lift F n b}
    (V' : ServedChart C') (chart : V'.chart = G.wideChartCore) :
    Series.SolvedColumns (frameCut := frameCut) A₀ V' branch := by
  intro a
  have transport {C₁ C₂ : PacketCore Tag F (n + q) (Fin.append b u)} (same : C₁ = C₂)
      (oldSweeps : CurveSweeps C₁ (A₀.good a).index) :
      ∃ newSweeps : CurveSweeps C₂ (A₀.good a).index,
        newSweeps.value = oldSweeps.value ∧ newSweeps.owner = oldSweeps.owner ∧
        newSweeps.offset = oldSweeps.offset ∧ newSweeps.period = oldSweeps.period := by
    subst C₂
    exact ⟨oldSweeps, rfl, rfl, rfl, rfl⟩
  obtain ⟨sweeps, v, o, f, p⟩ := transport oldChart (A₀.good a).sweeps
  obtain ⟨T, value, owner, offset, period⟩ := G.servedChart_sweeps oneRoom anchors sweeps agree V' chart
  exact ⟨T, fun c y => by rw [value, v], owner.trans o, offset.trans f, period.trans p⟩

end SheetGraph

end Columns

section Assembled

variable {V : ServedChart S.context}

/-- A square over a served chart with the room service, whose equations have angular laws of one room, has a graph of
recorded sheets with the marks, the power and at least the order of the chart, on which every solved slot of an old
scalar which restricts the context has a served chart with the room services, one neighbourhood for each bound of the
orders. For every list over the chart
the sweeps of its answers, read through the wide branch, are sweeps of every served chart of the wide chart, in a
neighbourhood fixed with each answer.
Source: `03-separation.tex:91–98,149–172`; `04-calculus.tex:34–77,101–127,210–241,663–694,905–1004,1077–1087`. -/
theorem exists_solvedSlots_columns {near : Set (ComplexSpace (n + q))} (service : JointGrowth.RoomService V near)
    (laws : ∀ c, AngularRoomLaw V (S.tuple.core c)) (X : WideSquare S V.toWideChart) (L : OrdinaryImplicitLimit P)
    {weight : ℝ} (weight0 : 0 ≤ weight) (leads : ∀ G : SheetGraph X L weight, G.WideGapsLeads service.oneCeiling) :
    ∃ G : SheetGraph X L weight, G.power = V.power ∧ G.old = V.mark ∧ V.order ≤ G.order ∧
      (∀ (Q : RealPacketField Tag F (n + q) (Fin.append b u)) (restrict : PacketRestriction S.context Q.core)
        (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain),
        ∃ (V' : ServedChart (G.slotCore Q restrict inside)) (near' : ℕ → Set (ComplexSpace n)),
          JointGrowth.RoomServices V' near' ∧
          V'.mark = (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) ∧ V'.order = 7 ∧
          V'.toWideChart.chart = G.wideChartCore) ∧
      ∀ {r : ℕ} {old : Fin r → FrameAtom S.context} {g : Fin r → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
        (A₀ : JointGrowth.ListAnswers V old g) {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C'),
          V'.chart = G.wideChartCore → ∀ a : A₀.Answer, ∃ T : CurveSweeps V'.chart (A₀.good a).index,
            (∀ c y, T.value c y = (A₀.good a).sweeps.value c (realOrdinaryGraphInput y (G.wide.value y))) ∧
            T.owner = (A₀.good a).sweeps.owner ∧ T.offset = (A₀.good a).sweeps.offset ∧
            T.period = (A₀.good a).sweeps.period := by
  obtain ⟨G, hpower, hold, horder, slots⟩ := exists_solvedSlots_roomService service laws X L weight0 leads
  have oneRoom : X.square.OneRoomReads := X.oneRoomReads fun c => farReadsFrom_equations service laws c
  exact ⟨G, hpower, hold, horder, slots, fun {_ _ _} A₀ {_} V' chart a =>
    G.servedChart_sweeps oneRoom S.contextData.regime (A₀.good a).sweeps (fun _ _ => rfl) V' chart⟩

end Assembled

#print axioms contDiffAt_spaceAppend
#print axioms norm_iteratedDeriv_spaceAppend_le
#print axioms contDiffAt_freePathInput
#print axioms freePathInput_graphCurve
#print axioms MeetsCurves.smaller
#print axioms SheetGraph.wideCurveJets_oneRoom
#print axioms SheetGraph.wideChartCore_sweeps_beforeRoom
#print axioms SheetGraph.wideChartCore_sweeps_in
#print axioms SheetGraph.wideChartCore_sweeps
#print axioms SheetGraph.servedChart_sweeps
#print axioms SheetGraph.solvedColumns_of_wideChart
#print axioms exists_solvedSlots_columns

end Hilbert16.CleanRoom
