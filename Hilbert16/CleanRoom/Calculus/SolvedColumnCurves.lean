import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.RoomGaps
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.WideCurveJets
/-! # The columns of the solved chart

A slow real curve of the solved chart, run on the free inputs of a far tuned path, together with the wide branch along
it is a slow real curve of the old chart over the same path. For each required order the wide branch has jets bounded
by the jets of the curve in an ordinary neighbourhood and stays near the limiting root. Its real
backgrounds are those of the solved chart. So the sweeps of an old answer, read through the wide branch, are sweeps of
the solved chart with the same owners and lattices: along every slow real curve of the solved chart, in a neighbourhood
of the ordinary point fixed with the answer, they have the controls which the old sweeps have along its graph curve.
Source: `03-separation.tex:91–98,149–172`; `04-calculus.tex:46–77,101–127,540–605,675–687,1077–1087`. -/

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

section Columns

variable {W : WideChart S.context} {X : WideSquare S W}

namespace SheetGraph

variable (G : SheetGraph X L weight)

end SheetGraph

end Columns

section Assembled

variable {V : ServedChart S.context}

end Assembled

end Hilbert16.CleanRoom
