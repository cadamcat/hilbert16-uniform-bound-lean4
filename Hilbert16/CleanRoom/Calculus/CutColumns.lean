import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchRayJets
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.EntireFreePath
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideCore
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Room
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
/-! # Real columns up to the prescribed start

A target may lie at the prescribed start of its member. The free path and its logarithms are defined there, so
the far region is reached there too. The ordinary reference is only known after the start, but a derivative is
bounded by the derivatives on its right. So the bounds along the ray hold at the start.
Source: `02-flags.tex:288–336`; `04-calculus.tex:40–77,675–687,847–849`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagPaths
open Set Filter
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The free logarithms are the reference logarithms from the start of the path on.
Source: `02-flags.tex:288–304`. -/
theorem freeLog_reference_closed {Q : FreePath F} (rules : FollowsFreeRules Q) {t : ℝ} (past : Q.start ≤ t) (l : Fin k) :
    Q.freeLog t l = (Q.referenceLog (F.freeNode l) t : ℂ) := by
  have equal : EqOn (fun t : ℝ => Q.freeLog t l) (fun t : ℝ => (Q.referenceLog (F.freeNode l) t : ℂ)) (Ioi Q.start) :=
    fun s hs => Complex.ext (Q.free_agreement l s hs).symm (Q.freeLog_real s hs l)
  exact equal.closure ((continuous_apply l).comp rules.freeLog_contDiff.continuous)
    (Complex.continuous_ofReal.comp (Q.referenceLog_smooth _).continuous) (by rwa [closure_Ioi])

theorem smallestLog_closed (Q : FreePath F) {t : ℝ} (past : Q.start ≤ t) :
    Q.referenceLog Q.smallestNode t = Real.exp t := by
  have equal : EqOn (Q.referenceLog Q.smallestNode) Real.exp (Ioi Q.start) := fun s hs => Q.smallest_log s hs
  exact equal.closure (Q.referenceLog_smooth _).continuous Real.continuous_exp (by rwa [closure_Ioi])

/-- A common threshold which makes all logarithms and gaps large, at every time.
Source: `04-calculus.tex:46–77`. -/
theorem exists_lateLogs {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (floor : ℝ) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i u, H.Ready (A.test i).path u →
      (∀ j, floor ≤ (A.test i).path.referenceLog j u) ∧
        ∀ j l, j < l → floor ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog l u := by
  let gap := fun i j : Fin m =>
    (RateExpression.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)), floor)
  let later := fun i : Fin m => (List.finRange m).filter fun j => decide (i < j)
  refine ⟨⟨(List.finRange m).map (fun j => (.logarithm j, floor)) ++
    (List.finRange m).flatMap fun i => (later i).map (gap i)⟩, fun e he => ?_, fun i u ready => ⟨fun j => ?_, fun j l lt => ?_⟩⟩
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact Or.inl ⟨j, rfl⟩
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact Or.inr (Or.inr (Or.inl ⟨i, j, of_decide_eq_true (List.mem_filter.mp hj).2, rfl⟩))
  · exact ready _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
  · have h := ready (gap j l) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
      List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true lt⟩, rfl⟩⟩))
    simpa only [gap, RateExpression.eval, neg_one_mul, ← sub_eq_add_neg] using h

/-- One common threshold brings the free points of a tuned controlled family into the far region, from the
prescribed start on. Source: `02-flags.tex:305–336,467–493`; `04-calculus.tex:46–77`. -/
theorem controlledFamily_farFree_closed {S : FlagSequence F} (sat : Saturated S) {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (tuned : ∀ i, TunedFreeRules (A.test i).path) {T : ℝ} (nonneg : 0 ≤ T) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i u, (A.test i).workingAnchor - R.backstep ≤ u →
      H.Ready (A.test i).path u → pathFreePoint (A.test i).path u ∈ farFree F T := by
  classical
  obtain ⟨H₁, common₁, inside⟩ := controlledFamily_farFree sat A tuned (T := T + 1) (by linarith)
  obtain ⟨H₂, common₂, floors⟩ := exists_lateLogs A (T + 1)
  refine ⟨⟨H₁.raise.comparisons ++ H₂.comparisons⟩, (common₁.raise).append common₂, fun i u cut ready => ?_⟩
  obtain ⟨ready₁, ready₂⟩ := (RateThreshold.ready_append H₁.raise H₂).mp ready
  let Q := (A.test i).path
  have rules : FollowsFreeRules Q := (tuned i).follows
  have past : Q.start ≤ u := (A.test i).path_backstep.trans cut
  obtain ⟨nodes, gaps⟩ := floors i u ready₂
  have value (l : Fin k) : pathFreePoint Q u l = Real.exp (Q.referenceLog (F.freeNode l) u) := by
    change (Complex.exp (Q.freeLog u l)).re = _
    rw [freeLog_reference_closed rules past, ← Complex.ofReal_exp, Complex.ofReal_re]
  have log (l : Fin k) : Real.log (pathFreePoint Q u l) = Q.referenceLog (F.freeNode l) u := by
    rw [value, Real.log_exp]
  refine ⟨fun l => by rw [value]; exact Real.exp_pos _, fun l => ?_, fun l r next => ?_, fun l t h dep last => ?_,
    fun d l c next lead lt => ?_⟩
  · rw [log]
    have : T + 1 ≤ Q.referenceLog (F.freeNode l) u := nodes (F.freeNode l)
    linarith
  · rw [log, log]
    have : T + 1 ≤ Q.referenceLog _ u - Q.referenceLog _ u :=
      gaps (F.freeNode l) (F.freeNode r) (Fin.lt_def.mpr (by omega))
    linarith
  · obtain ⟨seq, q', B, tuning, rules', _⟩ := tuned i
    rcases rules' l with ⟨end_, _⟩ | ⟨next, eq, _⟩ | ⟨length, chain, terminal, positive, first, final, links, xPositive, _, rule⟩
    · omega
    · exact absurd ⟨next, Fin.ext eq⟩ dep
    · have start : chain 0 = succNode (F.freeNode l) h := Fin.ext first
      have free : descendant (F := F) (succNode (F.freeNode l) h) length = F.freeNode terminal := by
        rw [← start, ← chain_eq_descendant links length le_rfl, ← final]
        rfl
      have len : length = chainLength (F := F) (succNode (F.freeNode l) h) := by
        rcases lt_trichotomy length (chainLength (F := F) (succNode (F.freeNode l) h)) with lt | eq | gt
        · exact absurd (free ▸ mem_range_self terminal) (chainLength_min _ lt)
        · exact eq
        · have link := (links ⟨chainLength (F := F) (succNode (F.freeNode l) h), gt⟩).1
          have at_ := chain_eq_descendant links _ gt.le
          rw [start] at at_
          simp only [Fin.castSucc_mk] at link
          rw [at_] at link
          exact absurd (chainLength_spec _) link
      have same : terminal = t := F.freeNode.injective (by rw [← free, len, last])
      subst same
      rw [← len]
      unfold towerX
      rw [log, value]
      have H := rule (u : ℂ)
      change Q.freeLog u l = _ at H
      rw [show (A.test i).path.freeLog u terminal = Q.freeLog u terminal from rfl, freeLog_reference_closed rules past l,
        freeLog_reference_closed rules past terminal,
        ← Complex.ofReal_exp, ← Complex.ofReal_pow, complex_exp_iterate_ofReal, ← Complex.ofReal_pow,
        ← Complex.ofReal_sub, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_add] at H
      have H' := Complex.ofReal_injective H
      rw [H']
      have := mul_pos xPositive (Real.exp_pos (u - Q.anchor))
      change 0 < _ + _ * Real.exp (u - Q.anchor) - _
      linarith
  · -- the cap condition is a limit from the right
    have near := (RateThreshold.raise_near (H := H₁) common₁ Q ready₁).2
    have bound : ∀ᶠ s in 𝓝[>] u, (T + 1) * (Real.log (pathFreePoint Q s l) - Real.log (pathFreePoint Q s c)) ≤
        pathFreePoint Q s c := by
      filter_upwards [nhdsWithin_le_nhds near, self_mem_nhdsWithin] with s hs later
      exact ((inside i s (cut.trans_lt later) hs).2.2.2.2 d l c next lead lt).le
    have continuous (l : Fin k) : Continuous fun s => pathFreePoint Q s l :=
      (continuous_apply l).comp rules.freePoint_contDiff.continuous
    have logs (l : Fin k) : ContinuousAt (fun s => Real.log (pathFreePoint Q s l)) u :=
      (continuous l).continuousAt.log (by rw [value]; exact (Real.exp_pos _).ne')
    have paid := le_of_tendsto_of_tendsto
      ((((logs l).sub (logs c)).const_mul (T + 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi u)))
      ((continuous c).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi u))) bound
    have gap : T + 1 ≤ Real.log (pathFreePoint Q u l) - Real.log (pathFreePoint Q u c) := by
      rw [log, log]
      exact gaps (F.freeNode l) (F.freeNode c) lt
    change (T + 1) * (Real.log (pathFreePoint Q u l) - Real.log (pathFreePoint Q u c)) ≤ pathFreePoint Q u c at paid
    change T * (Real.log (pathFreePoint Q u l) - Real.log (pathFreePoint Q u c)) < pathFreePoint Q u c
    nlinarith

/-- A derivative is bounded by the derivatives on its right. -/
theorem norm_deriv_le_of_right {g : ℝ → ℂ} {t δ c : ℝ} (δ0 : 0 < δ) (c0 : 0 ≤ c)
    (smooth : ∀ s ∈ Ioo t (t + δ), DifferentiableAt ℝ g s) (bound : ∀ s ∈ Ioo t (t + δ), ‖deriv g s‖ ≤ c) :
    ‖deriv g t‖ ≤ c := by
  by_cases h : DifferentiableAt ℝ g t
  · have slopes := (hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt).mono_left
      (nhdsWithin_mono t (fun s (hs : s ∈ Ioi t) => (ne_of_gt hs : s ≠ t)))
    refine le_of_tendsto slopes.norm ?_
    filter_upwards [Ioo_mem_nhdsGT (show t < t + δ by linarith)] with s hs
    have pair (r : ℝ) (hr : r ∈ Ioo t s) : ‖g s - g r‖ ≤ c * ‖s - r‖ := by
      refine (convex_Ioo t (t + δ)).norm_image_sub_le_of_norm_deriv_le (fun x hx => smooth x hx) (fun x hx => bound x hx)
        ⟨hr.1, hr.2.trans hs.2⟩ hs
    have limit : ‖g s - g t‖ ≤ c * ‖s - t‖ := by
      have left : Tendsto (fun r => ‖g s - g r‖) (𝓝[>] t) (𝓝 ‖g s - g t‖) :=
        ((tendsto_const_nhds.sub h.continuousAt.tendsto).norm).mono_left nhdsWithin_le_nhds
      have right : Tendsto (fun r => c * ‖s - r‖) (𝓝[>] t) (𝓝 (c * ‖s - t‖)) := by
        have : Continuous fun r : ℝ => c * ‖s - r‖ := by fun_prop
        exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto left right ?_
      filter_upwards [Ioo_mem_nhdsGT hs.1] with r hr
      exact pair r hr
    have positive : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs.1.ne')
    rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ positive, mul_comm]
    exact limit
  · rw [deriv_zero_of_not_differentiableAt h, norm_zero]
    exact c0

/-- The largest value of a vanishing modulus in a window of length one, below a fixed bound. -/
def windowModulus (μ : VanishingModulus) {c : ℝ} (c0 : 0 ≤ c) : VanishingModulus where
  value t := sSup ((fun s => min (μ.value s) c) '' Icc t (t + 1))
  nonnegative t := Real.sSup_nonneg fun x hx => by
    obtain ⟨s, _, rfl⟩ := hx
    exact le_min (μ.nonnegative s) c0
  tends_zero := by
    refine Metric.tendsto_atTop.mpr fun ε ε0 => ?_
    obtain ⟨U, small⟩ := eventually_atTop.mp (μ.tends_zero.eventually (gt_mem_nhds (half_pos ε0)))
    refine ⟨U, fun t late => ?_⟩
    have nonneg : 0 ≤ sSup ((fun s => min (μ.value s) c) '' Icc t (t + 1)) := Real.sSup_nonneg fun x hx => by
      obtain ⟨s, _, rfl⟩ := hx
      exact le_min (μ.nonnegative s) c0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg nonneg]
    refine (csSup_le ((nonempty_Icc.mpr (by linarith)).image _) fun x hx => ?_).trans_lt (half_lt_self ε0)
    obtain ⟨s, hs, rfl⟩ := hx
    exact (min_le_left _ _).trans (small s (late.le.trans hs.1)).le

theorem le_windowModulus (μ : VanishingModulus) {c : ℝ} (c0 : 0 ≤ c) {t s : ℝ} (hs : s ∈ Icc t (t + 1)) :
    min (μ.value s) c ≤ (windowModulus μ c0).value t :=
  le_csSup ⟨c, fun x hx => by obtain ⟨s, _, rfl⟩ := hx; exact min_le_right _ _⟩ (mem_image_of_mem _ hs)

/-- Along the real rays of a tuned family in a small box the branch of a square stays in its room and has bounded
derivatives, small in every fixed window about the anchors, just after every far time from the prescribed start on.
Source: `04-calculus.tex:46–77,540–605,675–687,839–869,943–967`. -/
theorem CoreSquare.exists_realColumns {S : CoreSquare P} (reads : S.RegionReads) (anchors : PacketRegimeWitness C₀)
    {level : ℝ} (levelNonneg : 0 ≤ level) (region : farFree F level ⊆ S.context.freeDomain) (room : CoreRoom S)
    (B : RealOrdinaryBranch room.problem) {V₀ : Set (Space n)} (openV₀ : IsOpen V₀) (inV₀ : b ∈ V₀) {T : ℝ} (nonneg : 0 ≤ T)
    (source : productSet V₀ (farFree F T) ⊆ room.problem.sourceDomain) (N : ℕ) :
    ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧ V ⊆ V₀ ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
        jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
        (∀ x : Space n, Blueprint.complexify x ∈ R.ordinary.larger → x ∈ V) →
        ∃ (C : ℝ) (small : ℝ → VanishingModulus) (far : RateThreshold m), 0 < C ∧ CommonFar A far ∧
          ∀ i t, (A.test i).workingAnchor - R.backstep ≤ t → far.Ready (A.test i).path t →
            pathFreePoint (A.test i).path t ∈ farFree F T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo t (t + δ),
              packetRealSourcePath (A.test i) s ∈ productSet V (farFree F T) ∧
              ∀ a, 0 < a → a ≤ N → ∀ l,
                ‖realJet a (fun s => (B.value (packetRealSourcePath (A.test i) s) l : ℂ)) s‖ ≤ C ∧
                ∀ L, |t - (A.test i).path.anchor| ≤ L →
                  ‖realJet a (fun s => (B.value (packetRealSourcePath (A.test i) s) l : ℂ)) s‖ ≤ (small L).value t := by
  obtain ⟨V₁, jets, openV₁, inV₁, serve⟩ := S.branchTestJets reads anchors levelNonneg region room B N one_pos
  refine ⟨V₁ ∩ V₀, max jets N, openV₁.inter openV₀, ⟨inV₁, inV₀⟩, inter_subset_right, ?_⟩
  intro R ι A jet taylor tuned box
  obtain ⟨K, far₁, K0, common₁, estimate⟩ := serve A ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor) tuned
  obtain ⟨far₂, common₂, inside⟩ := controlledFamily_farFree_closed anchors.flag_saturated A tuned nonneg
  have c0 : 0 ≤ A.commonBound := A.commonBound_positive.le
  have order : N ≤ R.jetOrder := (le_max_right _ _).trans jet
  let far₀ : RateThreshold m := ⟨far₁.comparisons ++ far₂.comparisons⟩
  have common₀ : CommonFar A far₀ := common₁.append common₂
  let small (L : ℝ) : VanishingModulus := {
    value := fun t => K * ((windowModulus (A.smallJets (L + 1)) c0).value t + Real.exp (-Real.exp t))
    nonnegative := fun t => mul_nonneg K0.le (add_nonneg ((windowModulus _ c0).nonnegative t) (Real.exp_pos _).le)
    tends_zero := by
      have clock : Tendsto (fun t : ℝ => Real.exp (-Real.exp t)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_exp_atTop
      simpa using ((windowModulus (A.smallJets (L + 1)) c0).tends_zero.add clock).const_mul K }
  refine ⟨K * (A.commonBound + 1), small, far₀.raise, by positivity, common₀.raise, fun i t cut ready => ?_⟩
  let U := A.test i
  obtain ⟨own, near⟩ := RateThreshold.raise_near (H := far₀) common₀ U.path ready
  refine ⟨inside i t cut fun e he => own e (List.mem_append_right _ he), ?_⟩
  obtain ⟨lo, hi, hit, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  refine ⟨min 1 (hi - t), lt_min one_pos (by linarith [hit.2]), fun s hs => ?_⟩
  have after : t < s := hs.1
  have short : s < t + 1 := hs.2.trans_le (by linarith [min_le_left 1 (hi - t)])
  have ready' : far₀.Ready U.path s := sub ⟨hit.1.trans after, hs.2.trans_le (by linarith [min_le_right 1 (hi - t)])⟩
  have cut' : U.workingAnchor - R.backstep < s := cut.trans_lt after
  have positive : 0 < m := U.path.smallestNode.pos
  have range := U.room_ordinary_range (U.root_ray_of_cut_lt ⟨0, positive⟩ rfl true cut')
  have ordinary : U.ordinary.real_reference s ∈ V₁ ∩ V₀ := by
    refine box _ ?_
    have h := range.2
    rw [U.ordinary.real_agreement s range.1] at h
    exact h
  have free : pathFreePoint U.path s ∈ farFree F T := inside i s cut'.le fun e he => ready' e (List.mem_append_right _ he)
  have place : packetRealSourcePath U s ∈ productSet (V₁ ∩ V₀) (farFree F T) := append_mem_productSet.mpr ⟨ordinary, free⟩
  refine ⟨place, fun a pos high l => ?_⟩
  obtain ⟨_, derivative⟩ := estimate i s cut' (fun e he => ready' e (List.mem_append_left _ he)) ordinary.1
    (source ⟨place.1.2, place.2⟩)
  have clock : Real.exp (-Real.exp s) ≤ Real.exp (-Real.exp t) :=
    Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr after.le))
  have one : Real.exp (-Real.exp s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
  constructor
  · refine (derivative A.commonBound c0 (fun l a _ ha => A.ordinary_jet_bound i l a (ha.trans order) s range.1 cut'.le)
      a pos high l).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) K0.le
  · intro L window
    have window' : |s - U.path.anchor| ≤ L + 1 := by
      rw [abs_le] at window ⊢
      constructor <;> linarith [window.1, window.2]
    refine (derivative (min ((A.smallJets (L + 1)).value s) A.commonBound)
      (le_min ((A.smallJets (L + 1)).nonnegative s) c0) (fun l a pos ha => le_min
        (A.positive_jet_small (L + 1) i l a pos (ha.trans order) s range.1 cut'.le window')
        (A.ordinary_jet_bound i l a (ha.trans order) s range.1 cut'.le)) a pos high l).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (le_windowModulus _ c0 ⟨after.le, short.le⟩) clock) K0.le

#print axioms controlledFamily_farFree_closed
#print axioms norm_deriv_le_of_right
#print axioms CoreSquare.exists_realColumns

end Hilbert16.CleanRoom
