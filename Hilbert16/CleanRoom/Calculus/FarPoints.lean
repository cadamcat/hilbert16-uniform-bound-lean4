import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PreparedNumericalSlack
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
/-! # Far points of tuned families lie in the far region

One common threshold brings the free points of all members of a controlled family of tuned paths into the
far region of a given level. The tower condition is the block-boundary rule, and the cap condition is the
common cap control. Conversely the selected scales of a saturated sequence enter every far region.
Source: `02-flags.tex:305–336,467–493`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The free point of a path at a real time after its start. -/
theorem pathFreePoint_eq (P : FreePath F) {t : ℝ} (past : P.start < t) (l : Fin k) :
    pathFreePoint P t l = Real.exp (P.referenceLog (F.freeNode l) t) := by
  change (Complex.exp (P.freeLog t l)).re = _
  have real : P.freeLog t l = (P.referenceLog (F.freeNode l) t : ℂ) :=
    Complex.ext (P.free_agreement l t past).symm (P.freeLog_real t past l)
  rw [real, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- One common threshold brings the free points of a tuned controlled family into the far region.
Source: `02-flags.tex:305–336,467–493`; `04-calculus.tex:46–77`. -/
theorem controlledFamily_farFree {S : FlagSequence F} (sat : Saturated S) (A : ControlledPacketTests F b R ι)
    (tuned : ∀ i, TunedFreeRules (A.test i).path) {T : ℝ} (nonneg : 0 ≤ T) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i u, (A.test i).workingAnchor - R.backstep < u →
      H.Ready (A.test i).path u → pathFreePoint (A.test i).path u ∈ farFree F T := by
  classical
  -- the cap control starts at one common time
  have caps : ∃ U : ℝ, ∀ (d : Fin m) (l c : Fin k), (F.freeNode l).val = d.val + 1 → LeadingChild F d (F.freeNode c) →
      F.freeNode l < F.freeNode c → ∀ i u, U ≤ u → (A.test i).workingAnchor - R.backstep ≤ u →
        (T + 1) * ((A.test i).path.referenceLog (F.freeNode l) u - (A.test i).path.referenceLog (F.freeNode c) u) ≤
          Real.exp ((A.test i).path.referenceLog (F.freeNode c) u) := by
    have each (x : Fin m × Fin k × Fin k) : ∃ U : ℝ, (F.freeNode x.2.1).val = x.1.val + 1 →
        LeadingChild F x.1 (F.freeNode x.2.2) → F.freeNode x.2.1 < F.freeNode x.2.2 →
        ∀ i u, U ≤ u → (A.test i).workingAnchor - R.backstep ≤ u →
          (T + 1) * ((A.test i).path.referenceLog (F.freeNode x.2.1) u -
            (A.test i).path.referenceLog (F.freeNode x.2.2) u) ≤
              Real.exp ((A.test i).path.referenceLog (F.freeNode x.2.2) u) := by
      obtain ⟨d, l, c⟩ := x
      by_cases h : (F.freeNode l).val = d.val + 1 ∧ LeadingChild F d (F.freeNode c) ∧ F.freeNode l < F.freeNode c
      · obtain ⟨next, lead, lt⟩ := h
        obtain ⟨U, bound⟩ := A.cap_control d (F.freeNode l) (F.freeNode c) next lt lead
          (fun j after before => by
            refine free_of_between_leading sat lead.1 next (mem_range_self l) lead ?_ before
            rw [Fin.le_def] at after
            rw [Fin.lt_def]
            omega) (1 / (T + 1)) (by positivity)
        refine ⟨U, fun _ _ _ i u late cut => ?_⟩
        have paid := (bound i u late cut).1
        have scaled := mul_le_mul_of_nonneg_left paid (show 0 ≤ T + 1 by linarith)
        have e : (T + 1) * (1 / (T + 1) * Real.exp ((A.test i).path.referenceLog (F.freeNode c) u)) =
            Real.exp ((A.test i).path.referenceLog (F.freeNode c) u) := by
          field_simp
        rwa [e] at scaled
      · exact ⟨0, fun a b' c' => absurd ⟨a, b', c'⟩ h⟩
    choose U bound using each
    refine ⟨∑ x, |U x|, fun d l c next lead lt i u late cut => bound (d, l, c) next lead lt i u ?_ cut⟩
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun x => |U x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (d, l, c))).trans late)
  obtain ⟨U, capped⟩ := caps
  obtain ⟨H, common, floors⟩ := controlledFamily_lateFloors A (max (T + 1) (Real.exp U)) one_pos
  refine ⟨H, common, fun i u cut ready => ?_⟩
  let P := (A.test i).path
  have past : P.start < u := (A.test i).path_backstep.trans_lt cut
  obtain ⟨_, nodes, gaps⟩ := floors i u past ready
  have level (j : Fin m) : T + 1 ≤ P.referenceLog j u := (le_max_left _ _).trans (nodes j).1
  have late : U ≤ u := by
    have h := (le_max_right (T + 1) (Real.exp U)).trans (nodes P.smallestNode).1
    change Real.exp U ≤ P.referenceLog P.smallestNode u at h
    rw [P.smallest_log u past] at h
    exact Real.exp_le_exp.mp h
  have value (l : Fin k) : pathFreePoint P u l = Real.exp (P.referenceLog (F.freeNode l) u) :=
    pathFreePoint_eq P past l
  have log (l : Fin k) : Real.log (pathFreePoint P u l) = P.referenceLog (F.freeNode l) u := by
    rw [value, Real.log_exp]
  refine ⟨fun l => by rw [value]; exact Real.exp_pos _, fun l => ?_, fun l r next => ?_, fun l t h dep last => ?_,
    fun d l c next lead lt => ?_⟩
  · rw [log]; linarith [level (F.freeNode l)]
  · rw [log, log]
    have := (le_max_left _ _).trans (gaps (F.freeNode l) (F.freeNode r) (Fin.lt_def.mpr (by omega)))
    change T + 1 ≤ P.referenceLog _ u - P.referenceLog _ u at this
    linarith
  · obtain ⟨seq, q, B, tuning, rules, _⟩ := tuned i
    rcases rules l with ⟨end_, _⟩ | ⟨next, eq, _⟩ | ⟨length, chain, terminal, positive, first, final, links, xPositive, _, rule⟩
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
      have real (j : Fin k) : P.freeLog u j = (P.referenceLog (F.freeNode j) u : ℂ) :=
        Complex.ext (P.free_agreement j u past).symm (P.freeLog_real u past j)
      have H := rule (u : ℂ)
      change P.freeLog u l = _ at H
      rw [show (A.test i).path.freeLog u terminal = P.freeLog u terminal from rfl, real l, real terminal,
        ← Complex.ofReal_exp, ← Complex.ofReal_pow, complex_exp_iterate_ofReal, ← Complex.ofReal_pow,
        ← Complex.ofReal_sub, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_add] at H
      have H' := Complex.ofReal_injective H
      rw [H']
      have := mul_pos xPositive (Real.exp_pos (u - P.anchor))
      change 0 < _ + _ * Real.exp (u - P.anchor) - _
      linarith
  · rw [log, log, value]
    have paid := capped d l c next lead lt i u late cut.le
    change (T + 1) * (P.referenceLog _ u - P.referenceLog _ u) ≤ _ at paid
    have gap := (le_max_left _ _).trans (gaps (F.freeNode l) (F.freeNode c) lt)
    change T + 1 ≤ P.referenceLog _ u - P.referenceLog _ u at gap
    change T * (P.referenceLog _ u - P.referenceLog _ u) < Real.exp (P.referenceLog _ u)
    nlinarith

#print axioms controlledFamily_farFree

end Hilbert16.CleanRoom
