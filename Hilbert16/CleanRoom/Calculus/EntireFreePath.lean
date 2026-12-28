import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # The free logarithms of a selected path are entire

Every free rule is an explicit entire formula in the later free logarithms. The real free coordinates and
the real input of a path are therefore smooth on the whole real line, also at the first column of the
worked ray. Source: `02-flags.tex:288–336,429–487`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {m k : ℕ} {F : FlagSignature m k}

/-- The free logarithms are entire. Each formula uses only later free nodes, and the denominator of the
capped formula is a positive tuning times an exponential. Source: `02-flags.tex:288–336,429–487`. -/
theorem _root_.Hilbert16.Blueprint.FollowsFreeRules.freeLog_entire {P : FreePath F} (rules : FollowsFreeRules P) :
    Differentiable ℂ P.freeLog := by
  obtain ⟨seq, q, B, tuning, rule⟩ := rules
  have clock : Differentiable ℂ fun z : ℂ => Complex.exp (z - (P.anchor : ℂ)) :=
    Complex.differentiable_exp.comp (differentiable_id.sub (differentiable_const _))
  have coord : ∀ d : ℕ, ∀ l : Fin k, m - (F.freeNode l).val = d →
      Differentiable ℂ (fun z => P.freeLog z l) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro l hd
      have later (r : Fin k) (lt : F.freeNode l < F.freeNode r) :
          Differentiable ℂ (fun z => P.freeLog z r) := by
        apply ih (m - (F.freeNode r).val) _ r rfl
        change (F.freeNode l).val < (F.freeNode r).val at lt
        omega
      rcases rule l with last | step | tower
      · rw [show (fun z => P.freeLog z l) = Complex.exp from funext fun z => (last.2 z).1]
        exact Complex.differentiable_exp
      · obtain ⟨next, succ, cases⟩ := step
        have hn := later next (by change (F.freeNode l).val < (F.freeNode next).val; omega)
        dsimp only at cases
        rcases cases with direct | capped
        · obtain ⟨_, _, _, formula⟩ := direct
          rw [funext formula]
          exact hn.add ((differentiable_const _).mul clock)
        · obtain ⟨d, r, owner, pos, _, _, _, _, _, formula⟩ := capped
          let gap := Real.log (seq.scale q (F.freeNode l)) - Real.log (seq.scale q (F.freeNode next))
          let y₀ := tuning l * seq.scale q (F.freeNode r)
          let x₀ := y₀ * Real.log (y₀ / (y₀ - gap))
          let x := fun z : ℂ => (x₀ : ℂ) * Complex.exp (z - P.anchor)
          let y := fun z : ℂ => (tuning l : ℂ) * Complex.exp (P.freeLog z r)
          have hx : Differentiable ℂ x := (differentiable_const _).mul clock
          have hy : Differentiable ℂ y := (differentiable_const _).mul
            (Complex.differentiable_exp.comp (later r owner.2.2.1))
          have ne (z : ℂ) : y z ≠ 0 :=
            mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') (Complex.exp_ne_zero _)
          have eq : (fun z => P.freeLog z l) =
              fun z => P.freeLog z next + y z * (1 - Complex.exp (-(x z / y z))) :=
            funext fun z => formula z
          rw [eq]
          exact hn.add (hy.mul ((differentiable_const _).sub (Complex.differentiable_exp.comp (hx.div hy ne).neg)))
      · obtain ⟨len, chain, r, _, first, last, edges, _, _, formula⟩ := tower
        have mono (i : Fin (len + 1)) : chain 0 ≤ chain i := by
          induction i using Fin.induction with
          | zero => exact le_rfl
          | succ i h => exact h.trans (edges i).2.1.le
        have lt : F.freeNode l < F.freeNode r := by
          have hr := mono (Fin.last len)
          rw [last] at hr
          change (chain 0).val ≤ (F.freeNode r).val at hr
          change (F.freeNode l).val < (F.freeNode r).val
          omega
        have iter (n : ℕ) : Differentiable ℂ (fun z =>
            (Complex.exp^[n]) (Complex.exp (P.freeLog z r) ^ 2)) := by
          induction n with
          | zero => exact (Complex.differentiable_exp.comp (later r lt)).pow 2
          | succ n h =>
            simp only [Function.iterate_succ_apply']
            exact Complex.differentiable_exp.comp h
        rw [funext formula]
        exact ((iter (len - 1)).pow 2).add ((differentiable_const _).mul clock)
  exact differentiable_pi.mpr fun l => coord _ l rfl

/-- The free logarithms on the real line are smooth. -/
theorem _root_.Hilbert16.Blueprint.FollowsFreeRules.freeLog_contDiff {P : FreePath F} (rules : FollowsFreeRules P) :
    ContDiff ℝ ∞ fun t : ℝ => P.freeLog t :=
  ((rules.freeLog_entire.contDiff (n := ∞)).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff

/-- The real free coordinates are smooth on the whole real line. -/
theorem _root_.Hilbert16.Blueprint.FollowsFreeRules.freePoint_contDiff {P : FreePath F} (rules : FollowsFreeRules P) :
    ContDiff ℝ ∞ fun t : ℝ => fun j => (Complex.exp (P.freeLog t j)).re := by
  refine contDiff_pi.mpr fun j => Complex.reCLM.contDiff.comp ?_
  exact ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp (contDiff_pi.mp rules.freeLog_contDiff j)

/-- The real input of a path with smooth ordinary coordinates is smooth on the whole real line. -/
theorem _root_.Hilbert16.Blueprint.FollowsFreeRules.freePathInput_contDiff {n : ℕ} {P : FreePath F} (rules : FollowsFreeRules P)
    {x : ℝ → Space n} (smooth : ContDiff ℝ ∞ x) : ContDiff ℝ ∞ (freePathInput P x) := by
  refine contDiff_pi.mpr fun j => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simpa only [freePathInput, Fin.append_left] using contDiff_pi.mp smooth l
  · simpa only [freePathInput, Fin.append_right] using contDiff_pi.mp rules.freePoint_contDiff l

/-- Raise every level of a threshold by one. -/
def _root_.Hilbert16.Blueprint.RateThreshold.raise (H : Blueprint.RateThreshold m) : Blueprint.RateThreshold m :=
  ⟨H.comparisons.map fun e => (e.1, e.2 + 1)⟩

/-- At a column which is ready for the raised levels the given threshold holds on a neighbourhood, because
the logarithms and the rates of a path are continuous. Source: `04-calculus.tex:46–53,66–77`. -/
theorem _root_.Hilbert16.Blueprint.RateThreshold.raise_near {H : RateThreshold m} (shape : ∀ e ∈ H.comparisons, RateGapExpression e.1)
    (P : FreePath F) {t : ℝ} (ready : H.raise.Ready P t) :
    H.Ready P t ∧ ∀ᶠ s in 𝓝 t, H.Ready P s := by
  have strict (e : RateExpression m × ℝ) (he : e ∈ H.comparisons) : e.2 + 1 ≤ e.1.eval P t :=
    ready (e.1, e.2 + 1) (List.mem_map_of_mem he)
  have continuous (e : RateExpression m × ℝ) (he : e ∈ H.comparisons) : Continuous fun s => e.1.eval P s := by
    have logs (i : Fin m) : Continuous (P.referenceLog i) := (P.referenceLog_smooth i).continuous
    have rates (i : Fin m) : Continuous (P.rate i) :=
      (P.referenceLog_smooth i).continuous_deriv (by simp)
    rcases shape e he with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, j, _, h⟩ | ⟨i, j, _, h⟩ <;>
      rw [h] <;> simp only [RateExpression.eval] <;> fun_prop
  refine ⟨fun e he => (le_add_of_nonneg_right zero_le_one).trans (strict e he), ?_⟩
  have all : ∀ e ∈ H.comparisons, ∀ᶠ s in 𝓝 t, e.2 ≤ e.1.eval P s := fun e he => by
    have h := (continuous e he).continuousAt.eventually (lt_mem_nhds (show e.2 < e.1.eval P t by linarith [strict e he]))
    exact h.mono fun _ => le_of_lt
  have finite : {e | e ∈ H.comparisons}.Finite := List.finite_toSet _
  exact (finite.eventually_all (p := fun e s => e.2 ≤ e.1.eval P s)).mpr all

theorem CommonFar.raise {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {H : RateThreshold m} (common : CommonFar A H) : CommonFar A H.raise := by
  intro e he
  obtain ⟨e', mem, rfl⟩ := List.mem_map.mp he
  exact common e' mem

#print axioms FollowsFreeRules.freeLog_entire
#print axioms FollowsFreeRules.freePathInput_contDiff
#print axioms RateThreshold.raise_near

end Hilbert16.CleanRoom
