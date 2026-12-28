import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.LocalElimination.Source.ParentChamberTower
import Hilbert16.Separation.HeightRegimes
/-! # Forward comparison at a free node followed by a dependent node -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.FlagSequences Filter Set
open scoped Topology

private theorem freeLog_as_real {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (l : Fin k) {u : ℝ} (after : P.start < u) :
    P.freeLog u l = (P.referenceLog (F.freeNode l) u : ℂ) := by
  apply Complex.ext
  · exact (P.free_agreement l u after).symm
  · simpa only [Complex.ofReal_im] using P.freeLog_real u after l

/-- The explicit free boundary tower dominates the adjacent dependent
scale recomputed with new ordinary backgrounds. Only the leading limits
of the already processed suffix are needed. Source: 02-flags.tex:321–337. -/
theorem dependent_successor_ratio_of_free_rules {ι : Type} {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (rules : FollowsFreeRules P) (l : Fin k) (d : Fin m)
    (adjacent : d.val = (F.freeNode l).val + 1) (dependent : d ∉ range F.freeNode)
    {L : Filter ι} (clock : ι → ℝ) (forward : Tendsto clock L atTop) (scale : Fin m → ι → ℝ)
    (positive : ∀ i t, 0 < scale i t)
    (free : ∀ j : Fin k, ∀ᶠ t in L, scale (F.freeNode j) t = P.scale (F.freeNode j) (clock t))
    (diverges : ∀ j, d ≤ j → Tendsto (scale j) L atTop)
    (leading : ∀ {i j}, d ≤ i → LeadingChild F i j →
      Tendsto (fun t => Real.log (scale i t) / scale j t) L (𝓝 (F.coefficient i j))) :
    Tendsto (fun t => scale d t / scale (F.freeNode l) t) L (𝓝 0) := by
  obtain ⟨A, q, B, tuning, allRules⟩ := rules
  rcases allRules l with ⟨last, _⟩ | ⟨next, nextIndex, _⟩ |
    ⟨length, chain, terminal, lengthPos, first, last, links, xPos, _, formula⟩
  · have := d.isLt
    omega
  · exact (dependent ⟨next, Fin.ext (nextIndex.trans adjacent.symm)⟩).elim
  · have start : chain 0 = d := Fin.ext (first.trans adjacent.symm)
    have mono : StrictMono chain :=
      Fin.strictMono_iff_lt_succ.mpr fun j => (links j).2.1
    have after (j : Fin (length + 1)) : d ≤ chain j := by
      rw [← start]
      exact mono.monotone (Fin.zero_le j)
    let x := Real.log (A.scale q (F.freeNode l)) -
      ((Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
    let W (t : ι) := (Real.exp^[length - 1]) (scale (F.freeNode terminal) t ^ 2)
    have small : Tendsto (fun t => scale d t / Real.exp (W t)) L (𝓝 0) := by
      have h := leading_chain_tower_ratio length (fun j => scale (chain j))
        (fun j => positive (chain j)) (fun j => diverges (chain j) (after j))
        (fun j => ⟨_, leading (after j.castSucc) (links j)⟩)
      have count : length = (length - 1) + 1 := by omega
      exact h.congr fun t => by
        rw [start, last]
        change scale d t / (Real.exp^[length]) (scale (F.freeNode terminal) t ^ 2) =
          scale d t / Real.exp ((Real.exp^[length - 1]) (scale (F.freeNode terminal) t ^ 2))
        congr 1
        calc
          (Real.exp^[length]) (scale (F.freeNode terminal) t ^ 2) =
              (Real.exp^[(length - 1) + 1]) (scale (F.freeNode terminal) t ^ 2) :=
            congrArg (fun n => (Real.exp^[n]) (scale (F.freeNode terminal) t ^ 2)) count
          _ = _ := Function.iterate_succ_apply' _ _ _
    have terminalDiv := diverges (F.freeNode terminal) (last ▸ after (Fin.last length))
    have square : Tendsto (fun t => scale (F.freeNode terminal) t ^ 2) L atTop := by
      apply tendsto_atTop_mono' L ?_ terminalDiv
      filter_upwards [terminalDiv.eventually_ge_atTop 1] with t ht
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (positive (F.freeNode terminal) t).le]
    have wDiv : Tendsto W L atTop :=
      Hilbert16.Separation.tendsto_exp_iterate_atTop square (length - 1)
    refine squeeze_zero' (Eventually.of_forall fun t =>
      div_nonneg (positive d t).le (positive (F.freeNode l) t).le) ?_ small
    filter_upwards [free l, free terminal, forward.eventually_gt_atTop P.start,
      wDiv.eventually_ge_atTop 1] with t hl hterminal ht hw
    have logFormula : P.referenceLog (F.freeNode l) (clock t) =
        W t ^ 2 + x * Real.exp (clock t - P.anchor) := by
      apply Complex.ofReal_injective
      rw [← freeLog_as_real P l ht, formula, freeLog_as_real P terminal ht,
        ← Complex.ofReal_exp, ← Complex.ofReal_pow, complex_exp_iterate_ofReal]
      change scale (F.freeNode terminal) t =
        Real.exp (P.referenceLog (F.freeNode terminal) (clock t)) at hterminal
      rw [← hterminal]
      dsimp only [W, x]
      push_cast
      rfl
    have below : Real.exp (W t) ≤ scale (F.freeNode l) t := by
      rw [hl, FreePath.scale, logFormula]
      have hW : W t ≤ W t ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hw) (by linarith : 0 ≤ W t)]
      have hx : 0 < x := xPos
      exact Real.exp_le_exp.mpr (hW.trans (le_add_of_nonneg_right
        (mul_nonneg hx.le (Real.exp_pos _).le)))
    exact div_le_div_of_nonneg_left (positive d t).le (Real.exp_pos _) below

#print axioms dependent_successor_ratio_of_free_rules

end Hilbert16.LocalElimination
