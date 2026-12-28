import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology
variable {m k : ℕ} {F : FlagSignature m k}

/-- A free successor without a cap has its exact exponential gap and rate,
with jet bounds of every finite order. Restrict the global rule to the ray,
identify the real references, then use the exponential-gap derivatives.
Source: 02-flags.tex:298–305,409–424. -/
theorem globalFreeNodeRule_uncapped_reference_controls (A : FlagSequence F) (q : ℕ)
    (P : FreePath F) (B : ℝ) (tuning : Fin k → ℝ) (l next : Fin k)
    (successor : (F.freeNode next).val = (F.freeNode l).val + 1)
    (noCap : ¬ ∃ d child, CapOwner A (F.freeNode l) d child)
    (rule : GlobalFreeNodeRule A q P B tuning l) (u : ℝ) (after : P.start < u) :
    let gap := fun v => P.referenceLog (F.freeNode l) v - P.referenceLog (F.freeNode next) v
    gap u = expGap (gapAt A q (F.freeNode l) (F.freeNode next)) P.anchor u ∧
      0 < gap u ∧ deriv gap u = gap u ∧ ∀ N : ℕ, JetsAt N 1 0 gap u := by
  let gap : ℝ → ℝ := fun v =>
    P.referenceLog (F.freeNode l) v - P.referenceLog (F.freeNode next) v
  change gap u = expGap (gapAt A q (F.freeNode l) (F.freeNode next)) P.anchor u ∧
    0 < gap u ∧ deriv gap u = gap u ∧ ∀ N : ℕ, JetsAt N 1 0 gap u
  have hrule : FreeNodeRule A q P B tuning l := by
    rcases rule with ⟨last, formula⟩ |
      ⟨next', successor', cases⟩ |
      ⟨length, chain, terminal, length_pos, first, last, links, input, anchor, formula⟩
    · exact Or.inl ⟨last, fun z _ => formula z⟩
    · refine Or.inr (Or.inl ⟨next', successor', ?_⟩)
      rcases cases with ⟨noCap', gap', anchor', formula'⟩ |
        ⟨d, child, owner, tuning_pos, gap_lt, floor, anchor', gap_pos, input_pos, formula'⟩
      · exact Or.inl ⟨noCap', gap', anchor', fun z _ => formula' z⟩
      · exact Or.inr ⟨d, child, owner, tuning_pos, gap_lt, floor, anchor', gap_pos,
          input_pos, fun z _ => formula' z⟩
    · exact Or.inr (Or.inr ⟨length, chain, terminal, length_pos, first, last, links,
        input, anchor, fun z _ => formula z⟩)
  have uncapped := rule_uncapped hrule successor noCap
  have formula : ∀ v, P.start < v →
      gap v = expGap (gapAt A q (F.freeNode l) (F.freeNode next)) P.anchor v := by
    intro v hv
    have h := uncapped.2.2 (v : ℂ) (P.ray v hv)
    have hleft : P.freeLog v l = (P.referenceLog (F.freeNode l) v : ℂ) := by
      apply Complex.ext
      · exact (P.free_agreement l v hv).symm
      · simpa only [Complex.ofReal_im] using P.freeLog_real v hv l
    have hright : P.freeLog v next = (P.referenceLog (F.freeNode next) v : ℂ) := by
      apply Complex.ext
      · exact (P.free_agreement next v hv).symm
      · simpa only [Complex.ofReal_im] using P.freeLog_real v hv next
    rw [hleft, hright] at h
    have realFormula : P.referenceLog (F.freeNode l) v =
        P.referenceLog (F.freeNode next) v +
          gapAt A q (F.freeNode l) (F.freeNode next) * Real.exp (v - P.anchor) := by
      apply Complex.ofReal_injective
      rw [h]
      dsimp only [gapAt]
      push_cast
      ring
    dsimp only [gap, expGap]
    linarith only [realFormula]
  have hgapJets : ∀ N : ℕ, JetsAt N 1 0 gap u := by
    intro N
    exact JetsAt.congr formula after (JetsAt.of_expGap uncapped.1)
  have germ : gap =ᶠ[𝓝 u]
      expGap (gapAt A q (F.freeNode l) (F.freeNode next)) P.anchor := by
    filter_upwards [Ioi_mem_nhds after] with v hv
    exact formula v hv
  have hderiv : deriv gap u =
      expGap (gapAt A q (F.freeNode l) (F.freeNode next)) P.anchor u := by
    calc
      deriv gap u = deriv
          (expGap (gapAt A q (F.freeNode l) (F.freeNode next)) P.anchor) u := germ.deriv_eq
      _ = expGap (gapAt A q (F.freeNode l) (F.freeNode next)) P.anchor u := by
        rw [deriv_expGap]
  have hgapPos : 0 < gap u := by
    rw [formula u after]
    exact expGap_pos uncapped.1 P.anchor u
  refine ⟨formula u after, hgapPos, ?_, hgapJets⟩
  calc
    deriv gap u = expGap (gapAt A q (F.freeNode l) (F.freeNode next)) P.anchor u := hderiv
    _ = gap u := (formula u after).symm

end Hilbert16.InversePackets.DatumEstimates
