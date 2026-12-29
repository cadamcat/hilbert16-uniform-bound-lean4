import Hilbert16.FlagPaths.RealPaths
/-! # Real cap estimates from the retained global free formulas -/

noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology
variable {m k : ℕ} {F : FlagSignature m k}

theorem globalFreeNodeRule_on_domain {A : FlagSequence F} {q : ℕ}
    {P : FreePath F} {B : ℝ} {tuning : Fin k → ℝ} {l : Fin k}
    (rule : GlobalFreeNodeRule A q P B tuning l) : FreeNodeRule A q P B tuning l := by
  rcases rule with ⟨last, formula⟩ | ⟨next, successor, rule⟩ |
    ⟨length, chain, terminal, length_pos, first, last, links, input, anchor, formula⟩
  · exact Or.inl ⟨last, fun z _ => formula z⟩
  · refine Or.inr (Or.inl ⟨next, successor, ?_⟩)
    rcases rule with ⟨noCap, gap, anchor, formula⟩ |
      ⟨d, child, owner, positive, gap, floor, anchor, gap_pos, input, formula⟩
    · exact Or.inl ⟨noCap, gap, anchor, fun z _ => formula z⟩
    · exact Or.inr ⟨d, child, owner, positive, gap, floor, anchor, gap_pos, input,
        fun z _ => formula z⟩
  · exact Or.inr (Or.inr ⟨length, chain, terminal, length_pos, first, last, links,
      input, anchor, fun z _ => formula z⟩)

private theorem freeLog_ofReal (P : FreePath F) (l : Fin k) (u : ℝ) (after : P.start < u) :
    P.freeLog u l = (P.referenceLog (F.freeNode l) u : ℂ) := by
  apply Complex.ext
  · exact (P.free_agreement l u after).symm
  · simpa only [Complex.ofReal_im] using P.freeLog_real u after l

/-- The global free formula supplies the real cap and its rate on the actual
ray. Its value is bounded by both the exponential input and its controlling
free scale; if the controlling rate is at least one, the cap's relative rate
lies between one and that rate. All cap parameters come from the same rule.
Source: 02-flags.tex:305–336,429–487. -/
theorem globalFreeNodeRule_capped_reference_estimates (A : FlagSequence F) (q : ℕ)
    (P : FreePath F) (B : ℝ) (tuning : Fin k → ℝ) (l next child : Fin k)
    (successor : (F.freeNode next).val = (F.freeNode l).val + 1)
    (d : Fin m) (owner : CapOwner A (F.freeNode l) d child)
    (rule : GlobalFreeNodeRule A q P B tuning l) (u : ℝ) (after : P.start < u) :
    let input := capInput (gapAt A q (F.freeNode l) (F.freeNode next))
      (tuning l * A.scale q (F.freeNode child))
    let gap := P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u
    let speed := P.rate (F.freeNode l) u - P.rate (F.freeNode next) u
    gap = capFun input P.anchor (tuning l) (P.referenceLog (F.freeNode child)) u ∧
      speed = deriv (capFun input P.anchor (tuning l) (P.referenceLog (F.freeNode child))) u ∧
      0 < gap ∧ gap ≤ expGap input P.anchor u ∧
      gap ≤ tuning l * Real.exp (P.referenceLog (F.freeNode child) u) ∧
      (1 ≤ P.rate (F.freeNode child) u →
        gap ≤ speed ∧ speed ≤ gap * P.rate (F.freeNode child) u) := by
  dsimp only
  let input := capInput (gapAt A q (F.freeNode l) (F.freeNode next))
    (tuning l * A.scale q (F.freeNode child))
  let g := capFun input P.anchor (tuning l) (P.referenceLog (F.freeNode child))
  have capped := rule_capped (globalFreeNodeRule_on_domain rule) successor owner
  have formula : ∀ v, P.start < v →
      P.referenceLog (F.freeNode l) v - P.referenceLog (F.freeNode next) v = g v := by
    intro v hv
    have h := capped.formula (v : ℂ) (P.ray v hv)
    rw [freeLog_ofReal P l v hv, freeLog_ofReal P next v hv,
      freeLog_ofReal P child v hv] at h
    have realFormula : P.referenceLog (F.freeNode l) v =
        P.referenceLog (F.freeNode next) v + g v := by
      apply Complex.ofReal_injective
      rw [h]
      dsimp only [g, input, capFun, expGap, capInput, gapAt]
      push_cast
      ring
    linarith only [realFormula]
  have germ : (fun v => P.referenceLog (F.freeNode l) v -
      P.referenceLog (F.freeNode next) v) =ᶠ[𝓝 u] g := by
    filter_upwards [Ioi_mem_nhds after] with v hv
    exact formula v hv
  have speed : P.rate (F.freeNode l) u - P.rate (F.freeNode next) u = deriv g u := by
    calc
      _ = deriv (fun v => P.referenceLog (F.freeNode l) v -
          P.referenceLog (F.freeNode next) v) u :=
        (deriv_sub ((P.referenceLog_smooth _).differentiable (by simp) u)
          ((P.referenceLog_smooth _).differentiable (by simp) u)).symm
      _ = deriv g u := germ.deriv_eq
  have smooth : Smooth (P.referenceLog (F.freeNode child)) :=
    fun n => (P.referenceLog_smooth _).of_le (by exact_mod_cast le_top)
  refine ⟨formula u after, speed, ?_⟩
  rw [formula u after, speed]
  exact ⟨capFun_pos capped.input_pos capped.tuning_pos u,
    capFun_le_left capped.input_pos capped.tuning_pos u,
    capFun_le_right capped.input_pos capped.tuning_pos u,
    fun hrate => capFun_deriv_bounds capped.input_pos capped.tuning_pos smooth hrate⟩

end Hilbert16.InversePackets.DatumEstimates
