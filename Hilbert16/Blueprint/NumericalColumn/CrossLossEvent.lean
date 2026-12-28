import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-! # Numerical cross losses at the sources of an all-cutoff packet -/

noncomputable section

namespace Hilbert16.Blueprint

/- Proof sketch. Take `κ, c₀ ≥ 0` from `hscale` (fixed with `D` before every budget). Given
`ε > 0`, put `δ := ε / (κ + 1)`. Apply `hsrc` and `henter` at `δ` and intersect the two family
events (larger constant `K₁`, concatenated thresholds). For the output take the constant
`max (κ * K₁ + c₀) 0` and the same thresholds. At a source `src` of `D'` (a cutoff source by
`hcut`), an active point `z` and a threshold `H` containing both baselines and ready at `z`:
`D.threshold` is ready (baseline of `D` in `H`); every current scale of every room containing `z`
is at most `V := δ * cost + K₁` (`cutoff_scale_loss` of `hsrc`), and so is every guarded entering
constant (cutoff branch of `henter`); so the cutoff clause of `hscale` at `V` bounds the factors of
`D` by `κ * V + c₀ ≤ ε * cost + K` (the cost is positive by `cost_large`). The join arm is vacuous
by `hcut`. -/
/-- **Numerical cross losses of one fixed packet at the sources of an all-cutoff packet**: the
scalar factor control of bounds `D` and the numerical entering event, the numerical source-loss
event and the cutoff provenance of bounds `D'` on the same controlled family give the numerical
cross-loss event of `D` at the sources of `D'`, with join weight `0`. All four inputs concern the
same fixed `D` and `D'`, before every loss level. On the numerical record the premise `hsrc` is
the field `D'.sourceLossEvent`.
Source: `03-separation.tex:174–204`; `04-calculus.tex:291–312,407–429`. -/
theorem numericalCrossLossEvent_of_cutoff {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C C' : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation C (T.test i)} {Ev' : ∀ i, PacketEvaluation C' (T.test i)}
    (D : DifferentiatedPacketBounds T Ev) (D' : DifferentiatedPacketBounds T Ev')
    (hscale : NumericalChartFrameScaleDomination T D)
    (henter : NumericalChartFrameEnteringCosts T D')
    (hsrc : FixedSourceLossEvent T Ev' D'.toUniformPacketBounds D'.fixedSourceLossData)
    (hcut : ∀ src : PacketSourceIndex D'.toUniformPacketBounds,
      src.term.mechanism.joinIndex = none) :
    FixedCrossLossEvent D.toUniformPacketBounds D.fixedSourceLossData
      D'.toUniformPacketBounds 0 := by
  obtain ⟨κ, c₀, hκ, hc₀, hcutS, -⟩ := hscale
  intro ε hε
  have hκ1 : 0 < κ + 1 := by linarith
  have hδ : 0 < ε / (κ + 1) := div_pos hε hκ1
  have hκδ : κ * (ε / (κ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hκ1]; nlinarith
  obtain ⟨K₁, H₁, hH₁, hev₁⟩ := hsrc _ hδ
  obtain ⟨K₂, H₂, hH₂, hev₂⟩ := henter _ hδ
  refine ⟨max (κ * max K₁ K₂ + c₀) 0, ⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    exacts [hH₁ e h, hH₂ e h]
  · intro K H hK hH
    refine ⟨(le_max_right _ _).trans hK, fun hbase hbase' src => ?_⟩
    obtain ⟨-, hsl⟩ := hev₁ (max K₁ K₂) H (le_max_left _ _)
      (fun e he => hH e (List.mem_append_left _ he))
    obtain ⟨-, hen⟩ := hev₂ (max K₁ K₂) H (le_max_right _ _)
      (fun e he => hH e (List.mem_append_right _ he))
    have hsl := hsl hbase'
    have hen := (hen hbase').1
    refine ⟨fun hnone z hz hready => ?_,
      fun j hj => absurd (hj.symm.trans (hcut src)) (Option.some_ne_none j)⟩
    have hcost := hsl.cost_large src z hz hready
    have hcpos : 0 < src.term.cost z := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_left hc hδ.le]
    have hDready : D.threshold.Ready (T.test src.member).path z.re :=
      fun e he => hready e (hbase e he)
    have hF := hcutS src.member src.sign src.band z
      (ε / (κ + 1) * src.term.cost z + max K₁ K₂)
      (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) hDready
      (fun sign' j' l hjl hzr => hsl.cutoff_scale_loss src hnone sign' j' l hjl z hz hready hzr)
      (fun sign' j' hb hf => hen src hnone z hz hready sign' j' hb hf)
    have key : κ * (ε / (κ + 1) * src.term.cost z + max K₁ K₂) + c₀ ≤
        ε * src.term.cost z + K := by
      have h1 := mul_le_mul_of_nonneg_right hκδ hcpos.le
      have h2 := le_max_left (κ * max K₁ K₂ + c₀) 0
      nlinarith
    obtain ⟨h1, h2, h3, h4⟩ := hF
    exact ⟨fun a b c d e f => (h1 a b c d e f).trans key,
      fun a b c d e f g h i => (h2 a b c d e f g h i).trans key,
      fun a b c => (h3 a b c).trans key, fun a b c d e => (h4 a b c d e).trans key⟩

end Hilbert16.Blueprint
