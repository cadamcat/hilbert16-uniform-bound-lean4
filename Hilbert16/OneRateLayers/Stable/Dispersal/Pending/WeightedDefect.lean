import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.PolarizedJetBound
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.FirstChild
import Hilbert16.OneRateLayers.Pending.WeightedDefect
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRawValue
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.Independent
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.InputGrowth
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.PathIdentity
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.Raw
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Anti-Cauchy–Riemann defects of the weighted prefix functions

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/- Proof sketch. Write the polarized prefix as `G p = ∑'_d ψ_C(v(p) - d) e_d(p.1)` (`stablePolarizedPrefix`), `v := p_κ A₀ sq`,
`e_d` the extractions (holomorphic in `p.1` alone). Only `ψ_C(v - d)` depends on `p.2`.
(1) Summation by parts: with `S_d := ∑_{d' ≤ d} e_{d'}` and `w_d := ψ_C(v - d)`, `∑_d w_d e_d = ∑_d (w_d - w_{d+1}) S_d`
(`w_d S_d → 0`: `|w_d| ≤ 2 exp (-√2 sinh (d - Re v))` and `|S_d| ≤ C (C d / |q₀|)^d`), hence
`D₂ G = ∑_d D₂(w_d - w_{d+1}) (S_d - S_J) + D₂ w_0 · S_J` for `J := ⌊Re v / 2⌋` (the differences sum to `w_0`).
(2) `‖D₂ w_d‖ ≤ ‖ψ_C'(v - d)‖ ‖D₂ v‖`, `‖D₂ v‖ ≤ C |q₀|` on the bidisk (`D₂ sq = sq · D(conj Z_i(conj ·))/(2 conj Z_i)`), and
`‖ψ_C'(u)‖ ≤ C exp (-c e^{|Re u|})` on `|Im u| ≤ π/4` (`ψ_C = 1/(1+e^{-2 sinh u})`, `ψ_C' = 2 cosh u e^{-2 sinh u} ψ_C²`):
doubly exponentially small away from `d ≈ Re v`.
(3) `‖S_d - S_J‖ ≤ ∑_{J < d' ≤ d} ‖e_{d'}‖ ≤ C e^{C s} ∑_{d' > J} G^{d'+1} d'! |q₀|^{-d'} (4/3)^{d'}`, and for `d' ≤ 2 Re v ≤ 4 p |q₀|`
each term is `≤ (1/2)^{d'} C`, so `≤ C e^{C s} 2^{-J} ≤ C e^{C s} exp (-(p log 2 / 4) |q₀|)`; beyond `2 Re v` the factor (2) wins.
(4) `D₂ w_0`: `Re v ≥ p |q₀| / 2` gives `‖ψ_C'(v)‖ ≤ exp (-e^{p |q₀|/2})`, times `‖S_J‖ ≤ C e^{C s}`.
So `‖D₂ G p (0, e)‖ ≤ C e^{C s} exp (-c₀ |q₀|)` on the bidisk; `inputDefect_jet_bound_of_polarization` gives the independent
defects; the path defect is a combination of the independent ones (the test input is holomorphic along the path: chain
rule). Below the side of a band `j ≤ σ` the test inputs satisfy the bidisk hypotheses (as in `stable_prefixWeightedRoomGrowth_of_bidisk`)
Choose `c₀` from the fixed leading coefficient and the step-profile constant.
Read `K` from `T.ordinary_room_growth` and `C` from the bidisk bound on `s`.
Apply `layer_prefix_lead_modulus_small` (stable: `stable_prefix_lead_modulus_small`)
at `δ = c₀ / (2 * max(C, K))`, and intersect that threshold with the decay threshold.
 Raw jets are the jets of `stableRawFun` at the input (`stableCore_raw_value`).

The path direction uses the family's ordinary-room growth constant. The entering exceptional
term is absorbed with the start floor: when it exceeds the geometry constant,
`exp(E_j) * exp(-startFloor) / constant ≤ rate(j-1)` by `exceptional_large_speed`.
The real rate bound and the leading-row dependency bound `E_j` by a family constant plus a
multiple of the reference logarithm at the inverse node. The chart-room dominance and retained
buffer make this negligible against the modulus of the leading scale after a logarithm threshold.
Keep the leading-row identity when comparing the earlier reference logarithms with the inverse
node; a lower bound on the inverse logarithm alone is insufficient.
For the free input slots in the path chain rule, use zero input defect at nodes before the
current band, since the extracted prefix does not read them. Only retained free slots require
a derivative bound; `free_path_jets` controls those. Do not assume a common derivative bound
for every earlier free slot. All numerical thresholds depend on the family's controls and finite
request, and precede variation of the member or point.
 -/
/-- The anti-holomorphic defects of the weighted prefix raw functions of a
re-evaluated stable jet are exponentially small in the modulus of the leading
scale, with every requested derivative. With `v := p_κ A₀ |Z_i|` and
`w_d := ψ (v - d)`: `∑_d w_d e_d = ∑_d (w_d - w_{d+1}) S_d` with the partial sums
`S_d` (`w_d → 0` doubly exponentially), and the weight differences sum to `w_0`,
whose derivatives are doubly exponentially small (`v` is huge); so the defect is
`∑_d ∂̄(w_d - w_{d+1}) (S_d - S_J)` with `J := ⌊v / 2⌋`. The derivatives of the weight
differences are `O (v^r exp (-c e^{|v - d|}))`, and the increments `S_d - S_J` are
sums of terms `C G^{e+1} e! |q₀|^{-e} exp (C Re Z_j)` with `e ≥ J`, small for `e ≤ 2 v`
(`8 p G ≤ 1`). Independent derivatives through the polarized bidisk (radius
polynomial in the scales) and Cauchy estimates; `|q₀| ≫ Re Z_j` on these rooms.
Source: `07-regular.tex:511–526`. -/
theorem stable_weightedDefect_bound (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        stableLabelPrefix X C A word sign j α → j.val ≤ stableInverseIndex A →
        ∀ word' ∈ (stableRequestPlan X C hC A word R').working.derivatives, ∀ direction,
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖)) := by
  classical
  obtain ⟨c₁, hc₁, Ki, Hi, hHi, hind⟩ := StableWeightedDefect.input_bound X C hC A word R' T hrooms
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs _ (stableLeadCoeff_pos A).ne'
  obtain ⟨s, hs, _, _, hzero⟩ := PrefixLeadModulus.first_child_index (stableLeadNode A) hdep
  obtain ⟨Cg, hCg, Hg, hHg, hgrowth⟩ := StableWeightedDefect.input_growth T (stableLeadNode A) s hdep hzero
  let c₀ := c₁ / 2
  let δ := c₁ / (2 * Cg)
  have hc₀ : 0 < c₀ := half_pos hc₁
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Ks, Hs, hHs, hsmall⟩ := stable_prefix_lead_modulus_small X C hC A word R' T hrooms δ hδ
  let Aamp := max 0 Ki
  have hAamp : 0 ≤ Aamp := le_max_left _ _
  let K₀ := max Aamp ((n + k : ℝ) * Aamp)
  let H₀ : RateThreshold m := ⟨Hi.comparisons ++ (Hg.comparisons ++ Hs.comparisons)⟩
  refine ⟨c₀, hc₀, K₀, H₀, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHi e he
    · rcases List.mem_append.mp he with he | he
      · exact hHg e he
      · exact hHs e he
  intro K' H hK' hH i sign j α hlab hprefix hσ word' hword' direction z hz admitted hready
  have seedMem : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩ := (hE i).domain ▸ admitted
  have hHiH : ∀ e ∈ Hi.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_left _ he)
  have hHgH : ∀ e ∈ Hg.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_right _ (List.mem_append_left _ he))
  have hHsH : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_right _ (List.mem_append_right _ he))
  let Z := ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖
  have hZ : 0 ≤ Z := norm_nonneg _
  have hAampK : Aamp ≤ K' := (le_max_left _ _).trans hK'
  have hpathK : (n + k : ℝ) * Aamp ≤ K' := (le_max_right _ _).trans hK'
  have hdef (l : Fin (n + k)) :
      ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' (.independent l) z‖ ≤
        Aamp * Real.exp (-(c₁ * Z)) := by
    rw [StableWeightedDefect.chartReevaluation_raw_liftedDefect X C hC A word R' T seed E' hE
      i sign j α hlab word' (.independent l) z seedMem,
      StableWeightedDefect.liftedDefect_independent_eq X C hC A word T seed i sign j α hlab hprefix word' l z seedMem]
    exact hind Aamp H (le_max_right _ _) hHiH i sign j α hlab hprefix hσ word' hword' l z hz hready
  cases direction with
  | independent l =>
    refine (hdef l).trans ?_
    apply mul_le_mul hAampK
    · exact Real.exp_le_exp.mpr (by dsimp [c₀]; nlinarith)
    · positivity
    · exact hAamp.trans hAampK
  | path =>
    have hjs : j ≤ s := by
      change j.val ≤ s.val
      rw [← hs]
      exact hσ
    obtain ⟨hu, ho, hf⟩ := hgrowth i sign j z (Fin.lt_def.mpr hprefix.2.2) hjs hz
      (fun e he => hready e (hHgH e he))
    have hsZ := hsmall Ks Hs le_rfl (fun _ he => he) i sign j z hprefix.2.2 hσ hz
      (fun e he => hready e (hHsH e he))
    have hgap : Cg * (((T.test i).geometry.determination sign j).scale j z).re ≤ (c₁ - c₀) * Z := by
      have hmul := mul_le_mul_of_nonneg_left hsZ hCg.le
      have heq : Cg * (δ * Z) = (c₁ - c₀) * Z := by
        dsimp [δ, c₀]
        field_simp [hCg.ne']
        <;> ring
      exact hmul.trans_eq heq
    have hzdom := admitted
    have hpath := StableWeightedDefect.path_bound (T.test i)
      ((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩)
      ((E' i).domain sign ⟨j.castSucc, α⟩) ((E' i).domain_open sign ⟨j.castSucc, α⟩)
      ((E' i).raw sign ⟨j.castSucc, α⟩) j
      ((stableCore X C hC A word).raw_independent sign ⟨j.castSucc, α⟩)
      word' z hzdom hu Aamp c₀ c₁ Z hAamp hdef
      (fun q => (ho q).trans (Real.exp_le_exp.mpr hgap))
      (fun l hl => (hf l hl).trans (Real.exp_le_exp.mpr hgap))
    exact hpath.trans (mul_le_mul_of_nonneg_right hpathK (Real.exp_pos _).le)

end Hilbert16.OneRateLayers
