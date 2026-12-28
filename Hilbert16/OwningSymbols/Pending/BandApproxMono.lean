import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
/-!
# Monotonicity of band approximations

Source: 04-calculus.tex:101–109.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

/- Proof sketch. Same `smooth`; `reps` for `c₀ < c' ≤ c`. `coef_growth`: `JetBound.of_le hN` and
`exp(η Y) ≤ exp(η' Y)` for `Y = Re Z ≥ 0` (add `displayedGrowthThreshold A` to the
threshold). `approx` at `c₀ ≤ c' ≤ c` uses the same terms; `exp(-(c₀-η)Y) ≤ exp(-(c₀-η')Y)`.
Tools: `Re Z_{i,i} ≥ 1` at ready fringe points from `displayedGrowth_point A a
(BandRoom.fringe_subset_belowSide _ hz) hr` with `displayedGrowthThreshold A`
(ExponentialMonomial/DisplayedFamilyGrowth.lean; provenance
`displayedGrowthThreshold_expressions`); thresholds are concatenations of comparison
lists; jet algebra `jetBound_add`, `jetBound_mul`, `jetBound_exp`, `jetBound_const_mul`
(ExponentialMonomial/Pending/JetBound*.lean), `JetBound.mono/of_le`; germ equality of jets
`complexIndependentJet_congr` (ImplicitRoots/Defects.lean) and `representative_jet_eq`
(PacketCalculus/LiftedEvaluation.lean); representatives of sums and products are
`AddRep`s (`liftedAdd`, PacketCalculus/ArithmeticCore.lean; `liftedMul`,
OwningSymbols/LiftedConstants.lean); jets of `W^a` with any loss `δ > 0`:
`transitionWeightJet_family_small_loss` (PacketCalculus/Pending/PolySourceAlgebra.lean),
after identifying `bandWeight` jets with `transitionWeightJet` (ExponentialMonomial/
MonomialEstimates.lean) through `representative_jet_eq` on the band logarithm (both
read `C.logarithm sign i i` at the lift of band `i`, `(E a).logarithm_lift`); a coefficient
outside the support vanishes on its domains (`TailSeries.absent_value`). -/

/-- `G exp(α Y)` is monotone in the rate `α` for a nonnegative prefactor and a
nonnegative real scale. -/
private theorem expRate_mono {G α β Y : ℝ} (hG : 0 ≤ G) (hα : α ≤ β) (hY : 0 ≤ Y) :
    G * Real.exp (α * Y) ≤ G * Real.exp (β * Y) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα hY)) hG

/-- On the owning fringe the band's own scale has positive real part. -/
private theorem fringe_scale_re_pos {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i) :
    0 < (((A.test a).geometry.determination sign i).scale i z).re := by
  have hdom : z ∈ ((A.test a).geometry.room sign i).domain :=
    BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz.1)
  let path := (A.test a).path
  let geo := (A.test a).geometry
  have hlog : 1 < path.referenceLog i z.re := geo.reference_positive sign i i z.re hdom.1
  have hden : 0 < 1 + path.referenceLog i z.re := by linarith
  have hpos : 0 < path.scale i z.re / (1 + path.referenceLog i z.re) ^ geo.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos hden _)
  exact hpos.trans_le (geo.retained_buffer sign i i z le_rfl hdom)

/-- A nonnegative jet prefactor stays nonnegative after reading one jet bound. -/
private theorem jetPrefactor_nonneg {G α Y : ℝ} {f : ComplexSpace (n + k) → ℂ}
    {x : ComplexSpace (n + k)} {M : ℕ}
    (hf : JetBound f x M (G * Real.exp (α * Y))) : 0 ≤ G :=
  nonneg_of_mul_nonneg_left (JetBound.nonneg hf) (Real.exp_pos _)

/-- A band approximation survives fewer derivatives, a larger loss and a smaller
maximal cutoff. -/
theorem BandApprox.mono {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N N' : ℕ} {η η' c c' : ℝ}
    (h : BandApprox A E g s N η c) (hN : N' ≤ N) (hη : η ≤ η') (hc : c' ≤ c) :
    BandApprox A E g s N' η' c' := by
  refine ⟨h.smooth, ?_, ?_, ?_⟩
  · intro c₀ hc₀ hc₀lt a sign z hz
    exact h.reps c₀ hc₀ (hc₀lt.trans_le hc) a sign z hz
  · intro c₀ hc₀ hc₀lt
    obtain ⟨G, Hθ, hFam, hgrowth⟩ := h.coef_growth c₀ hc₀ (hc₀lt.trans_le hc)
    refine ⟨G, Hθ, hFam, ?_⟩
    intro a sign z hz hready r
    have hj := hgrowth a sign z hz hready r
    have hY := fringe_scale_re_pos hz
    exact JetBound.mono (expRate_mono (jetPrefactor_nonneg hj) hη hY.le)
      (JetBound.of_le hN hj)
  · intro c₀ hc₀
    obtain ⟨K, Hθ, hFam, hrest⟩ := h.approx c₀ (hc₀.trans hc)
    refine ⟨K, Hθ, hFam, ?_⟩
    intro a sign z hz hready ρ reps
    have hj := hrest a sign z hz hready ρ reps
    have hY := fringe_scale_re_pos hz
    have hrate : -(c₀ - η) ≤ -(c₀ - η') := by linarith
    exact JetBound.mono (expRate_mono (jetPrefactor_nonneg hj) hrate hY.le)
      (JetBound.of_le hN hj)

end Hilbert16.OwningSymbols
