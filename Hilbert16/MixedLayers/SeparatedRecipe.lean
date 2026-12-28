import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.TerminalRecipe
/-!
# The terminal recipe of comparable slopes without proportional clocks

When the clocks are not proportional the detuning `H = W - c₀ L` is a primary
combination with a later leading node, and the gap costs of a tree are
`C_j = ν_j + B_j δ` with `δ = H/L`. Residue differentiation at each pole value
`ν + B δ` of a collision cluster (`MixedClusterCalculus.separated`) gives the exact
shift `e^{-νL - BH}` times `∑_l L^l/l! [w^{m-1-l}] Π(w, δ)`, where `m` is the
multiplicity of the slope `B` in the cluster and `Π` the product of the remaining pole
factors: the cluster factors with other slopes, homogeneous in `(w, δ)`, contribute
inverse powers of `δ`, and the outside factors are analytic near `(0, 0)`. Expanding in
`δ` gives the monomials `e^{-νL - BH} L^l δ^e = e^{-(ν - B c₀) L - B W} L^{l-e} H^e`.

Source: `08-mixed.tex:468–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {r : ℕ}

/-- The gaps of a collision cluster with detuning slope `B`. -/
def mixedSlopeGroup (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ) : Finset (Fin (r + 1)) :=
  (mixedCollisionCluster cost c₀ ν).filter fun j => (cost j).2 = B

/-- The cluster pole factors with other slopes, at unit detuning ratio: `∏ (w + B_j - B)⁻¹`. -/
def mixedInnerFactor (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ) (w : ℂ) : ℂ :=
  ∏ j ∈ mixedCollisionCluster cost c₀ ν \ mixedSlopeGroup cost c₀ ν B, (w + (((cost j).2 - B : ℚ) : ℂ))⁻¹

/-- The pole factors outside the cluster: `∏ (w + ν_j - ν + (B_j - B) δ)⁻¹`, analytic near `(0, 0)`. -/
def mixedOuterFactor (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ) (x : ℂ × ℂ) : ℂ :=
  ∏ j ∈ Finset.univ \ mixedCollisionCluster cost c₀ ν,
    (x.1 + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + (((cost j).2 - B : ℚ) : ℂ) * x.2)⁻¹

/-- The Taylor coefficient of order `(k, s)` at the origin of a function of two variables. -/
def taylorCoeffTwo (f : ℂ × ℂ → ℂ) (k s : ℕ) : ℂ :=
  iteratedDeriv k (fun w => iteratedDeriv s (fun δ => f (w, δ)) 0) 0 / ((k.factorial : ℂ) * (s.factorial : ℂ))

/-- The coefficient of `e^{-νL - BH} L^l δ^e` in the residue of a tree's convolution at the
pole value `ν + B δ`: `∑_{k} [w^k] ∏_{inner} · [w^{m-1-l-k} δ^{e + n + k}] Π_{outer} / l!`, with
`m` the multiplicity of `B` and `n` the number of other slopes in the cluster (the inner
factors are homogeneous of degree `-n` in `(w, δ)`). -/
def mixedSeparatedCoefficient (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ) (l : ℕ) (e : ℤ) : ℂ :=
  ∑ k ∈ Finset.range ((mixedSlopeGroup cost c₀ ν B).card - l),
    if 0 ≤ e + ((mixedCollisionCluster cost c₀ ν \ mixedSlopeGroup cost c₀ ν B).card : ℤ) + k then
      iteratedDeriv k (mixedInnerFactor cost c₀ ν B) 0 / (k.factorial : ℂ) *
        taylorCoeffTwo (mixedOuterFactor cost c₀ ν B) ((mixedSlopeGroup cost c₀ ν B).card - 1 - l - k)
          (e + ((mixedCollisionCluster cost c₀ ν \ mixedSlopeGroup cost c₀ ν B).card : ℤ) + k).toNat /
        (l.factorial : ℂ)
    else 0

/-- The terms of the separated recipe: the free term, and for every tree charge, detuning
slope, clock power and power of `δ` one residue term. -/
abbrev MixedSeparatedIndex (S : MixedSpec) (c₀ : ℝ) :=
  Option (mixedTreeChargeSet S c₀ × ℚ × ℕ × ℤ)

/-- The tree sum of the residue coefficients of one term. -/
def mixedTreeSeparatedSum {S : MixedSpec} (c₀ ν : ℝ) (B : ℚ) (l : ℕ) (e : ℤ) (x : MixedCoefficientPoint S) : ℂ := by
  classical
  exact ∑' T : OrderedMixedTree S,
    if ν ∈ mixedMainCharges T.cost c₀ then T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e else 0

/-- The coefficient of one term along the bounded arguments (constant in the clock remainders). -/
def mixedSeparatedCoefficientFun {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (c₀ : ℝ) : MixedSeparatedIndex S c₀ → Space a → ℝ → ℝ → ℂ
  | none => fun xb _ _ => (mixedKernelPoint C xb).2.2.1
  | some ⟨ν, B, l, e⟩ => fun xb _ _ => mixedTreeSeparatedSum c₀ (ν : ℝ) B l e (mixedKernelPoint C xb)

/-- The monomial of one term: `e^{-(ν - B c₀) L - B W} L^{l-e} H^e` with `H = W - c₀ L`. -/
def mixedSeparatedMonomial {S : MixedSpec} (c₀ : ℝ) : MixedSeparatedIndex S c₀ → MixedMonomial
  | none => ⟨![0, (if S.damped then 1 else 0)], 0, 0, c₀, 0, 0⟩
  | some ⟨ν, B, l, e⟩ => ⟨![(ν : ℝ) - (B : ℝ) * c₀, (B : ℝ)], ![((l : ℤ) - e).toNat, 0], ![(e - l).toNat, 0], c₀,
      e.toNat, (-e).toNat⟩

/-- There are countably many separated terms. -/
instance mixedSeparatedIndex_countable (S : MixedSpec) [Countable (OrderedMixedTree S)] (c₀ : ℝ) :
    Countable (MixedSeparatedIndex S c₀) :=
  haveI := (mixedTreeChargeSet_countable S c₀).to_subtype
  inferInstance

/-- A fixed injective numbering of the separated terms. -/
def mixedSeparatedNumbering (S : MixedSpec) (c₀ : ℝ) [Countable (OrderedMixedTree S)] :
    MixedSeparatedIndex S c₀ → ℕ :=
  (Countable.exists_injective_nat (MixedSeparatedIndex S c₀)).choose

/-- The separated recipe of the passage itself (the empty word). -/
def mixedSeparatedRecipe {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    [Countable (OrderedMixedTree S)] (C : MixedCertificate K S) (c₀ : ℝ) : MixedTerminalRecipe a := by
  classical
  exact
  { coefficient := fun _ p =>
      if h : ∃ i, mixedSeparatedNumbering S c₀ i = p then mixedSeparatedCoefficientFun C c₀ h.choose
      else fun _ _ _ => 0
    monomial := fun _ p =>
      if h : ∃ i, mixedSeparatedNumbering S c₀ i = p then mixedSeparatedMonomial c₀ h.choose
      else mixedSeparatedMonomial (S := S) c₀ none }

end Hilbert16.MixedLayers
