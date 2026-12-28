import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.PacketCalculus.LiftedDerivatives
/-!
# Closure of fringe smoothness

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

/- Proof sketch. Intersect the open sets (`IsOpen.inter`) and use `ContDiffOn.add/mul/sub/const_smul`
(`mul` by a constant: `contDiffOn_const.mul`); slot jets: `independentJet_smooth`
(PacketCalculus/LiftedDerivatives.lean); finite sums by induction on the list (empty: constant
zero on `Set.univ`); `repValue`: unfold, `dif_pos`, the chosen representative's open domain
contains the point and its value is smooth there (`LiftedFunction.smooth`, `domain_open`).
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

private theorem fringeSmooth_add {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    (hf : FringeSmooth A E i f) (hg : FringeSmooth A E i g) :
    FringeSmooth A E i (fun a sign z y => f a sign z y + g a sign z y) := by
  intro a sign z hz
  rcases hf a sign z hz with ⟨Uf, hUf_open, hUf_in, hUf_diff⟩
  rcases hg a sign z hz with ⟨Ug, hUg_open, hUg_in, hUg_diff⟩
  refine ⟨Uf ∩ Ug, hUf_open.inter hUg_open, ⟨hUf_in, hUg_in⟩, ?_⟩
  exact (hUf_diff.mono Set.inter_subset_left).add (hUg_diff.mono Set.inter_subset_right)

private theorem fringeSmooth_mul {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    (hf : FringeSmooth A E i f) (hg : FringeSmooth A E i g) :
    FringeSmooth A E i (fun a sign z y => f a sign z y * g a sign z y) := by
  intro a sign z hz
  rcases hf a sign z hz with ⟨Uf, hUf_open, hUf_in, hUf_diff⟩
  rcases hg a sign z hz with ⟨Ug, hUg_open, hUg_in, hUg_diff⟩
  refine ⟨Uf ∩ Ug, hUf_open.inter hUg_open, ⟨hUf_in, hUg_in⟩, ?_⟩
  exact (hUf_diff.mono Set.inter_subset_left).mul (hUg_diff.mono Set.inter_subset_right)

private theorem fringeSmooth_sub {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    (hf : FringeSmooth A E i f) (hg : FringeSmooth A E i g) :
    FringeSmooth A E i (fun a sign z y => f a sign z y - g a sign z y) := by
  intro a sign z hz
  rcases hf a sign z hz with ⟨Uf, hUf_open, hUf_in, hUf_diff⟩
  rcases hg a sign z hz with ⟨Ug, hUg_open, hUg_in, hUg_diff⟩
  refine ⟨Uf ∩ Ug, hUf_open.inter hUg_open, ⟨hUf_in, hUg_in⟩, ?_⟩
  exact (hUf_diff.mono Set.inter_subset_left).sub (hUg_diff.mono Set.inter_subset_right)

private theorem fringeSmooth_const_mul {f : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    (c : ℂ) (hf : FringeSmooth A E i f) :
    FringeSmooth A E i (fun a sign z y => c * f a sign z y) := by
  intro a sign z hz
  rcases hf a sign z hz with ⟨U, hU_open, hU_in, hU_diff⟩
  refine ⟨U, hU_open, hU_in, ?_⟩
  exact contDiffOn_const.mul hU_diff

private theorem fringeSmooth_slotJet {f : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    (slot : ComplexDerivativeSlot (n + k)) (hf : FringeSmooth A E i f) :
    FringeSmooth A E i (fun a sign z => complexIndependentJet [slot] (f a sign z)) := by
  intro a sign z hz
  rcases hf a sign z hz with ⟨U, hU_open, hU_in, hU_diff⟩
  refine ⟨U, hU_open, hU_in, ?_⟩
  exact independentJet_smooth hU_open hU_diff [slot]

private theorem fringeSmooth_sum (L : List (Fin m)) (c : Fin m → ℂ)
    (f : Fin m → ι → Bool → ℂ → ComplexSpace (n + k) → ℂ)
    (hf : ∀ q ∈ L, FringeSmooth A E i (f q)) :
    FringeSmooth A E i (fun a sign z y => (L.map fun q => c q * f q a sign z y).sum) := by
  induction L with
  | nil =>
    intro a sign z hz
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
    simp only [List.map_nil, List.sum_nil]
    exact contDiffOn_const
  | cons q L ih =>
    have hq : FringeSmooth A E i (fun a sign z y => c q * f q a sign z y) :=
      fringeSmooth_const_mul (c q) (hf q List.mem_cons_self)
    have hrest : FringeSmooth A E i (fun a sign z y => (L.map fun q => c q * f q a sign z y).sum) :=
      ih (fun q' hq' => hf q' (List.mem_cons_of_mem _ hq'))
    have hsum := fringeSmooth_add hq hrest
    intro a sign z hz
    rcases hsum a sign z hz with ⟨U, hU_open, hU_in, hU_diff⟩
    refine ⟨U, hU_open, hU_in, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    exact hU_diff

private theorem repValue_smooth {d : ℕ} (f : LiftedFunction Tag d) (t : Tag) (x : ComplexSpace d)
    (h : Nonempty (RepresentativeAt f t x)) :
    ∃ U : Set (ComplexSpace d), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (repValue f t x) U := by
  have hrep : repValue f t x = f.value h.some.representative := by
    unfold repValue
    rw [dif_pos h]
  rw [hrep]
  exact ⟨f.domain h.some.representative, f.domain_open h.some.representative,
    h.some.contains, f.smooth h.some.representative⟩

/-- Fringe smoothness is closed under sums, products, differences, constant multiples, slot
jets and finite sums of constant multiples; a `repValue` with a representative at the point is
smooth near it. -/
theorem fringeSmooth_closure :
    (∀ {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}, FringeSmooth A E i f → FringeSmooth A E i g →
      FringeSmooth A E i (fun a sign z y => f a sign z y + g a sign z y)) ∧
    (∀ {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}, FringeSmooth A E i f → FringeSmooth A E i g →
      FringeSmooth A E i (fun a sign z y => f a sign z y * g a sign z y)) ∧
    (∀ {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}, FringeSmooth A E i f → FringeSmooth A E i g →
      FringeSmooth A E i (fun a sign z y => f a sign z y - g a sign z y)) ∧
    (∀ {f : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} (c : ℂ), FringeSmooth A E i f →
      FringeSmooth A E i (fun a sign z y => c * f a sign z y)) ∧
    (∀ {f : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} (slot : ComplexDerivativeSlot (n + k)), FringeSmooth A E i f →
      FringeSmooth A E i (fun a sign z => complexIndependentJet [slot] (f a sign z))) ∧
    (∀ (L : List (Fin m)) (c : Fin m → ℂ) (f : Fin m → ι → Bool → ℂ → ComplexSpace (n + k) → ℂ),
      (∀ q ∈ L, FringeSmooth A E i (f q)) →
      FringeSmooth A E i (fun a sign z y => (L.map fun q => c q * f q a sign z y).sum)) ∧
    (∀ {d : ℕ} (f : LiftedFunction Tag d) (t : Tag) (x : ComplexSpace d),
      Nonempty (RepresentativeAt f t x) →
      ∃ U : Set (ComplexSpace d), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (repValue f t x) U) := by
  exact ⟨fun hf hg => fringeSmooth_add hf hg,
    fun hf hg => fringeSmooth_mul hf hg,
    fun hf hg => fringeSmooth_sub hf hg,
    fringeSmooth_const_mul,
    fringeSmooth_slotJet,
    fringeSmooth_sum,
    repValue_smooth⟩

end Hilbert16.OwningSymbols
