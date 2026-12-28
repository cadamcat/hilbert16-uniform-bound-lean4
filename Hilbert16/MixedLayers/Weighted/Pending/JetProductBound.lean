import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.ImplicitSymbols.Jets
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinCover
import Hilbert16.MixedLayers.Weighted.Pending.BinPartition
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.TransitionDefs
/-!
# Local form and jets of bin-weighted sums
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A)

private def weightedJetPartitions {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | slot :: rest =>
      (weightedJetPartitions rest).map (fun p => (slot :: p.1, p.2)) ++
        (weightedJetPartitions rest).map (fun p => (p.1, slot :: p.2))

private theorem weightedJetPartitions_length {α : Type} (word : List α) :
    (weightedJetPartitions word).length = 2 ^ word.length := by
  induction word with
  | nil => rfl
  | cons slot rest ih => simp [weightedJetPartitions, ih, pow_succ, Nat.mul_two]

private theorem weightedIndependentJet_smooth {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (v : List (ComplexDerivativeSlot d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet v f) U := by
  induction v with
  | nil => exact hf
  | cons slot rest ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem weightedJetPartitions_smooth_listSum {d : ℕ} {ι : Type}
    (L : List ι) (f : ι → ComplexSpace d → ℂ) (U : Set (ComplexSpace d))
    (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (L.map fun i => f i x).sum) U := by
  induction L with
  | nil => simpa only [List.map_nil, List.sum_nil] using (contDiffOn_const (c := (0 : ℂ)))
  | cons i L ih =>
      have ht := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
      simpa only [List.map_cons, List.sum_cons] using (hf i List.mem_cons_self).add ht

private theorem weightedFderiv_listSum_apply {d : ℕ} {ι : Type}
    (L : List ι) (f : ι → ComplexSpace d → ℂ) {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    {x : ComplexSpace d} (hx : x ∈ U) (v : ComplexSpace d) :
    fderiv ℝ (fun y => (L.map fun i => f i y).sum) x v =
      (L.map fun i => fderiv ℝ (f i) x v).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
      have ht : ∀ j ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f j) U :=
        fun j hj => hf j (List.mem_cons_of_mem i hj)
      have hdi := ((hf i List.mem_cons_self).contDiffAt (hU.mem_nhds hx)).differentiableAt
        (by simp)
      have hdt := ((weightedJetPartitions_smooth_listSum L f U ht).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      change fderiv ℝ (fun y => f i y + (L.map fun j => f j y).sum) x v = _
      rw [fderiv_fun_add hdi hdt, add_apply, ih ht]
      rfl

private theorem weightedIndependentJet_mul_formula {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (v : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet v (fun y => f y * g y) x =
      ((weightedJetPartitions v).map
        (fun p => complexIndependentJet p.1 f x * complexIndependentJet p.2 g x)).sum := by
  induction v generalizing x with
  | nil => simp [complexIndependentJet, weightedJetPartitions]
  | cons slot rest ih =>
      have hlocal : complexIndependentJet rest (fun y => f y * g y) =ᶠ[𝓝 x]
          fun y => ((weightedJetPartitions rest).map
            (fun p => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y)).sum := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hterm (p : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d)) :
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) U :=
        (weightedIndependentJet_smooth hU hf p.1).mul
          (weightedIndependentJet_smooth hU hg p.2)
      change fderiv ℝ (complexIndependentJet rest (fun y => f y * g y)) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
      rw [hlocal.fderiv_eq]
      rw [weightedFderiv_listSum_apply (weightedJetPartitions rest)
        (fun p => fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y)
        hU (fun p hp => hterm p) hx
        (Pi.single slot.1 (if slot.2 then Complex.I else 1))]
      simp only [weightedJetPartitions, List.map_append, List.sum_append,
        List.map_map, Function.comp_def]
      rw [← List.sum_map_add]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      have hdf := ((weightedIndependentJet_smooth hU hf p.1).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      have hdg := ((weightedIndependentJet_smooth hU hg p.2).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      rw [fderiv_fun_mul hdf hdg]
      simp only [complexIndependentJet, add_apply, smul_apply, smul_eq_mul]
      ring

private theorem weightedJetPartitions_sublist {α : Type} (v : List α) :
    ∀ p ∈ weightedJetPartitions v, p.1.Sublist v ∧ p.2.Sublist v := by
  induction v with
  | nil =>
      intro p hp
      simp only [weightedJetPartitions, List.mem_singleton] at hp
      subst p
      exact ⟨List.nil_sublist [], List.nil_sublist []⟩
  | cons slot rest ih =>
      intro p hp
      simp only [weightedJetPartitions, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨h1, h2⟩ := ih q hq
        exact ⟨h1.cons_cons slot, h2.cons slot⟩
      · obtain ⟨h1, h2⟩ := ih q hq
        exact ⟨h1.cons slot, h2.cons_cons slot⟩

private theorem weightedNormListSum_le {ι : Type} (L : List ι) (f : ι → ℂ) (K : ℝ)
    (hf : ∀ i ∈ L, ‖f i‖ ≤ K) : ‖(L.map f).sum‖ ≤ (L.length : ℝ) * K := by
  induction L with
  | nil => simp
  | cons i L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc
        ‖f i + (L.map f).sum‖ ≤ ‖f i‖ + ‖(L.map f).sum‖ := norm_add_le _ _
        _ ≤ K + (L.length : ℝ) * K :=
          add_le_add (hf i List.mem_cons_self)
            (ih (fun j hj => hf j (List.mem_cons_of_mem i hj)))
        _ = _ := by push_cast; ring

/- Proof sketch. Each derivative position is assigned to one of the two factors by the product rule, yielding `2 ^ |w|`
positional terms. In each term the two factor words are sublists of `w`, so their norms are bounded by `Mf` and `Mg`;
the triangle inequality gives the result with `B = 2 ^ |w|`. -/
/-- Leibniz bound for jets of products of functions smooth near the point, by the jets of the factors along words of
length at most `|w|`.
Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem jet_mul_bound (w : List (ComplexDerivativeSlot (n + k))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f g : ComplexSpace (n + k) → ℂ) (x₀ : ComplexSpace (n + k)) (U : Set (ComplexSpace (n + k)))
      (Mf Mg : ℝ), IsOpen U → x₀ ∈ U → ContDiffOn ℝ (⊤ : ℕ∞) f U → ContDiffOn ℝ (⊤ : ℕ∞) g U →
      (∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ w.length →
        ‖complexIndependentJet v f x₀‖ ≤ Mf) →
      (∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ w.length →
        ‖complexIndependentJet v g x₀‖ ≤ Mg) →
      ‖complexIndependentJet w (fun x => f x * g x) x₀‖ ≤ B * Mf * Mg := by
  refine ⟨(2 : ℝ) ^ w.length, pow_nonneg (by norm_num) _, ?_⟩
  intro f g x₀ U Mf Mg hU hx hf hg hfB hgB
  have hMf : 0 ≤ Mf := le_trans (norm_nonneg _) (hfB [] (by simp))
  rw [weightedIndependentJet_mul_formula hU hf hg w hx]
  calc
    ‖((weightedJetPartitions w).map fun p =>
        complexIndependentJet p.1 f x₀ * complexIndependentJet p.2 g x₀).sum‖ ≤
      ((weightedJetPartitions w).length : ℝ) * (Mf * Mg) := by
        apply weightedNormListSum_le
        intro p hp
        rw [norm_mul]
        obtain ⟨h1, h2⟩ := weightedJetPartitions_sublist w p hp
        exact mul_le_mul (hfB p.1 h1.length_le)
          (hgB p.2 h2.length_le) (norm_nonneg _) hMf
    _ = (2 : ℝ) ^ w.length * Mf * Mg := by
      rw [weightedJetPartitions_length]
      push_cast
      ring


end MixedWeightedChart

end Hilbert16.MixedLayers
