import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.HeightDecisions
/-!
# Genuine packet regimes under small real perturbations

Actual background vectors have convergent subsequences. Ordinary limits
and free-scale comparisons survive a vanishing displacement. When every
scale is free, selecting height comparisons therefore gives a genuine
saturated regime of the same packet on the perturbed points.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Actual real packet backgrounds are uniformly bounded as a full vector.
Source: `02-flags.tex:25–49`; `04-calculus.tex:141–158`. -/
theorem packet_realBackground_bound (C : PacketCore Tag F n b) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ C.realDomain, ‖C.realBackgroundFunction x‖ ≤ K := by
  obtain ⟨K, hK, hb⟩ := C.real_background_bounded
  refine ⟨K, hK, fun x hx => (pi_norm_le_iff_of_nonneg hK.le).mpr fun i => ?_⟩
  have h := hb x hx i
  rw [C.realBackground_identity] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

/-- Every sequence of admitted actual points has a convergent subsequence
of its actual background vectors, including the free-node backgrounds.
Source: `02-flags.tex:17–49`. -/
theorem packet_background_subsequence (C : PacketCore Tag F n b)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain) :
    ∃ (v : Space m) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun q => C.realBackgroundFunction (x (s q))) atTop (𝓝 v) := by
  obtain ⟨K, _, hb⟩ := packet_realBackground_bound C
  obtain ⟨v, _, s, hs, hv⟩ := (isCompact_closedBall (0 : Space m) K).tendsto_subseq
    (fun q => show C.realBackgroundFunction (x q) ∈ closedBall 0 K by
      simpa only [mem_closedBall, dist_zero_right] using hb (x q) (hx q))
  exact ⟨v, s, hs, hv⟩

/-- A vanishing displacement retains the actual ordinary basepoint.
Source: `05-elimination.tex:936–941,1008–1015`. -/
theorem packet_perturbation_ordinary (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k))
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) :
    Tendsto (fun q => fun j : Fin n => x q (Fin.castAdd k j)) atTop (𝓝 b) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have hd := ((continuous_apply (Fin.castAdd k j)).tendsto
    (0 : Space (n + k))).comp hclose
  have ha := (tendsto_pi_nhds.mp A.ordinary_converges) j
  simpa only [Function.comp_def, Pi.sub_apply, Pi.zero_apply, sub_add_cancel, zero_add]
    using hd.add ha

/-- Each actual perturbed free scale is asymptotic to the specified
original free scale. No dependent scale comparison is inferred.
Source: `02-flags.tex:33–49`; `05-elimination.tex:936–941`. -/
theorem packet_perturbation_free_ratio (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) (j : Fin k) :
    Tendsto (fun q => C.realScaleFunction (x q) (F.freeNode j) /
      A.flag.scale q (F.freeNode j)) atTop (𝓝 1) := by
  have hd := ((continuous_apply (Fin.natAdd n j)).tendsto
    (0 : Space (n + k))).comp hclose
  have hi := tendsto_inv_atTop_zero.comp (A.flag.diverges (F.freeNode j))
  have h := hd.mul hi
  have heq (q : ℕ) :
      C.realScaleFunction (x q) (F.freeNode j) / A.flag.scale q (F.freeNode j) =
        (x q (Fin.natAdd n j) - A.point q (Fin.natAdd n j)) *
          (A.flag.scale q (F.freeNode j))⁻¹ + 1 := by
    have ha : A.flag.scale q (F.freeNode j) = A.point q (Fin.natAdd n j) :=
      (A.flag_scale q _).trans (packet_real_free_scale C (A.admissible q) j)
    rw [C.realScale_identity _ (hx q), packet_real_free_scale C (hx q) j, ← ha]
    (field_simp [(A.flag.positive q (F.freeNode j)).ne']; ring)
  have h' : Tendsto (fun q => (x q (Fin.natAdd n j) - A.point q (Fin.natAdd n j)) *
      (A.flag.scale q (F.freeNode j))⁻¹ + 1) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Pi.sub_apply, Pi.zero_apply, zero_mul, zero_add]
      using h.add_const 1
  exact h'.congr' (Eventually.of_forall fun q => (heq q).symm)

/-- If every node is free, a vanishing perturbation retains the entire
actual scale divergence and hierarchy. Source: `02-flags.tex:17–49`. -/
theorem packet_perturbation_all_free_hierarchy (A : PacketRegimeWitness C)
    (hfree : ∀ i, i ∈ Set.range F.freeNode)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) :
    (∀ i, Tendsto (fun q => C.realScaleFunction (x q) i) atTop atTop) ∧
      ∀ i j, i < j → Tendsto (fun q =>
        C.realScaleFunction (x q) j / C.realScaleFunction (x q) i) atTop (𝓝 0) := by
  have hratio (i : Fin m) : Tendsto (fun q =>
      C.realScaleFunction (x q) i / A.flag.scale q i) atTop (𝓝 1) := by
    obtain ⟨j, rfl⟩ := hfree i
    exact packet_perturbation_free_ratio A x hx hclose j
  constructor
  · intro i
    have h := (A.flag.diverges i).atTop_mul_pos zero_lt_one (hratio i)
    apply h.congr' (Eventually.of_forall fun q => ?_)
    field_simp [(A.flag.positive q i).ne']
  · intro i j hij
    have h := ((hratio j).mul (A.flag.hierarchy i j hij)).div (hratio i) one_ne_zero
    have hp (q : ℕ) : 0 < C.realScaleFunction (x q) i := by
      rw [C.realScale_identity _ (hx q)]
      exact Real.exp_pos _
    have heq (q : ℕ) :
        (C.realScaleFunction (x q) j / A.flag.scale q j *
          (A.flag.scale q j / A.flag.scale q i)) /
          (C.realScaleFunction (x q) i / A.flag.scale q i) =
        C.realScaleFunction (x q) j / C.realScaleFunction (x q) i := by
      field_simp [(A.flag.positive q i).ne', (A.flag.positive q j).ne', (hp q).ne']
    change Tendsto (fun q =>
        (C.realScaleFunction (x q) j / A.flag.scale q j *
          (A.flag.scale q j / A.flag.scale q i)) /
          (C.realScaleFunction (x q) i / A.flag.scale q i)) atTop (𝓝 (1 * 0 / 1)) at h
    norm_num only [one_mul, zero_div] at h
    exact h.congr' (Eventually.of_forall heq)

/-- For an all-free packet, every admitted vanishing perturbation has an
actual saturated regime on an explicit further subsequence. The packet,
background samples and ordinary basepoint are unchanged.
Source: `02-flags.tex:17–49,51–61`; `05-elimination.tex:936–941`. -/
theorem packet_perturbation_all_free_regime (A : PacketRegimeWitness C)
    (hfree : ∀ i, i ∈ Set.range F.freeNode)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ W : PacketRegimeWitness C,
      ∀ q, W.point q = x (s q) := by
  obtain ⟨v, s, hs, hv⟩ := packet_background_subsequence C x hx
  obtain ⟨hd, hh⟩ := packet_perturbation_all_free_hierarchy A hfree x hx hclose
  let B : FlagSequence F := {
    scale q := C.realScaleFunction (x (s q))
    positive q i := by rw [C.realScale_identity _ (hx _)]; exact Real.exp_pos _
    diverges i := (hd i).comp hs.tendsto_atTop
    hierarchy i j hij := (hh i j hij).comp hs.tendsto_atTop
    background q := C.realBackgroundFunction (x (s q))
    backgroundLimit := v
    background_converges := hv
    exact_dependency := fun _ i hi => (hi (hfree i)).elim }
  obtain ⟨t, ht, hheight⟩ := Hilbert16.FlagSequences.exists_heightSeparated_subsequence B
  refine ⟨s ∘ t, hs.comp ht, {
    point q := x (s (t q))
    admissible q := hx _
    ordinary_converges := (packet_perturbation_ordinary A x hclose).comp
      (hs.comp ht).tendsto_atTop
    flag := B.reindex t ht
    flag_saturated := ⟨hheight, fun i _ hi => (hi (hfree i)).elim⟩
    flag_scale q i := C.realScale_identity _ (hx _) i
    flag_background q i := by
      rw [C.realBackground_identity]
      rfl }, fun _ => rfl⟩

end Hilbert16.EliminationCharts

#print axioms Hilbert16.EliminationCharts.packet_realBackground_bound
#print axioms Hilbert16.EliminationCharts.packet_background_subsequence
#print axioms Hilbert16.EliminationCharts.packet_perturbation_ordinary
#print axioms Hilbert16.EliminationCharts.packet_perturbation_free_ratio
#print axioms Hilbert16.EliminationCharts.packet_perturbation_all_free_hierarchy
#print axioms Hilbert16.EliminationCharts.packet_perturbation_all_free_regime
