import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.AdjustedPacketBackgrounds
import Hilbert16.EliminationCharts.PacketPerturbations
import Hilbert16.FlagSequences.BackgroundStability
import Hilbert16.FlagSequences.HeightDecisions
/-!
# Actual dependent-scale hierarchy under vanishing perturbations

The adjusted backgrounds turn auxiliary scales into a bounded-background
variation with the original free inputs fixed. The actual free scales are
asymptotic to those inputs, while the dependent scales agree exactly.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- An eventually bounded background sequence enters the uniform
bounded-background filter with its original time index. -/
theorem backgroundSequence_tendsto {m : ℕ} (background : ℕ → Space m) (M : ℝ)
    (hb : ∀ᶠ q in atTop, ∀ i, |background q i| ≤ M) :
    Tendsto (fun q => (q, background q)) atTop (backgroundVariationFilter m M) := by
  exact tendsto_id.prodMk (tendsto_principal.mpr hb)

/-- Original free values and actual dependent values form an ordered
divergent scale tuple after adjusting the bounded backgrounds.
Source: `02-flags.tex:197–259`; `05-elimination.tex:936–941`. -/
theorem packetHybridScale_hierarchy (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) :
    (∀ i, Tendsto (fun q => packetHybridScale A x q i) atTop atTop) ∧
      ∀ i j, i < j → Tendsto (fun q =>
        packetHybridScale A x q j / packetHybridScale A x q i) atTop (𝓝 0) := by
  obtain ⟨M, hM, hb⟩ := packetAdjustedBackground_eventually_bounded A x hx hclose
  have hmap := backgroundSequence_tendsto (packetAdjustedBackground A x) M hb
  obtain ⟨stability⟩ := Hilbert16.FlagSequences.bounded_background_stability
    A.flag A.flag_saturated (flagBackgroundVariation A.flag)
  constructor
  · intro i
    have h := (stability.divergent M hM.le i).comp hmap
    apply h.congr' (Eventually.of_forall fun q => ?_)
    exact (congrFun (packetHybridScale_eq_reevaluation A x hx q) i).symm
  · intro i j hij
    have h := (stability.separated M hM.le i j hij).comp hmap
    apply h.congr' (Eventually.of_forall fun q => ?_)
    change (flagBackgroundVariation A.flag).scale q (packetAdjustedBackground A x q) j /
      (flagBackgroundVariation A.flag).scale q (packetAdjustedBackground A x q) i = _
    rw [← packetHybridScale_eq_reevaluation A x hx q]

/-- Actual and auxiliary scales have ratio one asymptotically at EVERY
node. At dependent nodes they agree exactly.
Source: `02-flags.tex:33–49,197–217`. -/
theorem packet_scale_over_hybrid (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) (i : Fin m) :
    Tendsto (fun q => C.realScaleFunction (x q) i / packetHybridScale A x q i)
      atTop (𝓝 1) := by
  classical
  by_cases hi : i ∈ Set.range F.freeNode
  · obtain ⟨j, rfl⟩ := hi
    simpa only [packetHybridScale, ite_eq_left (show F.freeNode j ∈ Set.range F.freeNode from ⟨j, rfl⟩)]
      using packet_perturbation_free_ratio A x hx hclose j
  · have hpos (q : ℕ) : 0 < C.realScaleFunction (x q) i := by
      rw [C.realScale_identity _ (hx q)]
      exact Real.exp_pos _
    have heq : (fun q => C.realScaleFunction (x q) i / packetHybridScale A x q i) =
        fun _ : ℕ => 1 := by
      funext q
      simp only [packetHybridScale, ite_eq_right hi, div_self (hpos q).ne']
    rw [heq]
    exact tendsto_const_nhds

/-- Every actual scale diverges and every ordered scale ratio vanishes
under an admitted vanishing perturbation of a saturated packet regime.
No all-free hypothesis is needed. Source: `02-flags.tex:197–259`. -/
theorem packet_perturbation_hierarchy (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) :
    (∀ i, Tendsto (fun q => C.realScaleFunction (x q) i) atTop atTop) ∧
      ∀ i j, i < j → Tendsto (fun q =>
        C.realScaleFunction (x q) j / C.realScaleFunction (x q) i) atTop (𝓝 0) := by
  obtain ⟨hd, hh⟩ := packetHybridScale_hierarchy A x hx hclose
  have hratio := packet_scale_over_hybrid A x hx hclose
  constructor
  · intro i
    have h := (hd i).atTop_mul_pos zero_lt_one (hratio i)
    apply h.congr' (Eventually.of_forall fun q => ?_)
    field_simp [(packetHybridScale_positive A x hx q i).ne']
  · intro i j hij
    have h := ((hratio j).mul (hh i j hij)).div (hratio i) one_ne_zero
    change Tendsto (fun q =>
      (C.realScaleFunction (x q) j / packetHybridScale A x q j *
        (packetHybridScale A x q j / packetHybridScale A x q i)) /
        (C.realScaleFunction (x q) i / packetHybridScale A x q i))
      atTop (𝓝 (1 * 0 / 1)) at h
    norm_num only [one_mul, zero_div] at h
    apply h.congr' (Eventually.of_forall fun q => ?_)
    have hpos : 0 < C.realScaleFunction (x q) i := by
      rw [C.realScale_identity _ (hx q)]
      exact Real.exp_pos _
    field_simp [(packetHybridScale_positive A x hx q i).ne',
      (packetHybridScale_positive A x hx q j).ne', hpos.ne']

/-- Actual perturbed scales and actual convergent backgrounds give an
ordered flag with selected height comparisons on one further subsequence.
The dependent/free saturation cut remains a separate conclusion.
Source: `02-flags.tex:17–49,197–259`. -/
theorem packet_perturbation_selected_flag (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ B : FlagSequence F,
      HeightSeparated B ∧
      (∀ q i, B.scale q i = C.realScaleFunction (x (s q)) i) ∧
      (∀ q i, B.background q i = C.realBackgroundFunction (x (s q)) i) := by
  obtain ⟨v, s, hs, hv⟩ := packet_background_subsequence C x hx
  obtain ⟨hd, hh⟩ := packet_perturbation_hierarchy A x hx hclose
  let B : FlagSequence F := {
    scale q := C.realScaleFunction (x (s q))
    positive q i := by rw [C.realScale_identity _ (hx _)]; exact Real.exp_pos _
    diverges i := (hd i).comp hs.tendsto_atTop
    hierarchy i j hij := (hh i j hij).comp hs.tendsto_atTop
    background q := C.realBackgroundFunction (x (s q))
    backgroundLimit := v
    background_converges := hv
    exact_dependency := fun q i hi => packet_real_scale_dependency C (hx (s q)) i hi }
  obtain ⟨t, ht, hheight⟩ := Hilbert16.FlagSequences.exists_heightSeparated_subsequence B
  exact ⟨s ∘ t, hs.comp ht, B.reindex t ht, hheight, fun _ _ => rfl, fun _ _ => rfl⟩

end Hilbert16.EliminationCharts

#print axioms Hilbert16.EliminationCharts.backgroundSequence_tendsto
#print axioms Hilbert16.EliminationCharts.packetHybridScale_hierarchy
#print axioms Hilbert16.EliminationCharts.packet_scale_over_hybrid
#print axioms Hilbert16.EliminationCharts.packet_perturbation_hierarchy
#print axioms Hilbert16.EliminationCharts.packet_perturbation_selected_flag
