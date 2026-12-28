import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.AdjustedPacketBackgrounds
import Hilbert16.EliminationCharts.AsymptoticScaleCuts
import Hilbert16.EliminationCharts.BackgroundSaturation
import Hilbert16.EliminationCharts.PacketPerturbationHierarchy
import Hilbert16.EliminationCharts.PacketPerturbations
/-!
# Saturated actual packet regimes under vanishing perturbations

Auxiliary scales retain the original free inputs and exactly the actual
dependent values. Their adjusted backgrounds converge on the selected
subsequence. Fixed-free cut preservation and asymptotic scale equivalence
then saturate the actual perturbed flag without adding any scales.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The auxiliary flag on the same actual background-convergent
subsequence, with precisely the original free scales retained.
Source: `02-flags.tex:197–247`; `05-elimination.tex:936–941`. -/
def packetHybridFlag (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0))
    (s : ℕ → ℕ) (hs : StrictMono s) (B : FlagSequence F)
    (hbackground : ∀ q i, B.background q i = C.realBackgroundFunction (x (s q)) i) :
    FlagSequence F where
  scale q := packetHybridScale A x (s q)
  positive q := packetHybridScale_positive A x hx (s q)
  diverges i := ((packetHybridScale_hierarchy A x hx hclose).1 i).comp hs.tendsto_atTop
  hierarchy i j hij := ((packetHybridScale_hierarchy A x hx hclose).2 i j hij).comp
    hs.tendsto_atTop
  background q := packetAdjustedBackground A x (s q)
  backgroundLimit := B.backgroundLimit
  background_converges := by
    have hactual : Tendsto (fun q => C.realBackgroundFunction (x (s q)))
        atTop (𝓝 B.backgroundLimit) := by
      apply B.background_converges.congr' (Eventually.of_forall fun q => ?_)
      exact funext (hbackground q)
    have herror := (packetAdjustedBackground_error_tends_zero A x hx hclose).comp
      hs.tendsto_atTop
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using herror.add hactual
  exact_dependency q := packetHybridScale_dependency A x hx (s q)

/-- Every admitted vanishing perturbation has an actual saturated flag
on a further subsequence. All scales and backgrounds are the packet's
actual sampled values. Source: `02-flags.tex:17–71,197–247`. -/
theorem packet_perturbation_selected_saturated_flag (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ B : FlagSequence F,
      Saturated B ∧
      (∀ q i, B.scale q i = C.realScaleFunction (x (s q)) i) ∧
      (∀ q i, B.background q i = C.realBackgroundFunction (x (s q)) i) := by
  obtain ⟨s, hs, B, hheight, hscale, hbackground⟩ :=
    packet_perturbation_selected_flag A x hx hclose
  let H := packetHybridFlag A x hx hclose s hs B hbackground
  have hfree (q : ℕ) (i : Fin m) (hi : i ∈ Set.range F.freeNode) :
      H.scale q i = (A.flag.reindex s hs).scale q i := by
    change packetHybridScale A x (s q) i = A.flag.scale (s q) i
    rw [packetHybridScale, ite_eq_left hi]
  have hratio (i : Fin m) : Tendsto (fun q => B.scale q i / H.scale q i)
      atTop (𝓝 1) := by
    apply ((packet_scale_over_hybrid A x hx hclose i).comp hs.tendsto_atTop).congr'
      (Eventually.of_forall fun q => ?_)
    change C.realScaleFunction (x (s q)) i / packetHybridScale A x (s q) i =
      B.scale q i / packetHybridScale A x (s q) i
    rw [hscale]
  refine ⟨s, hs, B, ⟨hheight, ?_⟩, hscale, hbackground⟩
  intro i j hi hj hclass
  have hclassH := (sameHeight_scale_ratio_one_iff H B hratio i j).mp hclass
  obtain ⟨hij, hcut⟩ := sameFree_saturation_cut (A.flag.reindex s hs) H
    (A.flag_saturated.reindex s hs) hfree i j hi hj hclassH
  exact ⟨hij, logarithmic_cut_of_scale_ratio_one H B hratio i j hcut⟩

/-- A genuine perturbed packet regime retains the same packet, its
ordinary basepoint and the exact selected perturbed points. Dependent
nodes need not be free. Source: `05-elimination.tex:936–941,1008–1015`. -/
theorem packet_perturbation_regime (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ W : PacketRegimeWitness C,
      ∀ q, W.point q = x (s q) := by
  obtain ⟨s, hs, B, hB, hscale, hbackground⟩ :=
    packet_perturbation_selected_saturated_flag A x hx hclose
  refine ⟨s, hs, {
    point q := x (s q)
    admissible q := hx _
    ordinary_converges := (packet_perturbation_ordinary A x hclose).comp hs.tendsto_atTop
    flag := B
    flag_saturated := hB
    flag_scale q i := (hscale q i).trans (C.realScale_identity _ (hx _) i)
    flag_background q i := by
      rw [C.realBackground_identity]
      exact hbackground q i }, fun _ => rfl⟩

end Hilbert16.EliminationCharts

#print axioms Hilbert16.EliminationCharts.packetHybridFlag
#print axioms Hilbert16.EliminationCharts.packet_perturbation_selected_saturated_flag
#print axioms Hilbert16.EliminationCharts.packet_perturbation_regime
