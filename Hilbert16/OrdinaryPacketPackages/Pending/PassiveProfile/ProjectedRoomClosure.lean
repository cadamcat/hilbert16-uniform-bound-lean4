import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set
open scoped Topology

private lemma append_passiveOrdinaryProjection_passivePartC {n q : ℕ}
    (x : ComplexSpace (n + q)) :
    Fin.append (passiveOrdinaryProjection (𝕜 := ℂ) n q x) (passivePartC x) = x := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [passiveOrdinaryProjection, coordinateSelector_apply, Fin.append_left]
  · simp [passivePartC, Fin.append_right]

private lemma passiveOrdinaryProjection_append {n q : ℕ}
    (y : ComplexSpace n) (s : ComplexSpace q) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q (Fin.append y s) = y := by
  ext j
  simp [passiveOrdinaryProjection, coordinateSelector_apply, Fin.append_left]

private lemma continuous_append_pair {n q : ℕ} :
    Continuous (fun p : ComplexSpace n × ComplexSpace q => (Fin.append p.1 p.2 : ComplexSpace (n + q))) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact (continuous_apply j).comp continuous_fst
  · simp only [Fin.append_right]
    exact (continuous_apply j).comp continuous_snd

/-- In a fixed passive working tube, closure of the projected larger room
has representatives in the closure of the actual larger room.
Source: 04-calculus.tex:46–77,1089–1144. -/
/- The supplied inclusion bounds all passive coordinates by the original
outer room's half slack about r. For projected points approaching a limit,
choose representatives; their passive parts have a convergent subsequence
in finite dimension. Append that limit to the projected limit to get a
point of the original closure. This uses no compactness of the larger room. -/
theorem passiveProjectedRoom_larger_closure
    {n q : ℕ} {b : Space n} (r : Space q)
    (O O₀ : OrdinaryRoom (n + q) (Fin.append b r)) (W : OrdinaryRoom n b)
    (inside : O.larger ⊆ passiveWorkingLarger r O₀ W) :
    closure (passiveProjectedRoom r O).larger ⊆
      passiveOrdinaryProjection (𝕜 := ℂ) n q '' closure O.larger := by
  intro y hy
  have hproj_def : (passiveProjectedRoom r O).larger =
      passiveOrdinaryProjection (𝕜 := ℂ) n q '' O.larger := rfl
  rw [hproj_def] at hy
  obtain ⟨u, hu, hu_lim⟩ := mem_closure_iff_seq_limit.mp hy
  choose x hx using hu
  have hx_mem : ∀ k, x k ∈ O.larger := fun k => (hx k).1
  have hx_proj : ∀ k, passiveOrdinaryProjection (𝕜 := ℂ) n q (x k) = u k := fun k => (hx k).2
  have hx_s : ∀ k, passivePartC (x k) ∈ Metric.closedBall (fun j => (r j : ℂ)) (O₀.slack / 2) := by
    intro k
    have hx_in := inside (hx_mem k)
    rw [Metric.mem_closedBall]
    exact le_of_lt hx_in.2.2
  have hK_compact : IsCompact (Metric.closedBall (fun j => (r j : ℂ)) (O₀.slack / 2)) :=
    isCompact_closedBall _ _
  have hK_seq := hK_compact.isSeqCompact
  obtain ⟨s, hs_mem, φ, hφ_mono, hs_lim⟩ := hK_seq hx_s
  have hu_sub_lim : Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝 y) :=
    hu_lim.comp hφ_mono.tendsto_atTop
  have hx_sub_lim : Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 (Fin.append y s)) := by
    have h_prod : Filter.Tendsto (fun k => (u (φ k), passivePartC (x (φ k)))) Filter.atTop (𝓝 (y, s)) :=
      hu_sub_lim.prodMk_nhds hs_lim
    have h_app := continuous_append_pair.continuousAt.tendsto.comp h_prod
    refine Filter.Tendsto.congr (fun k => ?_) h_app
    dsimp [Function.comp_def]
    rw [← hx_proj (φ k)]
    exact append_passiveOrdinaryProjection_passivePartC (x (φ k))
  have h_in_closure : Fin.append y s ∈ closure O.larger :=
    mem_closure_of_tendsto hx_sub_lim (Filter.Eventually.of_forall (fun k => hx_mem (φ k)))
  exact ⟨Fin.append y s, h_in_closure, passiveOrdinaryProjection_append y s⟩

end Hilbert16.OrdinaryPacketPackages
