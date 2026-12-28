import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.PlanningRooms
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveRoomFacts
/-! # Compact nesting of monotone passive planning sets -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- The old smaller slice has compact closure. The inverse affine dilation
maps that compact set to the new smaller closure. An open convex set
containing the germ contains the midpoint of the germ and each point of
its closure, so the new closure lies in the original smaller slice.
Source: 04-calculus.tex:46–58,67–77,1089–1144. -/
theorem passivePlanning_compactness {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) : PassivePlanningCompactness r O := by
  obtain ⟨hSopen, -, hSconv, -, hgerm, hScompact, -, -, -, -⟩ := (passiveRoomFacts r O).1
  set ψ : ComplexSpace n → ComplexSpace n :=
    fun t i => (b i : ℂ) + 2 * (t i - (b i : ℂ)) with hψ
  have hcont : Continuous ψ := by
    rw [hψ]
    fun_prop
  have hmem : ∀ t, t ∈ passivePlanningSmaller r O ↔ ψ t ∈ passivePushSmaller r O := by
    intro t
    rw [passivePlanningSmaller, passivePlanningLarger, ← hψ]
    exact Iff.rfl
  have hsub : passivePlanningSmaller r O ⊆ passivePushSmaller r O := by
    intro t ht
    have ht' : t = (1 / 2 : ℝ) • (fun i => (b i : ℂ)) + (1 / 2 : ℝ) • ψ t := by
      rw [hψ]
      funext i
      simp
      ring
    rw [ht']
    exact hSconv hgerm ((hmem t).1 ht) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · exact hScompact.of_isClosed_subset isClosed_closure (closure_mono hsub)
  · intro y hy
    have hcl : closure (passivePlanningSmaller r O) ⊆
        ψ ⁻¹' closure (passivePushSmaller r O) := by
      refine closure_minimal ?_ (isClosed_closure.preimage hcont)
      intro t ht
      exact subset_closure ((hmem t).1 ht)
    have hψy : ψ y ∈ closure (passivePushSmaller r O) := hcl hy
    have hcombo : (1 / 2 : ℝ) • (fun i => (b i : ℂ)) + (1 / 2 : ℝ) • ψ y ∈
        interior (passivePushSmaller r O) :=
      hSconv.combo_interior_closure_mem_interior (by rwa [hSopen.interior_eq]) hψy
        (by norm_num) (by norm_num) (by norm_num)
    rw [hSopen.interior_eq] at hcombo
    have heq : (1 / 2 : ℝ) • (fun i => (b i : ℂ)) + (1 / 2 : ℝ) • ψ y = y := by
      rw [hψ]
      funext i
      simp
      ring
    rw [show passivePlanningLarger r O = passivePushSmaller r O from rfl, ← heq]
    exact hcombo

end Hilbert16.OrdinaryPacketPackages
