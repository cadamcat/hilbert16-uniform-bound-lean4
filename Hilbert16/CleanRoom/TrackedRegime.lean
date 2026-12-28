import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Store
/-! # Regimes of points approaching the tracked anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {n k : ℕ}

/-- Points that track a sequence of anchors: their ordinary parts converge
to the base, and the displacements of their free inputs from those of
the indexed anchors tend to zero. -/
def Tracks (A : ℕ → Space (n + k)) (b : Space n) (t : ℕ → Space (n + k)) (s : ℕ → ℕ) : Prop :=
  Tendsto s atTop atTop ∧ Tendsto (fun a j => t a (Fin.castAdd k j)) atTop (𝓝 b) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ i, |t a (Fin.natAdd n i) - A (s a) (Fin.natAdd n i)| < ε


theorem Tracks.of_sub {n k : ℕ} {a x : ℕ → Space (n + k)} {b : Space n}
    (conv : Tendsto (fun i j => a i (Fin.castAdd k j)) atTop (𝓝 b))
    (small : Tendsto (fun i => x i - a i) atTop (𝓝 0)) : Tracks a b x id := by
  refine ⟨tendsto_id, tendsto_pi_nhds.mpr fun j => ?_, fun ε hε => ?_⟩
  · have h := (tendsto_pi_nhds.mp small (Fin.castAdd k j)).add (tendsto_pi_nhds.mp conv j)
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_add_cancel, zero_add] using h
  · filter_upwards [Metric.tendsto_nhds.mp small ε hε] with i hi j
    have d := lt_of_le_of_lt (dist_le_pi_dist (x i - a i) 0 (Fin.natAdd n j)) hi
    simpa only [Real.dist_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, id_eq] using d

variable {Tag : Type} {m : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Select a regime of the tracking points while preserving an eventual
condition on the chosen indices. -/
theorem Tracks.select_regime {C : PacketCore Tag F n b} {B : PacketRegimeWitness C}
    {x : ℕ → Space (n + k)} (track : Tracks B.point b x id)
    (inside : ∀ᶠ i in atTop, x i ∈ C.realDomain)
    {p : ℕ → Prop} (hp : ∀ᶠ i in atTop, p i) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt C (x ∘ s) ∧ ∀ i, p (s i) := by
  obtain ⟨N, tail⟩ := eventually_atTop.mp (inside.and (hp.and (track.2.2 1 one_pos)))
  let t (i : ℕ) := i + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have ge (i : ℕ) : N ≤ t i := Nat.le_add_left _ _
  obtain ⟨u, hu, reg⟩ := regimeAt_of_free_near (reindex B t ht) C (x ∘ t)
    (fun i => (tail _ (ge i)).1) (track.2.1.comp ht.tendsto_atTop)
    (E := 1) (fun i j => ((tail _ (ge i)).2.2 j).le)
  exact ⟨t ∘ u, ht.comp hu, reg, fun i => (tail _ (ge (u i))).2.1⟩

#print axioms Tracks.of_sub
#print axioms Tracks.select_regime

end Hilbert16.CleanRoom
