import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.FlagSubsequence
/-
Zero root targets: subsequence extraction and target comap.

Mathematical names only. A receding target sequence needs a strictly
monotone subsequence whose composition with the sequence is strictly
monotone; targets comap along any strictly monotone subsequence keeping
all representatives, rooms, flags and saturation. Together these reduce
the root-target construction to the comapped case. Source:
03-separation.tex:222–227.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.ExactZeroCharts

/-- Every sequence tending to infinity has a strictly monotone subsequence
with strictly monotone composition. -/
theorem strictMono_pair_of_tendsto_atTop {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ StrictMono (f ∘ sub) := by
  classical
  have hex : ∀ m, ∃ k, m < k ∧ f m < f k := by
    intro m
    have h1 : ∀ᶠ k in atTop, f m < f k := hf.eventually (eventually_gt_atTop _)
    have h2 : ∀ᶠ k in atTop, m < k := eventually_gt_atTop m
    obtain ⟨k, hk2, hk1⟩ := (h2.and h1).exists
    exact ⟨k, hk2, hk1⟩
  choose g hg using hex
  let sub : ℕ → ℕ := fun n => Nat.rec 0 (fun _ m => g m) n
  have hS : ∀ n, sub (n + 1) = g (sub n) := fun n => rfl
  have h1 : StrictMono sub := strictMono_nat_of_lt_succ (fun n => by
    rw [hS]
    exact (hg (sub n)).1)
  have h2 : StrictMono (f ∘ sub) :=
    strictMono_nat_of_lt_succ (f := f ∘ sub) (fun n => by
      show f (sub n) < f (sub (n + 1))
      rw [hS]
      exact (hg (sub n)).2)
  exact ⟨sub, h1, h2⟩

#print axioms strictMono_pair_of_tendsto_atTop

/-- Restrict packet targets to a strictly monotone subsequence. -/
def targetsComap {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (T : PacketTargets C R) {sub : ℕ → ℕ} (hsub : StrictMono sub) :
    PacketTargets C R where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point := fun q => T.point (sub q)
  point_admissible := fun q => T.point_admissible (sub q)
  lift := fun q => T.lift (sub q)
  lift_real := fun q => T.lift_real (sub q)
  central := fun q => T.central (sub q)
  logarithm := fun q i => T.logarithm (sub q) i
  background := fun q i => T.background (sub q) i
  logarithm_real := fun q i => T.logarithm_real (sub q) i
  background_real := fun q i => T.background_real (sub q) i
  ordinary_range := fun q => T.ordinary_range (sub q)
  flag := flagComap T.flag hsub
  flag_saturated := saturated_comap T.flag hsub T.flag_saturated
  flag_scale := fun q i => T.flag_scale (sub q) i
  flag_background := fun q i => T.flag_background (sub q) i

#print axioms targetsComap

end Hilbert16.ZeroTargets
