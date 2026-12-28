import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryGrowth
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.IndependentRoom
import Hilbert16.CleanRoom.JetNeighborhood
import Hilbert16.CleanRoom.JetsAlong
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrialBlock
/-! # Bounds for the selected equation vector on frozen balls

The slots before a regular solve are positive. Their independent jets
are uniformly bounded on a fixed neighborhood inside the room. The
same bound holds for the selected vector after freezing the original
free inputs at the transported center.
Source: `04-calculus.tex:197–205,561–586`, `05-elimination.tex:264–269,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n q d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U : Endpoint source}

/-- The jets on a fixed neighborhood intersected with the actual domain.
No independent lower bound on the free room is needed. -/
theorem Segment.equation_jet_bound (C : Segment X I E)
    (idx : Fin q → Fin (d + 1)) (hd : d = U.d) (order : ℕ) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ i in atTop, ∀ x ∈ U.field.core.realDomain,
      dist x (U.anchors.point i) < c → ∀ z, C.freezeAt U z x = x →
      ∀ j, 1 ≤ j → j ≤ order →
        ‖iteratedFDeriv ℝ j (U.equations idx hd ∘ C.freezeAt U z) x‖ ≤ D := by
  let f := U.equations idx hd
  let slice (_ : ℕ) := U.field.core.realDomain
  have grow (l : Fin q) : GrowDIn U.anchors.point (fun _ => 1) 0 slice order 0
      (fun _ x => f x l) := by
    let j := Fin.cast (congrArg Nat.succ hd) (idx l)
    refine growDIn_of_tracking U.anchors.ordinary_converges ?_
      (U := U.field.core.realDomain) ⟨1, one_pos, Eventually.of_forall fun _ _ hx => hx.2⟩
      (Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩)
    intro x s tr inside
    obtain ⟨r, K, hr, hK, near⟩ :=
      U.history.jets_near (.base j) rfl (U.history.positive j) order 1
    refine ⟨K, hK, ?_⟩
    filter_upwards [tr.1.eventually near, tr.near hr, tr.2.2 1 one_pos, inside] with i hi hn hf hy
    have mem : x i ∈ (U.slots j).core.realDomain := (U.history.slot_domain j).symm.subset hy
    have ord := (hn (x i) (by simpa using half_pos hr)).1
    exact ⟨((U.slots j).analytic _ mem).contDiffAt, fun o _ ho =>
      hi (x i) mem ord (fun l => (hf l).le) o ho⟩
  obtain ⟨c, D, hc, hD, ev⟩ := GrowDIn.uniform (f := fun l (_ : ℕ) x => f x l) grow
    (Eventually.of_forall fun _ => zero_le_one)
  refine ⟨c, D, hc, hD, ?_⟩
  filter_upwards [ev] with i hi x hx d z fixed j hj1 hj
  have bound := hi x ⟨by simpa only [mem_ball, pow_zero, mul_one] using d, hx⟩
  have smooth : ContDiffAt ℝ j f x :=
    (contDiffAt_pi.mpr fun l => (bound l).1).of_le (by exact_mod_cast hj)
  have jets : ‖iteratedFDeriv ℝ j f x‖ ≤ D := norm_iteratedFDeriv_pi_le smooth hD.le
    fun l => by simpa only [pow_zero, mul_one] using (bound l).2 j hj1 hj
  have center : C.freezeAt U z 0 + C.freezeLinear U x = x := (C.freezeAt_affine U z x).symm.trans fixed
  have eq : U.equations idx hd ∘ C.freezeAt U z = fun y => f (C.freezeAt U z 0 + C.freezeLinear U y) :=
    funext fun y => congrArg f (C.freezeAt_affine U z y)
  rw [eq]
  have cd : ContDiffAt ℝ j f (C.freezeAt U z 0 + C.freezeLinear U x) := center.symm ▸ smooth
  exact (norm_iteratedFDeriv_comp_affine_le _ _ cd (C.norm_freezeLinear_le U)).trans (by
    rw [center]
    exact jets)

#print axioms Segment.equation_jet_bound

end Hilbert16.CleanRoom
