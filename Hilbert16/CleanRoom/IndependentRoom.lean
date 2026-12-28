import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.JetNeighborhood
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.JetsAlong
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
/-! # The independent derivative estimates on an admitted prefix room

At an independent input the actual map to the start of the segment has
bounded derivatives of every fixed positive order. Freezing the original
free coordinates is an affine contraction. Thus, for any prescribed
nonnegative forward exponents, only admission of the power ball remains.
Source: `05-elimination.tex:96–98,120–131,413–418,495–506,660–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Z : Endpoint source}
  (C : Segment X I E)

theorem independent_of_room (h : I.Earlier Z) (tail : Z.Earlier E)
    {ρ : ℕ → ℝ} (order : ℕ) (powers : Powers)
    (room : C.HitRoom Z tail ρ powers.availableSource)
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) :
    C.Independent Z ρ order powers := by
  let r := C.hitScale ρ
  let f := I.inputAt Z h
  let q := C.hitAt Z tail
  have track := tail.tracks_anchors
  have grow (l : Fin (I.n + I.k)) : GrowDIn q r powers.availableSource
      (C.hitSlice Z tail) (max order 2) 0 (fun _ x => f x l) :=
    growDIn_of_tracking track.2.1
      (fun _ _ tr dom => (h.jets_along (track.trans tr) dom (max order 2)).apply l)
      room (unit.mono fun _ hr => ⟨hr.1.le, hr.2⟩)

  obtain ⟨c, K, hc, hK, ev⟩ := GrowDIn.uniform (f := fun l (_ : ℕ) x => f x l) grow
    (unit.mono fun _ hr => hr.1.le)
  obtain ⟨d, hd, dom⟩ := room
  refine ⟨h, tail, min c d, K, lt_min hc hd, hK, ?_⟩
  filter_upwards [ev, dom, unit] with i hi hd hu
  dsimp only
  intro x hx
  have mem : x ∈ region q r powers.availableSource (C.hitSlice Z tail) (min c d) i := hx
  have scale := pow_nonneg hu.1.le powers.availableSource
  have inside := hd (mem_region_of_le scale (min_le_right _ _) mem)
  have bound := hi x (mem_region_of_le scale (min_le_left _ _) mem)
  refine ⟨inside, h.inside x inside, fun j hj1 hj => ?_⟩
  have smooth : ContDiffAt ℝ j f x :=
    (contDiffAt_pi.mpr fun l => (bound l).1).of_le (by exact_mod_cast hj)
  have jets : ‖iteratedFDeriv ℝ j f x‖ ≤ K := norm_iteratedFDeriv_pi_le smooth hK.le
    fun l => by simpa only [pow_zero, mul_one] using (bound l).2 j hj1 hj
  have fixed : C.freezeAt Z (q i) 0 + C.freezeLinear Z x = x := (C.freezeAt_affine Z (q i) x).symm.trans hx.2
  have cd : ContDiffAt ℝ j f (C.freezeAt Z (q i) 0 + C.freezeLinear Z x) := fixed.symm ▸ smooth
  have eq : I.inputAt Z h ∘ C.freezeAt Z (q i) = fun z => f (C.freezeAt Z (q i) 0 + C.freezeLinear Z z) :=
    funext fun z => congrArg f (C.freezeAt_affine Z (q i) z)
  rw [eq]
  refine (norm_iteratedFDeriv_comp_affine_le _ _ cd (C.norm_freezeLinear_le Z)).trans ?_
  rw [fixed]
  exact jets.trans (le_mul_of_one_le_right hK.le
    (one_le_inv₀ (pow_pos hu.1 _ ) |>.mpr (pow_le_one₀ hu.1.le hu.2)))

theorem independent_iff_room (h : I.Earlier Z) (tail : Z.Earlier E)
    {ρ : ℕ → ℝ} (order : ℕ) (powers : Powers)
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) :
    C.Independent Z ρ order powers ↔ C.HitRoom Z tail ρ powers.availableSource := by
  refine ⟨?_, fun room => C.independent_of_room h tail order powers room unit⟩
  rintro ⟨_, _, c, _, hc, _, ev⟩
  exact ⟨c, hc, ev.mono fun _ hi x hx => (hi x hx).1⟩

#print axioms independent_of_room
#print axioms independent_iff_room

end Hilbert16.CleanRoom.Segment
