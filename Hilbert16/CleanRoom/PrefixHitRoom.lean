import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.ReferenceRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrackPrefix
/-! # Power balls about corrected hits on earlier charts

The free inputs of the final hit belong to every prefix. At fixed retained
free inputs its layout supplies a power ball for the other free inputs,
while the ordinary coordinates need only converge to the prefix base.
This also applies before the zero section, with the physical transverse
coordinate restored.
Source: `05-elimination.tex:96–98,387–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

/-- The center layout supplies the domain at each earlier chart, also
when the ordinary coordinates are replaced by others tending to its base. -/
theorem Layout.prefix_hit_room (L : Layout C e r) (hC : C.Hits)
    {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers} {accuracy : Option ℕ}
    (bounds : L.Bounds ρ order powers accuracy) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hU : U.Earlier D) {a : ℕ → Space (U.n + U.k)}
    (conv : Tendsto (fun i j => a i (Fin.castAdd U.k j)) atTop (𝓝 U.b))
    (free : ∀ i j, a i (Fin.natAdd U.n j) =
      U.inputAt D hU (D.anchors.point i) (Fin.natAdd U.n j))
    {k' : ℕ} (frozen : Fin k' → Fin U.k)
    (retained : ∀ j, ∃ l, (frozen l).val = (C.oldFree j).val)
    {pw : ℕ} (hpw : powers.availableSource ≤ pw) :
    RoomIn a ρ pw (frozenSlice frozen a) U.field.core.realDomain := by
  obtain ⟨hk, c₂, hc₂, freeRoom⟩ := L.free_of_bounds hC bounds (unit.mono fun _ h => h.1) hU
  obtain ⟨_, flow⟩ := Endpoint.inputAt_free hU
  have coord (i : ℕ) (j : Fin D.k) :
      a i (Fin.natAdd U.n (Fin.cast hk.symm j)) = D.anchors.point i (Fin.natAdd D.n j) :=
    (free _ _).trans (flow _ j)
  obtain ⟨c₁, hc₁, ev₁⟩ := RoomIn.of_lipschitz_open (a := a)
    (pw := pw) (slice := frozenSlice frozen a)
    (fun x : Space (U.n + U.k) => fun j : Fin U.n => x (Fin.castAdd U.k j))
    (fun x y => (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist x y _)
    U.field.core.ordinaryDomain_open U.field.core.ordinary_contains conv
    (ρ := ρ) (unit.mono fun _ h => ⟨h.1.le, h.2⟩)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [ev₁, freeRoom, unit] with i h₁ h₂ hu x hx
  have hρ := pow_nonneg hu.1.le pw
  refine (U.field.core.real_domain_product _).mpr ⟨h₁ (mem_region_of_le hρ (min_le_left _ _) hx), ?_⟩
  have key := h₂ (fun j => x (Fin.natAdd U.n (Fin.cast hk.symm j))) (fun j => ?_) (fun j => ?_)
  · simpa only [Fin.cast_cast, Fin.cast_eq_self] using key
  · obtain ⟨l, hl⟩ := retained j
    have same : Fin.cast hk.symm (C.oldFree j) = frozen l := Fin.ext hl.symm
    rw [← coord i (C.oldFree j), same]
    exact hx.2 l
  · rw [← coord i j]
    calc dist (x (Fin.natAdd U.n (Fin.cast hk.symm j))) (a i (Fin.natAdd U.n (Fin.cast hk.symm j)))
        ≤ dist x (a i) := dist_le_pi_dist _ _ _
      _ < min c₁ c₂ * ρ i ^ pw := hx.1
      _ ≤ c₂ * ρ i ^ pw := mul_le_mul_of_nonneg_right (min_le_right _ _) hρ
      _ ≤ c₂ * ρ i ^ powers.availableSource :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 hpw) hc₂.le

/-- Apply the prefix room to the actual transported anchors. -/
theorem Layout.transported_room (L : Layout C e r) (hC : C.Hits)
    {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers} {accuracy : Option ℕ}
    (bounds : L.Bounds ρ order powers accuracy) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hU : U.Earlier D) {k' : ℕ} (frozen : Fin k' → Fin U.k)
    (retained : ∀ j, ∃ l, (frozen l).val = (C.oldFree j).val)
    {pw : ℕ} (hpw : powers.availableSource ≤ pw) :
    RoomIn (U.inputAt D hU ∘ D.anchors.point) ρ pw
      (frozenSlice frozen (U.inputAt D hU ∘ D.anchors.point)) U.field.core.realDomain :=
  L.prefix_hit_room hC bounds unit hU hU.tracks_anchors.2.1 (fun _ _ => rfl) frozen retained hpw

#print axioms Layout.prefix_hit_room
#print axioms Layout.transported_room

end Hilbert16.CleanRoom
