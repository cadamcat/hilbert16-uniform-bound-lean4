import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCondition
import Hilbert16.CleanRoom.TrackedRegime
/-! # The assembled center in the local inverse estimate

The assembly identity may be known only along a tail. Both tracking
and the cut power room pass to the assembled centers without changing
the exponents or the original free positions.
Source: `05-elimination.tex:383–400,413–435,653–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Tracks.congr {n k : ℕ} {a z z' : ℕ → Space (n + k)} {s : ℕ → ℕ} {b : Space n}
    (tr : Tracks a b z s) (same : ∀ᶠ i in atTop, z' i = z i) : Tracks a b z' s := by
  refine ⟨tr.1, tr.2.1.congr' ?_, fun ε he => ?_⟩
  · filter_upwards [same] with i hi
    rw [hi]
  · filter_upwards [same, tr.2.2 ε he] with i hi h
    rw [hi]
    exact h

theorem RoomIn.congr_frozen {n k k' : ℕ} {z z' : ℕ → Space (n + k)}
    {free : Fin k' → Fin k} {ρ : ℕ → ℝ} {pw : ℕ} {U : Set (Space (n + k))}
    (room : RoomIn z ρ pw (frozenSlice free z) U)
    (same : ∀ᶠ i in atTop, z' i = z i) : RoomIn z' ρ pw (frozenSlice free z') U := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ?_⟩
  filter_upwards [same, ev] with i hi h
  simpa only [region, frozenSlice, hi] using h

namespace Layout

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E}

def JacobianBound (L : Layout C e r) (time : ℕ → ℕ) (point : ℕ → Space (X.n + e))
    (ρ : ℕ → ℝ) (loss : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, (fderiv ℝ (L.square (time i)) (point i)).IsInvertible ∧
    ‖(fderiv ℝ (L.square (time i)) (point i)).inverse‖ ≤ K * (ρ i ^ loss)⁻¹

/-- All charts use the same powers once the order and two input
exponents are fixed. In particular these powers precede any family
of center charts. Source: `05-elimination.tex:184–200,233–252,847–864`. -/
theorem uniform_condition (order pw loss : ℕ) :
    ∃ p : Powers, p.availableSource = pw ∧ pw < p.inverseSource ∧
      ∀ {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
        {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
        {source : RootCertificate P A} {X I E : Endpoint source}
        {C : Segment X I E} {e r : ℕ} (L : Layout C e r)
        (time : ℕ → ℕ) (point : ℕ → Space (X.n + e)) (ρ : ℕ → ℝ) (q : ℕ → Space (E.n + E.k)),
        (∀ᶠ i in atTop, L.assemble (time i) (point i) = q i) →
        Tracks E.anchors.point E.b q time →
        Tendsto ρ atTop (𝓝 0) → (∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) →
        RoomIn q ρ pw (frozenSlice C.oldFree q) E.field.core.realDomain →
        L.JacobianBound time point ρ loss →
        L.boundsAt time point ρ order p none := by
  obtain ⟨p, size, margin, condition⟩ := boundsAt_of_jacobian order pw loss
  refine ⟨p, size, margin, ?_⟩
  intro T m k n F b P A source X I E C e r L time point ρ q center track lim unit room inv
  exact condition L time point ρ (track.congr center) lim unit (room.congr_frozen center) inv

end Layout

#print axioms Tracks.congr
#print axioms RoomIn.congr_frozen
#print axioms Layout.uniform_condition

end Hilbert16.CleanRoom
