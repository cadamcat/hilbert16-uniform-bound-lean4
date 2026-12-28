import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.Blueprint.FlagGeometry
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages.UniversalRoomWidth

open Hilbert16.Blueprint Set

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

theorem atHeight_signedHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [atHeight, signedHeight, lateralSign]

theorem atHeight_signedHeight_eq (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [atHeight, signedHeight, lateralSign]

theorem mem_atHeight {sign : Bool} (B : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ B.domain ↔
      B.start < u ∧ B.lower u < v ∧ v < B.upper u := by
  simp only [BandRoom.domain, mem_ofPred_eq, atHeight_re, atHeight_signedHeight]

theorem good_mem_collar (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : geometry.commonStart < u) :
    atHeight sign u ((geometry.room sign j).good u) ∈ (geometry.room sign j).collar := by
  have hs : (geometry.room sign j).start < u := by rwa [geometry.common_start]
  have hp := (geometry.room sign j).collar_positive u hs
  have hsp := (geometry.room sign j).side_positive u hs
  obtain ⟨h₁, h₂, h₃⟩ := (geometry.room sign j).ordered u hs
  refine ⟨(mem_atHeight _ _ _).2 ⟨hs, by linarith, by linarith⟩, ?_⟩
  simpa only [atHeight_re, atHeight_signedHeight, sub_self, abs_zero] using hp

def slices (geometry : AngularGeometry P) (sign : Bool) (u : ℝ) : Set ℝ :=
  ⋃ j : Fin m, Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u)

theorem slices_preconnected (geometry : AngularGeometry P) (sign : Bool)
    {u : ℝ} (hu : geometry.commonStart < u) : IsPreconnected (slices geometry sign u) := by
  let s : ℕ → Set ℝ := fun n => if h : n < m then
    Ioo ((geometry.room sign ⟨n, h⟩).lower u) ((geometry.room sign ⟨n, h⟩).upper u)
    else ∅
  have heq : slices geometry sign u = ⋃ n ∈ Iio m, s n := by
    ext v
    simp only [slices, mem_iUnion, mem_Iio]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j.val, j.isLt, by simpa [s, j.isLt] using hj⟩
    · rintro ⟨n, hn, hv⟩
      exact ⟨⟨n, hn⟩, by simpa [s, hn] using hv⟩
  rw [heq]
  apply IsPreconnected.biUnion_of_chain ordConnected_Iio
  · intro n hn
    have hnm : n < m := hn
    simpa [s, hnm] using (isPreconnected_Ioo :
      IsPreconnected (Ioo ((geometry.room sign ⟨n, hn⟩).lower u)
        ((geometry.room sign ⟨n, hn⟩).upper u)))
  · intro n hn hn'
    have hn0 : n < m := hn
    have hnm : n + 1 < m := hn'
    let j : Fin m := ⟨n, hn⟩
    let j' : Fin m := ⟨n + 1, hnm⟩
    have hg := good_mem_collar geometry sign j hu
    have ho := geometry.entering_overlap sign j' (by simp [j']) hg
    refine ⟨(geometry.room sign j).good u, ?_, ?_⟩
    · simpa [s, hn0, j, mem_atHeight] using (mem_atHeight _ _ _).1 hg.1 |>.2
    · simpa [s, hnm, j', mem_atHeight] using (mem_atHeight _ _ _).1 ho |>.2

theorem zero_mem_slices (geometry : AngularGeometry P) (sign : Bool)
    {u : ℝ} (hu : geometry.commonStart < u) : 0 ∈ slices geometry sign u := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le P.smallestNode.val) P.smallestNode.isLt
  let j : Fin m := ⟨0, hm⟩
  have h := geometry.root_ray j rfl sign u (by rwa [geometry.common_start])
  apply mem_iUnion.2 ⟨j, ?_⟩
  simpa [BandRoom.domain, signedHeight] using h.2

theorem mem_slices (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) :
    signedHeight sign z ∈ slices geometry sign z.re :=
  mem_iUnion.2 ⟨j, hz.2⟩

theorem slices_room (geometry : AngularGeometry P) (sign : Bool)
    {u v : ℝ} (hu : geometry.commonStart < u) (hv : v ∈ slices geometry sign u) :
    ∃ j, atHeight sign u v ∈ (geometry.room sign j).domain := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hv
  exact ⟨j, (mem_atHeight _ _ _).2 ⟨by rwa [geometry.common_start], hj⟩⟩

end Hilbert16.OrdinaryPacketPackages.UniversalRoomWidth
