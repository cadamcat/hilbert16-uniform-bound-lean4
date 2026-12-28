import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-!
# Selected children on the preceding owning fringe

Nested contours put the whole preceding fringe inside the next usable
band, below its good collar. The selected transition term therefore has
the next prefix's actual raw value, with an explicit change of background
in only the remaining later normalizer.
Source: 03-separation.tex:114–147,237–253,1300–1326.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- A preceding fringe lies strictly below the next good collar. -/
theorem probe_fringe_below_next_good {P : FreePath F} (G : AngularGeometry P)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (z : ℂ)
    (hz : z ∈ (G.room sign p).fringe) :
    signedHeight sign z < (G.room sign ⟨p.val + 1, hp⟩).good z.re -
      (G.room sign ⟨p.val + 1, hp⟩).collarWidth z.re := by
  have hstart : G.commonStart < z.re := by
    simpa only [G.common_start] using hz.1.1
  have hwidth := (G.room sign p).side_positive z.re hz.1.1
  have hnested := G.contours_nested sign p hp z.re hstart
  exact hz.2.2.trans_lt (lt_of_lt_of_le (by linarith) hnested.le)

/-- Both domain membership and the next buffered-side inequality hold on
the entire original preceding fringe. -/
theorem probe_fringe_next_usable (sign : Bool) (p : Fin m)
    (hp : p.val + 1 < m) (z : ℂ) (hz : z ∈ (T.geometry.room sign p).fringe) :
    z ∈ usablePacketBand T sign ⟨p.val + 1, hp⟩ := by
  have hd := T.geometry.fringe_overlap sign p hp hz
  have hgood := probe_fringe_below_next_good T.geometry sign p hp z hz
  have hc := (T.geometry.room sign ⟨p.val + 1, hp⟩).collar_positive z.re hd.1
  have hs := (T.geometry.room sign ⟨p.val + 1, hp⟩).side_positive z.re hd.1
  have ho := ((T.geometry.room sign ⟨p.val + 1, hp⟩).ordered z.re hd.1).2.1
  exact ⟨hd, by linarith⟩

/-- Original next-band raw growth is valid on the admitted preceding fringe;
its entering exceptional loss remains explicit. -/
theorem probe_child_fringe_growth {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E)
    (ν : Hilbert16.Retest.FlagExponent m) (sign : Bool) (p : Fin m)
    (hp : p.val + 1 < m) (a : ℝ)
    (requested : (sign, PacketLabel.child p
      (prefixCoefficients (exponentCoordinates m ν) p) a) ∈ R.labels)
    (hzero : [] ∈ R.derivatives) (i : ι) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign p).fringe)
    (hready : (A.test i).InWindow B.threshold z.re) :
    logPlusNorm (((E i).raw sign (PacketLabel.child p
      (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z) ≤
        B.constant * (((A.test i).geometry.determination sign ⟨p.val + 1, hp⟩).scale
          ⟨p.val + 1, hp⟩ z).re +
        B.constant * (A.test i).path.enteringExceptional ⟨p.val + 1, hp⟩ := by
  have hbelow := probe_fringe_next_usable sign p hp z hz
  exact B.raw_growth i sign ⟨p.val + 1, hp⟩ _ [] hzero z
    ⟨⟨hbelow, hready⟩, Or.inl ⟨⟨p.val + 1, hp⟩, _, rfl, requested, hbelow⟩⟩

/-- Every original good collar lies in its original owning fringe. -/
theorem probe_collar_subset_fringe {P : FreePath F} (G : AngularGeometry P)
    (sign : Bool) (p : Fin m) : (G.room sign p).collar ⊆ (G.room sign p).fringe := by
  intro z hz
  have hh := abs_lt.mp hz.2
  have hs := (G.room sign p).side_positive z.re hz.1.1
  have ho := ((G.room sign p).ordered z.re hz.1.1).2.1
  exact ⟨hz.1, by linarith, by linarith⟩


/-- On an admitted collar the requested prefixes at the two adjacent
levels both belong to their actual raw domains.
Source: 03-separation.tex:91–147,270–294. -/
theorem probe_join_membership {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E)
    (ell : Space m) (i : ι) (sign : Bool) (j j' : Fin m) (hstep : j'.val = j.val + 1)
    (hj : (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (hj' : (sign, ⟨j'.castSucc, prefixCoefficients ell j'⟩) ∈ R.labels)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).collar)
    (hw : (A.test i).InWindow B.threshold z.re) :
    z ∈ ((A.test i).geometry.room sign j).domain ∩
        (E i).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ ∧
    z ∈ ((A.test i).geometry.room sign j').domain ∩
        (E i).domain sign ⟨j'.castSucc, prefixCoefficients ell j'⟩ := by
  have hfr := probe_collar_subset_fringe (A.test i).geometry sign j hz
  have hnext : z ∈ ((A.test i).geometry.room sign j').belowSide := by
    have hm : j.val + 1 < m := hstep ▸ j'.isLt
    have he : (⟨j.val + 1, hm⟩ : Fin m) = j' := Fin.ext hstep.symm
    rw [← he]
    exact probe_fringe_next_usable sign j hm z hfr
  have cover := (B.coverage i z hw).1
  exact ⟨⟨hz.1, cover sign _ (Or.inl ⟨j, _, rfl, hj, BandRoom.fringe_subset_belowSide _ hfr⟩)⟩,
    ⟨hnext.1, cover sign _ (Or.inl ⟨j', _, rfl, hj', hnext⟩)⟩⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
