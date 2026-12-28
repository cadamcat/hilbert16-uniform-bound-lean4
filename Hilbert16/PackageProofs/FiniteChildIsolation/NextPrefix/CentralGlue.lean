import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CentralGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CoupledCover
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.GlueRegularity
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeightGeometry
/-!
# The unchanged central value below the first good contour

The original pins and ordered collars make the literal gluing equal to
its first-band value throughout the central part of the coupled domain.
Source: 03-separation.tex:114–120,270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem seamGlue_of_height_le_good {p : Fin m}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) (sign : Bool) (v : Fin m → ℂ → ℂ) {z : ℂ}
    (hz : z ∈ coupledDomain T.geometry sign p)
    (hheight : signedHeight sign z ≤ (T.geometry.room sign C.firstBand).good z.re) :
    seamGlue rule sign v z = v C.firstBand z := by
  rcases coupled_domain_closed_cover T.geometry sign p z hz with
    ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · by_cases hj0 : j.val = 0
    · have hjroot : j = C.firstBand := by
        apply Fin.ext
        rw [hj0, C.firstBand_zero]
      subst hjroot
      have hroot_le : C.firstBand ≤ p := by
        change C.firstBand.val ≤ p.val
        rw [C.firstBand_zero]
        exact Nat.zero_le _
      have hloc := (seamGlue_local rule left right sign v).1 C.firstBand hroot_le z hpiece
      exact hloc.eq_of_nhds
    · exfalso
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      let prev : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hprevle : (T.geometry.room sign prev).good z.re +
          (T.geometry.room sign prev).collarWidth z.re ≤ signedHeight sign z := hpiece.2.1 hjpos
      have hstart : T.geometry.commonStart < z.re := by
        simpa only [T.geometry.common_start] using hpiece.1.1
      have h0leprev : C.firstBand ≤ prev := by
        change C.firstBand.val ≤ prev.val
        rw [C.firstBand_zero]
        exact Nat.zero_le _
      rcases eq_or_lt_of_le h0leprev with heq | hlt
      · rw [← heq] at hprevle
        have hs : (T.geometry.room sign C.firstBand).start < z.re := by
          rwa [T.geometry.common_start]
        have hw := (T.geometry.room sign C.firstBand).collar_positive z.re hs
        linarith
      · have hsep := collar_edges_separated T.geometry sign hstart hlt
        have hs : (T.geometry.room sign C.firstBand).start < z.re := by
          rwa [T.geometry.common_start]
        have hw := (T.geometry.room sign C.firstBand).collar_positive z.re hs
        have hprev_start : (T.geometry.room sign prev).start < z.re := by
          rwa [T.geometry.common_start]
        have hw_prev := (T.geometry.room sign prev).collar_positive z.re hprev_start
        linarith
  · by_cases hj0 : j.val = 0
    · have hjroot : j = C.firstBand := by
        apply Fin.ext
        rw [hj0, C.firstBand_zero]
      subst hjroot
      have hloc := (seamGlue_local rule left right sign v).2.1 C.firstBand hj z hcollar
      have hleft := left sign C.firstBand hj z hcollar hheight
      have heq := hloc.eq_of_nhds
      rw [heq, hleft]
      ring
    · exfalso
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      obtain ⟨hlow, _⟩ := abs_lt.mp hcollar.2
      have hstart : T.geometry.commonStart < z.re := by
        simpa only [T.geometry.common_start] using hcollar.1.1
      have h0lt : C.firstBand < j := by
        change C.firstBand.val < j.val
        rw [C.firstBand_zero]
        exact hjpos
      have hsep := collar_edges_separated T.geometry sign hstart h0lt
      have hs : (T.geometry.room sign C.firstBand).start < z.re := by
        rwa [T.geometry.common_start]
      have hw := (T.geometry.room sign C.firstBand).collar_positive z.re hs
      linarith


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
