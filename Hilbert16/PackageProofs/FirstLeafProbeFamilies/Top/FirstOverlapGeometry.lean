import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstGlueGeometry
/-!
# The first coupled overlap stays below both good contours

The entering band has positive lower height. The original first-room
lower bounds therefore constrain every coupled point; on the lateral
overlap these bounds place both determinations in their central rooms.
Source: 03-separation.tex:270–294.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every first-child coupled point remains above the original first-room lower bound. -/
theorem probe_first_coupled_lower (G : AngularGeometry P) (sign : Bool)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1)
    {z : ℂ} (hz : z ∈ coupledDomain G sign p) :
    (G.room sign r).lower z.re < signedHeight sign z := by
  obtain ⟨j, hj, hroom, _⟩ := hz
  by_cases hjr : j = r
  · subst j
    exact hroom.2.1
  · have hjp : j = p := by
      apply Fin.ext
      have hne : j.val ≠ r.val := fun h => hjr (Fin.ext h)
      change j.val ≤ p.val at hj
      omega
    subst j
    have hstart : G.commonStart < z.re := by simpa only [G.common_start] using hroom.1
    have hrs : (G.room sign r).start < z.re := by rwa [G.common_start]
    have hroot := (G.root_ray r hr sign z.re hrs).2.1
    have hrootLower : (G.room sign r).lower z.re < 0 := by
      simpa only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] using hroot
    have hpp : 0 < p.val := by omega
    have hprev : (⟨p.val - 1, by omega⟩ : Fin m) = r :=
      Fin.ext (by change p.val - 1 = r.val; omega)
    have hheight := hroom.2.1
    rw [G.entering_boundary sign p hpp z.re hstart, hprev] at hheight
    have hsmall := (G.room sign r).collar_small z.re hrs
    linarith

/-- The two first-child coupled domains overlap only in their original
central rooms, strictly below both good contours. -/
theorem probe_first_overlap_central (G : AngularGeometry P)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1) {z : ℂ}
    (hz : z ∈ coupledDomain G true p ∩ coupledDomain G false p) :
    ∀ sign, z ∈ (G.room sign r).domain ∧
      signedHeight sign z < (G.room sign r).good z.re := by
  have ht := probe_first_coupled_lower G true r p hr hp hz.1
  have hf := probe_first_coupled_lower G false r p hr hp hz.2
  have hstart := (probe_first_coupled_rooms G true r p hr hp z hz.1).1
  have hlt := G.first_lower r hr false z.re hstart
  have hlf := G.first_lower r hr true z.re hstart
  change -(G.room false r).lower z.re ≤ (G.room true r).good z.re at hlt
  change -(G.room true r).lower z.re ≤ (G.room false r).good z.re at hlf
  have hheight : ∀ sign, signedHeight sign z < (G.room sign r).good z.re := by
    intro sign
    cases sign <;> simp [signedHeight, lateralSign] at ht hf hlt hlf ⊢ <;> linarith
  intro sign
  have hdom : z ∈ coupledDomain G sign p := by
    cases sign with
    | false => exact hz.2
    | true => exact hz.1
  have hrooms := probe_first_coupled_rooms G sign r p hr hp z hdom
  have hs : (G.room sign r).start < z.re := by simpa only [G.common_start] using hstart
  exact ⟨hrooms.2.1 (by linarith [(G.room sign r).collar_positive z.re hs, hheight sign]), hheight sign⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
