import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CentralAnalytic
/-!
# The two original rooms of the first coupled child

The entering boundary and the original fringe overlap identify the two
rooms around the selected first collar, including its endpoints.
Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A first-step coupled point lies in the inner room below the upper
collar edge and in the outer room above the lower collar edge. -/
theorem leaf_first_coupled_rooms (G : AngularGeometry P) (sign : Bool)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1)
    (z : ℂ) (hz : z ∈ coupledDomain G sign p) :
    G.commonStart < z.re ∧
      (signedHeight sign z ≤ (G.room sign r).good z.re + (G.room sign r).collarWidth z.re →
        z ∈ (G.room sign r).domain) ∧
      ((G.room sign r).good z.re - (G.room sign r).collarWidth z.re < signedHeight sign z →
        z ∈ (G.room sign p).domain) := by
  obtain ⟨j, hjp, hroom, hstop⟩ := hz
  have hstart : G.commonStart < z.re := by
    simpa only [G.common_start] using hroom.1
  have hrs : (G.room sign r).start < z.re := by rwa [G.common_start]
  have hps : (G.room sign p).start < z.re := by rwa [G.common_start]
  have hrp : r < p := by change r.val < p.val; omega
  have hnext : r.val + 1 < m := by have := p.isLt; omega
  have hnextEq : (⟨r.val + 1, hnext⟩ : Fin m) = p := Fin.ext (by change r.val + 1 = p.val; omega)
  by_cases hj : j = r
  · subst j
    refine ⟨hstart, fun _ => hroom, ?_⟩
    intro hlow
    have htop : signedHeight sign z < (G.room sign r).good z.re +
        (G.room sign r).collarWidth z.re := by simpa only [ite_eq_left hrp] using hstop
    have horder := (G.room sign r).ordered z.re hrs
    have hside := (G.room sign r).side_positive z.re hrs
    have hfringe : z ∈ (G.room sign r).fringe := ⟨hroom, hlow, by linarith⟩
    simpa only [hnextEq] using G.fringe_overlap sign r hnext hfringe
  · have hjEq : j = p := by
      apply Fin.ext
      have hne : j.val ≠ r.val := fun h => hj (Fin.ext h)
      change j.val ≤ p.val at hjp
      omega
    subst j
    refine ⟨hstart, ?_, fun _ => hroom⟩
    intro htop
    have hpp : 0 < p.val := by omega
    have hprev : (⟨p.val - 1, by omega⟩ : Fin m) = r := Fin.ext (by change p.val - 1 = r.val; omega)
    have hlow := hroom.2.1
    rw [G.entering_boundary sign p hpp z.re hstart, hprev] at hlow
    have horder := (G.room sign r).ordered z.re hrs
    have hside := (G.room sign r).side_positive z.re hrs
    exact ⟨hrs, by linarith, by linarith [horder.2.1, horder.2.2]⟩

/-- On the closed inner piece the height is strictly below the good
contour; on the closed outer piece it is above the upper collar edge. -/
theorem leaf_first_closed_heights (G : AngularGeometry P) (sign : Bool)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1)
    (j : Fin m) (hj : j ≤ p) (z : ℂ)
    (hz : z ∈ coupledClosedInterior G sign j p) :
    (j = r ∧ signedHeight sign z < (G.room sign r).good z.re) ∨
      (j = p ∧ (G.room sign r).good z.re + (G.room sign r).collarWidth z.re ≤
        signedHeight sign z) := by
  by_cases hroot : j = r
  · subst j
    have hrp : r < p := by change r.val < p.val; omega
    have hwidth := (G.room sign r).collar_positive z.re hz.1.1
    exact Or.inl ⟨rfl, by linarith [hz.2.2 hrp]⟩
  · have heq : j = p := by
      apply Fin.ext
      have hne : j.val ≠ r.val := fun h => hroot (Fin.ext h)
      change j.val ≤ p.val at hj
      omega
    subst j
    have hpp : 0 < p.val := by omega
    have hprev : (⟨p.val - 1, by omega⟩ : Fin m) = r := Fin.ext (by change p.val - 1 = r.val; omega)
    exact Or.inr ⟨rfl, by simpa only [hprev] using hz.2.1 hpp⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
