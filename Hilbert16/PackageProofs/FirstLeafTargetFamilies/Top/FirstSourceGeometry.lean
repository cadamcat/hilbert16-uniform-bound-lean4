import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstGlueGeometry
/-!
# Complete first-join cover and ownership of its source

The original closed pieces and open collar cover the full first coupled
domain, including endpoints. The collar lies in the original outer band.
Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The first join source is supported inside its original outer band. -/
theorem leaf_first_collar_outer (G : AngularGeometry P) (sign : Bool)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1) :
    (G.room sign r).collar ⊆ (G.room sign p).domain := by
  intro z hz
  have hnext : r.val + 1 < m := by have := p.isLt; omega
  have heq : (⟨r.val + 1, hnext⟩ : Fin m) = p := Fin.ext (by change r.val + 1 = p.val; omega)
  have hh := abs_lt.mp hz.2
  have horder := (G.room sign r).ordered z.re hz.1.1
  have hside := (G.room sign r).side_positive z.re hz.1.1
  have hfringe : z ∈ (G.room sign r).fringe := ⟨hz.1, by linarith, by linarith⟩
  simpa only [heq] using G.fringe_overlap sign r hnext hfringe

/-- Every first-step coupled point belongs to a closed pure piece or to
the original open collar. -/
theorem leaf_first_coupled_cover (G : AngularGeometry P) (sign : Bool)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1) (z : ℂ)
    (hz : z ∈ coupledDomain G sign p) :
    (∃ j : Fin m, j ≤ p ∧ z ∈ coupledClosedInterior G sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ (G.room sign j).collar := by
  have hrooms := leaf_first_coupled_rooms G sign r p hr hp z hz
  have hstart : (G.room sign r).start < z.re := by
    simpa only [G.common_start] using hrooms.1
  have hpos := (G.room sign r).collar_positive z.re hstart
  have hrp : r < p := by change r.val < p.val; omega
  by_cases hlow : signedHeight sign z ≤
      (G.room sign r).good z.re - (G.room sign r).collarWidth z.re
  · exact Or.inl ⟨r, hrp.le, hrooms.2.1 (by linarith),
      (fun h => by omega), fun _ => hlow⟩
  · by_cases hhigh : (G.room sign r).good z.re + (G.room sign r).collarWidth z.re ≤
        signedHeight sign z
    · refine Or.inl ⟨p, le_rfl, hrooms.2.2 (by linarith), ?_, ?_⟩
      · intro h
        have heq : (⟨p.val - 1, by omega⟩ : Fin m) = r := Fin.ext (by change p.val - 1 = r.val; omega)
        simpa only [heq] using hhigh
      · exact fun h => (lt_irrefl p h).elim
    · refine Or.inr ⟨r, hrp, hrooms.2.1 (by linarith), ?_⟩
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
