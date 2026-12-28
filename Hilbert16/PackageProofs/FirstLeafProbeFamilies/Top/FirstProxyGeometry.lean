import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CentralAnalytic
/-!
# The original root rooms cover the first proxy domain

On its nonnegative side a proxy point is above the root room's lower
boundary and below its upper boundary. A point also in the entering
room and below the root collar top belongs to that actual root collar.
Source: 03-separation.tex:270–294,321–331.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A root proxy point belongs to the root room on each side where its
signed height is nonnegative. -/
theorem probe_root_proxy_room (G : AngularGeometry P) (r : Fin m) (hr : r.val = 0)
    (sign : Bool) {z : ℂ} (hz : z ∈ innerProxyDomain G r)
    (hnonneg : 0 ≤ signedHeight sign z) : z ∈ (G.room sign r).domain := by
  have hstart : (G.room sign r).start < z.re := by rw [G.common_start]; exact hz.1
  have hlower : (G.room sign r).lower z.re < 0 := by
    have h := (G.root_ray r hr sign z.re hstart).2.1
    simpa only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] using h
  have ho := (G.room sign r).ordered z.re hstart
  have hs := (G.room sign r).side_positive z.re hstart
  exact ⟨hstart, by linarith, by linarith [hz.2 sign]⟩

/-- The two actual open root rooms cover the whole root proxy domain. -/
theorem probe_root_proxy_cover (G : AngularGeometry P) (r : Fin m) (hr : r.val = 0) :
    innerProxyDomain G r ⊆ (G.room true r).domain ∪ (G.room false r).domain := by
  intro z hz
  by_cases hi : 0 ≤ z.im
  · exact Or.inl (probe_root_proxy_room G r hr true hz (by simpa [signedHeight, lateralSign] using hi))
  · apply Or.inr
    apply probe_root_proxy_room G r hr false hz
    simp only [signedHeight, lateralSign, Bool.false_eq_true, ite_false, neg_mul, one_mul]
    linarith

/-- In the first entering room the requested proxy comparison region is
contained in the original root collar, where the adjacent join is controlled. -/
theorem probe_first_proxy_collar (G : AngularGeometry P) (r p : Fin m)
    (hr : r.val = 0) (hp : p.val = 1) (sign : Bool) {z : ℂ}
    (hz : z ∈ innerProxyDomain G r) (hnonneg : 0 ≤ signedHeight sign z)
    (hheight : signedHeight sign z < (G.room sign r).good z.re + (G.room sign r).collarWidth z.re)
    (houter : z ∈ (G.room sign p).domain) : z ∈ (G.room sign r).collar := by
  have hroot := probe_root_proxy_room G r hr sign hz hnonneg
  have hpos : 0 < p.val := by omega
  have hprev : (⟨p.val - 1, by omega⟩ : Fin m) = r := Fin.ext (by change p.val - 1 = r.val; omega)
  have hlower := houter.2.1
  rw [G.entering_boundary sign p hpos z.re hz.1, hprev] at hlower
  exact ⟨hroot, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
