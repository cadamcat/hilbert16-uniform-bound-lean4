import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.CoupledRegions
/-!
Lower collar endpoints belong to the coupled domain but are excluded by
the strict selected interiors and strict collars. The endpoint assertion
uses only the named geometric definitions and their entering-boundary identity.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

/-- The entering-boundary identity and room ordering strictly order all
lower boundary heights on the common forward ray. -/
theorem lower_height_strictMono {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ} (hu : geometry.commonStart < u) :
    StrictMono (fun j => (geometry.room sign j).lower u) := by
  cases m with
  | zero => exact fun j => Fin.elim0 j
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hstart : (geometry.room sign j.castSucc).start < u := by
      rwa [geometry.common_start]
    have horder := ((geometry.room sign j.castSucc).ordered u hstart).1
    have hwidth := inner_collarWidth_eq geometry sign j.castSucc (Nat.succ_lt_succ j.isLt) hu
    change (geometry.room sign j.castSucc).collarWidth u =
      (geometry.room sign j.castSucc).good u - (geometry.room sign j.succ).lower u at hwidth
    linarith

/-- At every forward real coordinate, a positive coupling depth has a
coupled-domain point in none of the strict named pieces or collars. -/
theorem exists_lower_collar_endpoint_outside_cover {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m) (hp : 0 < p.val)
    {u : ℝ} (hu : geometry.commonStart < u) :
    ∃ z : ℂ, z.re = u ∧ z ∈ coupledDomain geometry true p ∧
      (∀ j : Fin m, z ∉ coupledInterior geometry true j p) ∧
      (∀ j : Fin m, z ∉ (geometry.room true j).collar) := by
  let root : Fin m := ⟨0, by have := p.isLt; omega⟩
  let next : Fin m := ⟨1, by have := p.isLt; omega⟩
  let L := (geometry.room true root).good u - (geometry.room true root).collarWidth u
  let z : ℂ := ⟨u, L⟩
  have hre : z.re = u := rfl
  have hheight : signedHeight true z = L := by simp [signedHeight, lateralSign, z]
  have hstart : (geometry.room true root).start < u := by rwa [geometry.common_start]
  have hcollar := (geometry.room true root).collar_positive u hstart
  have hside := (geometry.room true root).side_positive u hstart
  have horder := (geometry.room true root).ordered u hstart
  have hrootBand : z ∈ (geometry.room true root).domain := by
    change _ < z.re ∧ _ < signedHeight true z ∧ signedHeight true z < _
    rw [hre, hheight]
    exact ⟨hstart, horder.1, by dsimp only [L]; linarith [horder.2.1, horder.2.2]⟩
  have hrootp : root < p := hp
  have hdomain : z ∈ coupledDomain geometry true p := by
    refine ⟨root, hrootp.le, hrootBand, ?_⟩
    simp only [hrootp, ite_true, hre, hheight]
    dsimp only [L]
    linarith
  have hnextLower : L = (geometry.room true next).lower u := by
    have hwidth := inner_collarWidth_eq geometry true root (by have := next.isLt; dsimp only [root, next] at *; omega) hu
    change (geometry.room true root).collarWidth u =
      (geometry.room true root).good u - (geometry.room true next).lower u at hwidth
    dsimp only [L]
    linarith
  have hlater (j : Fin m) (hj : j ≠ root) : z ∉ (geometry.room true j).domain := by
    have hne : j.val ≠ root.val := fun h => hj (Fin.ext h)
    have hnextj : next ≤ j := by
      change 1 ≤ j.val
      dsimp only [root] at hne
      omega
    have hlow := (lower_height_strictMono geometry true hu).monotone hnextj
    intro hz
    have hstrict : (geometry.room true j).lower u < L := by simpa only [hre, hheight] using hz.2.1
    rw [← hnextLower] at hlow
    exact (not_lt_of_ge hlow) hstrict
  refine ⟨z, hre, hdomain, ?_, ?_⟩
  · intro j hz
    by_cases hj : j = root
    · subst j
      have hstop := hz.2.2 hrootp
      rw [hre, hheight] at hstop
      exact (lt_irrefl L) hstop
    · exact hlater j hj hz.1
  · intro j hz
    by_cases hj : j = root
    · subst j
      have hstop := (abs_lt.mp hz.2).1
      rw [hre, hheight] at hstop
      dsimp only [L] at hstop
      linarith
    · exact hlater j hj hz.1

end Hilbert16.Separation

#print axioms Hilbert16.Separation.lower_height_strictMono
#print axioms Hilbert16.Separation.exists_lower_collar_endpoint_outside_cover
