import Hilbert16.Blueprint.FlagGeometry
/-! # Real lower bounds and angular starting points -/

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- A lower bound valid on every room is no later than the common angular
start, because a root room contains the entire real ray after that start.
Source: 02-flags.tex:581–634; 03-separation.tex:91–112. -/
theorem angularRooms_real_lower_le_commonStart {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (lower : ℝ)
    (hroom : ∀ sign j (z : ℂ), z ∈ (geometry.room sign j).domain → lower < z.re) :
    lower ≤ geometry.commonStart := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le P.smallestNode.val) P.smallestNode.isLt
  let root : Fin m := ⟨0, hm⟩
  by_contra h
  have hlt : geometry.commonStart < lower := lt_of_not_ge h
  let u : ℝ := (geometry.commonStart + lower) / 2
  have hu : (geometry.room true root).start < u := by
    rw [geometry.common_start]
    dsimp [u]
    linarith
  have hmem : (u : ℂ) ∈ (geometry.room true root).domain :=
    geometry.root_ray root rfl true u hu
  have hbound := hroom true root (u : ℂ) hmem
  simp only [Complex.ofReal_re] at hbound
  dsimp [u] at hbound
  linarith

end Hilbert16.OrdinaryPacketPackages
