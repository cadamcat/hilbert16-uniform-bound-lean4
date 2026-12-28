import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinateAdvance
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinateFamily
import Hilbert16.Retest.PrefixSupport
/-!
# Finite iteration of common selected-coordinate families

Each advance is chosen once for the whole family, including the actual
earlier children and the isolation records linking consecutive prefixes.
Source: 03-separation.tex:1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Finite coordinate induction retains common families and every matching
transition, with exactly the prescribed initial family. -/
theorem exists_probe_coordinate_chain
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (X₀ : ProbeCoordinateFamily D ν C.firstBand) :
    ∃ X : ∀ p : Fin m, ProbeCoordinateFamily D ν p,
      X C.firstBand = X₀ ∧ ∀ p hp, ProbeCoordinateTransition hp (X p) (X ⟨p.val + 1, hp⟩) := by
  classical
  let advance : ∀ (p : Fin m) (hp : p.val + 1 < m) (Y : ProbeCoordinateFamily D ν p),
      {Z : ProbeCoordinateFamily D ν ⟨p.val + 1, hp⟩ // ProbeCoordinateTransition hp Y Z} :=
    fun p hp Y => ⟨Classical.choose (exists_probe_coordinate_successor ν first p hp Y),
      Classical.choose_spec (exists_probe_coordinate_successor ν first p hp Y)⟩
  let familyAt : ∀ i (hi : i < m), ProbeCoordinateFamily D ν ⟨i, hi⟩ :=
    fun i => Nat.rec
      (motive := fun i => (hi : i < m) → ProbeCoordinateFamily D ν ⟨i, hi⟩)
      (fun hi => by
        have hroot : C.firstBand = (⟨0, hi⟩ : Fin m) := Fin.ext C.firstBand_zero
        exact hroot ▸ X₀)
      (fun i prev hi => by
        have hip : i < m := by omega
        let p : Fin m := ⟨i, hip⟩
        have hp : p.val + 1 < m := by simpa [p] using hi
        exact (advance p hp (prev hip)).val)
      i
  have familyAt_succ (i : ℕ) (hi : i + 1 < m) :
      familyAt (i + 1) hi =
        let p : Fin m := ⟨i, by omega⟩
        let hp : p.val + 1 < m := by omega
        (advance p hp (familyAt i (by omega))).val := by
    rfl
  let X : ∀ p : Fin m, ProbeCoordinateFamily D ν p := fun p =>
    if hp : p.val = 0 then
      (Fin.ext (C.firstBand_zero.trans hp.symm)) ▸ X₀
    else familyAt p.val p.isLt
  have X_eq (p : Fin m) : X p = familyAt p.val p.isLt := by
    by_cases hp : p.val = 0
    · cases p with
      | mk i hi =>
        simp only at hp
        subst i
        simp [X, familyAt]
    · simp [X, hp]
  refine ⟨X, ?_, ?_⟩
  · simp [X, C.firstBand_zero]
  · intro p hp
    rw [X_eq p, X_eq ⟨p.val + 1, hp⟩, familyAt_succ p.val hp]
    exact (advance p hp (familyAt p.val p.isLt)).property

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
