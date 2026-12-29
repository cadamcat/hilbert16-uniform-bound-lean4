import Hilbert16.CleanRoom.Calculus.OldReads
/-! # The sizes of the bands at the points of the trials

A served trial runs over the free path of a member of the new family. At its point the rooms of the old test leave every collar of an
earlier band, and a point of the fringe of the new band lies in the fringe of the old one. The old exceptional constants are at most
one more than the new ones. When the two tests have the same logarithms at the point, the old size of the band is at most one more
than the new one, and the defects are the same.
Source: `02-flags.tex:581–634,793–805`; `03-separation.tex:91–172`; `04-calculus.tex:46–77,95–127,223–241`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.ScaleLoss Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The inner edges of the collars lie below the lower contours of all later bands. Source: `02-flags.tex:581–634`. -/
theorem collar_edge_le {P : FreePath F} (G : AngularGeometry P) (sign : Bool) {u : ℝ} (hu : G.commonStart < u) {p j : Fin m} (lt : p < j) :
    (G.room sign p).good u - (G.room sign p).collarWidth u ≤ (G.room sign j).lower u := by
  have step (e : ℕ) (he : p.val + e + 1 < m) : (G.room sign p).good u - (G.room sign p).collarWidth u ≤
      (G.room sign ⟨p.val + e, by omega⟩).good u - (G.room sign ⟨p.val + e, by omega⟩).collarWidth u := by
    induction e with
    | zero => exact le_rfl
    | succ e ih =>
      refine (ih (by omega)).trans ?_
      let i : Fin m := ⟨p.val + e, by omega⟩
      have hi : (G.room sign i).start < u := by rw [G.common_start]; exact hu
      have nested := G.contours_nested sign i (show i.val + 1 < m by change p.val + e + 1 < m; omega) u hu
      have order := (G.room sign i).ordered u hi
      have collar := (G.room sign i).collar_positive u hi
      have side := (G.room sign i).side_positive u hi
      change (G.room sign i).good u - (G.room sign i).collarWidth u ≤
        (G.room sign ⟨i.val + 1, _⟩).good u - (G.room sign ⟨i.val + 1, _⟩).collarWidth u
      linarith [order.2.1]
  have lt' := Fin.lt_def.mp lt
  rw [G.entering_boundary sign j (by omega) u hu]
  have h := step (j.val - 1 - p.val) (by have := j.isLt; omega)
  have e : (⟨p.val + (j.val - 1 - p.val), by have := j.isLt; omega⟩ : Fin m) = ⟨j.val - 1, by have := j.isLt; omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [e] at h
  exact h

section Serving

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
  {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : FrameTrials C near order A}

end Serving

end Hilbert16.CleanRoom
