import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Systems
/-! # Vertical drift of a family with a forward strip and bounded ordinary derivatives -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Apply `OrdinaryRoomDrift.of_vertical_deriv test D`. Fix `i sign j z` in the room
with `|z.im| ≤ 1` and `t ∈ [0, 1]`; put `w := (z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I`, so
`w.re = z.re` and `w.im = t * z.im` (`simp`). The room's first condition gives
`(room sign j).start < z.re`, and `(test i).geometry.common_start sign j` rewrites the start to
`commonStart`. Further `|w.im| = t * |z.im| ≤ |z.im|` (`abs_mul`, `0 ≤ t ≤ 1`), so
`|w.im| < halfWidth` (`hwidth`) and `|w.im| ≤ 1`. Then `hstrip` puts `w` in the ordinary domain
and `hD` bounds the derivative there.
source: 04-calculus.tex:49–52,780–783; 03-separation.tex:78–112 (the forward strip of the rooms).
constants: C = D. -/
/-- Vertical drift on the rooms of a family whose ordinary domains contain the strip from the
angular start on the forward ranges, whose rooms fit the ordinary widths, and whose ordinary derivatives have one bound on
that part of the domain within unit height.
Source: 04-calculus.tex:49–52,780–783; 03-separation.tex:78–112. -/
theorem OrdinaryRoomDrift.of_strip_deriv {R : PacketRequest m n k b} {ι : Type}
    (test : ι → PacketTest F n b R) (D : ℝ)
    (hstrip : ∀ (i : ι) (z : ℂ), (test i).geometry.commonStart < z.re →
      (test i).workingAnchor - R.backstep ≤ z.re →
      |z.im| < (test i).ordinary.halfWidth → z ∈ (test i).ordinary.domain)
    (hwidth : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((test i).geometry.room sign j).domain → |z.im| < (test i).ordinary.halfWidth)
    (hD : ∀ (i : ι) (z : ℂ), z ∈ (test i).ordinary.domain →
      (test i).geometry.commonStart < z.re → |z.im| ≤ 1 →
        ‖deriv (test i).ordinary.value z‖ ≤ D) :
    OrdinaryRoomDrift test := by
  apply OrdinaryRoomDrift.of_vertical_deriv test D
  intro i sign j z hz hf hz1 t ht
  have hstart : (test i).geometry.commonStart < z.re := by
    have h := hz.1
    rwa [(test i).geometry.common_start sign j] at h
  set w : ℂ := (z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I with hw
  have hwre : w.re = z.re := by
    simp [hw]
  have hwim : w.im = t * z.im := by
    simp [hw]
  have hle : |w.im| ≤ |z.im| := by
    rw [hwim, abs_mul]
    calc |t| * |z.im| ≤ 1 * |z.im| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [abs_of_nonneg ht.1]
          exact ht.2
      _ = |z.im| := one_mul _
  have hwhalf : |w.im| < (test i).ordinary.halfWidth :=
    lt_of_le_of_lt hle (hwidth i sign j z hz)
  have hwdomain : w ∈ (test i).ordinary.domain := by
    apply hstrip i w
    · rw [hwre]
      exact hstart
    · rw [hwre]
      exact hf
    · exact hwhalf
  refine ⟨hwdomain, ?_⟩
  apply hD i w hwdomain
  · rw [hwre]
    exact hstart
  · exact le_trans hle hz1

end Hilbert16.Blueprint
