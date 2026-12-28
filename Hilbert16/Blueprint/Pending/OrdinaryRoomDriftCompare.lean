import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Vertical drift through a pointwise comparison of drifts -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Obtain `⟨C, hC⟩ := h` and take `C' := A * C`. Fix `i sign j z` with `z` in the room
of `test' i` and `|z.im| ≤ 1`. Then `z` lies in the room of `test (index i)` (`hroom`), so
`hC (index i) sign j z` (at or after the old cut, `hcut`) bounds the old drift by `C * |z.im|`; multiply by `A ≥ 0`
(`mul_le_mul_of_nonneg_left`) and chain with `hle i sign j z` (`le_trans`, `mul_assoc`).
source: 04-calculus.tex:49–52.
constants: C' = A * C. -/
/-- Vertical drift passes through a pointwise comparison: if the rooms of the new tests lie in the
rooms of the old ones and each new drift is at most `A` times the old drift at the same point, the
new family has a drift constant, when each new cut is at or after the old one. This serves affine changes, projections and sections of the
ordinary coordinates, which act on values and real references alike.
Source: 04-calculus.tex:49–52. -/
theorem OrdinaryRoomDrift.of_le {R : PacketRequest m n k b} {n' : ℕ} {b' : Space n'}
    {R' : PacketRequest m n' k b'} {ι ι' : Type} {test : ι → PacketTest F n b R}
    (h : OrdinaryRoomDrift test) (test' : ι' → PacketTest F n' b' R') (index : ι' → ι)
    (A : ℝ) (hA : 0 ≤ A)
    (hroom : ∀ i sign (j : Fin m) z, z ∈ ((test' i).geometry.room sign j).domain →
      |z.im| ≤ 1 → z ∈ ((test (index i)).geometry.room sign j).domain)
    (hle : ∀ i sign (j : Fin m) z, z ∈ ((test' i).geometry.room sign j).domain → |z.im| ≤ 1 →
      ‖(test' i).ordinary.value z - fun l => ((test' i).ordinary.real_reference z.re l : ℂ)‖ ≤
        A * ‖(test (index i)).ordinary.value z -
          fun l => ((test (index i)).ordinary.real_reference z.re l : ℂ)‖)
    (hcut : ∀ i, (test (index i)).workingAnchor - R.backstep ≤
      (test' i).workingAnchor - R'.backstep) :
    OrdinaryRoomDrift test' := by
  unfold OrdinaryRoomDrift at h ⊢
  obtain ⟨C, hC⟩ := h
  refine ⟨A * C, fun i sign j z hz hf hz1 => ?_⟩
  have hold := hC (index i) sign j z (hroom i sign j z hz hz1) ((hcut i).trans hf) hz1
  exact (hle i sign j z hz hz1).trans
    ((mul_le_mul_of_nonneg_left hold hA).trans_eq (mul_assoc A C |z.im|).symm)

end Hilbert16.Blueprint
