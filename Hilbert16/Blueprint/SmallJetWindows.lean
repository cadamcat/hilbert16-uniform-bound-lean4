import Hilbert16.Blueprint.PacketTests
/-!
# Window moduli of small ordinary jets

The positive-order ordinary jets of a controlled family are small on every fixed window about the
members' anchors, from the prescribed forward start on, with one modulus for each window length.
The bound may be read at the point or at the anchor: on a controlled family the two forms convert
into each other through the supremum of the modulus over the window, capped by the family's common
jet bound on the forward ranges. A member whose working
anchor lies within a fixed distance of its anchor has small jets on every window about the working
anchor.
Source: `04-calculus.tex:46–57`; `03-separation.tex:83–85,1147–1166,1350–1352`.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- The supremum of a modulus capped by `C` over the window of length `|L|` about a point. -/
def VanishingModulus.windowSupValue (ω : VanishingModulus) (L C x : ℝ) : ℝ :=
  sSup ((fun y => min (ω.value y) C) '' Icc (x - |L|) (x + |L|))

private theorem VanishingModulus.capped_bddAbove (ω : VanishingModulus) (C : ℝ) (s : Set ℝ) :
    BddAbove ((fun y => min (ω.value y) C) '' s) :=
  ⟨C, by rintro _ ⟨y, _, rfl⟩; exact min_le_right _ _⟩

private theorem self_mem_window (L x : ℝ) : x ∈ Icc (x - |L|) (x + |L|) :=
  ⟨by linarith [abs_nonneg L], by linarith [abs_nonneg L]⟩

/-- The capped modulus at a point of the window is at most the window supremum. -/
theorem VanishingModulus.le_windowSupValue (ω : VanishingModulus) {L C x y : ℝ}
    (h : |x - y| ≤ L) : min (ω.value y) C ≤ ω.windowSupValue L C x := by
  have hy : y ∈ Icc (x - |L|) (x + |L|) := by
    obtain ⟨h1, h2⟩ := abs_le.mp h
    constructor <;> linarith [le_abs_self L]
  exact le_csSup (ω.capped_bddAbove C (Icc (x - |L|) (x + |L|))) ⟨y, hy, rfl⟩

/-- The window supremum of a capped vanishing modulus is a vanishing modulus. -/
def VanishingModulus.windowSup (ω : VanishingModulus) (L C : ℝ) (hC : 0 ≤ C) :
    VanishingModulus where
  value := ω.windowSupValue L C
  nonnegative x :=
    le_csSup_of_le (ω.capped_bddAbove C (Icc (x - |L|) (x + |L|)))
      ⟨x, self_mem_window L x, rfl⟩ (le_min (ω.nonnegative x) hC)
  tends_zero := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Y, hY⟩ := eventually_atTop.mp (ω.tends_zero.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨Y + |L|, fun x hx => ?_⟩
    have upper : ω.windowSupValue L C x ≤ ε / 2 := by
      unfold VanishingModulus.windowSupValue
      refine csSup_le ⟨_, x, self_mem_window L x, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (min_le_left _ _).trans (hY y (by linarith [hy.1])).le
    have lower : 0 ≤ ω.windowSupValue L C x :=
      le_csSup_of_le (ω.capped_bddAbove C (Icc (x - |L|) (x + |L|)))
        ⟨x, self_mem_window L x, rfl⟩ (le_min (ω.nonnegative x) hC)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg lower]
    linarith

end Hilbert16.Blueprint
