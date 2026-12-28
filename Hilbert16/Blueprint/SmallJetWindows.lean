import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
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

/-- The point-valued window bounds of a controlled family give anchor-valued window bounds, by the
window supremum of each modulus capped by the common jet bound.
Source: `04-calculus.tex:46–57`; `03-separation.tex:1350–1352`. -/
theorem ControlledPacketTests.positive_jet_small_at_anchor {ι : Type}
    (A : ControlledPacketTests F b R ι) (L : ℝ) (i : ι) (j : Fin n) (a : ℕ) (ha : 0 < a)
    (hM : a ≤ R.jetOrder) (u : ℝ) (hu : (u : ℂ) ∈ (A.test i).ordinary.domain)
    (hf : (A.test i).workingAnchor - R.backstep ≤ u) (hL : |u - (A.test i).path.anchor| ≤ L) :
    ‖realJet a (fun v => ((A.test i).ordinary.real_reference v j : ℂ)) u‖ ≤
      ((A.smallJets L).windowSup L A.commonBound A.commonBound_positive.le).value
        (A.test i).path.anchor :=
  (le_min (A.positive_jet_small L i j a ha hM u hu hf hL)
    (A.ordinary_jet_bound i j a hM u hu hf)).trans
    ((A.smallJets L).le_windowSupValue (by rw [abs_sub_comm]; exact hL))

/-- Anchor-valued window bounds, with a common jet bound on the forward ranges, give point-valued
window bounds by the window supremum of each modulus capped by that bound.
Source: `04-calculus.tex:46–57`; `03-separation.tex:1350–1352`. -/
theorem positive_jet_small_at_point_of_anchor {ι : Type} {test : ι → PacketTest F n b R}
    {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ i j a, a ≤ R.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (test i).ordinary.domain →
      (test i).workingAnchor - R.backstep ≤ u →
      ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤ C)
    (ω : ℝ → VanishingModulus)
    (small : ∀ (L : ℝ) i j a, 0 < a → a ≤ R.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (test i).ordinary.domain → (test i).workingAnchor - R.backstep ≤ u →
        |u - (test i).path.anchor| ≤ L →
        ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤
          (ω L).value (test i).path.anchor) :
    ∀ (L : ℝ) i j a, 0 < a → a ≤ R.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (test i).ordinary.domain → (test i).workingAnchor - R.backstep ≤ u →
        |u - (test i).path.anchor| ≤ L →
        ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤
          ((ω L).windowSup L C hC).value u :=
  fun L i j a ha hM u hu hf hL =>
    (le_min (small L i j a ha hM u hu hf hL) (bound i j a hM u hu hf)).trans
      ((ω L).le_windowSupValue hL)

/-- A member whose working anchor lies within `d` of its anchor has small jets on every window of
length `L` about its working anchor, by the modulus of the window of length `L + d`.
Source: `04-calculus.tex:46–57`; `03-separation.tex:83–85,106–112`. -/
theorem ControlledPacketTests.positive_jet_small_working {ι : Type}
    (A : ControlledPacketTests F b R ι) {d : ℝ}
    (near : ∀ i, |(A.test i).workingAnchor - (A.test i).path.anchor| ≤ d)
    (L : ℝ) (i : ι) (j : Fin n) (a : ℕ) (ha : 0 < a) (hM : a ≤ R.jetOrder) (u : ℝ)
    (hu : (u : ℂ) ∈ (A.test i).ordinary.domain) (hf : (A.test i).workingAnchor - R.backstep ≤ u)
    (hL : |u - (A.test i).workingAnchor| ≤ L) :
    ‖realJet a (fun v => ((A.test i).ordinary.real_reference v j : ℂ)) u‖ ≤
      (A.smallJets (L + d)).value u :=
  A.positive_jet_small (L + d) i j a ha hM u hu hf
    ((abs_sub_le _ _ _).trans (add_le_add hL (near i)))

end Hilbert16.Blueprint
