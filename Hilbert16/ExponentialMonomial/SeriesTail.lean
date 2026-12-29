import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.ExponentialMonomial.Raw
/-!
# Ordinary raw functions of a formal packet series

A coefficient germ that already has a holomorphic representative becomes a
raw function of the ordinary coordinates. Full-length labels use that
representative. The root, when it is shorter than a leaf, uses a supplied
constant, and every proper nonterminal label is zero. A zero germ has to be
represented by the zero function, so an absent leaf vanishes.
Source: 04-calculus.tex:90–109,315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint
open Set

variable {m n k : ℕ} {b : Space n}

/-- Projection onto the ordinary coordinates of an independent chart. -/
def ordinaryProjectionCLM (n k : ℕ) : ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ) (Fin.castAdd k j)

def ordinaryProjection {n k : ℕ} (x : ComplexSpace (n + k)) : ComplexSpace n :=
  ordinaryProjectionCLM n k x

theorem ordinaryProjection_apply {n k : ℕ} (x : ComplexSpace (n + k)) (j : Fin n) :
    ordinaryProjection x j = x (Fin.castAdd k j) := rfl

/-- The ordinary representative, viewed on the independent chart and constant
in the free coordinates. -/
def ordinaryLifted (Tag : Type) {n : ℕ} (k : ℕ) {b : Space n} {c : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b c) : LiftedFunction Tag (n + k) where
  Representative := Tag
  tag := id
  domain := fun _ => ordinaryProjection ⁻¹' A.domain
  domain_open := fun _ => A.domain_open.preimage (ordinaryProjectionCLM n k).continuous
  value := fun _ x => A.value (ordinaryProjection x)
  smooth := fun _ => by
    have hA : AnalyticOnNhd ℂ
        (fun y : ComplexSpace (n + k) => A.value (ordinaryProjection (k := k) y))
        (ordinaryProjection (k := k) ⁻¹' A.domain) := by
      intro y hy
      exact (A.analytic (ordinaryProjection (k := k) y) hy).comp
        (AnalyticAt.pi fun j =>
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
            (Fin.castAdd k j)).analyticAt y)
    exact AnalyticOnNhd.contDiffOn_of_completeSpace (n := (⊤ : ℕ∞))
      (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) hA)
  overlap := fun _ _ _ _ _ => rfl

theorem ordinaryLifted_independent (Tag : Type) {n : ℕ} (k : ℕ) {b : Space n}
    {c : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b c) (node : Fin k → ℕ)
    (depth : ℕ) :
    (ordinaryLifted Tag k A).IndependentBefore node depth := by
  intro r x y _ _ hord _
  exact congrArg A.value (funext fun j => hord j)

/-- The last coordinate of a full-length child is the appended child value. -/
theorem castLeaf_child {m : ℕ} (j : Fin m) (α : Space j.val) (a : ℝ)
    (h : (PacketLabel.child j α a).1.val = m) :
    castLeaf (PacketLabel.child j α a) h j = a := by
  simp only [castLeaf]
  rw [show Fin.cast h.symm j = Fin.last j.val from Fin.ext rfl]
  simp only [PacketLabel.child, Fin.snoc_last]

/-- The earlier coordinates of a full-length child reproduce the prefix. -/
theorem castLeaf_child_prefix {m : ℕ} (j : Fin m) (α : Space j.val) (a : ℝ)
    (h : (PacketLabel.child j α a).1.val = m) :
    PacketLabel.takePrefix (castLeaf (PacketLabel.child j α a) h) j = α := by
  funext i
  simp only [PacketLabel.takePrefix, castLeaf]
  rw [show Fin.cast h.symm ⟨i.val, lt_trans i.isLt j.isLt⟩ = Fin.castSucc i from Fin.ext rfl]
  simp only [PacketLabel.child, Fin.snoc_castSucc]

end Hilbert16.ExponentialMonomial
