import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.BandTailCore
/-! # An early common factor for a finite band request

Source: 03-separation.tex:91–112,174–204; 04-calculus.tex:356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {m n k : ℕ} {b : Space n}

/-- The root and the finitely many requested children determine the factor
before any family or differentiated input bounds are chosen. -/
def bandSourceFactor (i : Fin m) (π : Space i.val)
    (thetaRoot : PacketRequest m n k b → ℝ)
    (thetaChild : ℝ → PacketRequest m n k b → ℝ) (R : PacketRequest m n k b) : ℝ :=
  ((bandChildKeys i R).map fun a => thetaChild a (childReq i π a R)).foldr min (thetaRoot R)

private lemma foldr_min_pos {init : ℝ} {l : List ℝ} (hinit : 0 < init)
    (hl : ∀ x ∈ l, 0 < x) : 0 < l.foldr min init := by
  induction l with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact lt_min (hl x (by simp)) (ih (fun y hy => hl y (by simp [hy])))

private lemma foldr_min_le_init (init : ℝ) (l : List ℝ) :
    l.foldr min init ≤ init := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact (min_le_right x (xs.foldr min init)).trans ih

private lemma foldr_min_le_of_mem {init : ℝ} {l : List ℝ} {x : ℝ} (hx : x ∈ l) :
    l.foldr min init ≤ x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hxys
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hxys)

/- Induct on the finite list of child factors. The empty list gives the
positive root factor. At a cons use positivity of min and its two upper
bounds; map membership identifies every requested child's factor.
No family, input bounds or growth constant enters this finite minimum. -/
theorem bandSourceFactor_spec (i : Fin m) (π : Space i.val)
    (thetaRoot : PacketRequest m n k b → ℝ)
    (thetaChild : ℝ → PacketRequest m n k b → ℝ) (R : PacketRequest m n k b)
    (hroot : 0 < thetaRoot R)
    (hchild : ∀ a ∈ bandChildKeys i R, 0 < thetaChild a (childReq i π a R)) :
    0 < bandSourceFactor i π thetaRoot thetaChild R ∧
      bandSourceFactor i π thetaRoot thetaChild R ≤ thetaRoot R ∧
      ∀ a ∈ bandChildKeys i R,
        bandSourceFactor i π thetaRoot thetaChild R ≤ thetaChild a (childReq i π a R) := by
  dsimp [bandSourceFactor]
  refine ⟨?_, foldr_min_le_init (thetaRoot R) _, ?_⟩
  · apply foldr_min_pos hroot
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact hchild a ha
  · intro a ha
    apply foldr_min_le_of_mem
    exact List.mem_map.mpr ⟨a, ha, rfl⟩

end Hilbert16.IndependentDerivatives
